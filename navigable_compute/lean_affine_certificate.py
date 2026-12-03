"""Proof-carrying export of NCR-006 quotients to the VL-Math GF(2) checker.

The producer's high-pivot basis is retained byte-for-byte. Each row receives
a finite XOR derivation from actual future observer pullbacks, while pivot
columns provide a right-inverse witness. The rendered Lean file asks the
VL-Math checker to decide the packet and exposes its exactness theorems.
"""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import json
import re
from typing import Iterable

from .symbolic_quotient import (
    AffineMap,
    SymbolicQuotient,
    SymbolicSource,
    canonical,
    row_times_matrix,
)
from .symbolic_quotient_verify import verify_symbolic_quotient

WIRE_SCHEMA = "vl-math.binary-affine-certificate.v0.1"
MAX_PACKET_BYTES = 2_000_000
MAX_WITNESS_TERMS = 1_000_000

# A witness atom means: pull this original observer row back through this
# finite action word. Coefficients are in F_2, so a proof is a symmetric set.
_WitnessAtom = tuple[tuple[int, ...], int]


def _xor_proofs(left: frozenset[_WitnessAtom],
                right: frozenset[_WitnessAtom]) -> frozenset[_WitnessAtom]:
    return left.symmetric_difference(right)


def _canonical_basis_with_witnesses(
    entries: Iterable[tuple[int, frozenset[_WitnessAtom]]],
) -> tuple[tuple[int, ...], tuple[frozenset[_WitnessAtom], ...]]:
    """Mirror canonical_basis while applying each GF(2) row operation to proofs."""
    pivots: dict[int, tuple[int, frozenset[_WitnessAtom]]] = {}
    for value, proof in entries:
        if type(value) is not int or value < 0:
            raise ValueError("invalid row in provenance closure")
        row = value
        derivation = proof
        for pivot in sorted(pivots, reverse=True):
            if row & (1 << pivot):
                basis_row, basis_proof = pivots[pivot]
                row ^= basis_row
                derivation = _xor_proofs(derivation, basis_proof)
        if row:
            pivots[row.bit_length() - 1] = (row, derivation)

    # Match the producer's second pass, including the corresponding proof XOR.
    for lower in sorted(pivots):
        for upper in sorted(pivots, reverse=True):
            if upper > lower and pivots[upper][0] & (1 << lower):
                upper_row, upper_proof = pivots[upper]
                lower_row, lower_proof = pivots[lower]
                pivots[upper] = (
                    upper_row ^ lower_row,
                    _xor_proofs(upper_proof, lower_proof),
                )

    order = sorted(pivots, reverse=True)
    return (
        tuple(pivots[p][0] for p in order),
        tuple(pivots[p][1] for p in order),
    )


def _future_row(source: SymbolicSource, word: tuple[int, ...],
                observer: int) -> int:
    """Evaluate Lean wordPullback's head-first word convention as bitsets."""
    row = source.observer_rows[observer]
    for action in reversed(word):
        row = row_times_matrix(row, source.generators[action].rows)
    return row


def _close_with_witnesses(
    source: SymbolicSource,
) -> tuple[tuple[int, ...], tuple[frozenset[_WitnessAtom], ...]]:
    entries = [
        (row, frozenset({((), observer)}))
        for observer, row in enumerate(source.observer_rows)
    ]
    basis, proofs = _canonical_basis_with_witnesses(entries)
    while True:
        closure_entries: list[tuple[int, frozenset[_WitnessAtom]]] = list(
            zip(basis, proofs)
        )
        for row, proof in zip(basis, proofs):
            for action, generator in enumerate(source.generators):
                image = row_times_matrix(row, generator.rows)
                # Prepending an action is dual to right-multiplying by A_action.
                image_proof = frozenset(
                    ((action,) + word, observer)
                    for word, observer in proof
                )
                closure_entries.append((image, image_proof))
        expanded, expanded_proofs = _canonical_basis_with_witnesses(closure_entries)
        if expanded == basis:
            return basis, expanded_proofs
        basis, proofs = expanded, expanded_proofs
        if sum(len(p) for p in proofs) > MAX_WITNESS_TERMS:
            raise ValueError("finite-future generation certificate exceeds witness budget")


@dataclass(frozen=True)
class LeanBinaryAffineCertificate:
    """Finite packet matching VLMath.BinaryAffineCertificate.Packet."""

    source_sha256: str
    quotient_sha256: str
    closure_rounds: int
    width: int
    generators: tuple[AffineMap, ...]
    observer_rows: tuple[int, ...]
    basis_rows: tuple[int, ...]
    # Matrix rows: source coordinate k maps to the rank-bit row R[k,*].
    right_inverse_rows: tuple[int, ...]
    quotient_operators: tuple[AffineMap, ...]
    observer_decoder: tuple[int, ...]
    # Per basis row: (action word, original observer index, F2 coefficient).
    future_witnesses: tuple[tuple[tuple[tuple[int, ...], int, int], ...], ...]

    @property
    def rank(self) -> int:
        return len(self.basis_rows)

    def certificate_dict(self) -> dict:
        return {
            "closure_rounds": self.closure_rounds,
            "rank": self.rank,
            "basis_rows": [str(x) for x in self.basis_rows],
            "right_inverse_rows": [str(x) for x in self.right_inverse_rows],
            "quotient_operators": [op.encode() for op in self.quotient_operators],
            "observer_decoder": [str(x) for x in self.observer_decoder],
            "future_witnesses": [
                [
                    {
                        "word": list(word),
                        "observer": observer,
                        "coefficient": coefficient,
                    }
                    for word, observer, coefficient in witnesses
                ]
                for witnesses in self.future_witnesses
            ],
        }

    def to_dict(self, source: SymbolicSource) -> dict:
        return {
            "schema": WIRE_SCHEMA,
            "source_sha256": self.source_sha256,
            "source": source.encode(),
            "quotient_sha256": self.quotient_sha256,
            "certificate": self.certificate_dict(),
        }

    def encode(self, source: SymbolicSource) -> bytes:
        if not verify_lean_certificate(source, self):
            raise ValueError("independent Lean-certificate audit refused")
        body = self.to_dict(source)
        packet = {**body, "sha256": sha256(canonical(body)).hexdigest()}
        raw = canonical(packet)
        if len(raw) > MAX_PACKET_BYTES:
            raise ValueError("Lean certificate packet exceeds byte budget")
        return raw


def construct_lean_certificate(
    source: SymbolicSource,
    quotient: SymbolicQuotient | None = None,
) -> LeanBinaryAffineCertificate:
    """Build a proof-carrying packet for a checked NCR-006 symbolic quotient."""
    if quotient is None:
        from .symbolic_quotient import construct_symbolic_quotient
        quotient = construct_symbolic_quotient(source)
    if not verify_symbolic_quotient(source, quotient):
        raise ValueError("NCR-006 quotient failed its independent audit")

    basis, proofs = _close_with_witnesses(source)
    if basis != quotient.basis_rows:
        raise ValueError("provenance closure disagrees with canonical NCR-006 basis")

    pivots = tuple(row.bit_length() - 1 for row in basis)
    # In reduced high-pivot form, these columns form an identity matrix.
    for i, pivot in enumerate(pivots):
        for j, row in enumerate(basis):
            if ((row >> pivot) & 1) != int(i == j):
                raise ValueError("canonical pivot columns do not form identity")
    right_inverse = tuple(
        sum((1 << j) for j, pivot in enumerate(pivots) if pivot == coordinate)
        for coordinate in range(source.width)
    )

    witnesses = tuple(
        tuple((word, observer, 1) for word, observer in sorted(proof))
        for proof in proofs
    )
    if sum(len(rows) for rows in witnesses) > MAX_WITNESS_TERMS:
        raise ValueError("finite-future generation certificate exceeds witness budget")

    certificate = LeanBinaryAffineCertificate(
        source_sha256=source.digest,
        quotient_sha256=quotient.digest,
        closure_rounds=quotient.closure_rounds,
        width=source.width,
        generators=source.generators,
        observer_rows=source.observer_rows,
        basis_rows=basis,
        right_inverse_rows=right_inverse,
        quotient_operators=quotient.operators,
        observer_decoder=quotient.observer_decoder,
        future_witnesses=witnesses,
    )
    if not verify_lean_certificate(source, certificate):
        raise ValueError("constructed Lean certificate failed independent audit")
    return certificate


def _dot_parity(left: int, right: int) -> int:
    return (left & right).bit_count() & 1


def _independent_pullback(row: int, matrix_rows: tuple[int, ...]) -> int:
    """Index-oriented implementation, separate from the producer helper."""
    output = 0
    for column, source_row in enumerate(matrix_rows):
        if (row >> column) & 1:
            output ^= source_row
    return output


def verify_lean_certificate(
    source: SymbolicSource,
    certificate: LeanBinaryAffineCertificate,
) -> bool:
    """Independently check every finite equation serialized for the Lean packet."""
    if not isinstance(source, SymbolicSource) or not isinstance(
        certificate, LeanBinaryAffineCertificate
    ):
        return False
    try:
        n = source.width
        rank = certificate.rank
        actions = len(source.generators)
        observers = len(source.observer_rows)
        if (
            certificate.source_sha256 != source.digest
            or certificate.width != n
            or type(certificate.closure_rounds) is not int
            or certificate.closure_rounds < 0
            or rank > n
            or len(certificate.right_inverse_rows) != n
            or len(certificate.quotient_operators) != actions
            or len(certificate.observer_decoder) != observers
            or len(certificate.future_witnesses) != rank
            or any(type(x) is not int or not 0 <= x < 1 << n
                   for x in certificate.basis_rows)
            or any(type(x) is not int or not 0 <= x < 1 << rank
                   for x in certificate.right_inverse_rows)
            or any(type(x) is not int or not 0 <= x < 1 << rank
                   for x in certificate.observer_decoder)
        ):
            return False

        quotient = SymbolicQuotient(
            source_sha256=source.digest,
            dimension=rank,
            basis_rows=certificate.basis_rows,
            operators=certificate.quotient_operators,
            observer_decoder=certificate.observer_decoder,
            closure_rounds=certificate.closure_rounds,
            digest=certificate.quotient_sha256,
        )
        # This verifier uses the separate low-pivot frontier saturation.
        if not verify_symbolic_quotient(source, quotient):
            return False

        # B R = I, where right_inverse_rows[k] encodes R[k,*].
        for i, basis_row in enumerate(certificate.basis_rows):
            for j in range(rank):
                value = 0
                for k, inverse_row in enumerate(certificate.right_inverse_rows):
                    value ^= ((basis_row >> k) & 1) & ((inverse_row >> j) & 1)
                if value != int(i == j):
                    return False

        # Rebuild each basis row from its listed finite-future observer rows.
        for basis_row, witnesses in zip(
            certificate.basis_rows, certificate.future_witnesses
        ):
            rebuilt = 0
            for word, observer, coefficient in witnesses:
                if (
                    type(word) is not tuple
                    or len(word) > 65536
                    or any(type(a) is not int or not 0 <= a < actions for a in word)
                    or type(observer) is not int
                    or not 0 <= observer < observers
                    or type(coefficient) is not int
                    or coefficient not in (0, 1)
                ):
                    return False
                if coefficient:
                    row = source.observer_rows[observer]
                    for action in reversed(word):
                        row = _independent_pullback(
                            row, source.generators[action].rows
                        )
                    rebuilt ^= row
            if rebuilt != basis_row:
                return False

        # Directly recheck transition, bias, and original-observer decoder rows.
        for original, induced in zip(source.generators, certificate.quotient_operators):
            for i, basis_row in enumerate(certificate.basis_rows):
                expected = _independent_pullback(basis_row, original.rows)
                lifted = 0
                for j, other_row in enumerate(certificate.basis_rows):
                    if (induced.rows[i] >> j) & 1:
                        lifted ^= other_row
                if expected != lifted:
                    return False
                if _dot_parity(basis_row, original.bias) != (
                    (induced.bias >> i) & 1
                ):
                    return False

        for observer, decoder in zip(
            source.observer_rows, certificate.observer_decoder
        ):
            decoded = 0
            for i, basis_row in enumerate(certificate.basis_rows):
                if (decoder >> i) & 1:
                    decoded ^= basis_row
            if decoded != observer:
                return False
        return True
    except (TypeError, ValueError, AttributeError, IndexError, OverflowError):
        return False


def _decode_source(doc: object) -> SymbolicSource:
    expected = {"schema", "width", "generators", "observer_rows", "origin", "claim"}
    if type(doc) is not dict or set(doc) != expected:
        raise ValueError("invalid source object")
    if (
        type(doc["generators"]) is not list
        or type(doc["observer_rows"]) is not list
        or doc["schema"] != "navigable-compute.symbolic-affine-source.v0.1"
    ):
        raise ValueError("invalid source schema")

    width = doc["width"]

    def decimal(value: object, bits: int) -> int:
        if type(value) is not str or not value or not value.isascii() or not value.isdecimal():
            raise ValueError("invalid decimal bitset")
        number = int(value)
        if str(number) != value or number.bit_length() > bits:
            raise ValueError("noncanonical or out-of-range bitset")
        return number

    generators = []
    for item in doc["generators"]:
        if type(item) is not dict or set(item) != {"rows", "bias_decimal"}:
            raise ValueError("invalid affine map")
        if type(item["rows"]) is not list:
            raise ValueError("invalid matrix rows")
        generators.append(AffineMap(
            tuple(decimal(row, width) for row in item["rows"]),
            decimal(item["bias_decimal"], width),
        ))
    source = SymbolicSource(
        width,
        tuple(generators),
        tuple(decimal(row, width) for row in doc["observer_rows"]),
        doc["origin"],
    )
    if source.encode() != doc:
        raise ValueError("noncanonical source")
    return source


def decode_lean_certificate(raw: bytes) -> tuple[SymbolicSource, LeanBinaryAffineCertificate]:
    if type(raw) is not bytes or not 0 < len(raw) <= MAX_PACKET_BYTES:
        raise ValueError("invalid bounded Lean certificate")

    def pairs(items):
        out = {}
        for key, value in items:
            if key in out:
                raise ValueError("duplicate JSON field")
            out[key] = value
        return out

    try:
        doc = json.loads(raw.decode("ascii"), object_pairs_hook=pairs)
    except (UnicodeError, json.JSONDecodeError) as exc:
        raise ValueError("malformed Lean certificate JSON") from exc

    required = {"schema", "source_sha256", "source", "quotient_sha256",
                "certificate", "sha256"}
    if type(doc) is not dict or set(doc) != required or doc["schema"] != WIRE_SCHEMA:
        raise ValueError("wrong or noncanonical Lean certificate schema")
    body = {key: value for key, value in doc.items() if key != "sha256"}
    if sha256(canonical(body)).hexdigest() != doc["sha256"] or canonical(doc) != raw:
        raise ValueError("Lean certificate digest or canonical encoding mismatch")

    source = _decode_source(doc["source"])
    if source.digest != doc["source_sha256"]:
        raise ValueError("source digest mismatch")

    packet = doc["certificate"]
    expected = {"closure_rounds", "rank", "basis_rows", "right_inverse_rows",
                "quotient_operators", "observer_decoder", "future_witnesses"}
    if type(packet) is not dict or set(packet) != expected:
        raise ValueError("wrong certificate fields")

    def decimal(value: object, bits: int) -> int:
        if type(value) is not str or not value or not value.isascii() or not value.isdecimal():
            raise ValueError("invalid decimal bitset")
        number = int(value)
        if str(number) != value or number.bit_length() > bits:
            raise ValueError("noncanonical or out-of-range bitset")
        return number

    rank = packet["rank"]
    if type(rank) is not int or not 0 <= rank <= source.width:
        raise ValueError("invalid quotient rank")
    if type(packet["quotient_operators"]) is not list:
        raise ValueError("invalid quotient operators")
    operators = []
    for item in packet["quotient_operators"]:
        if type(item) is not dict or set(item) != {"rows", "bias_decimal"}:
            raise ValueError("invalid quotient affine map")
        if type(item["rows"]) is not list:
            raise ValueError("invalid quotient matrix")
        operators.append(AffineMap(
            tuple(decimal(row, rank) for row in item["rows"]),
            decimal(item["bias_decimal"], rank),
        ))
    if type(packet["future_witnesses"]) is not list:
        raise ValueError("invalid future witnesses")
    future_witnesses = []
    for row_terms in packet["future_witnesses"]:
        if type(row_terms) is not list:
            raise ValueError("invalid witness row")
        terms = []
        for term in row_terms:
            if type(term) is not dict or set(term) != {
                "word", "observer", "coefficient"
            }:
                raise ValueError("invalid future witness term")
            if type(term["word"]) is not list:
                raise ValueError("invalid witness word")
            terms.append((tuple(term["word"]), term["observer"], term["coefficient"]))
        future_witnesses.append(tuple(terms))

    certificate = LeanBinaryAffineCertificate(
        source_sha256=doc["source_sha256"],
        quotient_sha256=doc["quotient_sha256"],
        closure_rounds=packet["closure_rounds"],
        width=source.width,
        generators=source.generators,
        observer_rows=source.observer_rows,
        basis_rows=tuple(decimal(row, source.width) for row in packet["basis_rows"]),
        right_inverse_rows=tuple(decimal(row, rank) for row in packet["right_inverse_rows"]),
        quotient_operators=tuple(operators),
        observer_decoder=tuple(decimal(row, rank) for row in packet["observer_decoder"]),
        future_witnesses=tuple(future_witnesses),
    )
    if not verify_lean_certificate(source, certificate):
        raise ValueError("source-anchored Lean certificate audit refused")
    return source, certificate


def _case(index: str, values: list[str], default: str) -> str:
    expression = default
    for i in reversed(range(len(values))):
        expression = f"if {index}.val = {i} then ({values[i]}) else ({expression})"
    return expression


def _bit_vector_body(bits: int, width: int, index: str) -> str:
    expression = "(0 : F2)"
    for i in reversed(range(width)):
        if (bits >> i) & 1:
            expression = f"if {index}.val = {i} then (1 : F2) else ({expression})"
    return expression


def _bit_vector(bits: int, width: int, index: str) -> str:
    return f"fun {index} => {_bit_vector_body(bits, width, index)}"


def _lean_matrix(rows: tuple[int, ...], columns: int) -> str:
    row_terms = [_bit_vector_body(bits, columns, "j") for bits in rows]
    return f"fun i j => {_case('i', row_terms, '(0 : F2)')}"


def render_lean_certificate(
    source: SymbolicSource,
    certificate: LeanBinaryAffineCertificate,
    *,
    namespace: str = "VLMath.Generated.NCR006Certificate",
) -> str:
    """Render packet data as a Lean module whose Boolean check is by_decide."""
    if not verify_lean_certificate(source, certificate):
        raise ValueError("cannot render an invalid Lean certificate")
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(\\.[A-Za-z_][A-Za-z0-9_]*)*", namespace):
        raise ValueError("invalid Lean namespace")

    n = source.width
    action_count = len(source.generators)
    observer_count = len(source.observer_rows)
    rank = certificate.rank

    source_matrices = [_lean_matrix(generator.rows, n) for generator in source.generators]
    source_biases = [_bit_vector(generator.bias, n, "coordinate")
                     for generator in source.generators]
    observers = [_bit_vector(row, n, "coordinate") for row in source.observer_rows]

    basis = [_bit_vector(row, n, "coordinate") for row in certificate.basis_rows]
    inverse_rows = [_bit_vector(row, rank, "basis")
                    for row in certificate.right_inverse_rows]
    quotient_matrices = [_lean_matrix(operator.rows, rank)
                        for operator in certificate.quotient_operators]
    quotient_biases = [_bit_vector(operator.bias, rank, "coordinate")
                       for operator in certificate.quotient_operators]
    decoders = [_bit_vector(row, rank, "basis")
                for row in certificate.observer_decoder]

    if rank:
        basis_term = f"fun i => {_case('i', basis, '(fun _ => (0 : F2))')}"
        inverse_vectors = [
            f"({_bit_vector(row, rank, 'basis')}) basis"
            for row in certificate.right_inverse_rows
        ]
        inverse_term = f"fun coordinate basis => {_case('coordinate', inverse_vectors, '(0 : F2)')}"
        quotient_terms = [
            f"({matrix}) i j" for matrix in quotient_matrices
        ]
        quotient_term = (
            "fun action i j => "
            + _case("action", quotient_terms, "(0 : F2)")
        )
        bias_vectors = [
            f"({vector}) coordinate" for vector in quotient_biases
        ]
        bias_term = (
            "fun action coordinate => "
            + _case("action", bias_vectors, "(0 : F2)")
        )
        decoder_vectors = [f"({vector}) basis" for vector in decoders]
        decoder_term = (
            "fun observer basis => "
            + _case("observer", decoder_vectors, "(0 : F2)")
        )
        witness_terms = []
        for witnesses in certificate.future_witnesses:
            terms = []
            for word, observer, coefficient in witnesses:
                word_term = "[" + ", ".join(
                    f"({action} : Fin {action_count})" for action in word
                ) + "]"
                terms.append(
                    f"({word_term}, ({observer} : Fin {observer_count}), ({coefficient} : F2))"
                )
            witness_terms.append("[" + ", ".join(terms) + "]")
        future_term = f"fun i => {_case('i', witness_terms, '[]')}"
        transition_terms = [f"({matrix}) i j" for matrix in source_matrices]
        transition_term = _case("action", transition_terms, "(0 : F2)")
        source_bias_terms = [
            f"({vector}) coordinate" for vector in source_biases
        ]
        source_bias_term = _case("action", source_bias_terms, "(0 : F2)")
        observer_terms = [f"({vector}) coordinate" for vector in observers]
        observer_term = _case("observer", observer_terms, "(0 : F2)")
    else:
        basis_term = "fun i => Fin.elim0 i"
        inverse_term = "fun _ basis => Fin.elim0 basis"
        quotient_term = "fun _ i _ => Fin.elim0 i"
        bias_term = "fun _ i => Fin.elim0 i"
        decoder_term = "fun _ basis => Fin.elim0 basis"
        future_term = "fun i => Fin.elim0 i"
        transition_terms = [f"({matrix}) i j" for matrix in source_matrices]
        transition_term = _case("action", transition_terms, "(0 : F2)")
        source_bias_terms = [f"({vector}) coordinate" for vector in source_biases]
        source_bias_term = _case("action", source_bias_terms, "(0 : F2)")
        observer_terms = [f"({vector}) coordinate" for vector in observers]
        observer_term = _case("observer", observer_terms, "(0 : F2)")

    return f"""import VLMath.Core.BinaryAffineCertificate

namespace {namespace}

open VLMath.BinaryAffineCertificate

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

def source : Source {n} (Fin {action_count}) (Fin {observer_count}) where
  transition := fun action i j => {transition_term}
  bias := fun action coordinate => {source_bias_term}
  observerRows := fun observer coordinate => {observer_term}

def certificate : Packet {n} (Fin {action_count}) (Fin {observer_count}) source where
  rank := {rank}
  basisRows := {basis_term}
  rightInverse := {inverse_term}
  quotientMatrices := {quotient_term}
  quotientBias := {bias_term}
  observerDecoder := {decoder_term}
  futureWitnesses := {future_term}

theorem certificate_accepted : verify source certificate = true := by
  decide

theorem certificate_rows_exact :
    packetRowSpace certificate = futureRowSpace source :=
  packetRowSpace_eq_futureRowSpace source certificate
    (verify_sound source certificate certificate_accepted)

theorem certificate_coordinates_exact (left right : Fin {n} → F2) :
    project certificate left = project certificate right ↔
      futureIndistinguishable source left right :=
  project_eq_iff_futureIndistinguishable source certificate
    (verify_sound source certificate certificate_accepted) left right

theorem certificate_execution_exact (left right : Fin {n} → F2) :
    project certificate left = project certificate right ↔
      ∀ word : List (Fin {action_count}), ∀ observer : Fin {observer_count},
        observe source observer (wordState source word left) =
          observe source observer (wordState source word right) :=
  (certificate_coordinates_exact left right).trans
    (futureIndistinguishable_iff_futureObserverOutputs source left right)

theorem certificate_transition_exact
    (action : Fin {action_count}) (state : Fin {n} → F2) :
    project certificate (sourceStep source action state) =
      quotientStep certificate action (project certificate state) :=
  project_sourceStep source certificate
    (verify_sound source certificate certificate_accepted) action state

end {namespace}
"""


def encode_lean_certificate(
    source: SymbolicSource,
    certificate: LeanBinaryAffineCertificate,
) -> bytes:
    """Canonical source-bound wire encoding with independent semantic replay."""
    return certificate.encode(source)


def certificate_summary(certificate: LeanBinaryAffineCertificate) -> dict:
    return {
        "rank": certificate.rank,
        "width": certificate.width,
        "right_inverse_rows": list(certificate.right_inverse_rows),
        "witness_term_count": sum(
            len(row) for row in certificate.future_witnesses
        ),
        "quotient_sha256": certificate.quotient_sha256,
    }
