"""NCR-006 to VL-Math proof-carrying certificate bridge tests."""

from dataclasses import replace
import json
import unittest

from navigable_compute.symbolic_quotient import (
    AffineMap, SymbolicSource, construct_symbolic_quotient,
)
from navigable_compute.lean_affine_certificate import (
    construct_lean_certificate,
    decode_lean_certificate,
    encode_lean_certificate,
    render_lean_certificate,
    verify_lean_certificate,
)


def two_bit_shear():
    """Present observer sees x0; one shear action exposes hidden x1."""
    return SymbolicSource(
        2,
        (AffineMap((0b11, 0b10), 0),),
        (0b01,),
        "ncr006-vl-math-two-bit-shear",
    )


def large_hidden_source(width=128, observed=3):
    hidden = width - observed
    generators = []
    for g in range(observed):
        shift = (1, 7, 13)[g] % hidden
        rows = [1 << i for i in range(width)]
        for i in range(observed, width):
            rows[i] = 1 << (observed + ((i - observed + shift) % hidden))
        rows[observed] ^= 1 << ((g + 1) % observed)
        generators.append(
            AffineMap(tuple(rows), (1 << g) | (1 << (observed + shift)))
        )
    return SymbolicSource(
        width,
        tuple(generators),
        tuple(1 << i for i in range(observed)),
        "lean-certificate-128-bit-hidden-family",
    )


class LeanAffineCertificateTests(unittest.TestCase):
    def test_shear_exports_canonical_basis_and_right_inverse(self):
        source = two_bit_shear()
        quotient = construct_symbolic_quotient(source)
        certificate = construct_lean_certificate(source, quotient)

        self.assertEqual(quotient.basis_rows, (0b10, 0b01))
        self.assertEqual(certificate.basis_rows, quotient.basis_rows)
        self.assertEqual(certificate.right_inverse_rows, (0b10, 0b01))
        self.assertEqual(certificate.quotient_operators[0].rows, (0b01, 0b11))
        self.assertEqual(certificate.observer_decoder, (0b10,))
        self.assertEqual(
            certificate.future_witnesses,
            (
                (((), 0, 1), ((0,), 0, 1)),
                (((), 0, 1),),
            ),
        )
        self.assertTrue(verify_lean_certificate(source, certificate))

    def test_canonical_wire_roundtrip_and_rehashed_semantic_refusal(self):
        source = two_bit_shear()
        quotient = construct_symbolic_quotient(source)
        certificate = construct_lean_certificate(source, quotient)
        encoded = encode_lean_certificate(source, certificate)
        decoded_source, decoded_certificate = decode_lean_certificate(encoded)
        self.assertEqual(decoded_source, source)
        self.assertEqual(decoded_certificate, certificate)

        packet = json.loads(encoded)
        packet["certificate"]["right_inverse_rows"] = ["0", "0"]
        from hashlib import sha256
        from navigable_compute.symbolic_quotient import canonical
        body = {k: v for k, v in packet.items() if k != "sha256"}
        packet["sha256"] = sha256(canonical(body)).hexdigest()
        self.assertRaises(
            ValueError, decode_lean_certificate, canonical(packet)
        )

    def test_independent_checker_rejects_each_certificate_witness_class(self):
        source = two_bit_shear()
        quotient = construct_symbolic_quotient(source)
        certificate = construct_lean_certificate(source, quotient)

        bad_inverse = replace(certificate, right_inverse_rows=(0, 0))
        self.assertFalse(verify_lean_certificate(source, bad_inverse))

        bad_generation = replace(
            certificate,
            future_witnesses=((), certificate.future_witnesses[1]),
        )
        self.assertFalse(verify_lean_certificate(source, bad_generation))

        bad_transition = replace(
            certificate,
            quotient_operators=(AffineMap((0, 0), 0),),
        )
        self.assertFalse(verify_lean_certificate(source, bad_transition))

        bad_decoder = replace(certificate, observer_decoder=(0,))
        self.assertFalse(verify_lean_certificate(source, bad_decoder))

    def test_renderer_exposes_lean_decision_and_semantic_theorems(self):
        source = two_bit_shear()
        quotient = construct_symbolic_quotient(source)
        certificate = construct_lean_certificate(source, quotient)
        lean = render_lean_certificate(source, certificate)
        self.assertIn("theorem certificate_accepted", lean)
        self.assertIn("by\n  decide", lean)
        self.assertIn("certificate_rows_exact", lean)
        self.assertIn("certificate_execution_exact", lean)
        self.assertIn("certificate_transition_exact", lean)


    def test_128_bit_source_exports_compact_three_bit_certificate(self):
        source = large_hidden_source()
        quotient = construct_symbolic_quotient(source)
        certificate = construct_lean_certificate(source, quotient)
        self.assertEqual((source.width, certificate.rank), (128, 3))
        self.assertEqual(certificate.basis_rows, (0b100, 0b010, 0b001))
        self.assertEqual(certificate.right_inverse_rows[:3], (0b100, 0b010, 0b001))
        self.assertEqual(certificate.right_inverse_rows[3:], (0,) * 125)
        self.assertEqual(certificate.observer_decoder, (0b100, 0b010, 0b001))
        self.assertEqual(sum(len(row) for row in certificate.future_witnesses), 3)
        self.assertTrue(verify_lean_certificate(source, certificate))
        wire = encode_lean_certificate(source, certificate)
        self.assertLess(len(wire), 10_000)
        self.assertLess(len(render_lean_certificate(source, certificate)), 100_000)


if __name__ == "__main__":
    unittest.main()
