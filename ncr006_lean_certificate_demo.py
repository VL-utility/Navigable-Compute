"""Generate a concrete NCR-006 certificate as a compilable VL-Math Lean module."""

from __future__ import annotations

import argparse
import json
from pathlib import Path

from navigable_compute.lean_affine_certificate import (
    certificate_summary,
    construct_lean_certificate,
    decode_lean_certificate,
    encode_lean_certificate,
    render_lean_certificate,
)
from navigable_compute.symbolic_quotient import (
    AffineMap,
    SymbolicSource,
    construct_symbolic_quotient,
)


def source_fixture() -> SymbolicSource:
    """Two-bit shear: a one-bit present observer misses a future distinction."""
    return SymbolicSource(
        2,
        (AffineMap((0b11, 0b10), 0),),
        (0b01,),
        "ncr006-vl-math-two-bit-shear",
    )


def build(output: Path) -> dict:
    source = source_fixture()
    quotient = construct_symbolic_quotient(source)
    certificate = construct_lean_certificate(source, quotient)
    encoded = encode_lean_certificate(source, certificate)
    decoded_source, decoded_certificate = decode_lean_certificate(encoded)
    if decoded_source != source or decoded_certificate != certificate:
        raise RuntimeError("certificate wire round-trip changed the mathematics")

    output.parent.mkdir(parents=True, exist_ok=True)
    output.write_text(
        render_lean_certificate(source, certificate),
        encoding="utf-8",
    )
    return {
        "wire_schema": "vl-math.binary-affine-certificate.v0.1",
        "source_sha256": source.digest,
        "certificate_sha256": json.loads(encoded)["sha256"],
        "lean_file": str(output),
        "packet_bytes": len(encoded),
        "certificate": certificate_summary(certificate),
        "expected_future_basis": list(quotient.basis_rows),
        "scope": "exact declared GF(2) affine source; not external runtime evidence",
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument(
        "--output",
        default="VL-Math/NCR006GeneratedCertificate.lean",
        help="path for the generated Lean verification module",
    )
    args = parser.parse_args()
    print(json.dumps(build(Path(args.output)), sort_keys=True, separators=(",", ":")))
