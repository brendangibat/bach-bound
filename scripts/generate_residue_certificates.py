#!/usr/bin/env python3
"""Regenerate the legacy finite interfaces using compact CRT certificates.

The filename and theorem names are retained for compatibility. The reusable
checker and certificate search live in generate_compressed_certificates.py.
"""

import argparse
from pathlib import Path

from generate_compressed_certificates import guard, module as compressed_module

ROOT = Path(__file__).resolve().parents[1]


def module(lo: int, hi: int) -> str:
    content = compressed_module(
        lo, hi, f"exists_small_not_mem_three_of_{lo}_{hi}"
    ).replace(
        "scripts/generate_compressed_certificates.py",
        "scripts/generate_residue_certificates.py",
        1,
    )
    return content.replace("{q : ℕ}\n", "{q : ℕ} [NeZero q]\n")


def aggregate(maximum: int) -> str:
    ranges = [(lo, min(lo + 24, maximum)) for lo in range(151, maximum + 1, 25)]
    parts = [f"import Imports.UnitCertificate{lo}_{hi}\n" for lo, hi in ranges]
    name = f"exists_small_not_mem_three_of_le_{maximum}"
    parts.append(
        "\nnamespace BachBound.Imported\n\n"
        f"/-- Kernel-checked unconditional coverage through {maximum}. -/\n"
        f"theorem {name} {{q : ℕ}} [NeZero q]\n"
        f"    (hq : 2 ≤ q) (hmax : q ≤ {maximum})\n"
        "    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :\n"
        "    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧\n"
        "      Nat.Coprime n q ∧ ¬ InSubgroup H n := by\n"
        "  by_cases h : q ≤ 150\n"
        "  · exact exists_small_not_mem_three_of_le_150 hq h H hH\n"
    )
    for lo, hi in ranges[:-1]:
        parts.append(
            f"  by_cases h{hi} : q ≤ {hi}\n"
            f"  · exact exists_small_not_mem_three_of_{lo}_{hi} (by omega) h{hi} H hH\n"
        )
    lo, hi = ranges[-1]
    parts.append(
        f"  exact exists_small_not_mem_three_of_{lo}_{hi} (by omega) hmax H hH\n"
    )
    parts.append("\n" + guard(name) + "\nend BachBound.Imported\n")
    return "".join(parts)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--max", type=int, default=512, dest="maximum")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    assert args.maximum >= 151
    for lo in range(151, args.maximum + 1, 25):
        hi = min(lo + 24, args.maximum)
        path = ROOT / "Imports" / f"UnitCertificate{lo}_{hi}.lean"
        content = module(lo, hi)
        if args.check:
            assert path.read_text() == content, path
        else:
            path.write_text(content)
    path = ROOT / "Imports" / "UnitFinite.lean"
    content = aggregate(args.maximum)
    if args.check:
        assert path.read_text() == content, path
    else:
        path.write_text(content)
    print(
        f"Certificates verified against generated text through {args.maximum}"
        if args.check
        else f"Generated certificates through {args.maximum}"
    )


if __name__ == "__main__":
    main()
