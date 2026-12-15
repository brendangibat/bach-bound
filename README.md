# Bach's explicit bound in Lean 4

A Lean 4 / Mathlib formalization of Bach's explicit bound for the least element outside
a proper subgroup of the unit group, with the constant 3, for **every** modulus q ≥ 2:

```lean
theorem BachBound.Imported.exists_small_not_mem_three
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ BachBound.InSubgroup H n
```

where `BachBound.InSubgroup H n` means `∃ u : (ZMod q)ˣ, (u : ZMod q) = n ∧ u ∈ H`.

The theorem has no hypotheses beyond those shown. The Generalized Riemann Hypothesis
for Dirichlet L-functions is not assumed: it is imported as the proved theorem
`LFunction_eq_zero_re` from
[leanprover-community/riemann-hypothesis](https://github.com/leanprover-community/riemann-hypothesis).

## Main results

All in namespace `BachBound.Imported`:

| Theorem | Statement |
|---|---|
| `exists_small_not_mem_three` | the bound above, unconditional (`Imports/GRH.lean`) |
| `exists_small_not_mem_three_of_grh` | the same bound from `GRHMiller.DirichletLZerosOnLine` (`Imports/UnitComplete.lean`) |
| `character_witness_three_of_grh` | every nonprincipal Dirichlet character χ mod q ≥ 2 has `χ n ≠ 1` for some `0 < n < 3 (log q)²` coprime to q (`Imports/UnitComplete.lean`) |
| `exists_small_nonresidue`, `least_nonresidue_lt` | for an odd prime p, a quadratic non-residue `n < 2 (log p)²` (`Imports/GRH.lean`) |
| `exists_miller_witness_lt` | every odd composite n has a Miller witness `a < 2 (log n)²` (`Imports/GRH.lean`) |

## How the proof is organised

- `Bach.lean` and `Imports/ExplicitFormula.lean`, `Imports/Bounds.lean`: the explicit
  formula with a tapered test function, adapted from Zeta23 and GRHMiller.
- `Imports/UnitBounds.lean`, `UnitLosses.lean`, `UnitLarge.lean`, `UnitPrime.lean`: the
  analytic comparison with both conductor losses, valid for log q ≥ 19.34.
- `Imports/UnitInterval*.lean`, `UnitLowerIntervals.lean`: rational test-parameter boxes
  that extend the analytic range down to log q ≥ 11.92.
- `Imports/UnitCertificate*.lean`, `UnitCompressed*.lean`, `UnitFinite.lean`,
  `UnitCompressedComplete.lean`: kernel-checked (`decide +kernel`) certificates for every
  q ≤ 150528 (log 150528 > 11.92). Each certificate gives a CRT basis of `(ZMod q)ˣ`
  written as words in units below 70; Lean checks every word. The search that proposes
  them (`scripts/`) is untrusted.
- `Imports/UnitComplete.lean`, `Imports/GRH.lean`: assembly, and the discharge of the GRH
  hypothesis with the imported proof.

## Building

Requires the Lean toolchain in `lean-toolchain` (`leanprover/lean4:v4.37.0-rc1`).

```sh
lake exe mathlib/cache get   # Mathlib build cache
lake build
lake env lean Audit.lean
```

`Audit.lean` runs `#print axioms` on every public result and every private certificate
check, and fails if any depends on anything other than `propext`, `Classical.choice` and
`Quot.sound`. The expected output for the main theorem is

```text
'BachBound.Imported.exists_small_not_mem_three' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Name the package in `mathlib/cache`: riemann-hypothesis also defines an executable
called `cache`, and the unqualified `lake exe cache get` runs that one instead.
The build compiles riemann-hypothesis (and its TauCeti dependency) from source unless a
cache for them is available, which takes several hours on one machine.

The certificate modules are generated. From `scripts/`, each of
`generate_residue_certificates.py`, `generate_compressed_certificates.py`,
`generate_complete_certificates.py` and `generate_lower_intervals.py` with `--check`
confirms that the committed files are exactly the generator output;
`python3 -m unittest test_small_unit_search` tests the untrusted search.

## Licence and attribution

Apache-2.0. Portions are adapted from Zeta23 (Copyright (c) 2026 Anthropic, PBC) and
`amrehan/grh-miller`; a Lean 4.37 port of both is vendored in `vendor/zeta23`. See
`NOTICE.md` for sources, revisions and modifications.
