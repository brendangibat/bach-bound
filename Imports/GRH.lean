import Imports.UnitFinite
import Imports.UnitCompressedFinite
import Imports.UnitComplete
import Imports.UnitLowerBounds
import Main
import Imports.ExplicitFormula
import Imports.Bounds
import Imports.UnitBounds
import Imports.UnitLosses
import Imports.UnitIntervalBounds

noncomputable section

namespace BachBound.Imported

/-- The full upstream GRH has exactly GRHMiller’s Dirichlet L-function interface. -/
theorem allCharacterGRH : GRHMiller.DirichletLZerosOnLine :=
  LFunction_eq_zero_re

theorem primitiveGRH : BachBound.PrimitiveGRH :=
  LFunction_eq_zero_re_of_isPrimitive

/-- The original NUM2 proposition, now discharged using the proved upstream GRH. -/
theorem primeSeparation_from_import : PrimeSeparationHypothesis :=
  primeSeparation allCharacterGRH

/-- The sharp prime bound has no remaining analytic or GRH parameters. -/
theorem exists_small_nonresidue (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 2 * Real.log (p : ℝ) ^ 2 ∧ ¬ IsSquare (n : ZMod p) :=
  exists_small_nonresidue_of_grh allCharacterGRH p hp

theorem least_nonresidue_lt (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ n : ℕ, ¬ IsSquare (n : ZMod p) ∧ (n : ℝ) < 2 * Real.log (p : ℝ) ^ 2 ∧
      ∀ m : ℕ, ¬ IsSquare (m : ZMod p) → n ≤ m :=
  least_nonresidue_lt_of_grh allCharacterGRH p hp

/-- Unconditional subgroup bound at the constant and endpoint proved upstream. -/
theorem exists_small_not_mem {q : ℕ} [NeZero q]
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ 270 * (Real.log (q : ℝ) + 1) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ BachBound.InSubgroup H n :=
  subgroup_bound allCharacterGRH H hH

/-- The general numerical interface, discharged using the imported GRH. -/
theorem unitSeparation_from_import : UnitSeparationHypothesis :=
  unitSeparation allCharacterGRH

/-- The strict constant-3 bound for every q ≥ 2, with all inputs discharged. -/
theorem exists_small_not_mem_three
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ BachBound.InSubgroup H n :=
  exists_small_not_mem_three_of_grh allCharacterGRH hq H hH

/-- info: 'BachBound.Imported.unitSeparation_from_import' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unitSeparation_from_import

/-- info: 'BachBound.Imported.exists_small_not_mem_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_small_not_mem_three

/-- Bach’s constant-2 Miller witness theorem, directly from GRHMiller. -/
theorem exists_miller_witness_lt {n : ℕ} (hodd : Odd n)
    (h1 : 1 < n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ a < n ∧ (a : ℝ) < 2 * Real.log n ^ 2 ∧
      GRHMiller.IsMillerWitness n a :=
  Bach.exists_miller_witness_lt allCharacterGRH hodd h1 hnp

end BachBound.Imported
