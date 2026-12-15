import Imports.GRH
import Imports.UnitCompressedAudit

/-! Kernel dependency regression checks. These inspect elaborated declarations,
not Lean source text. A new axiom or accidental incomplete proof in any audited theorem fails this file.
The original interfaces retain their explicit EF and numerical inputs; the final
imported interfaces below discharge them, including UnitSeparationHypothesis
and the constant-3 subgroup bound for every q ≥ 2. -/

/-- info: 'BachBound.primitiveGRH_of_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.primitiveGRH_of_all

/-- info: 'BachBound.cutoff_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.cutoff_pos

/-- info: 'BachBound.cutoff_mono_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.cutoff_mono_constant

/-- info: 'BachBound.cutoff_mono_modulus' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.cutoff_mono_modulus

/-- info: 'BachBound.inSubgroup_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.inSubgroup_one

/-- info: 'BachBound.not_inSubgroup_of_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.not_inSubgroup_of_character

/-- info: 'BachBound.two_le_of_nonresidue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.two_le_of_nonresidue

/-- info: 'BachBound.all_squares_mod_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.all_squares_mod_two

/-- info: 'BachBound.least_of_bounded_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.least_of_bounded_witness

/-- info: 'BachBound.ordinate_eq_im' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.ordinate_eq_im

/-- info: 'BachBound.weighted_norm_sum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.weighted_norm_sum_nonneg

/-- info: 'BachBound.primitive_reduction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.primitive_reduction

-- Boundary checks exercise the unit predicate and the excluded prime.
example : BachBound.InSubgroup (⊥ : Subgroup (ZMod 5)ˣ) 1 := BachBound.inSubgroup_one _

example : ¬ BachBound.InSubgroup (⊤ : Subgroup (ZMod 5)ˣ) 0 := by
  let : Fact (1 < (5 : ℕ)) := ⟨by norm_num⟩
  rintro ⟨u, hu, _⟩
  exact Units.ne_zero u hu

example (n : ℕ) : IsSquare (n : ZMod 2) := BachBound.all_squares_mod_two _

-- Normalization check: strengthening the constant preserves a strict witness bound.
example {q n : ℕ} (h : (n : ℝ) < BachBound.cutoff 2 q) :
    (n : ℝ) < BachBound.cutoff 3 q :=
  h.trans_le (BachBound.cutoff_mono_constant (by norm_num) q)

/-- info: 'BachBound.continuous_reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.continuous_reflected

/-- info: 'BachBound.compact_reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.compact_reflected

/-- info: 'BachBound.autocorrelation_eq_convolution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.autocorrelation_eq_convolution

/-- info: 'BachBound.autocorrelation_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.autocorrelation_regular

/-- info: 'BachBound.fourier_eq_mathlib' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.fourier_eq_mathlib

/-- info: 'BachBound.fourier_reflected' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.fourier_reflected

/-- info: 'BachBound.fourier_autocorrelation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.fourier_autocorrelation

/-- info: 'BachBound.explicit_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.explicit_formula

/-- info: 'BachBound.zero_sum_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.zero_sum_nonneg

/-- info: 'BachBound.primeSide_le_gammaSide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.primeSide_le_gammaSide

/-- info: 'BachBound.separating_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.separating_character

/-- info: 'BachBound.quadratic_character' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.quadratic_character

/-- info: 'BachBound.separating_test_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.separating_test_two

/-- info: 'BachBound.separating_test_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.separating_test_three

/-- info: 'BachBound.exists_character_witness_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.exists_character_witness_three

/-- info: 'BachBound.exists_small_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.exists_small_not_mem

/-- info: 'BachBound.exists_small_nonresidue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.exists_small_nonresidue

/-- info: 'BachBound.least_nonresidue_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.least_nonresidue_lt

-- Interface checks: the prime branch needs no unit-separation hypothesis;
-- positivity needs neither the explicit formula nor either numerical hypothesis.
example (hGRH : BachBound.PrimitiveGRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (f : BachBound.TestFunction) :
    0 ≤ (∑' ρ, BachBound.zeroTerm χ (BachBound.autocorrelation f.toFun) ρ).re :=
  BachBound.zero_sum_nonneg hGRH χ hχ f

example (hEF : BachBound.ExplicitFormulaHypothesis)
    (hNUM2 : BachBound.PrimeSeparationHypothesis) (hGRH : BachBound.PrimitiveGRH)
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ n : ℕ, ¬ IsSquare (n : ZMod p) ∧ (n : ℝ) < 2 * Real.log (p : ℝ) ^ 2 ∧
      ∀ m : ℕ, ¬ IsSquare (m : ZMod p) → n ≤ m :=
  BachBound.least_nonresidue_lt hEF hNUM2 hGRH p hp

example (hEF : BachBound.ExplicitFormulaHypothesis)
    (hNUM3 : BachBound.UnitSeparationHypothesis) (hGRH : BachBound.PrimitiveGRH)
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ BachBound.InSubgroup H n :=
  BachBound.exists_small_not_mem hEF hNUM3 hGRH hq H hH

-- These interface checks accept only the upstream GRH proposition.
example (hGRH : GRHMiller.DirichletLZerosOnLine)
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ n : ℕ, ¬ IsSquare (n : ZMod p) ∧ (n : ℝ) < 2 * Real.log (p : ℝ) ^ 2 ∧
      ∀ m : ℕ, ¬ IsSquare (m : ZMod p) → n ≤ m :=
  BachBound.Imported.least_nonresidue_lt_of_grh hGRH p hp

example (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ n : ℕ, ¬ IsSquare (n : ZMod p) ∧ (n : ℝ) < 2 * Real.log (p : ℝ) ^ 2 ∧
      ∀ m : ℕ, ¬ IsSquare (m : ZMod p) → n ≤ m :=
  BachBound.Imported.least_nonresidue_lt p hp

/-- info: 'BachBound.Imported.prime_character_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.prime_character_witness

/-- info: 'BachBound.Imported.primeSeparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.primeSeparation

/-- info: 'BachBound.Imported.explicitFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.explicitFormula

/-- info: 'BachBound.Imported.exists_small_nonresidue_of_grh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.exists_small_nonresidue_of_grh

/-- info: 'BachBound.Imported.least_nonresidue_lt_of_grh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.least_nonresidue_lt_of_grh

/-- info: 'BachBound.Imported.allCharacterGRH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.allCharacterGRH

/-- info: 'BachBound.Imported.exists_small_nonresidue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.exists_small_nonresidue

/-- info: 'BachBound.Imported.least_nonresidue_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.least_nonresidue_lt

-- Emit the main results as well as guarding them, for the verification transcript.
#print axioms BachBound.Imported.least_nonresidue_lt_of_grh
#print axioms BachBound.Imported.least_nonresidue_lt

/-- info: 'BachBound.Imported.weighted_character_sum_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.weighted_character_sum_ge

/-- info: 'BachBound.Imported.primeSide_eq_weighted_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.primeSide_eq_weighted_sum

/-- info: 'BachBound.Imported.primeSide_ge_conductor_losses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.primeSide_ge_conductor_losses

/-- info: 'BachBound.Imported.character_witness_three_of_le_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.character_witness_three_of_le_cutoff

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_le_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.exists_small_not_mem_three_of_le_cutoff

/-- info: 'BachBound.Imported.le_cutoff_three_of_le_forty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.le_cutoff_three_of_le_forty

/-- info: 'BachBound.Imported.subgroup_mod_two_eq_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.subgroup_mod_two_eq_top

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_le_forty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.exists_small_not_mem_three_of_le_forty

-- The existing unqualified imported name still has constant 270.
-- This guard audits that existing theorem; it does not certify constant 3.
/-- info: 'BachBound.Imported.exists_small_not_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.exists_small_not_mem

example {q : ℕ} [NeZero q] (hq : 2 ≤ q) (hq40 : q ≤ 40)
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ BachBound.InSubgroup H n :=
  BachBound.Imported.exists_small_not_mem_three_of_le_forty hq hq40 H hH

#print axioms BachBound.Imported.primeSide_ge_conductor_losses
#print axioms BachBound.Imported.exists_small_not_mem_three_of_le_forty

-- General constant-3 progress: decay losses, odd middle range, and explicit large range.

/-- info: 'BachBound.Imported.character_witness_three_of_odd_half_cutoff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.character_witness_three_of_odd_half_cutoff

/-- info: 'BachBound.Imported.half_le_cutoff_three_of_le_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.half_le_cutoff_three_of_le_128

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_odd_le_128' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.exists_small_not_mem_three_of_odd_le_128

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_prime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.exists_small_not_mem_three_of_prime

/-- info: 'BachBound.Imported.sum_log_primeFactors_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.sum_log_primeFactors_le

/-- info: 'BachBound.Imported.sum_vonMangoldt_div_nonunit_le_primeFactors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.sum_vonMangoldt_div_nonunit_le_primeFactors

/-- info: 'BachBound.Imported.primeFactors_cost_le_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.primeFactors_cost_le_split

/-- info: 'BachBound.Imported.primeFactors_cost_le_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.primeFactors_cost_le_threshold

/-- info: 'BachBound.Imported.primeFactors_card_le_log' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.primeFactors_card_le_log

/-- info: 'BachBound.Imported.tapered_weight_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.tapered_weight_le

/-- info: 'BachBound.Imported.tapered_nonunit_loss_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.tapered_nonunit_loss_le

/-- info: 'BachBound.Imported.conductor_losses_le_twice_nonunit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.conductor_losses_le_twice_nonunit

/-- info: 'BachBound.Imported.primeSide_tapered_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.primeSide_tapered_ge

/-- info: 'BachBound.Imported.primeSide_tapered_ge_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.primeSide_tapered_ge_threshold

/-- info: 'BachBound.Imported.tapered_full_sum_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.tapered_full_sum_ge

/-- info: 'BachBound.Imported.log_sq_le_div_thousand' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.log_sq_le_div_thousand

/-- info: 'BachBound.Imported.tapered_loss_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.tapered_loss_budget

/-- info: 'BachBound.Imported.tapered_comparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.tapered_comparison

/-- info: 'BachBound.Imported.largeTestParameter_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.largeTestParameter_spec

/-- info: 'BachBound.Imported.unit_analytic_contra' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.unit_analytic_contra

/-- info: 'BachBound.Imported.character_witness_three_of_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.character_witness_three_of_large

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_large' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.exists_small_not_mem_three_of_large

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_exp_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.exists_small_not_mem_three_of_exp_le

-- A composite modulus beyond the full-representative cutoff, without GRH.
example (H : Subgroup (ZMod 45)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (45 : ℝ) ^ 2 ∧
      Nat.Coprime n 45 ∧ ¬ BachBound.InSubgroup H n :=
  BachBound.Imported.exists_small_not_mem_three_of_odd_le_128
    (by norm_num) (by norm_num) (by norm_num) H hH

-- The large-range interface requires only imported GRH and its explicit threshold.
example (hGRH : GRHMiller.DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (hq : Real.exp 19.34 ≤ (q : ℝ))
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ BachBound.InSubgroup H n :=
  BachBound.Imported.exists_small_not_mem_three_of_exp_le hGRH hq H hH

#print axioms BachBound.Imported.tapered_comparison
#print axioms BachBound.Imported.exists_small_not_mem_three_of_large
#print axioms BachBound.Imported.exists_small_not_mem_three_of_odd_le_128

/-- info: 'BachBound.Imported.tapered_comparison_conductor_losses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.tapered_comparison_conductor_losses

-- Middle-range improvements: every new declaration is axiom-guarded.

/-- info: 'BachBound.Imported.log_sq_le_scaled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.log_sq_le_scaled

/-- info: 'BachBound.Imported.tapered_loss_budget_sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.tapered_loss_budget_sharp

/-- info: 'BachBound.Imported.half_lt_cutoff_three_of_le_150' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.half_lt_cutoff_three_of_le_150

/-- info: 'BachBound.Imported.character_witness_three_of_neg_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.character_witness_three_of_neg_one

/-- info: 'BachBound.Imported.character_witness_three_of_neg_one_product' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.character_witness_three_of_neg_one_product

/-- info: 'BachBound.Imported.neg_one_product_of_even_le_150' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.neg_one_product_of_even_le_150

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_le_150' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.exists_small_not_mem_three_of_le_150

-- The formerly first missing even modulus and the new elementary endpoint.
example (H : Subgroup (ZMod 42)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (42 : ℝ) ^ 2 ∧
      Nat.Coprime n 42 ∧ ¬ BachBound.InSubgroup H n :=
  BachBound.Imported.exists_small_not_mem_three_of_le_150 (by norm_num) (by norm_num) H hH

example (H : Subgroup (ZMod 150)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (150 : ℝ) ^ 2 ∧
      Nat.Coprime n 150 ∧ ¬ BachBound.InSubgroup H n :=
  BachBound.Imported.exists_small_not_mem_three_of_le_150 (by norm_num) (by norm_num) H hH

-- The sharpened budget is checked at its exact endpoints.
example :
    2 * (20000 * (64 + 12000 / (64 - 1)) +
      4 * Real.log 20000 ^ 2 * (12000 / Real.log 2))
      ≤ (12000 / 5) * (20000 / 2 + Real.log 20000) :=
  BachBound.Imported.tapered_loss_budget_sharp (by norm_num) (by norm_num)

-- Direct conductor comparison: every new theorem is axiom-guarded.

/-- info: 'BachBound.Imported.prime_power_triangle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.prime_power_triangle_le

/-- info: 'BachBound.Imported.nonunit_triangle_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.nonunit_triangle_le

/-- info: 'BachBound.Imported.tapered_weight_le_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.tapered_weight_le_triangle

/-- info: 'BachBound.Imported.tapered_nonunit_loss_le_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.tapered_nonunit_loss_le_triangle

/-- info: 'BachBound.Imported.conductor_losses_le_nonunit_add_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.conductor_losses_le_nonunit_add_quotient

/-- info: 'BachBound.Imported.primeSide_tapered_ge_triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.primeSide_tapered_ge_triangle

/-- info: 'BachBound.Imported.primeFactors_sum_le_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.primeFactors_sum_le_affine

/-- info: 'BachBound.Imported.prime_mem_lossPrimes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.prime_mem_lossPrimes

/-- info: 'BachBound.Imported.log_le_dyadic_tangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.log_le_dyadic_tangent

/-- info: 'BachBound.Imported.lossPrimes_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.lossPrimes_cost

/-- info: 'BachBound.Imported.primeFactors_cost_le_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.primeFactors_cost_le_affine

/-- info: 'BachBound.Imported.lossPrimes_card_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.lossPrimes_card_correction

/-- info: 'BachBound.Imported.primeFactors_card_le_affine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.primeFactors_card_le_affine

/-- info: 'BachBound.Imported.primeFactors_conductor_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.primeFactors_conductor_budget

/-- info: 'BachBound.Imported.log_conductor_endpoint_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.log_conductor_endpoint_bounds

/-- info: 'BachBound.Imported.log_bounds_of_conductor_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.log_bounds_of_conductor_endpoint

/-- info: 'BachBound.Imported.tapered_conductor_budget' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.tapered_conductor_budget

/-- info: 'BachBound.Imported.tapered_sum_sub_gamma_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.tapered_sum_sub_gamma_ge

/-- info: 'BachBound.Imported.sharpTestParameter_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.sharpTestParameter_spec

/-- info: 'BachBound.Imported.tapered_comparison_conductor_losses_sharp' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.tapered_comparison_conductor_losses_sharp

/-- info: 'BachBound.Imported.primitive_conductor_three_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.primitive_conductor_three_le

-- Numerical endpoint of the budget actually used by the character contradiction.
example :
    (22 - 1.0985) * (38.091 / 2 + Real.log 38.091)
        + ((38.091 + Real.log 38.091) * (117 / 50 + 22 / 31)
          + Real.log 38.091 ^ 2 * (7 / 2 + 22 / Real.log 32))
        + 0.35 * 38.091 + 2 * Real.log 38.091 ^ 2
      < 0.445 * 38.091 ^ 2 + (1.968 * Real.log 38.091 - 2.213) * 38.091
          - 2 * Real.log 38.091 ^ 2 - 1.038 * Real.log 38.091 - 31.15 :=
  BachBound.Imported.tapered_conductor_budget (by norm_num) (by norm_num)

#print axioms BachBound.Imported.tapered_comparison_conductor_losses_sharp
#print axioms BachBound.Imported.exists_small_not_mem_three_of_exp_le

-- Retained initial Abel sum and the lowered conductor comparison.

/-- info: 'BachBound.Imported.primeFactors_conductor_budget_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.primeFactors_conductor_budget_tight

/-- info: 'BachBound.Imported.mangoldt_log_sum_eq_integral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.mangoldt_log_sum_eq_integral

/-- info: 'BachBound.Imported.mangoldt_log_sum_ge_with_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.mangoldt_log_sum_ge_with_initial

/-- info: 'BachBound.Imported.small_prime_log_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.small_prime_log_bounds

/-- info: 'BachBound.Imported.mangoldt_prime_power_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.mangoldt_prime_power_lower

/-- info: 'BachBound.Imported.mangoldt_initial_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.mangoldt_initial_ge

/-- info: 'BachBound.Imported.lossPrimes_cost_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.lossPrimes_cost_tight

/-- info: 'BachBound.Imported.primeFactors_cost_le_affine_tight' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.primeFactors_cost_le_affine_tight

/-- info: 'BachBound.Imported.log_initial_endpoint_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.log_initial_endpoint_bounds

/-- info: 'BachBound.Imported.log_bounds_of_initial_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.log_bounds_of_initial_endpoint

/-- info: 'BachBound.Imported.tapered_conductor_budget_initial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.tapered_conductor_budget_initial

-- The certified initial contribution is used by tapered_sum_sub_gamma_ge.
example : (52.64 : ℝ) ≤ ∑ n ∈ Finset.Ioc 0 61,
    ArithmeticFunction.vonMangoldt n * (Real.log 61 - Real.log n) :=
  BachBound.Imported.mangoldt_initial_ge

-- Endpoint of the budget consumed by the new public interface.
example :
    (19.34 - 1.0985) * (33.49 / 2 + Real.log 33.49)
        + ((33.49 + Real.log 33.49) * (2.302 + 19.34 / 31)
          + Real.log 33.49 ^ 2 * (7 / 2 + 19.34 / Real.log 32))
        + 0.346574 * 33.49 + 2 * Real.log 33.49 ^ 2 - 0.54925 * Real.log 33.49
      < 0.44554 * 33.49 ^ 2 + (1.96875 * Real.log 33.49 - 2.21206) * 33.49
          - 2 * Real.log 33.49 ^ 2 - 1.0375 * Real.log 33.49 - 4.63585 :=
  BachBound.Imported.tapered_conductor_budget_initial (by norm_num) (by norm_num)

-- Finite interval certificates and the expanded public range.

/-- info: 'BachBound.Imported.interval_log_certificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_certificate

/-- info: 'BachBound.Imported.interval_log_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_2

/-- info: 'BachBound.Imported.interval_log_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_3

/-- info: 'BachBound.Imported.interval_log_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_5

/-- info: 'BachBound.Imported.interval_log_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_7

/-- info: 'BachBound.Imported.interval_log_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_11

/-- info: 'BachBound.Imported.interval_log_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_13

/-- info: 'BachBound.Imported.interval_log_17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_17

/-- info: 'BachBound.Imported.interval_log_19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_19

/-- info: 'BachBound.Imported.interval_log_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_23

/-- info: 'BachBound.Imported.interval_log_29' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_29

/-- info: 'BachBound.Imported.interval_log_31' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_31

/-- info: 'BachBound.Imported.interval_log_37' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_37

/-- info: 'BachBound.Imported.interval_log_41' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_41

/-- info: 'BachBound.Imported.interval_log_43' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_43

/-- info: 'BachBound.Imported.interval_log_47' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_47

/-- info: 'BachBound.Imported.interval_log_53' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_53

/-- info: 'BachBound.Imported.interval_log_59' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_59

/-- info: 'BachBound.Imported.interval_log_61' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_61

/-- info: 'BachBound.Imported.interval_log_67' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_67

/-- info: 'BachBound.Imported.interval_log_71' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_71

/-- info: 'BachBound.Imported.interval_log_73' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_73

/-- info: 'BachBound.Imported.interval_log_79' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_79

/-- info: 'BachBound.Imported.interval_log_83' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_83

/-- info: 'BachBound.Imported.interval_log_89' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_89

/-- info: 'BachBound.Imported.interval_log_97' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_97

/-- info: 'BachBound.Imported.interval_log_101' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_101

/-- info: 'BachBound.Imported.interval_log_103' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_103

/-- info: 'BachBound.Imported.interval_log_107' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_107

/-- info: 'BachBound.Imported.interval_log_109' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_109

/-- info: 'BachBound.Imported.interval_log_113' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_113

/-- info: 'BachBound.Imported.interval_log_127' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_127

/-- info: 'BachBound.Imported.interval_log_131' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_131

/-- info: 'BachBound.Imported.interval_log_137' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_137

/-- info: 'BachBound.Imported.interval_log_139' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_139

/-- info: 'BachBound.Imported.interval_log_149' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_149

/-- info: 'BachBound.Imported.interval_log_151' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_151

/-- info: 'BachBound.Imported.interval_log_157' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_157

/-- info: 'BachBound.Imported.interval_log_163' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_163

/-- info: 'BachBound.Imported.interval_log_167' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_167

/-- info: 'BachBound.Imported.interval_log_173' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_173

/-- info: 'BachBound.Imported.interval_log_179' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_179

/-- info: 'BachBound.Imported.interval_log_181' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_181

/-- info: 'BachBound.Imported.interval_log_191' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_191

/-- info: 'BachBound.Imported.interval_log_193' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_193

/-- info: 'BachBound.Imported.interval_log_197' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_197

/-- info: 'BachBound.Imported.interval_log_199' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_199

/-- info: 'BachBound.Imported.interval_log_211' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_211

/-- info: 'BachBound.Imported.interval_log_223' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_223

/-- info: 'BachBound.Imported.interval_log_227' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_227

/-- info: 'BachBound.Imported.interval_log_229' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_229

/-- info: 'BachBound.Imported.interval_log_233' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_233

/-- info: 'BachBound.Imported.interval_log_239' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_239

/-- info: 'BachBound.Imported.interval_log_241' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_241

/-- info: 'BachBound.Imported.interval_log_251' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_251

/-- info: 'BachBound.Imported.interval_log_257' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_257

/-- info: 'BachBound.Imported.interval_log_263' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_263

/-- info: 'BachBound.Imported.interval_log_269' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_269

/-- info: 'BachBound.Imported.interval_log_271' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_271

/-- info: 'BachBound.Imported.interval_log_277' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_277

/-- info: 'BachBound.Imported.interval_log_281' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_281

/-- info: 'BachBound.Imported.interval_log_283' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_283

/-- info: 'BachBound.Imported.interval_log_293' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_293

/-- info: 'BachBound.Imported.interval_log_307' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_307

/-- info: 'BachBound.Imported.interval_log_311' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_311

/-- info: 'BachBound.Imported.interval_log_313' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_313

/-- info: 'BachBound.Imported.interval_log_317' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_317

/-- info: 'BachBound.Imported.interval_log_331' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_331

/-- info: 'BachBound.Imported.interval_log_337' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_337

/-- info: 'BachBound.Imported.interval_log_347' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_347

/-- info: 'BachBound.Imported.interval_log_349' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_349

/-- info: 'BachBound.Imported.interval_log_353' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_353

/-- info: 'BachBound.Imported.interval_log_359' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_359

/-- info: 'BachBound.Imported.interval_log_367' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_367

/-- info: 'BachBound.Imported.interval_log_373' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_373

/-- info: 'BachBound.Imported.interval_log_379' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_379

/-- info: 'BachBound.Imported.interval_log_383' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_383

/-- info: 'BachBound.Imported.interval_log_389' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_389

/-- info: 'BachBound.Imported.interval_log_397' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_397

/-- info: 'BachBound.Imported.interval_log_401' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_401

/-- info: 'BachBound.Imported.interval_log_409' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_409

/-- info: 'BachBound.Imported.interval_log_419' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_419

/-- info: 'BachBound.Imported.interval_log_421' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_421

/-- info: 'BachBound.Imported.interval_log_431' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_431

/-- info: 'BachBound.Imported.interval_log_433' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_433

/-- info: 'BachBound.Imported.interval_log_439' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_439

/-- info: 'BachBound.Imported.interval_log_443' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_443

/-- info: 'BachBound.Imported.interval_log_449' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_449

/-- info: 'BachBound.Imported.interval_log_457' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_457

/-- info: 'BachBound.Imported.interval_log_461' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_461

/-- info: 'BachBound.Imported.interval_log_463' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_463

/-- info: 'BachBound.Imported.interval_log_467' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_467

/-- info: 'BachBound.Imported.interval_log_479' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_479

/-- info: 'BachBound.Imported.interval_log_487' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_487

/-- info: 'BachBound.Imported.interval_log_491' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_491

/-- info: 'BachBound.Imported.interval_log_499' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_499

/-- info: 'BachBound.Imported.interval_log_503' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_503

/-- info: 'BachBound.Imported.interval_log_509' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_509

/-- info: 'BachBound.Imported.interval_log_521' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_521

/-- info: 'BachBound.Imported.interval_log_523' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_523

/-- info: 'BachBound.Imported.interval_log_541' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_541

/-- info: 'BachBound.Imported.interval_log_547' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_547

/-- info: 'BachBound.Imported.interval_log_557' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_557

/-- info: 'BachBound.Imported.interval_log_563' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_563

/-- info: 'BachBound.Imported.interval_log_569' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_569

/-- info: 'BachBound.Imported.interval_log_571' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_571

/-- info: 'BachBound.Imported.interval_log_577' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_577

/-- info: 'BachBound.Imported.interval_log_587' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_587

/-- info: 'BachBound.Imported.interval_log_593' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_593

/-- info: 'BachBound.Imported.interval_log_599' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_599

/-- info: 'BachBound.Imported.interval_log_601' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_601

/-- info: 'BachBound.Imported.interval_log_607' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_607

/-- info: 'BachBound.Imported.interval_log_613' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_613

/-- info: 'BachBound.Imported.interval_log_617' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_617

/-- info: 'BachBound.Imported.interval_log_619' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_619

/-- info: 'BachBound.Imported.interval_log_631' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_631

/-- info: 'BachBound.Imported.interval_log_641' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_641

/-- info: 'BachBound.Imported.interval_log_643' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_643

/-- info: 'BachBound.Imported.interval_log_647' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_647

/-- info: 'BachBound.Imported.interval_log_653' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_653

/-- info: 'BachBound.Imported.interval_log_659' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_659

/-- info: 'BachBound.Imported.interval_log_661' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_661

/-- info: 'BachBound.Imported.interval_log_673' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_673

/-- info: 'BachBound.Imported.interval_log_677' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_677

/-- info: 'BachBound.Imported.interval_log_683' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_683

/-- info: 'BachBound.Imported.interval_log_691' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_691

/-- info: 'BachBound.Imported.interval_log_701' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_701

/-- info: 'BachBound.Imported.interval_log_709' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_709

/-- info: 'BachBound.Imported.interval_log_719' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_719

/-- info: 'BachBound.Imported.interval_log_727' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_727

/-- info: 'BachBound.Imported.interval_log_733' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_733

/-- info: 'BachBound.Imported.interval_log_739' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_739

/-- info: 'BachBound.Imported.interval_log_743' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_743

/-- info: 'BachBound.Imported.interval_log_751' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_751

/-- info: 'BachBound.Imported.interval_log_757' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_757

/-- info: 'BachBound.Imported.interval_log_761' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_761

/-- info: 'BachBound.Imported.interval_log_769' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_769

/-- info: 'BachBound.Imported.interval_log_773' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_773

/-- info: 'BachBound.Imported.interval_log_787' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_787

/-- info: 'BachBound.Imported.interval_log_797' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_log_797

/-- info: 'BachBound.Imported.prime_power_moments' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.prime_power_moments

/-- info: 'BachBound.Imported.interval_moment_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_moment_rows

/-- info: 'BachBound.Imported.interval_moments_480' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_moments_480

/-- info: 'BachBound.Imported.interval_moments_800' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_moments_800

/-- info: 'BachBound.Imported.interval_moments_450' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_moments_450

/-- info: 'BachBound.Imported.primeFactors_conductor_budget_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.primeFactors_conductor_budget_interval

/-- info: 'BachBound.Imported.proper_conductor_log_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.proper_conductor_log_le

/-- info: 'BachBound.Imported.conductor_losses_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.conductor_losses_self

/-- info: 'BachBound.Imported.tapered_finite_sum_sub_gamma_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.tapered_finite_sum_sub_gamma_ge

/-- info: 'BachBound.Imported.interval_budget_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_budget_box

/-- info: 'BachBound.Imported.tapered_comparison_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.tapered_comparison_interval

/-- info: 'BachBound.Imported.interval_parameter_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_0

/-- info: 'BachBound.Imported.interval_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_0

/-- info: 'BachBound.Imported.interval_parameter_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_1

/-- info: 'BachBound.Imported.interval_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_1

/-- info: 'BachBound.Imported.interval_parameter_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_2

/-- info: 'BachBound.Imported.interval_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_2

/-- info: 'BachBound.Imported.interval_parameter_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_3

/-- info: 'BachBound.Imported.interval_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_3

/-- info: 'BachBound.Imported.interval_parameter_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_4

/-- info: 'BachBound.Imported.interval_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_4

/-- info: 'BachBound.Imported.interval_parameter_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_5

/-- info: 'BachBound.Imported.interval_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_5

/-- info: 'BachBound.Imported.interval_parameter_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_6

/-- info: 'BachBound.Imported.interval_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_6

/-- info: 'BachBound.Imported.interval_parameter_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_7

/-- info: 'BachBound.Imported.interval_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_7

/-- info: 'BachBound.Imported.interval_parameter_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_8

/-- info: 'BachBound.Imported.interval_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_8

/-- info: 'BachBound.Imported.interval_parameter_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_9

/-- info: 'BachBound.Imported.interval_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_9

/-- info: 'BachBound.Imported.interval_parameter_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_10

/-- info: 'BachBound.Imported.interval_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_10

/-- info: 'BachBound.Imported.interval_parameter_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_11

/-- info: 'BachBound.Imported.interval_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_11

/-- info: 'BachBound.Imported.interval_parameter_12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_12

/-- info: 'BachBound.Imported.interval_12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_12

/-- info: 'BachBound.Imported.interval_parameter_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_13

/-- info: 'BachBound.Imported.interval_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_13

/-- info: 'BachBound.Imported.interval_parameter_14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_14

/-- info: 'BachBound.Imported.interval_14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_14

/-- info: 'BachBound.Imported.interval_parameter_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_15

/-- info: 'BachBound.Imported.interval_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_15

/-- info: 'BachBound.Imported.interval_parameter_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_16

/-- info: 'BachBound.Imported.interval_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_16

/-- info: 'BachBound.Imported.interval_parameter_17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_parameter_17

/-- info: 'BachBound.Imported.interval_17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_17

/-- info: 'BachBound.Imported.interval_table_covers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.interval_table_covers

/-- info: 'BachBound.Imported.unit_analytic_contra_interval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.unit_analytic_contra_interval

/-- info: 'BachBound.Imported.unit_analytic_contra_intervals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.unit_analytic_contra_intervals

/-- info: 'BachBound.Imported.character_witness_three_of_intervals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.character_witness_three_of_intervals

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_intervals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.exists_small_not_mem_three_of_intervals

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_exp1269_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.exists_small_not_mem_three_of_exp1269_le

-- Strict support, positivity, unit condition and subgroup nonmembership survive the cover.
example (hGRH : GRHMiller.DirichletLZerosOnLine) {q : ℕ} [NeZero q]
    (hq : Real.exp 12.69 ≤ (q : ℝ)) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ BachBound.InSubgroup H n :=
  BachBound.Imported.exists_small_not_mem_three_of_exp1269_le hGRH hq H hH

-- Both outer boundaries and an interior shared endpoint belong to the cover.
example : ∃ L U : ℝ, Nonempty (BachBound.Imported.TaperedInterval L U) ∧ L ≤ 12.69 ∧ 12.69 ≤ U :=
  BachBound.Imported.interval_table_covers (by norm_num) (by norm_num)
example : ∃ L U : ℝ, Nonempty (BachBound.Imported.TaperedInterval L U) ∧ L ≤ 12.7 ∧ 12.7 ≤ U :=
  BachBound.Imported.interval_table_covers (by norm_num) (by norm_num)
example : ∃ L U : ℝ, Nonempty (BachBound.Imported.TaperedInterval L U) ∧ L ≤ 19.34 ∧ 19.34 ≤ U :=
  BachBound.Imported.interval_table_covers (by norm_num) (by norm_num)

/-- info: 'BachBound.Imported.profile_budget_box' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.profile_budget_box

-- A full-modulus certificate for the noncyclic group of units modulo 8.
example : BachBound.Imported.ResidueCertificate 8 6
    [(0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (3,5,1)] := by decide

-- Corrupting the multiplication, a rank, or omitting the path is rejected.
example : ¬ BachBound.Imported.ResidueCertificate 8 6
    [(0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (3,3,1)] := by decide
example : ¬ BachBound.Imported.ResidueCertificate 8 6
    [(0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (0,0,0), (3,5,0)] := by decide
example : ¬ BachBound.Imported.ResidueCertificate 8 6 [] := by decide

example (H : Subgroup (ZMod 512)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (512 : ℝ) ^ 2 ∧
      Nat.Coprime n 512 ∧ ¬ BachBound.InSubgroup H n :=
  BachBound.Imported.exists_small_not_mem_three_of_le_512 (by norm_num) (by norm_num) H hH

example (hGRH : GRHMiller.DirichletLZerosOnLine) {q : ℕ} [NeZero q]
    (hq : Real.exp 11.92 ≤ (q : ℝ)) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ BachBound.InSubgroup H n :=
  BachBound.Imported.exists_small_not_mem_three_of_exp1192_le hGRH hq H hH

example : ∃ L U : ℝ, Nonempty (BachBound.Imported.TaperedInterval L U) ∧ L ≤ 11.92 ∧ 11.92 ≤ U :=
  BachBound.Imported.lower_interval_table_covers (by norm_num) (by norm_num)
example : ∃ L U : ℝ, Nonempty (BachBound.Imported.TaperedInterval L U) ∧ L ≤ 12.69 ∧ 12.69 ≤ U :=
  BachBound.Imported.lower_interval_table_covers (by norm_num) (by norm_num)

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_le_512' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BachBound.Imported.exists_small_not_mem_three_of_le_512

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_exp1192_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BachBound.Imported.exists_small_not_mem_three_of_exp1192_le

-- Compressed checker effects: cyclic order, isolated CRT lifts, word values,
-- positivity, coprimality, strict smallness, and batch coverage are all consumed.
section CompressedCertificates
open BachBound.Imported

example : (UnitBasisCertificate.cyclic 9 2).check = true := by decide +kernel
example : (UnitBasisCertificate.cyclic 9 4).check = false := by decide +kernel
example : (UnitBasisCertificate.cyclic 0 2).check = false := by decide +kernel

private def crt15 : UnitBasisCertificate := .crt (.cyclic 3 2) (.cyclic 5 2) [11] [7]
private def words15 : List (List (ℕ × ℕ)) := [[(2, 3), (7, 1)], [(7, 1)]]
example : CompressedUnitCheck 8 crt15 words15 = true := by decide +kernel
-- Surjectivity onto both factors is insufficient: the diagonal lift is rejected.
example : (UnitBasisCertificate.crt (.cyclic 3 2) (.cyclic 5 2) [2] [2]).check = false := by decide +kernel
example : (UnitBasisCertificate.crt (.cyclic 3 2) (.cyclic 9 2) [11] [7]).check = false := by decide +kernel
example : (UnitBasisCertificate.crt (.cyclic 3 2) (.cyclic 5 2) [] [7]).check = false := by decide +kernel

example : CompressedUnitCheck 6 (.twoPower 3) [[(3, 1), (5, 1)], [(5, 1)]] = true := by decide +kernel
example : CompressedUnitCheck 6 (.twoPower 3) [[(3, 2), (5, 1)], [(5, 1)]] = false := by decide +kernel
example : CompressedUnitCheck 6 (.twoPower 3) [[(3, 1), (5, 1)]] = false := by decide +kernel
-- Zero and nonunit factors are forbidden even when their exponent is zero.
example : CompressedUnitCheck 6 (.twoPower 3)
    [[(3, 1), (5, 1), (0, 0)], [(5, 1)]] = false := by decide +kernel
example : CompressedUnitCheck 6 (.twoPower 3)
    [[(3, 1), (5, 1), (2, 0)], [(5, 1)]] = false := by decide +kernel
example : CompressedUnitCheck 5 (.twoPower 3) [[(3, 1), (5, 1)], [(5, 1)]] = false := by decide +kernel

example : CompressedBatchCheck 15 1 8 [(crt15, words15)] = true := by decide +kernel
example : CompressedBatchCheck 15 2 8 [(crt15, words15)] = false := by decide +kernel
example : CompressedBatchCheck 14 1 8 [(crt15, words15)] = false := by decide +kernel

example (H : Subgroup (ZMod 513)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (513 : ℝ) ^ 2 ∧
      Nat.Coprime n 513 ∧ ¬ BachBound.InSubgroup H n :=
  exists_small_not_mem_three_of_le_8192 (by norm_num) (by norm_num) H hH

example (H : Subgroup (ZMod 8192)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (8192 : ℝ) ^ 2 ∧
      Nat.Coprime n 8192 ∧ ¬ BachBound.InSubgroup H n :=
  exists_small_not_mem_three_of_le_8192 (by norm_num) (by norm_num) H hH

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_le_8192' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BachBound.Imported.exists_small_not_mem_three_of_le_8192

end CompressedCertificates

-- Complete coverage, with no numerical-separation argument at either interface.
/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_le_150528' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BachBound.Imported.exists_small_not_mem_three_of_le_150528

/-- info: 'BachBound.Imported.log_150528_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BachBound.Imported.log_150528_ge

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_grh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BachBound.Imported.exists_small_not_mem_three_of_grh

/-- info: 'BachBound.Imported.character_witness_three_of_grh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BachBound.Imported.character_witness_three_of_grh

/-- info: 'BachBound.Imported.unitSeparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BachBound.Imported.unitSeparation

/-- info: 'BachBound.Imported.unitSeparation_from_import' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BachBound.Imported.unitSeparation_from_import

/-- info: 'BachBound.Imported.exists_small_not_mem_three' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms BachBound.Imported.exists_small_not_mem_three

example {q : ℕ} [NeZero q] (hq : 2 ≤ q) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ BachBound.InSubgroup H n :=
  BachBound.Imported.exists_small_not_mem_three hq H hH

example (hGRH : GRHMiller.DirichletLZerosOnLine) : BachBound.UnitSeparationHypothesis :=
  BachBound.Imported.unitSeparation hGRH

-- First former gap modulus, both sides of exp(11.92), and the finite endpoint.
example (q : ℕ) (hq : q ∈ ([8193, 150241, 150242, 150528] : List ℕ))
    [NeZero q] (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ BachBound.InSubgroup H n := by
  have hlo : 2 ≤ q := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  have hhi : q ≤ 150528 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
  exact BachBound.Imported.exists_small_not_mem_three_of_le_150528 hlo hhi H hH

-- The first modulus beyond the finite table is supplied by the analytic branch.
example (hGRH : GRHMiller.DirichletLZerosOnLine)
    (H : Subgroup (ZMod 150529)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (150529 : ℝ) ^ 2 ∧
      Nat.Coprime n 150529 ∧ ¬ BachBound.InSubgroup H n :=
  BachBound.Imported.exists_small_not_mem_three_of_grh hGRH (by norm_num) H hH

-- Inspect elaborated dependencies, including every private certificate proof.
run_cmd do
  let allowed := [`propext, `Classical.choice, `Quot.sound]
  for name in [``BachBound.Imported.exists_small_not_mem_three_of_le_150528,
      ``BachBound.Imported.exists_small_not_mem_three_of_grh,
      ``BachBound.Imported.character_witness_three_of_grh,
      ``BachBound.Imported.unitSeparation,
      ``BachBound.Imported.exists_small_not_mem_three,
      ``BachBound.Imported.unitSeparation_from_import] do
    let axioms ← Lean.collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError "Unexpected axiom {axiomName} in {name}"
  Lean.logInfo "Complete-range axiom audit: 0 sorryAx; only [propext, Classical.choice, Quot.sound]."
