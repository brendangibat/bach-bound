import Imports.UnitIntervalSums

noncomputable section
namespace BachBound.Imported
open Finset

/-- Coefficients certified uniformly in the modulus, chosen per interval. -/
structure LossProfile where
  s₀ : ℝ
  s₁ : ℝ
  w₀ : ℝ
  w₁ : ℝ
  sum_bound : ∀ q : ℕ, [NeZero q] →
    (∑ p ∈ q.primeFactors, Real.log p / (p - 1)) ≤ s₀ + Real.log q / s₁
  card_bound : ∀ q : ℕ, [NeZero q] →
    (q.primeFactors.card : ℝ) ≤ w₀ + w₁ * Real.log q

/-- The original B = 32 profile, retained for the existing intervals. -/
def lossProfile32 : LossProfile where
  s₀ := 2.302
  s₁ := 31
  w₀ := 3.5
  w₁ := 0.28854
  sum_bound := by
    intro q _
    simpa [div_eq_mul_inv, mul_comm] using primeFactors_cost_le_affine_tight q
  card_bound := by
    intro q _
    have hqlog0 : 0 ≤ Real.log q := Real.log_nonneg
      (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne q))
    have hdiv : Real.log q / Real.log 32 ≤ 0.28854 * Real.log q := by
      rw [div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 32))]
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
      have h := mul_le_mul_of_nonneg_right Bach.log_two_bounds.1 hqlog0
      norm_num only [Nat.cast_ofNat]
      nlinarith only [h, hqlog0]
    linarith [primeFactors_card_le_affine q]

private def primes16 : Finset ℕ := {2, 3, 5, 7, 11, 13}

theorem primeFactors_cost_le_sixteen (q : ℕ) [NeZero q] :
    ∑ p ∈ q.primeFactors, Real.log p / (p - 1) ≤ 1.737 + Real.log q / 15 := by
  have h := primeFactors_sum_le_affine q primes16
    (fun p ↦ Real.log p / (p - 1)) (d := 1 / 15) (by norm_num)
    (by
      intro p hp
      have hp2 : 2 ≤ p := by unfold primes16 at hp; fin_cases hp <;> norm_num
      have hp15 : p ≤ 15 := by unfold primes16 at hp; fin_cases hp <;> norm_num
      have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      have hp15' : (p : ℝ) ≤ 15 := by exact_mod_cast hp15
      have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
      have := div_le_div_of_nonneg_left hl (by linarith : (0 : ℝ) < p - 1)
        (by linarith : (p : ℝ) - 1 ≤ 15)
      linarith)
    (by
      intro p hp hnot
      have hp16 : 16 ≤ p := by
        by_contra h
        interval_cases p <;> norm_num [primes16] at *
      have hp16' : (16 : ℝ) ≤ p := by exact_mod_cast hp16
      have := div_le_div_of_nonneg_left (Real.log_nonneg (by linarith : (1 : ℝ) ≤ p))
        (by norm_num : (0 : ℝ) < 15) (by linarith : (15 : ℝ) ≤ p - 1)
      linarith)
  have hcorr : (∑ p ∈ primes16, (Real.log p / (p - 1) - (1 / 15) * Real.log p)) ≤
      (1.737 : ℝ) := by
    norm_num [primes16]
    linarith [Bach.log_two_bounds.2, interval_log_3.2, interval_log_5.2,
      interval_log_7.2, interval_log_11.2, interval_log_13.2]
  linarith

/-- Cardinality correction at B = 16, using certified prime logarithms. -/
theorem primeFactors_card_le_sixteen (q : ℕ) [NeZero q] :
    (q.primeFactors.card : ℝ) ≤ 2.284 + 0.360674 * Real.log q := by
  have h := primeFactors_sum_le_affine q primes16 (fun _ ↦ 1)
    (d := 0.360674) (by norm_num)
    (by
      intro p hp
      unfold primes16 at hp
      fin_cases hp <;> norm_num <;>
        linarith [Bach.log_two_bounds.2, interval_log_3.2, interval_log_5.2,
          interval_log_7.2, interval_log_11.2, interval_log_13.2])
    (by
      intro p hp hnot
      have hp16 : 16 ≤ p := by
        by_contra h
        interval_cases p <;> norm_num [primes16] at *
      have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 16)
        (by exact_mod_cast hp16 : (16 : ℝ) ≤ p)
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at hl
      norm_num only [Nat.cast_ofNat] at hl
      linarith [Bach.log_two_bounds.1])
  have hcorr : (∑ p ∈ primes16, (1 - 0.360674 * Real.log p)) ≤ (2.284 : ℝ) := by
    norm_num [primes16]
    linarith [Bach.log_two_bounds.1, interval_log_3.1, interval_log_5.1,
      interval_log_7.1, interval_log_11.1, interval_log_13.1]
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  linarith

/-- The smaller cutoff extends the comparison below log q = 12.69. -/
def lossProfile16 : LossProfile where
  s₀ := 1.737
  s₁ := 15
  w₀ := 2.284
  w₁ := 0.360674
  sum_bound := by
    intro q _
    simpa [div_eq_mul_inv, mul_comm] using primeFactors_cost_le_sixteen q
  card_bound := primeFactors_card_le_sixteen

/-- info: 'BachBound.Imported.lossProfile32' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lossProfile32

/-- info: 'BachBound.Imported.primeFactors_cost_le_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primeFactors_cost_le_sixteen

/-- info: 'BachBound.Imported.primeFactors_card_le_sixteen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms primeFactors_card_le_sixteen

/-- info: 'BachBound.Imported.lossProfile16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms lossProfile16

end BachBound.Imported
