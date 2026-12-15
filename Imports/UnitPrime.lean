import Imports.UnitNumeric

/-!
The Abel integral argument adapts `GRHMiller/Bach/Prime.lean` from the
Apache-2.0 Zeta23 sources (see NOTICE.md). Unlike the imported bound, it
retains the integral on [1,61]. All finite logarithm and prime-power
certificates below are checked by Lean using rational arithmetic.
-/

noncomputable section
namespace BachBound.Imported
open ArithmeticFunction Finset Real MeasureTheory
open scoped Nat

/-- Abel summation with the full initial interval retained. -/
theorem mangoldt_log_sum_eq_integral {X : ℝ} (hX : 1 ≤ X) :
    (∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n * (Real.log X - Real.log n)) =
      ∫ t in Set.Ioc (1 : ℝ) X, t⁻¹ * ∑ k ∈ Icc 0 ⌊t⌋₊, (Λ k : ℝ) := by
  set f : ℝ → ℝ := fun t => Real.log X - Real.log t with hf
  have hderiv : ∀ t, t ≠ 0 → HasDerivAt f (-t⁻¹) t := by
    intro t ht
    exact (Real.hasDerivAt_log ht).const_sub (Real.log X)
  have hdiff : ∀ t ∈ Set.Icc (1 : ℝ) X, DifferentiableAt ℝ f t :=
    fun t ht => (hderiv t (by linarith [ht.1])).differentiableAt
  have hderiv_eq : Set.EqOn (deriv f) (fun t => -t⁻¹) (Set.Icc (1 : ℝ) X) :=
    fun t ht => (hderiv t (by linarith [ht.1])).deriv
  have hint : MeasureTheory.IntegrableOn (deriv f) (Set.Icc (1 : ℝ) X) := by
    have : ContinuousOn (fun t : ℝ => -t⁻¹) (Set.Icc (1 : ℝ) X) :=
      (continuousOn_inv₀.mono (fun t ht => by simp; linarith [ht.1])).neg
    exact (this.integrableOn_compact isCompact_Icc).congr_fun hderiv_eq.symm measurableSet_Icc
  have hab := sum_mul_eq_sub_sub_integral_mul (c := fun k => (Λ k : ℝ)) (f := f) zero_le_one
    (by linarith) hdiff hint
  have h01 : ∑ k ∈ Icc 0 1, (Λ k : ℝ) = 0 := by
    rw [show Icc 0 1 = ({0, 1} : Finset ℕ) by decide]; simp [vonMangoldt_apply_one]
  have hfX : f X = 0 := by simp [hf]
  rw [hfX, Nat.floor_one, h01, zero_mul, mul_zero, sub_self, zero_sub] at hab
  -- the sum over Ioc 0 ⌊X⌋ equals the sum over Ioc 1 ⌊X⌋ (the n = 1 term vanishes)
  have hsplit : ∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n * (Real.log X - Real.log n)
      = ∑ k ∈ Ioc 1 ⌊X⌋₊, (Real.log X - Real.log k) * Λ k := by
    have h1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by norm_num; linarith)
    rw [show Ioc 0 ⌊X⌋₊ = insert 1 (Ioc 1 ⌊X⌋₊) by
      ext x; simp only [mem_insert, mem_Ioc]; omega, sum_insert (by simp)]
    simp only [vonMangoldt_apply_one, zero_mul, zero_add]
    exact sum_congr rfl (fun k _ => by ring)
  rw [hsplit, hab]
  -- rewrite the integrand
  have hI : ∫ t in Set.Ioc (1 : ℝ) X, deriv f t * ∑ k ∈ Icc 0 ⌊t⌋₊, (Λ k : ℝ)
      = ∫ t in Set.Ioc (1 : ℝ) X, -(t⁻¹ * ∑ k ∈ Icc 0 ⌊t⌋₊, (Λ k : ℝ)) := by
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc (fun t ht => ?_)
    rw [hderiv_eq ⟨ht.1.le, ht.2⟩]; ring
  rw [hI, MeasureTheory.integral_neg, neg_neg]

/-- The Chebyshev integral bound plus its exact finite initial contribution. -/
theorem mangoldt_log_sum_ge_with_initial {X : ℝ} (hX : 61 ≤ X) :
    (∑ n ∈ Ioc 0 61, Λ n * (Real.log 61 - Real.log n)) +
      (0.9196 * (X - 61) - (Real.log X ^ 2 - Real.log 61 ^ 2) +
        2.9 * (Real.log X - Real.log 61))
      ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n * (Real.log X - Real.log n) := by
  -- integrability of t⁻¹ ψ(t) on [1, X]
  have hψI : MeasureTheory.IntegrableOn (fun t : ℝ => t⁻¹ * ∑ k ∈ Icc 0 ⌊t⌋₊, (Λ k : ℝ)) (Set.Icc (1 : ℝ) X) :=
    integrableOn_mul_sum_Icc (c := fun k => (Λ k : ℝ)) zero_le_one
      ((continuousOn_inv₀.mono (fun t ht => by simp; linarith [ht.1])).integrableOn_compact isCompact_Icc)
  have hsplit := setIntegral_union
    (show Disjoint (Set.Ioc (1 : ℝ) 61) (Set.Ioc (61 : ℝ) X) from
      Set.disjoint_left.mpr (fun _ h₁ h₂ ↦ (not_lt_of_ge h₁.2) h₂.1))
    measurableSet_Ioc
    (hψI.mono_set (by intro t ht; exact ⟨ht.1.le, ht.2.trans hX⟩ :
      Set.Ioc (1 : ℝ) 61 ⊆ Set.Icc 1 X))
    (hψI.mono_set (by intro t ht; exact ⟨by linarith [ht.1], ht.2⟩ :
      Set.Ioc (61 : ℝ) X ⊆ Set.Icc 1 X))
  have hunion : Set.Ioc (1 : ℝ) 61 ∪ Set.Ioc 61 X = Set.Ioc 1 X := by
    ext t
    simp only [Set.mem_union, Set.mem_Ioc]
    constructor
    · rintro (h | h) <;> constructor <;> linarith [h.1, h.2]
    · intro h
      by_cases ht : t ≤ 61
      · exact Or.inl ⟨h.1, ht⟩
      · exact Or.inr ⟨by linarith, h.2⟩
  rw [hunion] at hsplit
  rw [mangoldt_log_sum_eq_integral (by linarith : 1 ≤ X), hsplit]
  rw [← mangoldt_log_sum_eq_integral (by norm_num : (1 : ℝ) ≤ 61)]
  rw [show ⌊(61 : ℝ)⌋₊ = 61 by norm_num]
  apply add_le_add_right
  -- pointwise lower bound on [61, X]
  have hg : ∀ t ∈ Set.Ioc (61 : ℝ) X, 0.9196 - 2 * (Real.log t / t) + 2.9 * t⁻¹
      ≤ t⁻¹ * ∑ k ∈ Icc 0 ⌊t⌋₊, (Λ k : ℝ) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hψ := Bach.psi_ge_real (t := t) ht.1.le
    have hIcc : ∑ k ∈ Icc 0 ⌊t⌋₊, (Λ k : ℝ) = ∑ n ∈ Ioc 0 ⌊t⌋₊, Λ n := by
      rw [show Icc 0 ⌊t⌋₊ = insert 0 (Ioc 0 ⌊t⌋₊) by
        ext x; simp only [mem_insert, mem_Icc, mem_Ioc]; omega, sum_insert (by simp)]
      simp
    rw [hIcc]
    have e : 0.9196 - 2 * (Real.log t / t) + 2.9 * t⁻¹ = t⁻¹ * (0.9196 * t - 2 * Real.log t + 2.9) := by
      field_simp
    rw [e]; exact mul_le_mul_of_nonneg_left hψ (inv_nonneg.mpr ht0.le)
  have hcontg : ContinuousOn (fun t : ℝ => 0.9196 - 2 * (Real.log t / t) + 2.9 * t⁻¹) (Set.Icc (61 : ℝ) X) := by
    have hne : ∀ t ∈ Set.Icc (61 : ℝ) X, t ≠ 0 := fun t ht => by linarith [ht.1]
    exact ((continuousOn_const.sub (continuousOn_const.mul
      ((Real.continuousOn_log.mono (fun t ht => hne t ht)).div continuousOn_id hne))).add
      (continuousOn_const.mul (continuousOn_inv₀.mono hne)))
  calc 0.9196 * (X - 61) - (Real.log X ^ 2 - Real.log 61 ^ 2) + 2.9 * (Real.log X - Real.log 61)
      = ∫ t in Set.Ioc (61 : ℝ) X, (0.9196 - 2 * (Real.log t / t) + 2.9 * t⁻¹) := by
        rw [← intervalIntegral.integral_of_le hX]
        have hF : ∀ t ∈ Set.uIcc (61 : ℝ) X, HasDerivAt
            (fun t : ℝ => 0.9196 * t - Real.log t ^ 2 + 2.9 * Real.log t)
            (0.9196 - 2 * (Real.log t / t) + 2.9 * t⁻¹) t := by
          intro t ht
          rw [Set.uIcc_of_le hX] at ht
          have ht0 : t ≠ 0 := by linarith [ht.1]
          have h1 : HasDerivAt (fun y : ℝ => 0.9196 * y) 0.9196 t := by
            simpa using (hasDerivAt_id t).const_mul (0.9196 : ℝ)
          have h2 : HasDerivAt (fun y : ℝ => Real.log y ^ 2) (2 * (Real.log t / t)) t := by
            have := (Real.hasDerivAt_log ht0).fun_pow 2
            refine this.congr_deriv ?_
            push_cast; ring
          have h3 : HasDerivAt (fun y : ℝ => 2.9 * Real.log y) (2.9 * t⁻¹) t :=
            (Real.hasDerivAt_log ht0).const_mul (2.9 : ℝ)
          exact (h1.sub h2).add h3
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
          ((hcontg.mono (Set.uIcc_of_le hX).le).intervalIntegrable)]
        ring
    _ ≤ ∫ t in Set.Ioc (61 : ℝ) X, t⁻¹ * ∑ k ∈ Icc 0 ⌊t⌋₊, (Λ k : ℝ) :=
        MeasureTheory.setIntegral_mono_on
          ((hcontg.integrableOn_compact isCompact_Icc).mono_set Set.Ioc_subset_Icc_self)
          (hψI.mono_set (Set.Ioc_subset_Icc_self.trans (Set.Icc_subset_Icc_left (by norm_num))))
          measurableSet_Ioc hg

/-- Rational logarithm certificates for the finite prime sum below 61. -/
theorem small_prime_log_bounds :
    (0.69314 ≤ Real.log 2 ∧ Real.log 2 ≤ 0.69451) ∧
    (1.09793 ≤ Real.log 3 ∧ Real.log 3 ≤ 1.09929) ∧
    (1.60831 ≤ Real.log 5 ∧ Real.log 5 ≤ 1.60968) ∧
    (1.94541 ≤ Real.log 7 ∧ Real.log 7 ≤ 1.94677) ∧
    (2.39758 ≤ Real.log 11 ∧ Real.log 11 ≤ 2.39894) ∧
    (2.56410 ≤ Real.log 13 ∧ Real.log 13 ≤ 2.56546) ∧
    (2.83215 ≤ Real.log 17 ∧ Real.log 17 ≤ 2.83351) ∧
    (2.94316 ≤ Real.log 19 ∧ Real.log 19 ≤ 2.94453) ∧
    (3.13540 ≤ Real.log 23 ∧ Real.log 23 ≤ 3.13677) ∧
    (3.36690 ≤ Real.log 29 ∧ Real.log 29 ≤ 3.36827) ∧
    (3.43324 ≤ Real.log 31 ∧ Real.log 31 ≤ 3.43460) ∧
    (3.61059 ≤ Real.log 37 ∧ Real.log 37 ≤ 3.61195) ∧
    (3.71348 ≤ Real.log 41 ∧ Real.log 41 ≤ 3.71484) ∧
    (3.76086 ≤ Real.log 43 ∧ Real.log 43 ≤ 3.76222) ∧
    (3.84886 ≤ Real.log 47 ∧ Real.log 47 ≤ 3.85022) ∧
    (3.96935 ≤ Real.log 53 ∧ Real.log 53 ≤ 3.97071) ∧
    (4.07630 ≤ Real.log 59 ∧ Real.log 59 ≤ 4.07766) ∧
    (4.11014 ≤ Real.log 61 ∧ Real.log 61 ≤ 4.11150) := by
  have h2 := Bach.log_two_bounds
  have h3l := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 811)
    (by
      rw [show (811 : ℕ) = 128 * 6 + 43 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 811 ≤ 3 ^ 512)
  have h3u := Real.log_le_log (by positivity : (0 : ℝ) < 3 ^ 512)
    (by
      rw [show (812 : ℕ) = 128 * 6 + 44 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (3 : ℝ) ^ 512 ≤ 2 ^ 812)
  simp only [Real.log_pow] at h3l h3u
  norm_num only [Nat.cast_ofNat] at h3l h3u
  have h5l := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 1188)
    (by
      rw [show (1188 : ℕ) = 128 * 9 + 36 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 1188 ≤ 5 ^ 512)
  have h5u := Real.log_le_log (by positivity : (0 : ℝ) < 5 ^ 512)
    (by
      rw [show (1189 : ℕ) = 128 * 9 + 37 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (5 : ℝ) ^ 512 ≤ 2 ^ 1189)
  simp only [Real.log_pow] at h5l h5u
  norm_num only [Nat.cast_ofNat] at h5l h5u
  have h7l := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 1437)
    (by
      rw [show (1437 : ℕ) = 128 * 11 + 29 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 1437 ≤ 7 ^ 512)
  have h7u := Real.log_le_log (by positivity : (0 : ℝ) < 7 ^ 512)
    (by
      rw [show (1438 : ℕ) = 128 * 11 + 30 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (7 : ℝ) ^ 512 ≤ 2 ^ 1438)
  simp only [Real.log_pow] at h7l h7u
  norm_num only [Nat.cast_ofNat] at h7l h7u
  have h11l := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 1771)
    (by
      rw [show (1771 : ℕ) = 128 * 13 + 107 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 1771 ≤ 11 ^ 512)
  have h11u := Real.log_le_log (by positivity : (0 : ℝ) < 11 ^ 512)
    (by
      rw [show (1772 : ℕ) = 128 * 13 + 108 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (11 : ℝ) ^ 512 ≤ 2 ^ 1772)
  simp only [Real.log_pow] at h11l h11u
  norm_num only [Nat.cast_ofNat] at h11l h11u
  have h13l := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 1894)
    (by
      rw [show (1894 : ℕ) = 128 * 14 + 102 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 1894 ≤ 13 ^ 512)
  have h13u := Real.log_le_log (by positivity : (0 : ℝ) < 13 ^ 512)
    (by
      rw [show (1895 : ℕ) = 128 * 14 + 103 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (13 : ℝ) ^ 512 ≤ 2 ^ 1895)
  simp only [Real.log_pow] at h13l h13u
  norm_num only [Nat.cast_ofNat] at h13l h13u
  have h17l := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 2092)
    (by
      rw [show (2092 : ℕ) = 128 * 16 + 44 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 2092 ≤ 17 ^ 512)
  have h17u := Real.log_le_log (by positivity : (0 : ℝ) < 17 ^ 512)
    (by
      rw [show (2093 : ℕ) = 128 * 16 + 45 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (17 : ℝ) ^ 512 ≤ 2 ^ 2093)
  simp only [Real.log_pow] at h17l h17u
  norm_num only [Nat.cast_ofNat] at h17l h17u
  have h19l := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 2174)
    (by
      rw [show (2174 : ℕ) = 128 * 16 + 126 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 2174 ≤ 19 ^ 512)
  have h19u := Real.log_le_log (by positivity : (0 : ℝ) < 19 ^ 512)
    (by
      rw [show (2175 : ℕ) = 128 * 16 + 127 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (19 : ℝ) ^ 512 ≤ 2 ^ 2175)
  simp only [Real.log_pow] at h19l h19u
  norm_num only [Nat.cast_ofNat] at h19l h19u
  have h23l := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 2316)
    (by
      rw [show (2316 : ℕ) = 128 * 18 + 12 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 2316 ≤ 23 ^ 512)
  have h23u := Real.log_le_log (by positivity : (0 : ℝ) < 23 ^ 512)
    (by
      rw [show (2317 : ℕ) = 128 * 18 + 13 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (23 : ℝ) ^ 512 ≤ 2 ^ 2317)
  simp only [Real.log_pow] at h23l h23u
  norm_num only [Nat.cast_ofNat] at h23l h23u
  have h29l := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 2487)
    (by
      rw [show (2487 : ℕ) = 128 * 19 + 55 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 2487 ≤ 29 ^ 512)
  have h29u := Real.log_le_log (by positivity : (0 : ℝ) < 29 ^ 512)
    (by
      rw [show (2488 : ℕ) = 128 * 19 + 56 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (29 : ℝ) ^ 512 ≤ 2 ^ 2488)
  simp only [Real.log_pow] at h29l h29u
  norm_num only [Nat.cast_ofNat] at h29l h29u
  have h31l := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 2536)
    (by
      rw [show (2536 : ℕ) = 128 * 19 + 104 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 2536 ≤ 31 ^ 512)
  have h31u := Real.log_le_log (by positivity : (0 : ℝ) < 31 ^ 512)
    (by
      rw [show (2537 : ℕ) = 128 * 19 + 105 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (31 : ℝ) ^ 512 ≤ 2 ^ 2537)
  simp only [Real.log_pow] at h31l h31u
  norm_num only [Nat.cast_ofNat] at h31l h31u
  have h37l := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 2667)
    (by
      rw [show (2667 : ℕ) = 128 * 20 + 107 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 2667 ≤ 37 ^ 512)
  have h37u := Real.log_le_log (by positivity : (0 : ℝ) < 37 ^ 512)
    (by
      rw [show (2668 : ℕ) = 128 * 20 + 108 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (37 : ℝ) ^ 512 ≤ 2 ^ 2668)
  simp only [Real.log_pow] at h37l h37u
  norm_num only [Nat.cast_ofNat] at h37l h37u
  have h41l := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 2743)
    (by
      rw [show (2743 : ℕ) = 128 * 21 + 55 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 2743 ≤ 41 ^ 512)
  have h41u := Real.log_le_log (by positivity : (0 : ℝ) < 41 ^ 512)
    (by
      rw [show (2744 : ℕ) = 128 * 21 + 56 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (41 : ℝ) ^ 512 ≤ 2 ^ 2744)
  simp only [Real.log_pow] at h41l h41u
  norm_num only [Nat.cast_ofNat] at h41l h41u
  have h43l := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 2778)
    (by
      rw [show (2778 : ℕ) = 128 * 21 + 90 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 2778 ≤ 43 ^ 512)
  have h43u := Real.log_le_log (by positivity : (0 : ℝ) < 43 ^ 512)
    (by
      rw [show (2779 : ℕ) = 128 * 21 + 91 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (43 : ℝ) ^ 512 ≤ 2 ^ 2779)
  simp only [Real.log_pow] at h43l h43u
  norm_num only [Nat.cast_ofNat] at h43l h43u
  have h47l := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 2843)
    (by
      rw [show (2843 : ℕ) = 128 * 22 + 27 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 2843 ≤ 47 ^ 512)
  have h47u := Real.log_le_log (by positivity : (0 : ℝ) < 47 ^ 512)
    (by
      rw [show (2844 : ℕ) = 128 * 22 + 28 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (47 : ℝ) ^ 512 ≤ 2 ^ 2844)
  simp only [Real.log_pow] at h47l h47u
  norm_num only [Nat.cast_ofNat] at h47l h47u
  have h53l := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 2932)
    (by
      rw [show (2932 : ℕ) = 128 * 22 + 116 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 2932 ≤ 53 ^ 512)
  have h53u := Real.log_le_log (by positivity : (0 : ℝ) < 53 ^ 512)
    (by
      rw [show (2933 : ℕ) = 128 * 22 + 117 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (53 : ℝ) ^ 512 ≤ 2 ^ 2933)
  simp only [Real.log_pow] at h53l h53u
  norm_num only [Nat.cast_ofNat] at h53l h53u
  have h59l := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 3011)
    (by
      rw [show (3011 : ℕ) = 128 * 23 + 67 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 3011 ≤ 59 ^ 512)
  have h59u := Real.log_le_log (by positivity : (0 : ℝ) < 59 ^ 512)
    (by
      rw [show (3012 : ℕ) = 128 * 23 + 68 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (59 : ℝ) ^ 512 ≤ 2 ^ 3012)
  simp only [Real.log_pow] at h59l h59u
  norm_num only [Nat.cast_ofNat] at h59l h59u
  have h61l := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 3036)
    (by
      rw [show (3036 : ℕ) = 128 * 23 + 92 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 3036 ≤ 61 ^ 512)
  have h61u := Real.log_le_log (by positivity : (0 : ℝ) < 61 ^ 512)
    (by
      rw [show (3037 : ℕ) = 128 * 23 + 93 by norm_num, pow_add, pow_mul,
        show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
      norm_num : (61 : ℝ) ^ 512 ≤ 2 ^ 3037)
  simp only [Real.log_pow] at h61l h61u
  norm_num only [Nat.cast_ofNat] at h61l h61u
  refine ⟨⟨by linarith only [h2.1], by linarith only [h2.2]⟩, ⟨by linarith only [h3l, h2.1], by linarith only [h3u, h2.2]⟩, ⟨by linarith only [h5l, h2.1], by linarith only [h5u, h2.2]⟩, ⟨by linarith only [h7l, h2.1], by linarith only [h7u, h2.2]⟩, ⟨by linarith only [h11l, h2.1], by linarith only [h11u, h2.2]⟩, ⟨by linarith only [h13l, h2.1], by linarith only [h13u, h2.2]⟩, ⟨by linarith only [h17l, h2.1], by linarith only [h17u, h2.2]⟩, ⟨by linarith only [h19l, h2.1], by linarith only [h19u, h2.2]⟩, ⟨by linarith only [h23l, h2.1], by linarith only [h23u, h2.2]⟩, ⟨by linarith only [h29l, h2.1], by linarith only [h29u, h2.2]⟩, ⟨by linarith only [h31l, h2.1], by linarith only [h31u, h2.2]⟩, ⟨by linarith only [h37l, h2.1], by linarith only [h37u, h2.2]⟩, ⟨by linarith only [h41l, h2.1], by linarith only [h41u, h2.2]⟩, ⟨by linarith only [h43l, h2.1], by linarith only [h43u, h2.2]⟩, ⟨by linarith only [h47l, h2.1], by linarith only [h47u, h2.2]⟩, ⟨by linarith only [h53l, h2.1], by linarith only [h53u, h2.2]⟩, ⟨by linarith only [h59l, h2.1], by linarith only [h59u, h2.2]⟩, ⟨by linarith only [h61l, h2.1], by linarith only [h61u, h2.2]⟩⟩

/-- A rational lower certificate for one prime-power term of the initial sum. -/
theorem mangoldt_prime_power_lower {p j : ℕ} (hp : p.Prime) (hj : j ≠ 0)
    {l u v : ℝ} (hl : l ≤ Real.log p) (hu : Real.log p ≤ u)
    (hv : v ≤ Real.log 61) (hl0 : 0 ≤ l) (hrem : 0 ≤ v - j * u) :
    l * (v - j * u) ≤ Λ (p ^ j) * (Real.log 61 - Real.log (p ^ j : ℕ)) := by
  rw [vonMangoldt_apply_pow hj, vonMangoldt_apply_prime hp, Nat.cast_pow, Real.log_pow]
  exact mul_le_mul hl (by nlinarith [Nat.cast_nonneg (α := ℝ) j]) hrem (hl0.trans hl)

/-- Kernel-checked initial Abel sum. Only explicit prime powers below 61
are used; all omitted summands are nonnegative. -/
theorem mangoldt_initial_ge :
    (52.64 : ℝ) ≤ ∑ n ∈ Ioc 0 61, Λ n * (Real.log 61 - Real.log n) := by
  have hlogs := small_prime_log_bounds
  obtain ⟨⟨h2l, h2u⟩, ⟨h3l, h3u⟩, ⟨h5l, h5u⟩, ⟨h7l, h7u⟩, ⟨h11l, h11u⟩, ⟨h13l, h13u⟩, ⟨h17l, h17u⟩, ⟨h19l, h19u⟩, ⟨h23l, h23u⟩, ⟨h29l, h29u⟩, ⟨h31l, h31u⟩, ⟨h37l, h37u⟩, ⟨h41l, h41u⟩, ⟨h43l, h43u⟩, ⟨h47l, h47u⟩, ⟨h53l, h53u⟩, ⟨h59l, h59u⟩, ⟨h61l, h61u⟩⟩ := hlogs
  let S : Finset ℕ := {2, 4, 8, 16, 32, 3, 9, 27, 5, 25, 7, 49, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59}
  have hsub : S ⊆ Ioc 0 61 := by decide
  have hsum := sum_le_sum_of_subset_of_nonneg hsub
    (f := fun n : ℕ ↦ Λ n * (Real.log 61 - Real.log n)) (by
      intro n hn _
      have hn0 : (0 : ℝ) < n := by exact_mod_cast (mem_Ioc.mp hn).1
      have hn61 : (n : ℝ) ≤ 61 := by exact_mod_cast (mem_Ioc.mp hn).2
      exact mul_nonneg vonMangoldt_nonneg (sub_nonneg.mpr (Real.log_le_log hn0 hn61)))
  have hb2 := mangoldt_prime_power_lower (p := 2) (j := 1)
    (by norm_num) (by norm_num) h2l h2u h61l (by norm_num) (by norm_num)
  have hb4 := mangoldt_prime_power_lower (p := 2) (j := 2)
    (by norm_num) (by norm_num) h2l h2u h61l (by norm_num) (by norm_num)
  have hb8 := mangoldt_prime_power_lower (p := 2) (j := 3)
    (by norm_num) (by norm_num) h2l h2u h61l (by norm_num) (by norm_num)
  have hb16 := mangoldt_prime_power_lower (p := 2) (j := 4)
    (by norm_num) (by norm_num) h2l h2u h61l (by norm_num) (by norm_num)
  have hb32 := mangoldt_prime_power_lower (p := 2) (j := 5)
    (by norm_num) (by norm_num) h2l h2u h61l (by norm_num) (by norm_num)
  have hb3 := mangoldt_prime_power_lower (p := 3) (j := 1)
    (by norm_num) (by norm_num) h3l h3u h61l (by norm_num) (by norm_num)
  have hb9 := mangoldt_prime_power_lower (p := 3) (j := 2)
    (by norm_num) (by norm_num) h3l h3u h61l (by norm_num) (by norm_num)
  have hb27 := mangoldt_prime_power_lower (p := 3) (j := 3)
    (by norm_num) (by norm_num) h3l h3u h61l (by norm_num) (by norm_num)
  have hb5 := mangoldt_prime_power_lower (p := 5) (j := 1)
    (by norm_num) (by norm_num) h5l h5u h61l (by norm_num) (by norm_num)
  have hb25 := mangoldt_prime_power_lower (p := 5) (j := 2)
    (by norm_num) (by norm_num) h5l h5u h61l (by norm_num) (by norm_num)
  have hb7 := mangoldt_prime_power_lower (p := 7) (j := 1)
    (by norm_num) (by norm_num) h7l h7u h61l (by norm_num) (by norm_num)
  have hb49 := mangoldt_prime_power_lower (p := 7) (j := 2)
    (by norm_num) (by norm_num) h7l h7u h61l (by norm_num) (by norm_num)
  have hb11 := mangoldt_prime_power_lower (p := 11) (j := 1)
    (by norm_num) (by norm_num) h11l h11u h61l (by norm_num) (by norm_num)
  have hb13 := mangoldt_prime_power_lower (p := 13) (j := 1)
    (by norm_num) (by norm_num) h13l h13u h61l (by norm_num) (by norm_num)
  have hb17 := mangoldt_prime_power_lower (p := 17) (j := 1)
    (by norm_num) (by norm_num) h17l h17u h61l (by norm_num) (by norm_num)
  have hb19 := mangoldt_prime_power_lower (p := 19) (j := 1)
    (by norm_num) (by norm_num) h19l h19u h61l (by norm_num) (by norm_num)
  have hb23 := mangoldt_prime_power_lower (p := 23) (j := 1)
    (by norm_num) (by norm_num) h23l h23u h61l (by norm_num) (by norm_num)
  have hb29 := mangoldt_prime_power_lower (p := 29) (j := 1)
    (by norm_num) (by norm_num) h29l h29u h61l (by norm_num) (by norm_num)
  have hb31 := mangoldt_prime_power_lower (p := 31) (j := 1)
    (by norm_num) (by norm_num) h31l h31u h61l (by norm_num) (by norm_num)
  have hb37 := mangoldt_prime_power_lower (p := 37) (j := 1)
    (by norm_num) (by norm_num) h37l h37u h61l (by norm_num) (by norm_num)
  have hb41 := mangoldt_prime_power_lower (p := 41) (j := 1)
    (by norm_num) (by norm_num) h41l h41u h61l (by norm_num) (by norm_num)
  have hb43 := mangoldt_prime_power_lower (p := 43) (j := 1)
    (by norm_num) (by norm_num) h43l h43u h61l (by norm_num) (by norm_num)
  have hb47 := mangoldt_prime_power_lower (p := 47) (j := 1)
    (by norm_num) (by norm_num) h47l h47u h61l (by norm_num) (by norm_num)
  have hb53 := mangoldt_prime_power_lower (p := 53) (j := 1)
    (by norm_num) (by norm_num) h53l h53u h61l (by norm_num) (by norm_num)
  have hb59 := mangoldt_prime_power_lower (p := 59) (j := 1)
    (by norm_num) (by norm_num) h59l h59u h61l (by norm_num) (by norm_num)
  norm_num [S] at hsum
  norm_num only [Nat.reducePow, Nat.cast_ofNat] at hb2 hb4 hb8 hb16 hb32 hb3 hb9 hb27 hb5 hb25 hb7 hb49 hb11 hb13 hb17 hb19 hb23 hb29 hb31 hb37 hb41 hb43 hb47 hb53 hb59
  linarith only [hsum, hb2, hb4, hb8, hb16, hb32, hb3, hb9, hb27, hb5, hb25, hb7, hb49, hb11, hb13, hb17, hb19, hb23, hb29, hb31, hb37, hb41, hb43, hb47, hb53, hb59]

/-- Tightened eleven-prime correction, using the certified logarithm table. -/
theorem lossPrimes_cost_tight :
    ∑ p ∈ lossPrimes, (Real.log p / (p - 1) - (1 / 31) * Real.log p) ≤ (2.302 : ℝ) := by
  obtain ⟨⟨_, h2⟩, ⟨_, h3⟩, ⟨_, h5⟩, ⟨_, h7⟩, ⟨_, h11⟩, ⟨_, h13⟩,
    ⟨_, h17⟩, ⟨_, h19⟩, ⟨_, h23⟩, ⟨_, h29⟩, ⟨_, h31⟩, _⟩ := small_prime_log_bounds
  have h2 := Bach.log_two_bounds.2
  norm_num [lossPrimes]
  linarith

/-- The tightened finite correction with the same radical tail. -/
theorem primeFactors_cost_le_affine_tight (q : ℕ) [NeZero q] :
    ∑ p ∈ q.primeFactors, Real.log p / (p - 1) ≤ 2.302 + Real.log q / 31 := by
  have h := primeFactors_sum_le_affine q lossPrimes
    (fun p ↦ Real.log p / (p - 1)) (d := 1 / 31) (by norm_num)
    (by
      intro p hp
      have hp2 : 2 ≤ p := by unfold lossPrimes at hp; fin_cases hp <;> norm_num
      have hp31 : p ≤ 31 := by unfold lossPrimes at hp; fin_cases hp <;> norm_num
      have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      have hp31' : (p : ℝ) ≤ 31 := by exact_mod_cast hp31
      have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
      have := div_le_div_of_nonneg_left hl (by linarith : (0 : ℝ) < p - 1)
        (by linarith : (p : ℝ) - 1 ≤ 31)
      linarith)
    (by
      intro p hp hnot
      have hp32 : 32 ≤ p := by by_contra h; exact hnot (prime_mem_lossPrimes hp (by omega))
      have hp32' : (32 : ℝ) ≤ p := by exact_mod_cast hp32
      have := div_le_div_of_nonneg_left (Real.log_nonneg (by linarith : (1 : ℝ) ≤ p))
        (by norm_num : (0 : ℝ) < 31) (by linarith : (31 : ℝ) ≤ p - 1)
      linarith)
  linarith [lossPrimes_cost_tight]

/-- Integer-power certificates for the lowered analytic endpoint. -/
theorem log_initial_endpoint_bounds :
    3.51108 ≤ Real.log 33.489 ∧ Real.log 33.489 ≤ 3.51177 := by
  have hlo := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 5187)
    (by
      rw [show (5187 : ℕ) = 128 * 40 + 67 by norm_num, pow_add, pow_mul,
        show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
      norm_num : (2 : ℝ) ^ 5187 ≤ 33.489 ^ 1024)
  have hup := Real.log_le_log (by positivity : (0 : ℝ) < 33.489 ^ 1024)
    (by
      rw [show (5188 : ℕ) = 128 * 40 + 68 by norm_num, pow_add, pow_mul,
        show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
      norm_num : (33.489 : ℝ) ^ 1024 ≤ 2 ^ 5188)
  simp only [Real.log_pow, Nat.cast_ofNat] at hlo hup
  obtain ⟨h2l, h2u⟩ := Bach.log_two_bounds
  constructor <;> linarith

/-- Uniform bounds for the two logarithmic errors from the endpoint 33.489. -/
theorem log_bounds_of_initial_endpoint {E : ℝ} (hE : 33.489 ≤ E) :
    3.51108 ≤ Real.log E ∧ Real.log E ≤ 0.104864 * E ∧ Real.log E ^ 2 ≤ 0.368257 * E := by
  have hE0 : 0 < E := by linarith
  have he1 : Real.exp 1 ≤ 33.489 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 ≤ 33.489 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  obtain ⟨hlo, hup⟩ := log_initial_endpoint_bounds
  have hlow := hlo.trans (Real.log_le_log (by norm_num) hE)
  refine ⟨hlow, ?_, ?_⟩
  · have h := Real.log_div_self_antitoneOn he1 (he1.trans hE) hE
    have he := (div_le_iff₀ hE0).mp h
    have hend : Real.log 33.489 / 33.489 ≤ (0.104864 : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 33.489)]
      linarith
    exact he.trans (mul_le_mul_of_nonneg_right hend hE0.le)
  · have h := Real.log_div_sqrt_antitoneOn he2 (he2.trans hE) hE
    have hs0 : 0 < Real.sqrt 33.489 := Real.sqrt_pos.mpr (by norm_num)
    have hsE0 : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE0
    have hcross := (div_le_div_iff₀ hsE0 hs0).mp h
    have hprod : Real.log E * Real.sqrt 33.489 ≤ 3.51177 * Real.sqrt E :=
      hcross.trans (mul_le_mul_of_nonneg_right hup hsE0.le)
    have hsq := mul_self_le_mul_self (mul_nonneg (by linarith : 0 ≤ Real.log E) hs0.le) hprod
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33.489)
    have hsE := Real.sq_sqrt hE0.le
    nlinarith

/-- The retained initial sum and tightened losses close uniformly for log q ≥ 19.34. -/
theorem tapered_conductor_budget_initial {E L : ℝ} (hL : 19.34 ≤ L) (hEL : 1.7316 * L ≤ E) :
    (L - 1.0985) * (E / 2 + Real.log E)
        + ((E + Real.log E) * (2.302 + L / 31)
          + Real.log E ^ 2 * (7 / 2 + L / Real.log 32))
        + 0.346574 * E + 2 * Real.log E ^ 2 - 0.54925 * Real.log E
      < 0.44554 * E ^ 2 + (1.96875 * Real.log E - 2.21206) * E
          - 2 * Real.log E ^ 2 - 1.0375 * Real.log E - 4.63585 := by
  have hE : 33.489 ≤ E := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨hal, hau, ha2⟩ := log_bounds_of_initial_endpoint hE
  have hl32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
  have hdiv : L / Real.log 32 ≤ 0.28854 * L := by
    rw [div_le_iff₀ hl32]
    have heq : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
    have := mul_le_mul_of_nonneg_right Bach.log_two_bounds.1 hL0
    rw [heq]
    nlinarith
  have hcost := mul_le_mul_of_nonneg_left hdiv (sq_nonneg (Real.log E))
  have hsqL := mul_le_mul_of_nonneg_right ha2 hL0
  have haL := mul_le_mul_of_nonneg_right hau hL0
  have haE := mul_le_mul_of_nonneg_right hal hE0
  have hEE := mul_le_mul_of_nonneg_right hEL hE0
  have hLE := mul_le_mul_of_nonneg_right hL hE0
  nlinarith only [hcost, hsqL, haL, haE, hEE, hLE, ha2, hau, hE]

end BachBound.Imported
