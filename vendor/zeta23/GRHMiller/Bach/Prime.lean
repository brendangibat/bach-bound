-- MODIFIED 2026-12-14 (Apache-2.0 section 4(b)): changed to build on Lean v4.37.0-rc1 / Mathlib 31ce06ea; see NOTICE.
import GRHMiller.Bach.Cheb

open ArithmeticFunction Finset Real
open scoped Nat

noncomputable section
namespace Bach

/-- **Elementary Mertens lower bound.** `Σ_{n ≤ N} Λ(n)/n ≥ log N − 1`. -/
theorem sum_vonMangoldt_div_ge {N : ℕ} (hN : 1 ≤ N) :
    Real.log N - 1 ≤ ∑ n ∈ Ioc 0 N, Λ n / n := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN
  have hS := Stirling.le_log_factorial_stirling (n := N) (by omega)
  have hlog : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  have h2pi : 0 ≤ Real.log (2 * π) := Real.log_nonneg (by nlinarith [Real.pi_gt_three])
  have hle : Real.log (N ! : ℝ) ≤ N * ∑ n ∈ Ioc 0 N, Λ n / n := by
    rw [log_factorial_eq_sum, mul_sum]
    refine sum_le_sum (fun d hd => ?_)
    have hd0 : (0 : ℝ) < d := by
      have := (mem_Ioc.mp hd).1; exact_mod_cast this
    have hfl : ((N / d : ℕ) : ℝ) ≤ N / d := Nat.cast_div_le
    rw [show (N : ℝ) * (Λ d / d) = Λ d * (N / d) by field_simp]
    exact mul_le_mul_of_nonneg_left hfl vonMangoldt_nonneg
  have : N * (Real.log N - 1) ≤ N * ∑ n ∈ Ioc 0 N, Λ n / n := by nlinarith
  exact le_of_mul_le_mul_left this hN0

/-- `ψ(t) ≥ 0.9196 t − 2 log t + 2.9` for real `t ≥ 61`. -/
theorem psi_ge_real {t : ℝ} (ht : 61 ≤ t) :
    0.9196 * t - 2 * Real.log t + 2.9 ≤ ∑ n ∈ Ioc 0 ⌊t⌋₊, Λ n := by
  have hN : 60 ≤ ⌊t⌋₊ := Nat.le_floor (by norm_num; linarith)
  have h := psi_ge_explicit hN
  have hfl : t - 1 ≤ (⌊t⌋₊ : ℝ) := (Nat.lt_floor_add_one t).le |> fun h => by linarith
  have hfl2 : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le (by linarith)
  have hlog : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t := Real.log_le_log (by
    have : (60 : ℝ) ≤ ⌊t⌋₊ := by exact_mod_cast hN
    linarith) hfl2
  linarith

end Bach

namespace Bach

/-- **Abel summation + Chebyshev.** For `X ≥ 61`,
`Σ_{n ≤ X} Λ(n) (log X − log n) ≥ 0.9196 (X − 61) − (log² X − log² 61) + 2.9 (log X − log 61)`. -/
theorem sum_vonMangoldt_mul_log_ge {X : ℝ} (hX : 61 ≤ X) :
    0.9196 * (X - 61) - (Real.log X ^ 2 - Real.log 61 ^ 2) + 2.9 * (Real.log X - Real.log 61)
      ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n * (Real.log X - Real.log n) := by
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
  have hX0 : 0 < X := by linarith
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
  -- integrability of t⁻¹ ψ(t) on [1, X]
  have hψI : MeasureTheory.IntegrableOn (fun t : ℝ => t⁻¹ * ∑ k ∈ Icc 0 ⌊t⌋₊, (Λ k : ℝ)) (Set.Icc (1 : ℝ) X) :=
    integrableOn_mul_sum_Icc (c := fun k => (Λ k : ℝ)) zero_le_one
      ((continuousOn_inv₀.mono (fun t ht => by simp; linarith [ht.1])).integrableOn_compact isCompact_Icc)
  have hnn : ∀ t : ℝ, 0 ≤ t → 0 ≤ t⁻¹ * ∑ k ∈ Icc 0 ⌊t⌋₊, (Λ k : ℝ) := fun t ht =>
    mul_nonneg (inv_nonneg.mpr ht) (sum_nonneg (fun k _ => vonMangoldt_nonneg))
  -- restrict to [61, X]
  have hmono1 : ∫ t in Set.Ioc (61 : ℝ) X, t⁻¹ * ∑ k ∈ Icc 0 ⌊t⌋₊, (Λ k : ℝ)
      ≤ ∫ t in Set.Ioc (1 : ℝ) X, t⁻¹ * ∑ k ∈ Icc 0 ⌊t⌋₊, (Λ k : ℝ) := by
    refine MeasureTheory.setIntegral_mono_set (hψI.mono_set Set.Ioc_subset_Icc_self) ?_ ?_
    · exact (MeasureTheory.ae_restrict_iff' measurableSet_Ioc).mpr
        (Filter.Eventually.of_forall fun t ht => hnn t (by linarith [ht.1]))
    · exact Filter.Eventually.of_forall fun x hx => Set.Ioc_subset_Ioc_left (by norm_num : (1 : ℝ) ≤ 61) hx
  refine le_trans ?_ hmono1
  -- pointwise lower bound on [61, X]
  have hg : ∀ t ∈ Set.Ioc (61 : ℝ) X, 0.9196 - 2 * (Real.log t / t) + 2.9 * t⁻¹
      ≤ t⁻¹ * ∑ k ∈ Icc 0 ⌊t⌋₊, (Λ k : ℝ) := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    have hψ := psi_ge_real (t := t) ht.1.le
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

end Bach
