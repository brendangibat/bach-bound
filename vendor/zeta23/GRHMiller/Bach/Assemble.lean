import GRHMiller.Bach.Arch
import GRHMiller.Bach.Prime

open MeasureTheory Complex Zeta23 Zeta23.EF Zeta23.ThmE ArithmeticFunction Finset
open scoped Real

noncomputable section
namespace Bach

open GRHMiller

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- **Exact prime-side bound** (positivity of the zero side under GRH, Gamma term kept exactly). -/
theorem primeSide_le_exact (hGRH : DirichletLZerosOnLine) (hq : 1 < q) (hprim : χ.IsPrimitive)
    {f : ℝ → ℂ} (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f) :
    (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
        * (coeff χ n * weilTest f f (Real.log n)
          + (starRingEnd ℂ) (coeff χ n) * weilTest f f (-Real.log n))).re
      ≤ (1 / (2 * π)) * (∫ r : ℝ, ‖paperFT f (r : ℂ)‖ ^ 2
          * (Complex.digamma (1 / 4 + ((parity χ : ℕ) : ℂ) / 2 + I * r / 2)).re)
        + Real.log (q / π) * (weilTest f f 0).re := by
  have hκ : parity χ ≤ 1 := by unfold parity; split_ifs <;> norm_num
  have hM := master_inequality hGRH hq hprim hf hfs
  unfold literatureRHSchi at hM
  rw [Complex.add_re, Complex.neg_re, gammaTerm_weilTest_self hf.continuous hfs, Complex.ofReal_re] at hM
  have h1 := integrable_normSq_mul_redigamma hf hfs hκ
  have h2 : Integrable (fun r : ℝ => ‖paperFT f (r : ℂ)‖ ^ 2) := by
    simpa using integrable_normSq_paperFT_mul_log hf hfs 0 1
  have hsplit : ∫ r : ℝ, ‖paperFT f (r : ℂ)‖ ^ 2 * gammaDensity (parity χ) q r
      = (∫ r : ℝ, ‖paperFT f (r : ℂ)‖ ^ 2
          * (Complex.digamma (1 / 4 + ((parity χ : ℕ) : ℂ) / 2 + I * r / 2)).re)
        + Real.log (q / π) * ∫ r : ℝ, ‖paperFT f (r : ℂ)‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_add h1 (h2.const_mul _)]
    congr 1; funext r; simp only [gammaDensity]; ring
  rw [hsplit, mul_add, ← mul_assoc, mul_comm (1 / (2 * π)) (Real.log (q / π)), mul_assoc,
    integral_normSq_eq_k0 hf hfs] at hM
  linarith

end Bach

namespace Bach

open GRHMiller

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- Pointwise: for `1 ≤ n ≤ X' = e^{2a'}`, the prime-side term is at least
`Λ(n) (e^{a'}/n − e^{−a'} + (log X' − log n)/2)`. -/
theorem term_ge {a : ℝ} (n : ℕ) (hn : 0 < n) (hnX : Real.log n ≤ 2 * (a - 1 / 64)) :
    Λ n * (Real.exp (a - 1 / 64) / n - Real.exp (-(a - 1 / 64))
        + (2 * (a - 1 / 64) - Real.log n) / 2)
      ≤ Λ n / Real.sqrt n * (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re) := by
  set b := a - 1 / 64
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  set u := Real.log n with hu
  have hu0 : 0 ≤ u := Real.log_nonneg (by exact_mod_cast hn)
  have hL : Real.sinh (b - u / 2) + (b - u / 2) * Real.cosh (u / 2)
      ≤ (weilTest (Narrow.testFnN a) (Narrow.testFnN a) u).re :=
    re_weilTest_testFnN_ge_plateau (a := a) hu0 hnX
  set s := Real.exp (u / 2) with hs
  have hs0 : 0 < s := Real.exp_pos _
  have hsq : Real.sqrt n = s := by rw [hs, hu, exp_log_div_two hn0]
  have hnn : (n : ℝ) = s ^ 2 := by
    rw [hs, sq, ← Real.exp_add, show u / 2 + u / 2 = u by ring, hu, Real.exp_log hn0]
  have hsinh : 2 * Real.sinh (b - u / 2) = Real.exp b / s - Real.exp (-b) * s := by
    rw [Real.sinh_eq, hs, show b - u / 2 = b + -(u / 2) by ring, show -(b + -(u / 2)) = -b + u / 2 by ring,
      Real.exp_add, Real.exp_add, Real.exp_neg (u / 2)]; field_simp
  have hcosh : 1 ≤ Real.cosh (u / 2) := Real.one_le_cosh _
  have hcs : s ≤ 2 * Real.cosh (u / 2) := by
    rw [Real.cosh_eq, hs]; linarith [Real.exp_pos (-(u / 2))]
  have hbu : 0 ≤ b - u / 2 := by linarith
  have hΛ := vonMangoldt_nonneg (n := n)
  rw [hsq]
  -- 2 Re k(u) / s ≥ e^b/s² − e^{−b} + (b − u/2)
  have hk : Real.exp b / s ^ 2 - Real.exp (-b) + (2 * b - u) / 2
      ≤ 2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) u).re / s := by
    rw [le_div_iff₀ hs0]
    have : (2 * b - u) / 2 * s ≤ (b - u / 2) * (2 * Real.cosh (u / 2)) := by
      nlinarith [mul_le_mul_of_nonneg_left hcs hbu]
    have e1 : (Real.exp b / s ^ 2 - Real.exp (-b) + (2 * b - u) / 2) * s
        = (Real.exp b / s - Real.exp (-b) * s) + (2 * b - u) / 2 * s := by
      field_simp
    rw [e1]
    linarith [hL, hsinh, this]
  rw [hnn]
  calc Λ n * (Real.exp b / s ^ 2 - Real.exp (-b) + (2 * b - u) / 2)
      ≤ Λ n * (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) u).re / s) :=
        mul_le_mul_of_nonneg_left hk hΛ
    _ = Λ n / s * (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) u).re) := by ring

end Bach

namespace Bach

open GRHMiller

variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

/-- **Prime-side lower bound** when `χ(n) = 1` for all `n ≤ e^{2a}`. -/
theorem primeSide_testFnN_ge {a : ℝ} (ha : 1 ≤ a)
    (hχ : ∀ n ∈ Ioc 0 ⌊Real.exp (2 * a)⌋₊, χ (n : ZMod q) = 1) :
    Real.exp (a - 1 / 64) * (Real.log (⌊Real.exp (2 * (a - 1 / 64))⌋₊ : ℝ) - 1)
        - Real.exp (-(a - 1 / 64)) * (∑ n ∈ Ioc 0 ⌊Real.exp (2 * (a - 1 / 64))⌋₊, Λ n)
        + (1 / 2) * ∑ n ∈ Ioc 0 ⌊Real.exp (2 * (a - 1 / 64))⌋₊,
            Λ n * (Real.log (Real.exp (2 * (a - 1 / 64))) - Real.log n)
      ≤ (∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ)
        * (coeff χ n * weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)
          + (starRingEnd ℂ) (coeff χ n)
            * weilTest (Narrow.testFnN a) (Narrow.testFnN a) (-Real.log n))).re := by
  set f := Narrow.testFnN a with hfdef
  set b := a - 1 / 64 with hb
  set X := Real.exp (2 * b) with hX
  have hfL : tsupport f ⊆ Set.Icc (-(2 * a / 2)) (2 * a / 2) := by
    rw [show 2 * a / 2 = a by ring]; exact Narrow.tsupport_testFnN_subset a
  have key := primeSum_re_ge_of_trivial_mod (Q := 1) (χ := χ) (weilTest_self_neg f)
    (tsupport_weilTest_subset hfL hfL) (fun n hn _ => hχ n hn)
  have hu : ∀ n : ℕ, IsUnit (n : ZMod 1) := fun n => isUnit_of_subsingleton _
  simp only [hu, not_true_eq_false, Finset.filter_false, sum_empty, sub_zero, Finset.filter_true] at key
  refine le_trans ?_ key
  -- restrict to n ≤ X
  have hXle : ⌊X⌋₊ ≤ ⌊Real.exp (2 * a)⌋₊ :=
    Nat.floor_le_floor (Real.exp_le_exp.mpr (by linarith))
  have hnn : ∀ n : ℕ, 0 ≤ Λ n / Real.sqrt n * (2 * (weilTest f f (Real.log n)).re) := fun n =>
    mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _))
      (mul_nonneg zero_le_two (Narrow.weilTest_testFnN_re_nonneg a _))
  have hsub := sum_le_sum_of_subset_of_nonneg (Ioc_subset_Ioc_right (a := 0) hXle)
    (f := fun n => Λ n / Real.sqrt n * (2 * (weilTest f f (Real.log n)).re)) (fun n _ _ => hnn n)
  refine le_trans ?_ hsub
  -- termwise
  have hterm : ∀ n ∈ Ioc 0 ⌊X⌋₊, Λ n * (Real.exp b / n - Real.exp (-b) + (2 * b - Real.log n) / 2)
      ≤ Λ n / Real.sqrt n * (2 * (weilTest f f (Real.log n)).re) := by
    intro n hn
    obtain ⟨hn0, hnX⟩ := mem_Ioc.mp hn
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hlog : Real.log n ≤ 2 * b := by
      have : (n : ℝ) ≤ X := (Nat.cast_le.mpr hnX).trans (Nat.floor_le (Real.exp_pos _).le)
      calc Real.log n ≤ Real.log X := Real.log_le_log hn0' this
        _ = 2 * b := Real.log_exp _
    exact term_ge (a := a) n hn0 hlog
  refine le_trans ?_ (sum_le_sum hterm)
  -- split the sum
  have hX1 : 1 ≤ ⌊X⌋₊ := Nat.le_floor (by
    have : (1 : ℝ) ≤ X := Real.one_le_exp (by linarith)
    exact_mod_cast this)
  have hmert := sum_vonMangoldt_div_ge hX1
  have hlogX : Real.log X = 2 * b := Real.log_exp _
  have hsplit : ∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n * (Real.exp b / n - Real.exp (-b) + (2 * b - Real.log n) / 2)
      = Real.exp b * (∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n / n) - Real.exp (-b) * (∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n)
        + (1 / 2) * ∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n * (Real.log X - Real.log n) := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_sub_distrib, ← sum_add_distrib, hlogX]
    refine sum_congr rfl (fun n _ => by ring)
  rw [hsplit]
  have hEb := Real.exp_pos b
  nlinarith [mul_le_mul_of_nonneg_left hmert hEb.le]

end Bach
