import Imports.UnitProfiles

noncomputable section
namespace BachBound.Imported
open MeasureTheory Complex Zeta23 Zeta23.EF Zeta23.ThmE ArithmeticFunction Finset
open GRHMiller Bach
open scoped Real Nat

/-- Keep the positive linear-in-a part of the large-prime conductor saving.
This condition is usable for smaller supports than a² ≤ 0.39 E. -/
theorem primeFactors_conductor_budget_interval (r : ℕ) [NeZero r] {E a : ℝ}
    (hE : 0 ≤ E) (ha : 2.7 ≤ a)
    (ha2 : a ^ 2 ≤ 0.3975 * E + 1.1925 * a) :
    (E + a) * (∑ p ∈ r.primeFactors, Real.log p / (p - 1))
        + a ^ 2 * (r.primeFactors.card : ℝ)
      ≤ (E / 2 + a) * Real.log r + 0.346574 * E + 2 * a ^ 2 - 0.54925 * a := by
  have ha0 : 0 ≤ a := by linarith
  have h3u : Real.log 3 ≤ 1.5 := by
    have := log_le_dyadic_tangent (by norm_num : (0 : ℝ) < 3) 2
    have := Bach.log_two_bounds.2
    norm_num at *
    linarith
  have h5l : 1.59 ≤ Real.log 5 := by
    have := Bach.log_five_ge
    have := Bach.log_two_bounds.1
    linarith
  have h := primeFactors_sum_le_affine r {2, 3}
    (fun p ↦ (E + a) * (Real.log p / (p - 1)) + a ^ 2)
    (d := E / 2 + a) (by positivity)
    (by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · norm_num
        nlinarith [mul_nonneg hE (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
      · norm_num
        nlinarith [mul_le_mul_of_nonneg_right h3u ha0])
    (by
      intro p hp hnot
      have hp5 : 5 ≤ p := by
        by_contra h
        interval_cases p <;> norm_num at *
      have hp5R : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      have hl := h5l.trans (Real.log_le_log (by norm_num) hp5R)
      have hd := div_le_div_of_nonneg_left (by linarith : 0 ≤ Real.log p)
        (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ p - 1)
      have hdM := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ E + a)
      have hEl := mul_le_mul_of_nonneg_left hl hE
      have hal := mul_le_mul_of_nonneg_left hl ha0
      nlinarith)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  norm_num at h
  have h2 := mul_le_mul_of_nonneg_left Bach.log_two_bounds.2 hE
  have h3 := mul_le_mul_of_nonneg_left Bach.log_three_ge' ha0
  nlinarith

/-- The proper-conductor branch saves at least log 2. -/
theorem proper_conductor_log_le {q c : ℕ} [NeZero q] (hc : 0 < c)
    (hcq : c ∣ q) (hne : c ≠ q) :
    c ≤ q / 2 ∧ Real.log c ≤ Real.log q - Real.log 2 := by
  have hr : 2 ≤ q / c := by
    have hp := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hcq) hc
    have hm := Nat.div_mul_cancel hcq
    by_contra h
    have : q / c = 1 := by omega
    rw [this, one_mul] at hm
    exact hne hm
  have hmul := Nat.div_mul_cancel hcq
  have htw : 2 * c ≤ q := by nlinarith
  refine ⟨by omega, ?_⟩
  have hcR : (0 : ℝ) < c := by exact_mod_cast hc
  have hlog := Real.log_le_log (mul_pos (by norm_num : (0 : ℝ) < 2) hcR)
    (by exact_mod_cast htw : (2 : ℝ) * c ≤ q)
  rw [Real.log_mul (by norm_num) hcR.ne'] at hlog
  linarith

/-- At full conductor the second loss is identically zero. -/
theorem conductor_losses_self (q : ℕ) (s : Finset ℕ) (w : ℕ → ℝ) :
    (∑ n ∈ s with ¬ Nat.Coprime n q, w n) +
        2 * (∑ n ∈ s with Nat.Coprime n q ∧ ¬ Nat.Coprime n q, w n) =
      ∑ n ∈ s with ¬ Nat.Coprime n q, w n := by
  simp

/-- A finite prime-power certificate for the actual tapered sum minus Gamma.
The finite set may omit terms because the kernel and Mangoldt are nonnegative. -/
theorem tapered_finite_sum_sub_gamma_ge {E a m pl ph t : ℝ} {N : ℕ}
    (S : Finset ℕ) (hS : ∀ n ∈ S, 0 < n ∧ n ≤ N)
    (hE : 0 < E) (ha : 2.7 ≤ a) (hexp : Real.exp a = E)
    (hN : (N : ℝ) ≤ (63 / 64 * E) ^ 2)
    (hm0 : 0 ≤ m) (_hph0 : 0 ≤ ph)
    (hm : m ≤ ∑ n ∈ S, Λ n / n)
    (hpl : pl ≤ ∑ n ∈ S, Λ n)
    (hph : (∑ n ∈ S, Λ n) ≤ ph)
    (ht : (∑ n ∈ S, Λ n * Real.log n) ≤ t)
    {κ : ℕ} (hκ : κ ≤ 1) :
    (63 / 64 * E) * m - 64 / (63 * E) * ph + (a - 1 / 64) * pl - t / 2
        + 0.1775 * E - 5.411
      ≤ (∑ n ∈ Ioc 0 ⌊Real.exp (2 * a)⌋₊, Λ n / Real.sqrt n *
          (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re))
        - (1 / (2 * π)) * (∫ r : ℝ, ‖paperFT (Narrow.testFnN a) (r : ℂ)‖ ^ 2
          * (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re) := by
  let b := a - 1 / 64
  have hEp : 63 / 64 * E ≤ Real.exp b := by
    dsimp only [b]
    rw [Real.exp_sub, hexp]
    have h := mul_le_mul_of_nonneg_left Bach.exp_neg_64_bounds.1 hE.le
    rw [Real.exp_neg, ← div_eq_mul_inv] at h
    nlinarith only [h]
  have hEp0 : 0 < 63 / 64 * E := by positivity
  have hIp : Real.exp (-b) ≤ 64 / (63 * E) := by
    rw [Real.exp_neg]
    have h := (inv_le_inv₀ (Real.exp_pos b) hEp0).mpr hEp
    convert h using 1; field_simp
  have hX : (N : ℝ) ≤ Real.exp (2 * b) := by
    rw [show 2 * b = b + b by ring, Real.exp_add, ← sq]
    exact hN.trans (pow_le_pow_left₀ hEp0.le hEp 2)
  have hnlog : ∀ n ∈ S, Real.log n ≤ 2 * b := by
    intro n hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (hS n hn).1
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (hS n hn).2
    have h := Real.log_le_log hn0 (hnN.trans hX)
    rwa [Real.log_exp] at h
  have hsub : S ⊆ Ioc 0 ⌊Real.exp (2 * a)⌋₊ := by
    intro n hn
    refine mem_Ioc.mpr ⟨(hS n hn).1, Nat.le_floor ?_⟩
    have hnN : (n : ℝ) ≤ N := by exact_mod_cast (hS n hn).2
    exact (hnN.trans hX).trans (Real.exp_le_exp.mpr (by dsimp [b]; linarith))
  have hsum := sum_le_sum_of_subset_of_nonneg hsub
    (f := fun n : ℕ => Λ n / Real.sqrt n *
      (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re))
    (by
      intro n _ _
      exact mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _))
        (mul_nonneg (by norm_num) (Narrow.weilTest_testFnN_re_nonneg _ _)))
  have hterm := sum_le_sum (fun n hn => Bach.term_ge (a := a) n (hS n hn).1 (hnlog n hn))
  have heq : (∑ n ∈ S, Λ n * (Real.exp b / n - Real.exp (-b) + (2 * b - Real.log n) / 2)) =
      Real.exp b * (∑ n ∈ S, Λ n / n) - Real.exp (-b) * (∑ n ∈ S, Λ n) +
        b * (∑ n ∈ S, Λ n) - (∑ n ∈ S, Λ n * Real.log n) / 2 := by
    rw [mul_sum, mul_sum, mul_sum, sum_div, ← sum_sub_distrib, ← sum_add_distrib,
      ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    ring
  change (∑ n ∈ S, Λ n * (Real.exp b / n - Real.exp (-b) + (2 * b - Real.log n) / 2)) ≤ _ at hterm
  rw [heq] at hterm
  have hM := mul_le_mul hEp hm hm0 (Real.exp_pos b).le
  have hP := mul_le_mul hIp hph (sum_nonneg (fun _ _ => vonMangoldt_nonneg)) (by positivity)
  have hB := mul_le_mul_of_nonneg_left hpl (show 0 ≤ b by dsimp [b]; linarith)
  have hΓ := Bach.gamma_explicit ha hκ
  rw [hexp] at hΓ
  dsimp only [b] at hterm hB hEp hΓ
  linarith only [hterm, hsum, hM, hP, hB, ht, hΓ, hEp, hE]

/-- Rational loss majorant after the conductor saving is applied. -/
def intervalCost (E a L : ℝ) : ℝ :=
  (L - 1.0985) * (E / 2 + a) + (E + a) * (2.302 + L / 31) +
    a ^ 2 * (3.5 + 0.28854 * L) + 0.346574 * E + 2 * a ^ 2 - 0.54925 * a

def intervalLower (E a m pl ph t : ℝ) : ℝ :=
  (63 / 64 * E) * m - 64 / (63 * E) * ph + (a - 1 / 64) * pl - t / 2 +
    0.1775 * E - 5.411

/-- Certify each box separately, without transporting an endpoint inequality. -/
theorem interval_budget_box {E a L U lo hi m pl ph t : ℝ}
    (hE : 0 ≤ E) (hL : 2 ≤ L) (hLU : L ≤ U)
    (hlo0 : 0 ≤ lo) (hlo : lo ≤ a) (hhi : a ≤ hi) (hpl : 0 ≤ pl)
    (hnum : (U - 1.0985) * (E / 2 + hi) + (E + hi) * (2.302 + U / 31) +
      hi ^ 2 * (3.5 + 0.28854 * U) + 0.346574 * E + 2 * hi ^ 2 - 0.54925 * lo <
      (63 / 64 * E) * m - 64 / (63 * E) * ph + (lo - 1 / 64) * pl - t / 2 +
        0.1775 * E - 5.411) :
    intervalCost E a L < intervalLower E a m pl ph t := by
  have ha0 : 0 ≤ a := hlo0.trans hlo
  have h1 : (L - 1.0985) * (E / 2 + a) ≤ (U - 1.0985) * (E / 2 + hi) := by
    gcongr
    linarith
  have h2 : (E + a) * (2.302 + L / 31) ≤ (E + hi) * (2.302 + U / 31) := by gcongr; linarith
  have h3 : a ^ 2 * (3.5 + 0.28854 * L) ≤ hi ^ 2 * (3.5 + 0.28854 * U) := by gcongr
  have h4 : a ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ ha0 hhi 2
  have h5 := mul_le_mul_of_nonneg_right hlo hpl
  dsimp only [intervalCost, intervalLower]
  linarith

/-- Loss budget with the small-prime profile selected by the interval. -/
def profileCost (P : LossProfile) (E a L : ℝ) : ℝ :=
  (L - 1.0985) * (E / 2 + a) + (E + a) * (P.s₀ + L / P.s₁) +
    a ^ 2 * (P.w₀ + P.w₁ * L) + 0.346574 * E + 2 * a ^ 2 - 0.54925 * a

/-- Certify each box separately, without transporting an endpoint inequality. -/
theorem profile_budget_box (P : LossProfile) {E a L U lo hi m pl ph t : ℝ}
    (hs₀ : 0 ≤ P.s₀) (hs₁ : 0 ≤ P.s₁) (hw₀ : 0 ≤ P.w₀) (hw₁ : 0 ≤ P.w₁)
    (hE : 0 ≤ E) (hL : 2 ≤ L) (hLU : L ≤ U)
    (hlo0 : 0 ≤ lo) (hlo : lo ≤ a) (hhi : a ≤ hi) (hpl : 0 ≤ pl)
    (hnum : (U - 1.0985) * (E / 2 + hi) + (E + hi) * (P.s₀ + U / P.s₁) +
      hi ^ 2 * (P.w₀ + P.w₁ * U) + 0.346574 * E + 2 * hi ^ 2 - 0.54925 * lo <
      (63 / 64 * E) * m - 64 / (63 * E) * ph + (lo - 1 / 64) * pl - t / 2 +
        0.1775 * E - 5.411) :
    profileCost P E a L < intervalLower E a m pl ph t := by
  have ha0 : 0 ≤ a := hlo0.trans hlo
  have h1 : (L - 1.0985) * (E / 2 + a) ≤ (U - 1.0985) * (E / 2 + hi) := by
    gcongr
    linarith
  have h2 : (E + a) * (P.s₀ + L / P.s₁) ≤ (E + hi) * (P.s₀ + U / P.s₁) := by gcongr; linarith
  have h3 : a ^ 2 * (P.w₀ + P.w₁ * L) ≤ hi ^ 2 * (P.w₀ + P.w₁ * U) := by gcongr
  have h4 : a ^ 2 ≤ hi ^ 2 := pow_le_pow_left₀ ha0 hhi 2
  have h5 := mul_le_mul_of_nonneg_right hlo hpl
  dsimp only [profileCost, intervalLower]
  linarith

/-- Proof data for one closed logarithmic interval. Adjacent closed boxes
also cover the half-open partition, including its boundaries. -/
structure TaperedInterval (L U : ℝ) where
  loss : LossProfile := lossProfile32
  E : ℝ
  N : ℕ
  S : Finset ℕ
  m : ℝ
  pl : ℝ
  ph : ℝ
  t : ℝ
  E_pos : 0 < E
  L_pos : 2 ≤ L
  a_min : 2.7 ≤ Real.log E
  support : E ^ 2 < 3 * L ^ 2
  S_support : ∀ n ∈ S, 0 < n ∧ n ≤ N
  N_support : (N : ℝ) ≤ (63 / 64 * E) ^ 2
  m_nonneg : 0 ≤ m
  ph_nonneg : 0 ≤ ph
  moments : m ≤ ∑ n ∈ S, Λ n / n ∧ pl ≤ ∑ n ∈ S, Λ n ∧
    (∑ n ∈ S, Λ n) ≤ ph ∧ (∑ n ∈ S, Λ n * Real.log n) ≤ t
  conductor : Real.log E ^ 2 ≤ 0.3975 * E + 1.1925 * Real.log E
  budget : ∀ x : ℝ, L ≤ x → x ≤ U →
    profileCost loss E (Real.log E) x < intervalLower E (Real.log E) m pl ph t

/-- Finite interval comparison, split at full versus proper conductor. -/
theorem tapered_comparison_interval {L U : ℝ} (C : TaperedInterval L U)
    {q c : ℕ} [NeZero q] [NeZero c]
    (hc : 3 ≤ c) (hcq : c ∣ q) {κ : ℕ} (hκ : κ ≤ 1)
    (hL : L ≤ Real.log q) (hU : Real.log q ≤ U) :
    let a := Real.log C.E
    let s := Ioc 0 ⌊Real.exp (2 * a)⌋₊
    let w := fun n : ℕ ↦ Λ n / Real.sqrt n *
      (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re)
    (1 / (2 * π)) * (∫ r : ℝ, ‖paperFT (Narrow.testFnN a) (r : ℂ)‖ ^ 2
        * (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re)
      + Real.log (c / π) * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) 0).re
      < (∑ n ∈ s, w n) - (∑ n ∈ s with ¬ Nat.Coprime n c, w n)
        - 2 * (∑ n ∈ s with Nat.Coprime n c ∧ ¬ Nat.Coprime n q, w n) := by
  let a := Real.log C.E
  let E := C.E
  let s := Ioc 0 ⌊Real.exp (2 * a)⌋₊
  let w := fun n : ℕ ↦ Λ n / Real.sqrt n *
    (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re)
  have ha : 2.7 ≤ a := C.a_min
  have ha0 : 0 ≤ a := by linarith
  have hE0 : 0 ≤ E := C.E_pos.le
  have hexp : Real.exp a = E := Real.exp_log C.E_pos
  have hlow := tapered_finite_sum_sub_gamma_ge C.S C.S_support C.E_pos ha hexp
    C.N_support C.m_nonneg C.ph_nonneg C.moments.1 C.moments.2.1
    C.moments.2.2.1 C.moments.2.2.2 hκ
  have hbudget := C.budget (Real.log q) hL hU
  change profileCost C.loss E a (Real.log q) < intervalLower E a C.m C.pl C.ph C.t at hbudget
  dsimp only [profileCost, intervalLower] at hbudget
  have hk0 := Narrow.weilTest_testFnN_re_nonneg a 0
  have hk0u := Narrow.weilTest_testFnN_zero_le (a := a) ha0
  have hsinh : Real.sinh a ≤ E / 2 := by
    rw [Real.sinh_eq, hexp]
    linarith [Real.exp_pos (-a)]
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hlogc : 1.0985 ≤ Real.log c := Bach.log_three_ge'.trans
    (Real.log_le_log (by norm_num) (by exact_mod_cast hc))
  have hlogcpi : Real.log (c / π) ≤ Real.log c - 1.0985 := by
    rw [Real.log_div hc0.ne' Real.pi_pos.ne']
    linarith [log_pi_ge]
  have hC : Real.log (c / π) * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) 0).re
      ≤ (Real.log c - 1.0985) * (E / 2 + a) := by
    calc _ ≤ (Real.log c - 1.0985) * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) 0).re :=
        mul_le_mul_of_nonneg_right hlogcpi hk0
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have hw : ∀ n ∈ s, 0 ≤ w n := by
    intro n _
    exact mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num) (Narrow.weilTest_testFnN_re_nonneg _ _))
  have hDq := tapered_nonunit_loss_le_triangle q ha0
  rw [hexp] at hDq
  have hcost := mul_le_mul_of_nonneg_left (C.loss.sum_bound q)
    (show 0 ≤ E + a by positivity)
  have hcard := mul_le_mul_of_nonneg_left (C.loss.card_bound q) (sq_nonneg a)
  change (∑ n ∈ s with ¬ Nat.Coprime n q, w n) ≤ _ at hDq
  change _ ≤ (∑ n ∈ s, w n) - _ at hlow
  dsimp only
  change _ < (∑ n ∈ s, w n) - (∑ n ∈ s with ¬ Nat.Coprime n c, w n) -
    2 * (∑ n ∈ s with Nat.Coprime n c ∧ ¬ Nat.Coprime n q, w n)
  by_cases hself : c = q
  · subst c
    have hzero := conductor_losses_self q s w
    have hcorr : 0 ≤ 0.346574 * E + 2 * a ^ 2 - 0.54925 * a := by nlinarith
    linarith only [hlow, hbudget, hC, hDq, hcost, hcard, hzero, hcorr]
  · obtain ⟨hcproper, _⟩ := proper_conductor_log_le (by omega : 0 < c) hcq hself
    have hr : 2 ≤ q / c := (Nat.le_div_iff_mul_le (by omega : 0 < c)).mpr (by omega)
    have hrpos : 0 < q / c := by omega
    let : NeZero (q / c) := ⟨by omega⟩
    have hdc := conductor_losses_le_nonunit_add_quotient hcq s w hw
    have hDr := tapered_nonunit_loss_le_triangle (q / c) ha0
    rw [hexp] at hDr
    have hCr := primeFactors_conductor_budget_interval (q / c) hE0 ha C.conductor
    have hlogmul : Real.log q = Real.log (q / c : ℕ) + Real.log c := by
      have hmul : (q : ℝ) = (q / c : ℕ) * (c : ℝ) := by
        exact_mod_cast (Nat.div_mul_cancel hcq).symm
      rw [hmul, Real.log_mul (by positivity) hc0.ne']
    have hCsave : Real.log (c / π) * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) 0).re +
        (Real.log (q / c : ℕ) - Real.log 2) * (E / 2 + a) ≤
        (Real.log q - Real.log 2 - 1.0985) * (E / 2 + a) := by
      rw [hlogmul]
      nlinarith only [hC]
    have hlogC : (Real.log q - Real.log 2 - 1.0985) * (E / 2 + a) -
        (Real.log (q / c : ℕ) - Real.log 2) * (E / 2 + a) +
        (E / 2 + a) * Real.log (q / c : ℕ) = (Real.log q - 1.0985) * (E / 2 + a) := by ring
    change (∑ n ∈ s with ¬ Nat.Coprime n (q / c), w n) ≤ _ at hDr
    linarith only [hlow, hbudget, hCsave, hdc, hDq, hcost, hcard, hDr, hCr, hlogC]

end BachBound.Imported
