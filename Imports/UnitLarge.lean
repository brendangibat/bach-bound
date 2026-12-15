import Imports.UnitPrime

noncomputable section
namespace BachBound.Imported
open MeasureTheory Complex Zeta23 Zeta23.EF Zeta23.ThmE ArithmeticFunction Finset
open GRHMiller Bach
open scoped Real

/-- The unconditional full-weight lower bound underlying the imported
all-integer prime-side estimate. No character premise is used here. -/
theorem tapered_full_sum_ge {a : ℝ} (ha : 1 ≤ a) :
    Real.exp (a - 1 / 64) * (Real.log (⌊Real.exp (2 * (a - 1 / 64))⌋₊ : ℝ) - 1)
        - Real.exp (-(a - 1 / 64)) * (∑ n ∈ Ioc 0 ⌊Real.exp (2 * (a - 1 / 64))⌋₊, Λ n)
        + (1 / 2) * ∑ n ∈ Ioc 0 ⌊Real.exp (2 * (a - 1 / 64))⌋₊,
            Λ n * (Real.log (Real.exp (2 * (a - 1 / 64))) - Real.log n)
      ≤ ∑ n ∈ Ioc 0 ⌊Real.exp (2 * a)⌋₊, Λ n / Real.sqrt n *
          (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re) := by
  let f := Narrow.testFnN a
  set b := a - 1 / 64 with hb
  set X := Real.exp (2 * b) with hX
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

/-- A coarse explicit logarithmic estimate, proved by monotonicity of
`log x / sqrt x` beyond a numerical endpoint. -/
theorem log_sq_le_div_thousand {E : ℝ} (hE : 1000000 ≤ E) :
    Real.log E ^ 2 ≤ E / 1000 := by
  have hE0 : 0 < E := by linarith
  have hexp : Real.exp 2 ≤ 1000000 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hlog : Real.log 1000000 ≤ 14 := by
    have h := Real.log_le_log (by norm_num : (0 : ℝ) < 1000000)
      (by norm_num : (1000000 : ℝ) ≤ 2 ^ 20)
    rw [Real.log_pow] at h
    have := Bach.log_two_bounds.2
    norm_num only [Nat.cast_ofNat] at h
    linarith
  have hratio := Real.log_div_sqrt_antitoneOn hexp (hexp.trans hE) hE
  have hs : Real.sqrt 1000000 = 1000 := by norm_num
  dsimp only at hratio
  rw [hs] at hratio
  have hprod : Real.log E ≤ (14 / 1000) * Real.sqrt E := by
    have := hratio.trans (div_le_div_of_nonneg_right hlog (by norm_num))
    exact (div_le_iff₀ (Real.sqrt_pos.mpr hE0)).mp this
  have hlog0 : 0 ≤ Real.log E := Real.log_nonneg (by linarith)
  have hsq := mul_self_le_mul_self hlog0 hprod
  have hsE := Real.sq_sqrt hE0.le
  nlinarith

/-- At this explicit threshold, both unit-only losses fit inside the spare
conductor allowance used to reuse `Bach.closing_num`. -/
theorem tapered_loss_budget {E y : ℝ} (hy : 1000000 ≤ y) (hyE : y ≤ E) :
    2 * (E * (64 + y / (64 - 1)) + 4 * Real.log E ^ 2 * (y / Real.log 2))
      ≤ (y / 5) * (E / 2 + Real.log E) := by
  have hE : 1000000 ≤ E := hy.trans hyE
  have hE0 : 0 ≤ E := by linarith
  have hy0 : 0 ≤ y := by linarith
  have ha0 : 0 ≤ Real.log E := Real.log_nonneg (by linarith)
  have ha2 := log_sq_le_div_thousand hE
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : y / Real.log 2 ≤ 2 * y := by
    rw [div_le_iff₀ hl2]
    have := mul_le_mul_of_nonneg_right Bach.log_two_bounds.1 hy0
    nlinarith
  have hcost := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 4 * Real.log E ^ 2 by positivity)
  have ha2y := mul_le_mul_of_nonneg_right ha2 hy0
  have hEy := mul_le_mul_of_nonneg_left hy hE0
  have hay := mul_nonneg ha0 hy0
  nlinarith

/-- A sharper endpoint estimate for the loss budget. The bound at 20000
uses the tangent inequality for log relative to the exact power 2^14. -/
theorem log_sq_le_scaled {E : ℝ} (hE : 20000 ≤ E) :
    Real.log E ^ 2 ≤ (99 / 20000) * E := by
  have hE0 : 0 < E := by linarith
  have hexp : Real.exp 2 ≤ 20000 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have hlog : Real.log 20000 ≤ 9.925 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 20000 / 16384)
    rw [Real.log_div (by norm_num) (by norm_num),
      show (16384 : ℝ) = 2 ^ 14 by norm_num, Real.log_pow] at h
    have := Bach.log_two_bounds.2
    norm_num only [Nat.cast_ofNat] at h
    linarith
  have hratio := Real.log_div_sqrt_antitoneOn hexp (hexp.trans hE) hE
  have hs0 : 0 < Real.sqrt 20000 := Real.sqrt_pos.mpr (by norm_num)
  have hsE0 : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE0
  have hcross := (div_le_div_iff₀ hsE0 hs0).mp hratio
  have hprod : Real.log E * Real.sqrt 20000 ≤ 9.925 * Real.sqrt E :=
    hcross.trans (mul_le_mul_of_nonneg_right hlog hsE0.le)
  have hlog0 : 0 ≤ Real.log E := Real.log_nonneg (by linarith)
  have hsq := mul_self_le_mul_self (mul_nonneg hlog0 hs0.le) hprod
  have hsE := Real.sq_sqrt hE0.le
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 20000)
  nlinarith

/-- At log q = 12000 the actual test has E ≥ (5/3) log q.
The sharper logarithmic estimate and log 2 budget absorb both losses. -/
theorem tapered_loss_budget_sharp {E y : ℝ} (hy : 12000 ≤ y) (hyE : (5 / 3) * y ≤ E) :
    2 * (E * (64 + y / (64 - 1)) + 4 * Real.log E ^ 2 * (y / Real.log 2))
      ≤ (y / 5) * (E / 2 + Real.log E) := by
  have hE : 20000 ≤ E := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hy0 : 0 ≤ y := by linarith
  have ha0 : 0 ≤ Real.log E := Real.log_nonneg (by linarith)
  have ha2 := log_sq_le_scaled hE
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : y / Real.log 2 ≤ (29 / 20) * y := by
    rw [div_le_iff₀ hl2]
    have := mul_le_mul_of_nonneg_right Bach.log_two_bounds.1 hy0
    nlinarith
  have hcost := mul_le_mul_of_nonneg_left hdiv (show 0 ≤ 4 * Real.log E ^ 2 by positivity)
  have ha2y := mul_le_mul_of_nonneg_right ha2 hy0
  have hEy := mul_le_mul_of_nonneg_left hy hE0
  have hay := mul_nonneg ha0 hy0
  nlinarith

/-- The supported tapered test used for the explicit large-modulus range. -/
def largeTestParameter (q : ℕ) : ℝ :=
  Real.log (Real.sqrt (2 * ((6 / 5 : ℝ) * Real.log q) ^ 2 - 1 / 2))

set_option maxHeartbeats 3000000 in
/-- A strict analytic comparison, independent of GRH and of any character
premise. The majorant includes both conductor losses. -/
theorem tapered_comparison {q c : ℕ} [NeZero q] [NeZero c]
    (hc : 1 < c) (hcq : c ∣ q) {κ : ℕ} (hκ : κ ≤ 1)
    (hqlog : 12000 ≤ Real.log q) :
    let a := largeTestParameter q
    (1 / (2 * π)) * (∫ r : ℝ, ‖paperFT (Narrow.testFnN a) (r : ℂ)‖ ^ 2
        * (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re)
      + Real.log (c / π) * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) 0).re
      < (∑ n ∈ Ioc 0 ⌊Real.exp (2 * a)⌋₊, Λ n / Real.sqrt n *
          (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re))
        - 2 * (Real.exp a * (64 + Real.log q / (64 - 1))
          + 4 * a ^ 2 * (Real.log q / Real.log 2)) := by
  dsimp only
  by_contra hcompare
  push Not at hcompare
  let y := (6 / 5 : ℝ) * Real.log q
  have hy : 10.8 ≤ y := by dsimp [y]; linarith
  have hlogc : Real.log c ≤ Real.log q := Real.log_le_log
    (by exact_mod_cast (by omega : 0 < c))
    (by exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hcq))
  set E := Real.sqrt (2 * y ^ 2 - 1 / 2) with hEdef
  have hpos : (0 : ℝ) < 2 * y ^ 2 - 1 / 2 := by nlinarith
  have hE2 : E ^ 2 = 2 * y ^ 2 - 1 / 2 := Real.sq_sqrt hpos.le
  have hE0 : 0 < E := Real.sqrt_pos.mpr hpos
  have hE : 15.25 ≤ E := by nlinarith
  set a := Real.log E with hadef
  have hexpa : Real.exp a = E := Real.exp_log hE0
  obtain ⟨hl2l, hl2u⟩ := log_two_bounds
  have hlog16 : Real.log 16 = 4 * Real.log 2 := by
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; push_cast; ring
  have hlogE16 : Real.log (E / 16) = a - Real.log 16 := Real.log_div hE0.ne' (by norm_num)
  have ha_up : a ≤ 1.77259 + E / 16 := by
    have := Real.log_le_sub_one_of_pos (show 0 < E / 16 by positivity); linarith
  have ha_lo' : 1 - (E / 16)⁻¹ ≤ a - Real.log 16 := by
    rw [← hlogE16]; exact Real.one_sub_inv_le_log_of_pos (by positivity)
  have ha_lo : 3.77258 * E - 16 ≤ a * E := by
    have hinv : (E / 16)⁻¹ * E = 16 := by field_simp
    have := mul_le_mul_of_nonneg_right ha_lo' hE0.le
    nlinarith
  have ha : 2.7 ≤ a := by nlinarith
  have hy0 : y ≤ 0.70711 * E + 0.013 := by
    by_contra h; push Not at h
    have h0 : 0 ≤ 0.70711 * E + 0.013 := by linarith
    nlinarith [mul_self_lt_mul_self h0 h]
  have hexp2a : Real.exp (2 * a) = 2 * y ^ 2 - 1 / 2 := by
    rw [show 2 * a = a + a by ring, Real.exp_add, hexpa, ← hE2]; ring
  have hlow := tapered_full_sum_ge (by linarith : (1 : ℝ) ≤ a)
  have hΓ := gamma_explicit ha hκ
  -- the prime-side quantities
  set b := a - 1 / 64 with hbdef
  set Ep := Real.exp b with hEpdef
  set X := Real.exp (2 * b) with hXdef
  obtain ⟨hc1, hc2⟩ := exp_neg_64_bounds
  have hEpE : Ep = E * Real.exp (-(1 / 64)) := by
    rw [hEpdef, hbdef, ← hexpa, ← Real.exp_add]; ring_nf
  have hEp : 63 / 64 * E ≤ Ep := by rw [hEpE]; nlinarith
  have hXEp : X = Ep ^ 2 := by
    rw [hXdef, hEpdef, sq, ← Real.exp_add]; ring_nf
  have hX101 : 101 ≤ X := by rw [hXEp]; nlinarith
  have hlogX : Real.log X = 2 * b := Real.log_exp _
  -- log ⌊X⌋ ≥ 2b − 0.01
  have hfl1 : X - 1 < (⌊X⌋₊ : ℝ) := Nat.sub_one_lt_floor X
  have hfl0 : (0 : ℝ) < ⌊X⌋₊ := by linarith
  have hL : 2 * (a - 1 / 64) - 0.01 ≤ Real.log (⌊X⌋₊ : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < (⌊X⌋₊ : ℝ) / X by positivity)
    rw [Real.log_div hfl0.ne' (by linarith), hlogX, inv_div] at h
    have hfX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
    have : X / (⌊X⌋₊ : ℝ) ≤ 1.01 := by
      rw [div_le_iff₀ hfl0]; nlinarith
    linarith
  -- ψ(X) ≤ log 4 · X + 2 √X log X
  have hψ := Chebyshev.psi_le (x := X) (by linarith)
  have hψsum : Chebyshev.psi X = ∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n := by
    rw [Chebyshev.psi_eq_sum_Icc, show Icc 0 ⌊X⌋₊ = insert 0 (Ioc 0 ⌊X⌋₊) by
      ext x; simp only [mem_insert, mem_Icc, mem_Ioc]; omega, sum_insert (by simp)]
    simp
  have hsqrtX : Real.sqrt X = Ep := by rw [hXEp]; exact Real.sqrt_sq (Real.exp_pos _).le
  have hlog4 : Real.log 4 ≤ 1.3863 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have hT : Real.exp (-b) * (∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n) ≤ 1.3863 * Ep + 4 * (a - 1 / 64) := by
    have hinv : Real.exp (-b) * Ep = 1 := by rw [hEpdef, ← Real.exp_add]; simp
    have hneg := Real.exp_pos (-b)
    rw [← hψsum]
    calc Real.exp (-b) * Chebyshev.psi X
        ≤ Real.exp (-b) * (Real.log 4 * X + 2 * Real.sqrt X * Real.log X) :=
          mul_le_mul_of_nonneg_left hψ hneg.le
      _ = Real.log 4 * (Real.exp (-b) * Ep) * Ep + 2 * (Real.exp (-b) * Ep) * (2 * b) := by
          rw [hsqrtX, hlogX, hXEp]; ring
      _ ≤ 1.3863 * Ep + 4 * (a - 1 / 64) := by
          rw [hinv]; nlinarith [Real.exp_pos b]
  -- Abel summation
  have hAb := sum_vonMangoldt_mul_log_ge (X := X) (by linarith)
  rw [hlogX] at hAb
  obtain ⟨h61l, h61u⟩ := log_61_bounds
  have hAb' : 0.9196 * (Ep ^ 2 - 61) - (4 * (a - 1 / 64) ^ 2 - 4.08 ^ 2)
      + 2.9 * (2 * (a - 1 / 64) - 4.1589)
      ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n * (2 * b - Real.log n) := by
    rw [← hXEp]; nlinarith
  -- conductor term
  have hk0 := Narrow.weilTest_testFnN_re_nonneg a 0
  have hk0u := Narrow.weilTest_testFnN_zero_le (a := a) (by linarith)
  have hsinh : Real.sinh a ≤ E / 2 := by
    rw [Real.sinh_eq, hexpa]; linarith [Real.exp_pos (-a)]
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (by omega : 0 < c)
  have hlogcπ : Real.log (c / π) ≤ Real.log q - 1.0985 := by
    rw [Real.log_div hc0.ne' Real.pi_pos.ne']; linarith [log_pi_ge]
  have hC : Real.log (c / π) * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) 0).re
      ≤ (Real.log q - 1.0985) * (E / 2 + a) := by
    calc _ ≤ (Real.log q - 1.0985) * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) 0).re :=
          mul_le_mul_of_nonneg_right hlogcπ hk0
      _ ≤ (Real.log q - 1.0985) * (E / 2 + a) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [hexpa] at hΓ
  rw [hlogX] at hlow
  have hyE : (5 / 3) * Real.log q ≤ E := by
    dsimp [y] at hE2
    nlinarith only [hE2, hE0, hqlog]
  have hbudget := tapered_loss_budget_sharp hqlog hyE
  rw [← hadef] at hbudget
  let loss := E * (64 + Real.log q / (64 - 1)) + 4 * a ^ 2 * (Real.log q / Real.log 2)
  have hCtotal : Real.log (c / π) * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) 0).re
      + 2 * loss ≤ (y - 1.0985) * (E / 2 + a) := by
    dsimp [loss, y]
    nlinarith only [hC, hbudget]
  have hupTotal : (∑ n ∈ Ioc 0 ⌊Real.exp (2 * a)⌋₊,
      Λ n / Real.sqrt n * (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re))
      ≤ (1 / (2 * π)) * (∫ r : ℝ, ‖paperFT (Narrow.testFnN a) (r : ℂ)‖ ^ 2
          * (Complex.digamma (1 / 4 + ((κ : ℕ) : ℂ) / 2 + I * r / 2)).re)
        + (Real.log (c / π) * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) 0).re + 2 * loss) := by
    change (∑ n ∈ Ioc 0 ⌊Real.exp (2 * a)⌋₊,
        Λ n / Real.sqrt n * (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re))
        - 2 * (Real.exp a * (64 + Real.log q / (64 - 1))
          + 4 * a ^ 2 * (Real.log q / Real.log 2)) ≤ _ at hcompare
    rw [hexpa] at hcompare
    rw [show largeTestParameter q = a from rfl] at hcompare
    dsimp [loss]
    linarith only [hcompare]
  exact closing_num hE ha_up ha_lo ha hy0 (by linarith) hEp hL hT hAb' hlow hupTotal hΓ hCtotal


/-- The imported Gamma and prime-sum estimates, closed directly without
inflating the conductor logarithm. -/
theorem tapered_sum_sub_gamma_ge {E a : ℝ} (hE : 16 ≤ E)
    (ha : 2.7 ≤ a) (hexpa : Real.exp a = E) {κ : ℕ} (hκ : κ ≤ 1) :
    0.44554 * E ^ 2 + (1.96875 * a - 2.21206) * E - 2 * a ^ 2 - 1.0375 * a - 4.63585
      ≤ (∑ n ∈ Ioc 0 ⌊Real.exp (2 * a)⌋₊, Λ n / Real.sqrt n *
          (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re))
        - (1 / (2 * π)) * (∫ r : ℝ, ‖paperFT (Narrow.testFnN a) (r : ℂ)‖ ^ 2
          * (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re) := by
  have hE0 : 0 < E := by linarith
  obtain ⟨hl2l, hl2u⟩ := log_two_bounds
  have hlow := tapered_full_sum_ge (by linarith : (1 : ℝ) ≤ a)
  have hΓ := gamma_explicit ha hκ
  -- the prime-side quantities
  set b := a - 1 / 64 with hbdef
  set Ep := Real.exp b with hEpdef
  set X := Real.exp (2 * b) with hXdef
  obtain ⟨hc1, hc2⟩ := exp_neg_64_bounds
  have hEpE : Ep = E * Real.exp (-(1 / 64)) := by
    rw [hEpdef, hbdef, ← hexpa, ← Real.exp_add]; ring_nf
  have hEp : 63 / 64 * E ≤ Ep := by rw [hEpE]; nlinarith
  have hXEp : X = Ep ^ 2 := by
    rw [hXdef, hEpdef, sq, ← Real.exp_add]; ring_nf
  have hX101 : 101 ≤ X := by rw [hXEp]; nlinarith
  have hlogX : Real.log X = 2 * b := Real.log_exp _
  -- log ⌊X⌋ ≥ 2b − 0.01
  have hfl1 : X - 1 < (⌊X⌋₊ : ℝ) := Nat.sub_one_lt_floor X
  have hfl0 : (0 : ℝ) < ⌊X⌋₊ := by linarith
  have hL : 2 * (a - 1 / 64) - 0.01 ≤ Real.log (⌊X⌋₊ : ℝ) := by
    have h := Real.one_sub_inv_le_log_of_pos (show 0 < (⌊X⌋₊ : ℝ) / X by positivity)
    rw [Real.log_div hfl0.ne' (by linarith), hlogX, inv_div] at h
    have hfX : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
    have : X / (⌊X⌋₊ : ℝ) ≤ 1.01 := by
      rw [div_le_iff₀ hfl0]; nlinarith
    linarith
  -- ψ(X) ≤ log 4 · X + 2 √X log X
  have hψ := Chebyshev.psi_le (x := X) (by linarith)
  have hψsum : Chebyshev.psi X = ∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n := by
    rw [Chebyshev.psi_eq_sum_Icc, show Icc 0 ⌊X⌋₊ = insert 0 (Ioc 0 ⌊X⌋₊) by
      ext x; simp only [mem_insert, mem_Icc, mem_Ioc]; omega, sum_insert (by simp)]
    simp
  have hsqrtX : Real.sqrt X = Ep := by rw [hXEp]; exact Real.sqrt_sq (Real.exp_pos _).le
  have hlog4 : Real.log 4 ≤ 1.3863 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have hT : Real.exp (-b) * (∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n) ≤ 1.3863 * Ep + 4 * (a - 1 / 64) := by
    have hinv : Real.exp (-b) * Ep = 1 := by rw [hEpdef, ← Real.exp_add]; simp
    have hneg := Real.exp_pos (-b)
    rw [← hψsum]
    calc Real.exp (-b) * Chebyshev.psi X
        ≤ Real.exp (-b) * (Real.log 4 * X + 2 * Real.sqrt X * Real.log X) :=
          mul_le_mul_of_nonneg_left hψ hneg.le
      _ = Real.log 4 * (Real.exp (-b) * Ep) * Ep + 2 * (Real.exp (-b) * Ep) * (2 * b) := by
          rw [hsqrtX, hlogX, hXEp]; ring
      _ ≤ 1.3863 * Ep + 4 * (a - 1 / 64) := by
          rw [hinv]; nlinarith [Real.exp_pos b]
  -- Abel summation
  have hAb := mangoldt_log_sum_ge_with_initial (X := X) (by linarith)
  have hinit := mangoldt_initial_ge
  rw [hlogX] at hAb
  have h61 := small_prime_log_bounds
  rcases h61 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, h61l, h61u⟩
  have hAb' : 52.64 + 0.9196 * (Ep ^ 2 - 61) - (4 * (a - 1 / 64) ^ 2 - 4.11014 ^ 2)
      + 2.9 * (2 * (a - 1 / 64) - 4.11150)
      ≤ ∑ n ∈ Ioc 0 ⌊X⌋₊, Λ n * (2 * b - Real.log n) := by
    rw [← hXEp]; nlinarith
  rw [hexpa] at hΓ
  rw [hlogX] at hlow
  have hEp0 : 0 ≤ Ep := (Real.exp_pos _).le
  have hEL := mul_le_mul_of_nonneg_left hL hEp0
  have h1 : 0 ≤ (Ep - 63 / 64 * E) * (2 * a - 2.17755) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 63 / 64 * E) hEp 2
  have haE : 0 ≤ a * E := by positivity
  nlinarith only [hEL, h1, h2, haE, hE0, ha, hlow, hΓ, hT, hAb', sq_nonneg E]

/-- The chosen test satisfies the lower endpoint of the gamma estimate and
has a strict support margin below `3 log² q`. -/
theorem largeTestParameter_spec {q : ℕ} (hqlog : 12000 ≤ Real.log q) :
    2.7 ≤ largeTestParameter q ∧
      Real.exp (2 * largeTestParameter q) < cutoff 3 q := by
  let E := Real.sqrt (2 * ((6 / 5 : ℝ) * Real.log q) ^ 2 - 1 / 2)
  have hpos : 0 < 2 * ((6 / 5 : ℝ) * Real.log q) ^ 2 - 1 / 2 := by
    nlinarith only [hqlog]
  have hE0 : 0 < E := Real.sqrt_pos.mpr hpos
  have hE2 : E ^ 2 = 2 * ((6 / 5 : ℝ) * Real.log q) ^ 2 - 1 / 2 := Real.sq_sqrt hpos.le
  have hE16 : 16 ≤ E := by nlinarith only [hE0, hE2, hqlog]
  change 2.7 ≤ Real.log E ∧ Real.exp (2 * Real.log E) < cutoff 3 q
  constructor
  · have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 16) hE16
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow] at hl
    have h2 := Bach.log_two_bounds.1
    norm_num only [Nat.cast_ofNat] at hl
    linarith only [hl, h2]
  · rw [show 2 * Real.log E = Real.log E + Real.log E by ring,
      Real.exp_add, Real.exp_log hE0, ← sq, hE2]
    unfold cutoff
    nlinarith only [sq_nonneg (Real.log (q : ℝ))]

/-- The strict comparison with the two actual conductor losses.
This theorem requires neither GRH nor a character. -/
theorem tapered_comparison_conductor_losses {q c : ℕ} [NeZero q] [NeZero c]
    (hc : 1 < c) (hcq : c ∣ q) {κ : ℕ} (hκ : κ ≤ 1)
    (hqlog : 12000 ≤ Real.log q) :
    let a := largeTestParameter q
    let s := Ioc 0 ⌊Real.exp (2 * a)⌋₊
    let w := fun n : ℕ ↦ Λ n / Real.sqrt n *
      (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re)
    (1 / (2 * π)) * (∫ r : ℝ, ‖paperFT (Narrow.testFnN a) (r : ℂ)‖ ^ 2
        * (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re)
      + Real.log (c / π) * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) 0).re
      < (∑ n ∈ s, w n) - (∑ n ∈ s with ¬ Nat.Coprime n c, w n)
        - 2 * (∑ n ∈ s with Nat.Coprime n c ∧ ¬ Nat.Coprime n q, w n) := by
  dsimp only
  have ha : 0 ≤ largeTestParameter q := (by norm_num : (0 : ℝ) ≤ 2.7).trans
    (largeTestParameter_spec hqlog).1
  have hcompare := tapered_comparison hc hcq hκ hqlog
  dsimp only at hcompare
  have hw : ∀ n ∈ Ioc 0 ⌊Real.exp (2 * largeTestParameter q)⌋₊,
      0 ≤ Λ n / Real.sqrt n *
        (2 * (weilTest (Narrow.testFnN (largeTestParameter q))
          (Narrow.testFnN (largeTestParameter q)) (Real.log n)).re) := by
    intro n _
    exact mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num) (Narrow.weilTest_testFnN_re_nonneg _ _))
  have hdc := conductor_losses_le_twice_nonunit hcq _ _ hw
  have hD := tapered_nonunit_loss_le q ha
  have hcost := mul_le_mul_of_nonneg_left (primeFactors_cost_le_threshold q 64 (by norm_num))
    (Real.exp_pos (largeTestParameter q)).le
  have hcard := mul_le_mul_of_nonneg_left (primeFactors_card_le_log q)
    (show 0 ≤ 4 * largeTestParameter q ^ 2 by positivity)
  norm_num only [Nat.cast_ofNat] at hcost
  linarith only [hcompare, hdc, hD, hcost, hcard]

/-- Fill the strict constant-three support, leaving a margin of one half. -/
def sharpTestParameter (q : ℕ) : ℝ :=
  Real.log (Real.sqrt (3 * Real.log q ^ 2 - 1 / 2))

/-- Support and numerical prerequisites of the sharpened conductor comparison. -/
theorem sharpTestParameter_spec {q : ℕ} (hqlog : 19.34 ≤ Real.log q) :
    2.7 ≤ sharpTestParameter q ∧
      Real.exp (2 * sharpTestParameter q) < cutoff 3 q ∧
      1.7316 * Real.log q ≤ Real.exp (sharpTestParameter q) ∧
      sharpTestParameter q ^ 2 ≤ 0.39 * Real.exp (sharpTestParameter q) := by
  let E := Real.sqrt (3 * Real.log q ^ 2 - 1 / 2)
  have hpos : 0 < 3 * Real.log q ^ 2 - 1 / 2 := by nlinarith only [hqlog]
  have hE0 : 0 < E := Real.sqrt_pos.mpr hpos
  have hE2 : E ^ 2 = 3 * Real.log q ^ 2 - 1 / 2 := Real.sq_sqrt hpos.le
  have hEL : 1.7316 * Real.log q ≤ E := by nlinarith only [hqlog, hE0, hE2]
  have hE : 33.489 ≤ E := by linarith only [hEL, hqlog]
  obtain ⟨hal, _, ha2⟩ := log_bounds_of_initial_endpoint hE
  change 2.7 ≤ Real.log E ∧ Real.exp (2 * Real.log E) < cutoff 3 q ∧
    1.7316 * Real.log q ≤ Real.exp (Real.log E) ∧ Real.log E ^ 2 ≤ 0.39 * Real.exp (Real.log E)
  rw [Real.exp_log hE0]
  refine ⟨by linarith, ?_, hEL, by linarith⟩
  rw [show 2 * Real.log E = Real.log E + Real.log E by ring,
    Real.exp_add, Real.exp_log hE0, ← sq, hE2]
  unfold cutoff
  linarith

/-- The sharpened comparison with the actual conductor losses. The second
loss is charged against log(q/c), rather than doubling the entire q loss. -/
theorem tapered_comparison_conductor_losses_sharp {q c : ℕ} [NeZero q] [NeZero c]
    (hc : 3 ≤ c) (hcq : c ∣ q) {κ : ℕ} (hκ : κ ≤ 1)
    (hqlog : 19.34 ≤ Real.log q) :
    let a := sharpTestParameter q
    let s := Ioc 0 ⌊Real.exp (2 * a)⌋₊
    let w := fun n : ℕ ↦ Λ n / Real.sqrt n *
      (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re)
    (1 / (2 * π)) * (∫ r : ℝ, ‖paperFT (Narrow.testFnN a) (r : ℂ)‖ ^ 2
        * (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re)
      + Real.log (c / π) * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) 0).re
      < (∑ n ∈ s, w n) - (∑ n ∈ s with ¬ Nat.Coprime n c, w n)
        - 2 * (∑ n ∈ s with Nat.Coprime n c ∧ ¬ Nat.Coprime n q, w n) := by
  let a := sharpTestParameter q
  let E := Real.exp a
  let s := Ioc 0 ⌊Real.exp (2 * a)⌋₊
  let w := fun n : ℕ ↦ Λ n / Real.sqrt n *
    (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re)
  obtain ⟨ha, _, hEL, ha2⟩ := sharpTestParameter_spec hqlog
  have hE : 33.489 ≤ E := by dsimp only [E, a]; linarith only [hEL, hqlog]
  have hE0 : 0 ≤ E := by linarith
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith
  have halog : Real.log E = a := Real.log_exp a
  have hlow := tapered_sum_sub_gamma_ge (by linarith : (16 : ℝ) ≤ E) ha rfl hκ
  have hbudget := tapered_conductor_budget_initial hqlog hEL
  rw [halog] at hbudget
  have hk0 := Narrow.weilTest_testFnN_re_nonneg a 0
  have hk0u := Narrow.weilTest_testFnN_zero_le (a := a) ha0
  have hsinh : Real.sinh a ≤ E / 2 := by
    rw [Real.sinh_eq]
    change (E - Real.exp (-a)) / 2 ≤ E / 2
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
  have hdc := conductor_losses_le_nonunit_add_quotient hcq s w hw
  have hDq := tapered_nonunit_loss_le_triangle q ha0
  have hcost := mul_le_mul_of_nonneg_left (primeFactors_cost_le_affine_tight q)
    (show 0 ≤ E + a by positivity)
  have hcard := mul_le_mul_of_nonneg_left (primeFactors_card_le_affine q) (sq_nonneg a)
  have hrpos : 0 < q / c := Nat.div_pos
    (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hcq) (by omega)
  let : NeZero (q / c) := ⟨by omega⟩
  have hDr := tapered_nonunit_loss_le_triangle (q / c) ha0
  have hCr := primeFactors_conductor_budget_tight (q / c) hE0 ha ha2
  have hlogmul : Real.log q = Real.log (q / c : ℕ) + Real.log c := by
    have hmul : (q : ℝ) = (q / c : ℕ) * (c : ℝ) := by
      exact_mod_cast (Nat.div_mul_cancel hcq).symm
    rw [hmul, Real.log_mul (by positivity) hc0.ne']
  have hlogC : (Real.log c - 1.0985) * (E / 2 + a) +
      (E / 2 + a) * Real.log (q / c : ℕ) = (Real.log q - 1.0985) * (E / 2 + a) := by
    rw [hlogmul]; ring
  dsimp only at hlow ⊢
  change _ < (∑ n ∈ s, w n) - (∑ n ∈ s with ¬ Nat.Coprime n c, w n) -
    2 * (∑ n ∈ s with Nat.Coprime n c ∧ ¬ Nat.Coprime n q, w n)
  change (∑ n ∈ s with ¬ Nat.Coprime n q, w n) ≤ _ at hDq
  change (∑ n ∈ s with ¬ Nat.Coprime n (q / c), w n) ≤ _ at hDr
  change _ ≤ (∑ n ∈ s, w n) - _ at hlow
  linarith only [hlow, hbudget, hC, hdc, hDq, hcost, hcard, hDr, hCr, hlogC]

/-- A nontrivial primitive conductor is at least three. -/
theorem primitive_conductor_three_le {c : ℕ} [NeZero c] (hc : 1 < c)
    {χ : DirichletCharacter ℂ c} (hprim : χ.IsPrimitive) : 3 ≤ c := by
  by_contra h
  have hχ := Bach.eq_one_of_le_two (by omega : c ≤ 2) χ
  rw [DirichletCharacter.isPrimitive_def, hχ, DirichletCharacter.conductor_one] at hprim
  omega

/-- The large-range unit-only contradiction, with the imported GRH as its
only analytic hypothesis. -/
theorem unit_analytic_contra (hGRH : DirichletLZerosOnLine)
    {q c : ℕ} [NeZero q] [NeZero c] (hc : 1 < c) (hcq : c ∣ q)
    {χ : DirichletCharacter ℂ c} (hprim : χ.IsPrimitive)
    (hqlog : 19.34 ≤ Real.log q)
    (hsmall : ∀ n : ℕ, 0 < n → (n : ℝ) < cutoff 3 q → Nat.Coprime n q → χ n = 1) :
    False := by
  obtain ⟨ha, hmargin, _, _⟩ := sharpTestParameter_spec hqlog
  let a := sharpTestParameter q
  let f := Narrow.testFnN a
  have hκ : Zeta23.ThmE.parity χ ≤ 1 := by
    unfold Zeta23.ThmE.parity
    split_ifs <;> norm_num
  have hcompare := tapered_comparison_conductor_losses_sharp
    (primitive_conductor_three_le hc hprim) hcq hκ hqlog
  have hfL : tsupport f ⊆ Set.Icc (-(2 * a / 2)) (2 * a / 2) := by
    rw [show 2 * a / 2 = a by ring]
    exact Narrow.tsupport_testFnN_subset a
  have hreal : ∀ u, (weilTest f f u).im = 0 := by
    intro u
    rw [Narrow.weilTest_testFnN]
    exact Complex.ofReal_im _
  have hprime := primeSide_ge_conductor_losses hcq χ (weilTest_self_neg f) hreal
    (Narrow.weilTest_testFnN_re_nonneg a) (tsupport_weilTest_subset hfL hfL) hmargin hsmall
  have hup := primeSide_le_exact hGRH hc hprim (Narrow.contDiff_testFnN a)
    (Narrow.hasCompactSupport_testFnN a)
  dsimp only at hcompare hprime
  dsimp only [BachBound.primeSide, Zeta23.ThmE.coeff] at hprime hup
  exact (not_lt_of_ge (hprime.trans hup)) hcompare

/-- Character separation in the explicit large-modulus range. -/
theorem character_witness_three_of_large (hGRH : DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (hqlog : 19.34 ≤ Real.log q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < cutoff 3 q ∧ Nat.Coprime n q ∧ χ n ≠ 1 := by
  by_contra h
  push Not at h
  obtain ⟨c, ψ, hc, hcq, hψ, hagree⟩ := primitive_reduction χ hχ
  let : NeZero c := ⟨by omega⟩
  apply unit_analytic_contra hGRH hc hcq hψ hqlog
  intro n hn hB hcop
  rw [hagree n hcop]
  exact h n hn hB hcop

/-- The constant-3 subgroup bound for `log q ≥ 19.34`. -/
theorem exists_small_not_mem_three_of_large (hGRH : DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (hqlog : 19.34 ≤ Real.log q)
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  obtain ⟨χ, hχ, htriv⟩ := separating_character H hH
  obtain ⟨n, hn, hB, hcop, hne⟩ := character_witness_three_of_large hGRH hqlog χ hχ
  exact ⟨n, hn, hB, hcop, not_inSubgroup_of_character H χ htriv hne⟩

/-- The same result with the explicit real threshold `Q₀ = exp(19.34)`. -/
theorem exists_small_not_mem_three_of_exp_le (hGRH : DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (hq : Real.exp 19.34 ≤ (q : ℝ))
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  apply exists_small_not_mem_three_of_large hGRH _ H hH
  have h := Real.log_le_log (Real.exp_pos 19.34) hq
  rwa [Real.log_exp] at h

end BachBound.Imported
