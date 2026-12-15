-- MODIFIED 2026-12-14 (Apache-2.0 section 4(b)): changed to build on Lean v4.37.0-rc1 / Mathlib 31ce06ea; see NOTICE.
import GRHMiller.Bach.Assemble

open MeasureTheory Complex Zeta23 Zeta23.EF Zeta23.ThmE ArithmeticFunction Finset
open scoped Real

noncomputable section
namespace Bach

open GRHMiller

/-! ### Numerical constants -/

theorem log_two_bounds : 0.6931471803 ≤ Real.log 2 ∧ Real.log 2 ≤ 0.6931471808 :=
  ⟨Real.log_two_gt_d9.le, Real.log_two_lt_d9.le⟩

theorem log_three_ge' : 1.0985 ≤ Real.log 3 := by
  have := log_three_ge; have := log_two_bounds.1; linarith

theorem log_pi_ge : 1.0985 ≤ Real.log π :=
  log_three_ge'.trans (Real.log_le_log (by norm_num) Real.pi_gt_three.le)

theorem log_61_bounds : 4.08 ≤ Real.log 61 ∧ Real.log 61 ≤ 4.1589 := by
  obtain ⟨h2l, h2u⟩ := log_two_bounds
  have h3 := log_three_ge; have h5 := log_five_ge
  constructor
  · have e : Real.log 60 = 2 * Real.log 2 + Real.log 3 + Real.log 5 := by
      rw [show (60 : ℝ) = 2 ^ 2 * 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        Real.log_mul (by norm_num) (by norm_num), Real.log_pow]; push_cast; ring
    have : Real.log 60 ≤ Real.log 61 := Real.log_le_log (by norm_num) (by norm_num)
    nlinarith
  · have e : Real.log 64 = 6 * Real.log 2 := by
      rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; push_cast; ring
    have : Real.log 61 ≤ Real.log 64 := Real.log_le_log (by norm_num) (by norm_num)
    linarith

theorem exp_one_pow_ge (n : ℕ) : (2.7182818283 : ℝ) ^ n ≤ Real.exp n := by
  rw [show (n : ℝ) = n * 1 by ring, Real.exp_nat_mul]
  exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le n

theorem log_399_le : Real.log 399 ≤ 6 := by
  rw [Real.log_le_iff_le_exp (by norm_num)]
  have := exp_one_pow_ge 6; push_cast at this
  linarith [show (399 : ℝ) ≤ (2.7182818283 : ℝ) ^ 6 by norm_num]

theorem s4_le : 1 / (16 * (1 - Real.exp (-(1 / 4)))) ≤ 0.285 := by
  have h := Real.quadratic_le_exp_of_nonneg (x := 1 / 4) (by norm_num)
  have hpos := Real.exp_pos (1 / 4)
  have he : Real.exp (-(1 / 4)) = (Real.exp (1 / 4))⁻¹ := Real.exp_neg _
  have hle : Real.exp (-(1 / 4)) ≤ 0.7805 := by
    rw [he, inv_le_comm₀ hpos (by norm_num)]; norm_num at h ⊢; linarith
  rw [div_le_iff₀ (by linarith)]; nlinarith

theorem s3_le : 1 / (1 - Real.exp (-3)) ≤ 20 / 19 := by
  have h := exp_one_pow_ge 3; push_cast at h
  have h20 : (20 : ℝ) ≤ Real.exp 3 := le_trans (by norm_num) h
  have he : Real.exp (-3) = (Real.exp 3)⁻¹ := Real.exp_neg _
  have hle : Real.exp (-3) ≤ 1 / 20 := by
    rw [he, inv_le_comm₀ (Real.exp_pos 3) (by norm_num)]; simpa using h20
  rw [div_le_iff₀ (by linarith)]; nlinarith

theorem exp_neg_64_bounds : 63 / 64 ≤ Real.exp (-(1 / 64)) ∧ Real.exp (-(1 / 64)) ≤ 1 := by
  constructor
  · linarith [Real.add_one_le_exp (-(1 / 64))]
  · exact Real.exp_le_one_iff.mpr (by norm_num)

/-! ### Explicit Gamma bound -/

theorem Gcoef_bounds {a : ℝ} (ha : 2 ≤ a) :
    Real.exp a / 130 + 0.38 ≤ Gcoef a ∧ Gcoef a ≤ Real.exp a / 128 + 0.515625 := by
  obtain ⟨hc1, hc2⟩ := exp_neg_64_bounds
  have hea : Real.exp (a - 1 / 64) = Real.exp a * Real.exp (-(1 / 64)) := by
    rw [← Real.exp_add]; ring_nf
  have hsinh : Real.sinh a = (Real.exp a - Real.exp (-a)) / 2 := Real.sinh_eq a
  have hEa := Real.exp_pos a
  have hEna := Real.exp_pos (-a)
  have hEna1 : Real.exp (-a) ≤ 0.25 := by
    have : Real.exp (-a) ≤ Real.exp (-2) := Real.exp_le_exp.mpr (by linarith)
    have h2 : Real.exp (-2) = (Real.exp 2)⁻¹ := Real.exp_neg _
    have h7 : (7 : ℝ) ≤ Real.exp 2 := by
      have := exp_one_pow_ge 2; push_cast at this; nlinarith
    have : (Real.exp 2)⁻¹ ≤ 1 / 7 := by rw [inv_le_comm₀ (Real.exp_pos 2) (by norm_num)]; simpa using h7
    linarith
  -- 1 - e^{-1/64} ≥ 1/65
  have hc3 : Real.exp (-(1 / 64)) ≤ 64 / 65 := by
    have h := Real.add_one_le_exp (1 / 64)
    have he : Real.exp (-(1 / 64)) = (Real.exp (1 / 64))⁻¹ := Real.exp_neg _
    rw [he, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]; norm_num at h ⊢; linarith
  unfold Gcoef Acoef
  rw [hea, hsinh]
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hc3 hEa.le]
  · nlinarith [mul_le_mul_of_nonneg_left hc1 hEa.le]

theorem digamma_half_re :
    (Complex.digamma ((1 / 4 + ((0 : ℕ) : ℝ) / 2 + 1 / 4 : ℝ) : ℂ)).re
      = -2 * Real.log 2 - Real.eulerMascheroniConstant := by
  have : (((1 / 4 + ((0 : ℕ) : ℝ) / 2 + 1 / 4 : ℝ)) : ℂ) = 1 / 2 := by push_cast; norm_num
  rw [this, Complex.digamma_one_half]
  simp [Complex.log_re]

theorem digamma_one_re :
    (Complex.digamma ((1 / 4 + ((1 : ℕ) : ℝ) / 2 + 1 / 4 : ℝ) : ℂ)).re
      = -Real.eulerMascheroniConstant := by
  have : (((1 / 4 + ((1 : ℕ) : ℝ) / 2 + 1 / 4 : ℝ)) : ℂ) = 1 := by push_cast; norm_num
  rw [this, Complex.digamma_one]
  simp

set_option maxHeartbeats 1000000 in
/-- **Explicit Gamma bound**, valid for both parities. -/
theorem gamma_explicit {a : ℝ} (ha : 2.7 ≤ a) {κ : ℕ} (hκ : κ ≤ 1) :
    (1 / (2 * π)) * ∫ r : ℝ, ‖paperFT (Narrow.testFnN a) (r : ℂ)‖ ^ 2
        * (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re
      ≤ -Real.exp (a - 1 / 64) / 4 + 0.285 * (16 / 9 + 4 / 3)
        + 20 / 19 * (Real.exp a / 128 + 0.515625) * (4 / 3 + 7) := by
  obtain ⟨hGl, hGu⟩ := Gcoef_bounds (a := a) (by linarith)
  have hEa := Real.exp_pos a
  have hm : 3 * (Real.exp a + 1) ≤ 2 * (400 : ℕ) * Gcoef a := by push_cast; nlinarith
  have hG := gamma_arch_le (m := 400) (by linarith) hκ hm
  have hs4 := s4_le
  have hs3 := s3_le
  have hs3p : 0 < 1 / (1 - Real.exp (-3)) := by
    have : Real.exp (-3) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact one_div_pos.mpr (by linarith)
  have hs4p : 0 < 1 / (16 * (1 - Real.exp (-(1 / 4)))) := by
    have : Real.exp (-(1 / 4)) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
    exact one_div_pos.mpr (by linarith)
  have hl399 := log_399_le
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  have hl2 := log_two_bounds.1
  obtain ⟨hc1, -⟩ := exp_neg_64_bounds
  have hEp : Real.exp (a - 1 / 64) = Real.exp a * Real.exp (-(1 / 64)) := by
    rw [← Real.exp_add]; ring_nf
  have hEp1 : 63 / 64 * Real.exp a ≤ Real.exp (a - 1 / 64) := by
    rw [hEp]; have := mul_le_mul_of_nonneg_left hc1 (Real.exp_pos a).le; linarith
  have hE15 : (14 : ℝ) ≤ Real.exp a := by
    have := exp_one_pow_ge 2; push_cast at this
    have h27 : Real.exp 2 ≤ Real.exp a := Real.exp_le_exp.mpr (by linarith)
    have : Real.exp (2.7 : ℝ) ≥ 14 := by
      have h1 : Real.exp (2.7 : ℝ) = Real.exp 2 * Real.exp 0.7 := by rw [← Real.exp_add]; norm_num
      have h2 := Real.quadratic_le_exp_of_nonneg (x := (0.7 : ℝ)) (by norm_num)
      rw [h1]
      have hA : (7.389 : ℝ) ≤ Real.exp 2 := le_trans (by norm_num) this
      have hB : (1.9449 : ℝ) ≤ Real.exp 0.7 := le_trans (by norm_num) h2
      have hAB := mul_le_mul hA hB (by norm_num) (Real.exp_pos 2).le
      linarith
    linarith [Real.exp_le_exp.mpr ha]
  have hGcoef0 : 0 ≤ Gcoef a := by linarith
  -- the factor `G/(1 - e^{-3})`
  have hGs : Gcoef a / (1 - Real.exp (-3)) ≤ 20 / 19 * (Real.exp a / 128 + 0.515625) := by
    rw [div_eq_mul_one_div]
    calc Gcoef a * (1 / (1 - Real.exp (-3))) ≤ (Real.exp a / 128 + 0.515625) * (20 / 19) :=
          mul_le_mul hGu hs3 hs3p.le (by positivity)
      _ = _ := by ring
  have hGs0 : 0 ≤ Gcoef a / (1 - Real.exp (-3)) := by
    rw [div_eq_mul_one_div]; exact mul_nonneg hGcoef0 hs3p.le
  interval_cases κ
  · -- κ = 0: w = 1/4, ψ(1/2)
    rw [digamma_half_re] at hG
    have hsum : ∑ j ∈ Finset.range 400, 1 / ((1 / 4 + ((0 : ℕ) : ℝ) / 2) + (j : ℝ)) ≤ 11 := by
      have := sum_range_inv_le (x := 1 / 4 + ((0 : ℕ) : ℝ) / 2) (by norm_num) 399
      have h399 : ((399 : ℕ) : ℝ) = 399 := by norm_num
      rw [h399] at this; norm_num at this ⊢; try linarith
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range 400, 1 / ((1 / 4 + ((0 : ℕ) : ℝ) / 2) + (j : ℝ)) :=
      Finset.sum_nonneg (fun j _ => by positivity)
    have hw : (1 / (1 / 4 + ((0 : ℕ) : ℝ) / 2) ^ 2 + 1 / (1 / 4 + ((0 : ℕ) : ℝ) / 2)) = 20 := by norm_num
    rw [hw] at hG
    have hA : Acoef a = Real.exp (a - 1 / 64) / 2 := rfl
    rw [hA] at hG
    have hprod := mul_le_mul hGs hsum hsum0 (by positivity)
    have hEp0 := Real.exp_pos (a - 1 / 64)
    have hψ : Real.exp (a - 1 / 64) / 2 * (-2 * Real.log 2 - Real.eulerMascheroniConstant)
        ≤ -Real.exp (a - 1 / 64) / 4 - Real.exp (a - 1 / 64) * 0.6931 := by nlinarith
    have h4 := mul_le_mul_of_nonneg_left hs4 (show (0:ℝ) ≤ 20 by norm_num)
    have h4' : 20 * (1 / (16 * (1 - Real.exp (-(1 / 4))))) ≤ 20 * 0.285 := h4
    linarith only [hG, hψ, h4', hprod, hEp1, hE15]
  · -- κ = 1: w = 3/4, ψ(1)
    rw [digamma_one_re] at hG
    have hsum : ∑ j ∈ Finset.range 400, 1 / ((1 / 4 + ((1 : ℕ) : ℝ) / 2) + (j : ℝ)) ≤ 4 / 3 + 7 := by
      have := sum_range_inv_le (x := 1 / 4 + ((1 : ℕ) : ℝ) / 2) (by norm_num) 399
      have h399 : ((399 : ℕ) : ℝ) = 399 := by norm_num
      rw [h399] at this; norm_num at this ⊢; try linarith
    have hsum0 : 0 ≤ ∑ j ∈ Finset.range 400, 1 / ((1 / 4 + ((1 : ℕ) : ℝ) / 2) + (j : ℝ)) :=
      Finset.sum_nonneg (fun j _ => by positivity)
    have hw : (1 / (1 / 4 + ((1 : ℕ) : ℝ) / 2) ^ 2 + 1 / (1 / 4 + ((1 : ℕ) : ℝ) / 2)) = 16 / 9 + 4 / 3 := by
      norm_num
    rw [hw] at hG
    have hA : Acoef a = Real.exp (a - 1 / 64) / 2 := rfl
    rw [hA] at hG
    have hprod := mul_le_mul hGs hsum hsum0 (by positivity)
    have hEp0 := Real.exp_pos (a - 1 / 64)
    have hψ : Real.exp (a - 1 / 64) / 2 * (-Real.eulerMascheroniConstant)
        ≤ -Real.exp (a - 1 / 64) / 4 := by
      have := mul_le_mul_of_nonneg_left hγ.le (by positivity : (0 : ℝ) ≤ Real.exp (a - 1 / 64) / 2)
      linarith only [this]
    have h4 : (1 / (16 * (1 - Real.exp (-(1 / 4))))) * (16 / 9 + 4 / 3) ≤ 0.285 * (16 / 9 + 4 / 3) :=
      mul_le_mul_of_nonneg_right hs4 (by norm_num)
    linarith only [hG, hψ, h4, hprod]

/-! ### The closing inequality -/

/-- Pure arithmetic: the prime-side lower bound beats the Gamma and conductor upper bounds. -/
theorem closing_num {E a y Ep L T Ab P Γ C : ℝ}
    (hE : 15.25 ≤ E) (ha_up : a ≤ 1.77259 + E / 16) (ha_lo : 3.77258 * E - 16 ≤ a * E)
    (ha : 2.7 ≤ a) (hy : y ≤ 0.70711 * E + 0.013) (hy0 : 1.0985 ≤ y)
    (hEp : 63 / 64 * E ≤ Ep) (hL : 2 * (a - 1 / 64) - 0.01 ≤ L)
    (hT : T ≤ 1.3863 * Ep + 4 * (a - 1 / 64))
    (hAb : 0.9196 * (Ep ^ 2 - 61) - (4 * (a - 1 / 64) ^ 2 - 4.08 ^ 2) + 2.9 * (2 * (a - 1 / 64) - 4.1589) ≤ Ab)
    (hlow : Ep * (L - 1) - T + 1 / 2 * Ab ≤ P)
    (hup : P ≤ Γ + C)
    (hΓ : Γ ≤ -Ep / 4 + 0.285 * (16 / 9 + 4 / 3) + 20 / 19 * (E / 128 + 0.515625) * (4 / 3 + 7))
    (hC : C ≤ (y - 1.0985) * (E / 2 + a)) : False := by
  have hE0 : 0 ≤ E := by linarith
  have hEp0 : 0 ≤ Ep := by linarith
  have hEL : Ep * (2 * (a - 1 / 64) - 0.01) ≤ Ep * L := mul_le_mul_of_nonneg_left hL hEp0
  have h1 : 0 ≤ (Ep - 63 / 64 * E) * (2 * a - 2.1776) := mul_nonneg (by linarith) (by linarith)
  have h2 : (63 / 64 * E) ^ 2 ≤ Ep ^ 2 := pow_le_pow_left₀ (by positivity) hEp 2
  have h3 : (y - (0.70711 * E + 0.013)) * (E / 2 + a) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have h4 : 0 ≤ a * (1.77259 + E / 16 - a) := mul_nonneg (by linarith) (by linarith)
  have h6 : 15.25 * E ≤ E * E := mul_le_mul_of_nonneg_right hE hE0
  nlinarith [hEL, h1, h2, h3, h4, ha_lo, h6, hlow, hup, hΓ, hC, hT, hAb]

/-! ### The analytic theorem -/

set_option maxHeartbeats 2000000 in
/-- **Analytic step (GRH).** Let `χ` be primitive mod `c > 1`, `y ≥ 10.8`, `log c ≤ y`.
Then `χ(n) ≠ 1` for some `1 ≤ n ≤ 2y² − 1/2`. -/
theorem analytic_contra (hGRH : DirichletLZerosOnLine) {c : ℕ} [NeZero c] (hc : 1 < c)
    {χ : DirichletCharacter ℂ c} (hprim : χ.IsPrimitive) {y : ℝ} (hy : 10.8 ≤ y)
    (hlogc : Real.log c ≤ y)
    (hχ : ∀ n : ℕ, 0 < n → (n : ℝ) ≤ 2 * y ^ 2 - 1 / 2 → χ n = 1) : False := by
  -- the parameters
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
    by_contra h; push_neg at h
    have h0 : 0 ≤ 0.70711 * E + 0.013 := by linarith
    nlinarith [mul_self_lt_mul_self h0 h]
  -- hypothesis on χ
  have hexp2a : Real.exp (2 * a) = 2 * y ^ 2 - 1 / 2 := by
    rw [show 2 * a = a + a by ring, Real.exp_add, hexpa, ← hE2]; ring
  have hχ' : ∀ n ∈ Ioc 0 ⌊Real.exp (2 * a)⌋₊, χ (n : ZMod c) = 1 := by
    intro n hn
    obtain ⟨hn0, hnX⟩ := mem_Ioc.mp hn
    refine hχ n hn0 ?_
    rw [← hexp2a]
    exact (Nat.cast_le.mpr hnX).trans (Nat.floor_le (Real.exp_pos _).le)
  have hlow := primeSide_testFnN_ge (by linarith : (1 : ℝ) ≤ a) hχ'
  have hup := primeSide_le_exact hGRH hc hprim (Narrow.contDiff_testFnN a)
    (Narrow.hasCompactSupport_testFnN a)
  have hκ : parity χ ≤ 1 := by unfold parity; split_ifs <;> norm_num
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
  have hlogcπ : Real.log (c / π) ≤ y - 1.0985 := by
    rw [Real.log_div hc0.ne' Real.pi_pos.ne']; linarith [log_pi_ge]
  have hC : Real.log (c / π) * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) 0).re
      ≤ (y - 1.0985) * (E / 2 + a) := by
    calc _ ≤ (y - 1.0985) * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) 0).re :=
          mul_le_mul_of_nonneg_right hlogcπ hk0
      _ ≤ (y - 1.0985) * (E / 2 + a) :=
          mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  rw [hexpa] at hΓ
  rw [hlogX] at hlow
  exact closing_num hE ha_up ha_lo ha hy0 (by linarith) hEp hL hT hAb' hlow hup hΓ hC

end Bach
