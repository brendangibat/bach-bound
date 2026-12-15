-- MODIFIED 2026-12-14 (Apache-2.0 section 4(b)): changed to build on Lean v4.37.0-rc1 / Mathlib 31ce06ea; see NOTICE.
import GRHMiller.Ankeny
import Zeta23.GammaFacts.Series

open MeasureTheory Complex Zeta23 Zeta23.EF FourierTransform
open scoped Real Convolution

noncomputable section
namespace Bach

/-- `∫_{(0,∞)} e^{(-l + i r) u} du = 1/(l - i r)`. -/
theorem integral_Ioi_exp_cauchy {l : ℝ} (hl : 0 < l) (r : ℝ) :
    ∫ u in Set.Ioi (0 : ℝ), cexp ((-(l : ℂ) + I * r) * u) = 1 / ((l : ℂ) - I * r) := by
  have hre : ((-(l : ℂ) + I * r)).re < 0 := by simp [hl]
  rw [integral_exp_mul_complex_Ioi hre]
  have hne : ((l : ℂ) - I * r) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne' : (-(l : ℂ) + I * r) ≠ 0 := by
    intro h; apply hne; linear_combination -h
  simp only [Complex.ofReal_zero, mul_zero, neg_zero, add_zero, Complex.exp_zero, mul_one]
  field_simp
  ring

end Bach

namespace Bach

/-- The two-sided exponential `e^{-l|u|}` as a complex function. -/
def expAbs (l : ℝ) (u : ℝ) : ℂ := ((Real.exp (-(l * |u|)) : ℝ) : ℂ)

theorem integrableOn_expAbs_mul_Ioi {l : ℝ} (hl : 0 < l) (r : ℝ) :
    IntegrableOn (fun u : ℝ => expAbs l u * cexp (I * r * u)) (Set.Ioi 0) := by
  have hre : ((-(l : ℂ) + I * r)).re < 0 := by simp [hl]
  refine (integrableOn_exp_mul_complex_Ioi hre 0).congr_fun (fun u hu => ?_) measurableSet_Ioi
  have hu0 : 0 < u := hu
  simp only [expAbs, abs_of_pos hu0, Complex.ofReal_exp]
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem integrableOn_expAbs_mul_Iic {l : ℝ} (hl : 0 < l) (r : ℝ) :
    IntegrableOn (fun u : ℝ => expAbs l u * cexp (I * r * u)) (Set.Iic 0) := by
  have hre : 0 < (((l : ℂ) + I * r)).re := by simp [hl]
  refine (integrableOn_exp_mul_complex_Iic hre 0).congr_fun (fun u hu => ?_) measurableSet_Iic
  have hu0 : u ≤ 0 := hu
  simp only [expAbs, abs_of_nonpos hu0, Complex.ofReal_exp]
  rw [← Complex.exp_add]; congr 1; push_cast; ring

theorem integrable_expAbs_mul {l : ℝ} (hl : 0 < l) (r : ℝ) :
    Integrable (fun u : ℝ => expAbs l u * cexp (I * r * u)) := by
  have := (integrableOn_expAbs_mul_Iic hl r).union (integrableOn_expAbs_mul_Ioi hl r)
  rwa [Set.Iic_union_Ioi, integrableOn_univ] at this

/-- `paperFT (e^{-l|·|}) r = 2l/(l² + r²)`. -/
theorem paperFT_expAbs {l : ℝ} (hl : 0 < l) (r : ℝ) :
    paperFT (expAbs l) r = ((2 * l / (l ^ 2 + r ^ 2) : ℝ) : ℂ) := by
  unfold paperFT
  rw [← integral_add_compl (measurableSet_Ioi (a := (0 : ℝ))) (integrable_expAbs_mul hl r),
    Set.compl_Ioi]
  have h1 : ∫ u in Set.Ioi (0 : ℝ), expAbs l u * cexp (I * r * u)
      = ∫ u in Set.Ioi (0 : ℝ), cexp ((-(l : ℂ) + I * r) * u) := by
    refine setIntegral_congr_fun measurableSet_Ioi (fun u hu => ?_)
    have hu0 : 0 < u := hu
    simp only [expAbs, abs_of_pos hu0, Complex.ofReal_exp]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have h2 : ∫ u in Set.Iic (0 : ℝ), expAbs l u * cexp (I * r * u)
      = ∫ u in Set.Iic (0 : ℝ), cexp (((l : ℂ) + I * r) * u) := by
    refine setIntegral_congr_fun measurableSet_Iic (fun u hu => ?_)
    have hu0 : u ≤ 0 := hu
    simp only [expAbs, abs_of_nonpos hu0, Complex.ofReal_exp]
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hre1 : ((-(l : ℂ) + I * r)).re < 0 := by simp [hl]
  have hre2 : 0 < (((l : ℂ) + I * r)).re := by simp [hl]
  rw [h1, h2, integral_exp_mul_complex_Ioi hre1, integral_exp_mul_complex_Iic hre2]
  have hne1 : (-(l : ℂ) + I * r) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hne2 : ((l : ℂ) + I * r) ≠ 0 := by
    intro h; have := congrArg Complex.re h; simp at this; linarith
  have hden : ((l : ℂ) ^ 2 + (r : ℂ) ^ 2) ≠ 0 := by
    have : (0 : ℝ) < l ^ 2 + r ^ 2 := by positivity
    exact_mod_cast this.ne'
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
  push_cast
  field_simp
  ring_nf
  rw [Complex.I_sq]; ring

end Bach

namespace Bach

theorem continuous_expAbs (l : ℝ) : Continuous (expAbs l) := by
  unfold expAbs; fun_prop

theorem integrable_expAbs {l : ℝ} (hl : 0 < l) : Integrable (expAbs l) := by
  simpa using integrable_expAbs_mul hl 0

/-- The Lorentzian `2l/(l² + r²)` as a complex function. -/
def lor (l : ℝ) (r : ℝ) : ℂ := ((2 * l / (l ^ 2 + r ^ 2) : ℝ) : ℂ)

theorem integrable_lor {l : ℝ} (hl : 0 < l) : Integrable (lor l) := by
  have h0 : Integrable (fun x : ℝ => (1 + x ^ 2)⁻¹) := integrable_inv_one_add_sq
  have h1 : Integrable (fun r : ℝ => (2 / l) * (1 + (l⁻¹ * r) ^ 2)⁻¹) :=
    (h0.comp_mul_left' (inv_ne_zero hl.ne')).const_mul (2 / l)
  have h2 : (fun r : ℝ => (2 / l) * (1 + (l⁻¹ * r) ^ 2)⁻¹) = fun r => 2 * l / (l ^ 2 + r ^ 2) := by
    funext r
    have : l ^ 2 + r ^ 2 ≠ 0 := by positivity
    field_simp
  rw [h2] at h1
  exact h1.ofReal

theorem fourier_expAbs {l : ℝ} (hl : 0 < l) (w : ℝ) :
    𝓕 (expAbs l) w = lor l (-(2 * π * w)) := by
  rw [Zeta23.fourier_eq_paperFT]
  have := paperFT_expAbs hl (-(2 * π * w))
  push_cast at this ⊢
  rw [this, lor]; push_cast; ring_nf

theorem integrable_fourier_expAbs {l : ℝ} (hl : 0 < l) : Integrable (𝓕 (expAbs l)) := by
  have hfun : 𝓕 (expAbs l) = fun w => lor l ((-(2 * π)) * w) := by
    funext w; rw [fourier_expAbs hl]; ring_nf
  rw [hfun]
  exact (integrable_lor hl).comp_mul_left' (neg_ne_zero.mpr (by positivity))

/-- Fourier transform of the Lorentzian: `∫ lor l (r) e^{iru} dr = 2π e^{-l|u|}`. -/
theorem integral_lor_mul_exp {l : ℝ} (hl : 0 < l) (u : ℝ) :
    ∫ r : ℝ, lor l r * cexp (I * r * u) = 2 * π * expAbs l u := by
  have hinv := Zeta23.EF.paper_inversion (continuous_expAbs l) (integrable_expAbs hl)
    (integrable_fourier_expAbs hl) (-u)
  have hsym : expAbs l (-u) = expAbs l u := by simp [expAbs, abs_neg]
  rw [hsym] at hinv
  have hpt : ∀ r : ℝ, paperFT (expAbs l) r * cexp (-I * r * (-u : ℝ)) = lor l r * cexp (I * r * u) := by
    intro r; rw [paperFT_expAbs hl r, lor]; congr 1; push_cast; ring_nf
  simp_rw [hpt] at hinv
  set J := ∫ r : ℝ, lor l r * cexp (I * r * u)
  have hπ : (2 * (π : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < 2 * π := by positivity
    exact_mod_cast this.ne'
  rw [hinv, ← mul_assoc, mul_one_div_cancel hπ, one_mul]

end Bach

namespace Bach

/-- **Cauchy-kernel pairing.** `(1/2π) ∫ k̂(r) · 2l/(l²+r²) dr = ∫ k(u) e^{-l|u|} du`. -/
theorem integral_paperFT_mul_lor {k : ℝ → ℂ} (hk : Continuous k) (hki : Integrable k)
    {l : ℝ} (hl : 0 < l) :
    (1 / (2 * π) : ℂ) * ∫ r : ℝ, paperFT k r * lor l r = ∫ u : ℝ, k u * expAbs l u := by
  set F : ℝ × ℝ → ℂ := fun z => k z.2 * cexp (I * z.1 * z.2) * lor l z.1 with hF
  have hlor_c : Continuous (lor l) := by
    unfold lor
    have : ∀ r : ℝ, l ^ 2 + r ^ 2 ≠ 0 := fun r => by positivity
    fun_prop (disch := exact this _)
  have hFint : Integrable F (volume.prod volume) := by
    have hprod := (Integrable.mul_prod (integrable_lor hl) hki : Integrable (fun z : ℝ × ℝ => lor l z.1 * k z.2) (volume.prod volume))
    refine hprod.norm.mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
    · refine Continuous.aestronglyMeasurable ?_
      simp only [hF]; fun_prop
    · simp only [hF, norm_mul]
      rw [show ‖cexp (I * (z.1 : ℂ) * (z.2 : ℂ))‖ = 1 by
        rw [Complex.norm_exp]; simp]
      rw [mul_one, mul_comm]
  have hswap := MeasureTheory.integral_integral_swap (f := fun r u => F (r, u)) hFint
  have hL : ∫ r : ℝ, paperFT k r * lor l r = ∫ r : ℝ, ∫ u : ℝ, F (r, u) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    simp only [paperFT, hF]
    rw [← integral_mul_const]
  have hR : ∀ u : ℝ, ∫ r : ℝ, F (r, u) = k u * (2 * π * expAbs l u) := by
    intro u
    simp only [hF]
    rw [← integral_lor_mul_exp hl u, ← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun r => ?_)
    ring
  rw [hL, hswap]
  simp_rw [hR]
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  have hπ : (2 * (π : ℂ)) ≠ 0 := by
    have : (0 : ℝ) < 2 * π := by positivity
    exact_mod_cast this.ne'
  field_simp

end Bach

namespace Bach

/-- `w + i r/2` lies off the integers when `0 < w < 1`. -/
theorem mem_integerComplement {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (r : ℝ) :
    ((w : ℂ) + I * (r / 2 : ℝ)) ∈ Complex.integerComplement := by
  rw [Complex.integerComplement, Set.mem_compl_iff, Set.mem_range]
  rintro ⟨m, hm⟩
  have := congrArg Complex.re hm
  simp at this
  have h1 : (m : ℝ) = w := by exact_mod_cast this
  rcases lt_or_ge m 1 with h | h
  · have : m ≤ 0 := by omega
    have : (m : ℝ) ≤ 0 := by exact_mod_cast this
    linarith
  · have : (1 : ℝ) ≤ m := by exact_mod_cast h
    linarith

/-- The `n`-th Lorentzian difference: `1/(n+w) − Re 1/(w + n + i r/2)`. -/
def gterm (w r : ℝ) (n : ℕ) : ℝ := 1 / (n + w) - (n + w) / ((n + w) ^ 2 + (r / 2) ^ 2)

theorem re_inv_add (w r : ℝ) (n : ℕ) (hw : 0 < w) :
    (1 / ((w : ℂ) + I * (r / 2 : ℝ) + n)).re = (n + w) / ((n + w) ^ 2 + (r / 2) ^ 2) := by
  have : ((w : ℂ) + I * (r / 2 : ℝ) + n) = ((n + w : ℝ) : ℂ) + ((r / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  rw [this, one_div, Complex.inv_re]
  simp [Complex.normSq_apply]
  ring

theorem gterm_nonneg {w : ℝ} (hw : 0 < w) (r : ℝ) (n : ℕ) : 0 ≤ gterm w r n := by
  unfold gterm
  have h0 : 0 < (n : ℝ) + w := by positivity
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) h0]
  nlinarith [sq_nonneg (r / 2)]

end Bach

namespace Bach

open Zeta23.DigammaSeries in
theorem digamma_sub_hasSum {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (r : ℝ) :
    HasSum (fun m : ℕ => 1 / ((w : ℂ) + m) - 1 / ((w : ℂ) + I * (r / 2 : ℝ) + m))
      (Complex.digamma ((w : ℂ) + I * (r / 2 : ℝ)) - Complex.digamma (w : ℂ)) := by
  set z : ℂ := (w : ℂ) + I * (r / 2 : ℝ) with hz
  have hzc : z ∈ Complex.integerComplement := mem_integerComplement hw0 hw1 r
  have hz0c : (w : ℂ) ∈ Complex.integerComplement := by
    simpa using mem_integerComplement hw0 hw1 0
  have hs1 := summable_digamma_series hzc
  have hs0 := summable_digamma_series hz0c
  have hdiff : Summable (fun n : ℕ => 1 / ((w : ℂ) + n + 1) - 1 / (z + n + 1)) := by
    have := hs1.sub hs0
    refine this.congr (fun n => ?_)
    ring
  set b : ℕ → ℂ := fun m => 1 / ((w : ℂ) + m) - 1 / (z + m) with hb
  have hb1 : (fun n : ℕ => b (n + 1)) = fun n : ℕ => 1 / ((w : ℂ) + n + 1) - 1 / (z + n + 1) := by
    funext n; simp only [hb]; push_cast; ring_nf
  have hbs : Summable b := by
    rw [← summable_nat_add_iff 1]; rw [hb1]; exact hdiff
  have hval : ∑' m, b m = Complex.digamma z - Complex.digamma (w : ℂ) := by
    rw [hbs.tsum_eq_zero_add, hb1, digamma_series hzc, digamma_series hz0c]
    rw [show (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (z + n + 1)))
        = (∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / ((w : ℂ) + n + 1)))
          + ∑' n : ℕ, (1 / ((w : ℂ) + n + 1) - 1 / (z + n + 1)) by
      rw [← hs0.tsum_add hdiff]; congr 1; funext n; ring]
    simp only [hb, Nat.cast_zero, add_zero]
    ring
  rw [← hval]
  exact hbs.hasSum

theorem re_digamma_sub_hasSum {w : ℝ} (hw0 : 0 < w) (hw1 : w < 1) (r : ℝ) :
    HasSum (gterm w r)
      ((Complex.digamma ((w : ℂ) + I * (r / 2 : ℝ))).re - (Complex.digamma (w : ℂ)).re) := by
  have h := (Complex.reCLM.hasSum (digamma_sub_hasSum hw0 hw1 r))
  simp only [Complex.reCLM_apply, Complex.sub_re] at h
  refine h.congr_fun (fun m => ?_)
  rw [re_inv_add w r m hw0]
  unfold gterm
  congr 1
  have : (1 / ((w : ℂ) + (m : ℂ))) = (((1 / ((m : ℝ) + w)) : ℝ) : ℂ) := by push_cast; ring
  rw [this, Complex.ofReal_re]

end Bach

namespace Bach

variable {f : ℝ → ℂ}

theorem kprops (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f) :
    Continuous (weilTest f f) ∧ Integrable (weilTest f f) ∧ Integrable (𝓕 (weilTest f f)) := by
  have hk := weilTest_contDiff hf hf.continuous hfs
  have hks := weilTest_hasCompactSupport hfs hfs
  exact ⟨hk.continuous, hk.continuous.integrable_of_hasCompactSupport hks,
    Zeta23.EF.integrable_fourier_of_contDiff_two hk hks⟩

/-- `(1/2π) ∫ ‖f̂‖² = Re k(0)`. -/
theorem integral_normSq_eq_k0 (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f) :
    (1 / (2 * π)) * ∫ r : ℝ, ‖paperFT f (r : ℂ)‖ ^ 2 = (weilTest f f 0).re := by
  obtain ⟨hkc, hki, hFk⟩ := kprops hf hfs
  have h := Zeta23.EF.paper_inversion hkc hki hFk 0
  simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at h
  simp_rw [GRHMiller.paperFT_weilTest_self_ofReal hf.continuous hfs] at h
  rw [integral_complex_ofReal] at h
  rw [h]
  simp [← Complex.ofReal_mul]

/-- `(1/2π) ∫ ‖f̂‖² · Re lor l = ∫ Re k(u) e^{-l|u|}`. -/
theorem integral_normSq_mul_lor (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f) {l : ℝ}
    (hl : 0 < l) :
    (1 / (2 * π)) * ∫ r : ℝ, ‖paperFT f (r : ℂ)‖ ^ 2 * (2 * l / (l ^ 2 + r ^ 2))
      = ∫ u : ℝ, (weilTest f f u).re * Real.exp (-(l * |u|)) := by
  obtain ⟨hkc, hki, -⟩ := kprops hf hfs
  have h := integral_paperFT_mul_lor hkc hki hl
  simp_rw [GRHMiller.paperFT_weilTest_self_ofReal hf.continuous hfs, lor, ← Complex.ofReal_mul] at h
  rw [integral_complex_ofReal] at h
  have h2 := congrArg Complex.re h
  rw [← Complex.ofReal_one, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_mul, Complex.ofReal_re] at h2
  have hint : Integrable (fun u : ℝ => weilTest f f u * expAbs l u) := by
    refine (hki.norm.mono' ((hkc.mul (continuous_expAbs l)).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_))
    rw [norm_mul]
    have : ‖expAbs l u‖ ≤ 1 := by
      simp only [expAbs, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg u])
    nlinarith [norm_nonneg (weilTest f f u)]
  rw [h2, show (∫ u, weilTest f f u * expAbs l u).re = ∫ u, (weilTest f f u * expAbs l u).re
    from (integral_re hint).symm]
  congr 1; funext u
  rw [expAbs, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

end Bach

namespace Bach

variable {f : ℝ → ℂ}

/-- Integrability of `‖f̂‖² · Re ψ(1/4 + κ/2 + i r/2)`. -/
theorem integrable_normSq_mul_redigamma (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f)
    {κ : ℕ} (hκ : κ ≤ 1) :
    Integrable (fun r : ℝ => ‖paperFT f (r : ℂ)‖ ^ 2
      * (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re) := by
  have h1 := GRHMiller.integrable_normSq_paperFT_mul_gammaDensity hf hfs hκ 1
  have h2 := GRHMiller.integrable_normSq_paperFT_mul_log hf hfs 0 1
  have h3 := h1.sub (h2.const_mul (Real.log (1 / π)))
  refine h3.congr (Filter.Eventually.of_forall fun r => ?_)
  simp only [Pi.sub_apply, GRHMiller.gammaDensity, Nat.cast_one]
  ring

/-- The `n`-th physical-space term. -/
def physTerm (f : ℝ → ℂ) (w : ℝ) (n : ℕ) : ℝ :=
  (weilTest f f 0).re / (n + w) - ∫ u : ℝ, (weilTest f f u).re * Real.exp (-((2 * (n + w)) * |u|))

theorem integral_normSq_mul_gterm (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f) {w : ℝ}
    (hw : 0 < w) (n : ℕ) :
    (1 / (2 * π)) * ∫ r : ℝ, ‖paperFT f (r : ℂ)‖ ^ 2 * gterm w r n = physTerm f w n := by
  have hnw : 0 < (n : ℝ) + w := by positivity
  have hl : 0 < 2 * ((n : ℝ) + w) := by positivity
  have hI0 := GRHMiller.integrable_normSq_paperFT_mul_log hf hfs 0 1
  have hI0' : Integrable (fun r : ℝ => ‖paperFT f (r : ℂ)‖ ^ 2) := by
    simpa using hI0
  have hlorI : Integrable (fun r : ℝ => ‖paperFT f (r : ℂ)‖ ^ 2
      * (2 * (2 * ((n : ℝ) + w)) / ((2 * ((n : ℝ) + w)) ^ 2 + r ^ 2))) := by
    refine hI0'.mul_bdd (c := 1 / ((n : ℝ) + w)) ?_ (Filter.Eventually.of_forall fun r => ?_)
    · have : Continuous (fun r : ℝ => 2 * (2 * ((n : ℝ) + w)) / ((2 * ((n : ℝ) + w)) ^ 2 + r ^ 2)) := by
        have : ∀ r : ℝ, (2 * ((n : ℝ) + w)) ^ 2 + r ^ 2 ≠ 0 := fun r => by positivity
        fun_prop (disch := exact this _)
      exact this.aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_div_iff₀ (by positivity) hnw]
      nlinarith [sq_nonneg r]
  have hg : ∀ r : ℝ, gterm w r n = 1 / ((n : ℝ) + w)
      - (2 * (2 * ((n : ℝ) + w)) / ((2 * ((n : ℝ) + w)) ^ 2 + r ^ 2)) := by
    intro r; unfold gterm
    congr 1
    field_simp
  simp_rw [hg, mul_sub]
  rw [integral_sub (hI0'.mul_const _) hlorI, mul_sub, integral_mul_const,
    integral_normSq_mul_lor hf hfs hl, physTerm, ← integral_normSq_eq_k0 hf hfs]
  ring

end Bach

namespace Bach

variable {f : ℝ → ℂ}

theorem integrable_normSq_mul_gterm (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f) {w : ℝ}
    (hw : 0 < w) (n : ℕ) :
    Integrable (fun r : ℝ => ‖paperFT f (r : ℂ)‖ ^ 2 * gterm w r n) := by
  have hI0 : Integrable (fun r : ℝ => ‖paperFT f (r : ℂ)‖ ^ 2) := by
    simpa using GRHMiller.integrable_normSq_paperFT_mul_log hf hfs 0 1
  have hnw : 0 < (n : ℝ) + w := by positivity
  refine hI0.mul_bdd (c := 1 / ((n : ℝ) + w)) ?_ (Filter.Eventually.of_forall fun r => ?_)
  · have : Continuous (fun r : ℝ => gterm w r n) := by
      unfold gterm
      have : ∀ r : ℝ, ((n : ℝ) + w) ^ 2 + (r / 2) ^ 2 ≠ 0 := fun r => by positivity
      fun_prop (disch := exact this _)
    exact this.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_nonneg (gterm_nonneg hw r n)]
    unfold gterm
    have : 0 ≤ ((n : ℝ) + w) / (((n : ℝ) + w) ^ 2 + (r / 2) ^ 2) := by positivity
    linarith

/-- **Physical-space formula for the Gamma term.** With `w = 1/4 + κ/2` and `k = f ⋆ f̃`:
`(1/2π) ∫ ‖f̂‖² Re ψ(w + i r/2) dr = Re k(0) · ψ(w) + Σ_n [k(0)/(n+w) − ∫ Re k(u) e^{−2(n+w)|u|} du]`. -/
theorem gamma_physical (hf : ContDiff ℝ 2 f) (hfs : HasCompactSupport f) {κ : ℕ} (hκ : κ ≤ 1) :
    Summable (physTerm f (1 / 4 + κ / 2)) ∧
    (1 / (2 * π)) * ∫ r : ℝ, ‖paperFT f (r : ℂ)‖ ^ 2
        * (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re
      = (weilTest f f 0).re * (Complex.digamma ((1 / 4 + κ / 2 : ℝ) : ℂ)).re
        + ∑' n, physTerm f (1 / 4 + κ / 2) n := by
  set w : ℝ := 1 / 4 + κ / 2 with hw
  have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  have hw0 : 0 < w := by positivity
  have hw1 : w < 1 := by rw [hw]; linarith
  set F : ℝ → ℝ := fun r => ‖paperFT f (r : ℂ)‖ ^ 2 with hF
  have hF0 : ∀ r, 0 ≤ F r := fun r => by positivity
  have harg : ∀ r : ℝ, (1 / 4 + (κ : ℂ) / 2 + I * r / 2) = (w : ℂ) + I * ((r / 2 : ℝ) : ℂ) := by
    intro r; rw [hw]; push_cast; ring
  set h : ℕ → ℝ → ℝ := fun n r => F r * gterm w r n with hh
  have hhs : ∀ r, HasSum (fun n => h n r)
      (F r * ((Complex.digamma ((w : ℂ) + I * ((r / 2 : ℝ) : ℂ))).re - (Complex.digamma (w : ℂ)).re)) :=
    fun r => (re_digamma_sub_hasSum hw0 hw1 r).mul_left (F r)
  have hint : ∀ n, Integrable (h n) := fun n => integrable_normSq_mul_gterm hf hfs hw0 n
  have hnn : ∀ n r, 0 ≤ h n r := fun n r => mul_nonneg (hF0 r) (gterm_nonneg hw0 r n)
  -- total integrand
  have hG : Integrable (fun r : ℝ => F r * ((Complex.digamma ((w : ℂ) + I * ((r / 2 : ℝ) : ℂ))).re
      - (Complex.digamma (w : ℂ)).re)) := by
    have h1 := integrable_normSq_mul_redigamma hf hfs hκ
    have h2 : Integrable F := by simpa using GRHMiller.integrable_normSq_paperFT_mul_log hf hfs 0 1
    refine (h1.sub (h2.mul_const (Complex.digamma (w : ℂ)).re)).congr
      (Filter.Eventually.of_forall fun r => ?_)
    simp only [Pi.sub_apply, hF, harg r]; ring
  -- summability of the integrals
  have hsum : Summable (fun n => ∫ r, ‖h n r‖) := by
    have hnorm : ∀ n, ∫ r, ‖h n r‖ = ∫ r, h n r := fun n => by
      congr 1; funext r; rw [Real.norm_eq_abs, abs_of_nonneg (hnn n r)]
    simp_rw [hnorm]
    refine summable_of_sum_range_le (c := ∫ r, F r * ((Complex.digamma ((w : ℂ) + I * ((r / 2 : ℝ) : ℂ))).re
      - (Complex.digamma (w : ℂ)).re)) (fun n => integral_nonneg (hnn n)) (fun N => ?_)
    rw [← integral_finsetSum _ (fun n _ => hint n)]
    refine integral_mono (integrable_finsetSum _ (fun n _ => hint n)) hG (fun r => ?_)
    exact (hhs r).summable.sum_le_tsum _ (fun n _ => hnn n r) |>.trans_eq (hhs r).tsum_eq
  have hswap := integral_tsum_of_summable_integral_norm hint hsum
  have hphys : ∀ n, (1 / (2 * π)) * ∫ r, h n r = physTerm f w n :=
    fun n => integral_normSq_mul_gterm hf hfs hw0 n
  have hnorm' : ∀ n, ∫ r, ‖h n r‖ = ∫ r, h n r := fun n => by
    congr 1; funext r; rw [Real.norm_eq_abs, abs_of_nonneg (hnn n r)]
  have hsumphys : Summable (physTerm f w) := by
    have := hsum.mul_left (1 / (2 * π))
    refine this.congr (fun n => ?_)
    rw [hnorm' n]; exact hphys n
  refine ⟨hsumphys, ?_⟩
  have hpt : ∀ r, F r * (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re
      = F r * (Complex.digamma (w : ℂ)).re + ∑' n, h n r := by
    intro r; rw [(hhs r).tsum_eq, harg r]; ring
  simp_rw [show (fun r : ℝ => ‖paperFT f (r : ℂ)‖ ^ 2 * (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re)
    = fun r => F r * (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re from rfl, hpt]
  have h2 : Integrable F := by simpa using GRHMiller.integrable_normSq_paperFT_mul_log hf hfs 0 1
  have hT : Integrable (fun r => ∑' n, h n r) := by
    refine hG.congr (Filter.Eventually.of_forall fun r => ?_)
    exact (hhs r).tsum_eq.symm
  rw [integral_add (h2.mul_const _) hT, integral_mul_const, ← hswap, mul_add,
    ← mul_assoc, integral_normSq_eq_k0 hf hfs, ← tsum_mul_left]
  congr 1
  exact tsum_congr hphys

end Bach

namespace Bach

/-- Telescoping: `Σₙ (1/(n+1) − 1/(n+2)) = 1`. -/
theorem hasSum_telescope :
    HasSum (fun n : ℕ => (1 : ℂ) / ((n : ℂ) + 1) - 1 / ((n : ℂ) + 1 + 1)) 1 := by
  set g : ℕ → ℂ := fun n => 1 / ((n : ℂ) + 1) with hg
  have hsum : Summable (fun n : ℕ => g n - g (n + 1)) := by
    refine Summable.of_norm_bounded (g := fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) ?_ (fun n => ?_)
    · exact (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_pow.mpr one_lt_two)
        |>.congr (fun n => by push_cast; ring)
    · simp only [hg]; push_cast
      have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hn1 : ((n : ℂ) + 1) ≠ 0 := by
        have : (0 : ℝ) < (n : ℝ) + 1 := by positivity
        exact_mod_cast this.ne'
      have hn2 : ((n : ℂ) + 1 + 1) ≠ 0 := by
        have : (0 : ℝ) < (n : ℝ) + 1 + 1 := by positivity
        exact_mod_cast this.ne'
      have e : (1 : ℂ) / ((n : ℂ) + 1) - 1 / ((n : ℂ) + 1 + 1) = (((1 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) : ℝ) : ℂ) := by
        push_cast
        rw [show ((n : ℂ) + 2) = (n : ℂ) + 1 + 1 by ring]
        field_simp
        ring
      rw [e, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (g n - g (n + 1)) = 1 - g N := by
    intro N; rw [Finset.sum_range_sub']; simp [hg]
  have hlim : Filter.Tendsto (fun N : ℕ => 1 - g N) Filter.atTop (nhds 1) := by
    have : Filter.Tendsto g Filter.atTop (nhds 0) := by
      simp only [hg]
      have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℂ)
      exact this
    simpa using (tendsto_const_nhds (x := (1 : ℂ))).sub this
  have := (hsum.hasSum_iff_tendsto_nat).mpr (by simpa [hpart] using hlim)
  refine this.congr_fun (fun n => ?_)
  simp only [hg]; push_cast; ring

open Zeta23.DigammaSeries in
/-- `Σₙ (1/(n+x) − 1/(n+1)) = −γ − ψ(x)` for `x` off the integers. -/
theorem hasSum_inv_sub_inv_one {x : ℂ} (hx : x ∈ Complex.integerComplement) :
    HasSum (fun n : ℕ => 1 / ((n : ℂ) + x) - 1 / ((n : ℂ) + 1))
      (-(Real.eulerMascheroniConstant : ℂ) - Complex.digamma x) := by
  have hs := (summable_digamma_series hx).hasSum
  refine (hasSum_nat_add_iff' 1).mp ?_
  have hx0 : x ≠ 0 := by
    intro h; apply hx; exact ⟨0, by simp [h]⟩
  have key : HasSum (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℂ) + x) - 1 / (((n + 1 : ℕ) : ℂ) + 1))
      (-(∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (x + n + 1))) + 1) := by
    refine (hs.neg.add hasSum_telescope).congr_fun (fun n => ?_)
    push_cast; ring
  have hv : (-(Real.eulerMascheroniConstant : ℂ) - Complex.digamma x)
      - ∑ i ∈ Finset.range 1, (1 / ((i : ℂ) + x) - 1 / ((i : ℂ) + 1))
      = -(∑' n : ℕ, (1 / ((n : ℂ) + 1) - 1 / (x + n + 1))) + 1 := by
    rw [digamma_series hx]
    simp only [Finset.range_one, Finset.sum_singleton, Nat.cast_zero, zero_add]
    ring
  rw [hv]
  exact key

end Bach

namespace Bach

/-- Real version: for `x > 0` off the integers, `Σₙ (1/(n+x) − 1/(n+1)) = −γ − ψ(x)`. -/
theorem hasSum_inv_sub_inv_one_real {x : ℝ} (hx : (x : ℂ) ∈ Complex.integerComplement)
    (hx0 : 0 < x) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + x) - 1 / ((n : ℝ) + 1))
      (-Real.eulerMascheroniConstant - (Complex.digamma x).re) := by
  have h := Complex.reCLM.hasSum (hasSum_inv_sub_inv_one hx)
  simp only [Complex.reCLM_apply, Complex.sub_re, Complex.neg_re, Complex.ofReal_re] at h
  refine h.congr_fun (fun n => ?_)
  have e1 : (1 / ((n : ℂ) + x)) = ((1 / ((n : ℝ) + x) : ℝ) : ℂ) := by push_cast; ring
  have e2 : (1 / ((n : ℂ) + 1)) = ((1 / ((n : ℝ) + 1) : ℝ) : ℂ) := by push_cast; ring
  rw [e1, e2, Complex.ofReal_re, Complex.ofReal_re]

/-- The same at `x = 1` (both sides vanish). -/
theorem hasSum_inv_sub_inv_one_at_one :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + 1) - 1 / ((n : ℝ) + 1))
      (-Real.eulerMascheroniConstant - (Complex.digamma (1 : ℝ)).re) := by
  simp only [sub_self, Complex.ofReal_one, Complex.digamma_one, Complex.neg_re, Complex.ofReal_re]
  simpa using hasSum_zero

theorem quarter_mem {m : ℕ} (hm : m % 4 = 1 ∨ m % 4 = 3) :
    ((m / 4 : ℝ) : ℂ) ∈ Complex.integerComplement := by
  rw [Complex.integerComplement, Set.mem_compl_iff, Set.mem_range]
  rintro ⟨j, hj⟩
  have h := congrArg Complex.re hj
  simp only [Complex.intCast_re, Complex.ofReal_re] at h
  have h4 : (m : ℝ) = 4 * j := by linarith
  have : (m : ℤ) = 4 * j := by exact_mod_cast h4
  omega

theorem half_mem : ((1 / 2 : ℝ) : ℂ) ∈ Complex.integerComplement := by
  rw [Complex.integerComplement, Set.mem_compl_iff, Set.mem_range]
  rintro ⟨j, hj⟩
  have h := congrArg Complex.re hj
  simp only [Complex.intCast_re, Complex.ofReal_re] at h
  have : (2 * j : ℝ) = 1 := by linarith
  have : (2 * j : ℤ) = 1 := by exact_mod_cast this
  omega

/-- `∫ e^{-l|u|} du = 2/l`. -/
theorem integral_exp_abs {l : ℝ} (hl : 0 < l) : ∫ u : ℝ, Real.exp (-(l * |u|)) = 2 / l := by
  have h := paperFT_expAbs hl 0
  simp only [paperFT, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    expAbs] at h
  rw [integral_complex_ofReal] at h
  have h2 := congrArg Complex.re h
  simp only [Complex.ofReal_re] at h2
  rw [h2]; field_simp; ring

theorem integrable_exp_abs {l : ℝ} (hl : 0 < l) : Integrable (fun u : ℝ => Real.exp (-(l * |u|))) := by
  have := (integrable_expAbs hl).re
  refine this.congr (Filter.Eventually.of_forall fun u => ?_)
  simp only [expAbs]; exact Complex.ofReal_re _

/-- `∫ (1 − e^{-β|u|}) e^{-l|u|} du = 2/l − 2/(l+β)`. -/
theorem integral_one_sub_exp_mul_exp {l β : ℝ} (hl : 0 < l) (hβ : 0 ≤ β) :
    ∫ u : ℝ, (1 - Real.exp (-(β * |u|))) * Real.exp (-(l * |u|)) = 2 / l - 2 / (l + β) := by
  have hlb : 0 < l + β := by linarith
  have e : ∀ u : ℝ, (1 - Real.exp (-(β * |u|))) * Real.exp (-(l * |u|))
      = Real.exp (-(l * |u|)) - Real.exp (-((l + β) * |u|)) := by
    intro u; rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; ring
  simp_rw [e]
  rw [integral_sub (integrable_exp_abs hl) (integrable_exp_abs hlb), integral_exp_abs hl,
    integral_exp_abs hlb]

end Bach

namespace Bach

open GRHMiller

/-- Plateau lower bound: for `0 ≤ u ≤ 2a'` (`a' = a − 1/64`),
`Re k(u) ≥ sinh(a' − u/2) + (a' − u/2) cosh(u/2)`. -/
theorem re_weilTest_testFnN_ge_plateau {a u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 2 * (a - 1 / 64)) :
    Real.sinh ((a - 1 / 64) - u / 2) + ((a - 1 / 64) - u / 2) * Real.cosh (u / 2)
      ≤ (weilTest (Narrow.testFnN a) (Narrow.testFnN a) u).re := by
  set b := a - 1 / 64 with hb
  rw [Narrow.weilTest_testFnN, Complex.ofReal_re]
  set g : ℝ → ℝ := fun t ↦ Narrow.testFN a t * Narrow.testFN a (t - u)
  have hgi : Integrable g := Narrow.integrable_testFN_shift a u
  have hg0 : ∀ t, 0 ≤ g t := fun t ↦ mul_nonneg (Narrow.testFN_nonneg a t) (Narrow.testFN_nonneg a _)
  set I := Set.Icc (u - b) b
  have hplat : ∀ t ∈ I, g t = (Real.cosh (t - u / 2) + Real.cosh (u / 2)) / 2 := by
    intro t ht
    obtain ⟨h1, h2⟩ := ht
    have hA : |t| ≤ a - 1 / 64 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hB : |t - u| ≤ a - 1 / 64 := abs_le.mpr ⟨by linarith, by linarith⟩
    simp only [g, Narrow.testFN, Narrow.etaN_eq_one hA, Narrow.etaN_eq_one hB, mul_one]
    have e1 := Real.cosh_add (t / 2) ((t - u) / 2)
    have e2 := Real.cosh_sub (t / 2) ((t - u) / 2)
    rw [show t / 2 + (t - u) / 2 = t - u / 2 by ring] at e1
    rw [show t / 2 - (t - u) / 2 = u / 2 by ring] at e2
    linarith
  have hc : Continuous (fun t : ℝ ↦ (Real.cosh (t - u / 2) + Real.cosh (u / 2)) / 2) := by fun_prop
  calc Real.sinh (b - u / 2) + (b - u / 2) * Real.cosh (u / 2)
      = ∫ t in I, (Real.cosh (t - u / 2) + Real.cosh (u / 2)) / 2 := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
        have hd : ∀ x, HasDerivAt (fun t : ℝ ↦ Real.sinh (t - u / 2)) (Real.cosh (x - u / 2)) x :=
          fun x ↦ by simpa using ((hasDerivAt_id x).sub_const (u / 2)).sinh
        have hci : Continuous (fun t : ℝ ↦ Real.cosh (t - u / 2)) := by fun_prop
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add
          (hci.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
            (hci.intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul,
          show u - b - u / 2 = -(b - u / 2) by ring, Real.sinh_neg]
        ring
    _ = ∫ t in I, g t := setIntegral_congr_fun measurableSet_Icc (fun t ht => (hplat t ht).symm)
    _ ≤ ∫ t, g t := setIntegral_le_integral hgi (Filter.Eventually.of_forall hg0)

/-- `testFN a ≤ cosh(a/2)` everywhere. -/
theorem testFN_le_cosh_half {a : ℝ} (t : ℝ) : Narrow.testFN a t ≤ Real.cosh (a / 2) := by
  by_cases h : Narrow.testFN a t = 0
  · rw [h]; exact (Real.cosh_pos _).le
  · have hs := Narrow.support_testFN_subset a h
    rw [Set.mem_Icc] at hs
    refine (Narrow.testFN_le_cosh a t).trans ?_
    rw [Real.cosh_le_cosh]
    rw [abs_div, abs_div, abs_two]
    have : |t| ≤ |a| := by
      rw [abs_le]; constructor <;> [linarith [le_abs_self a, neg_abs_le a]; linarith [le_abs_self a]]
    linarith

end Bach

namespace Bach

open GRHMiller

/-- The derivative of `k = f ⋆ f̃` is bounded by `cosh(a/2) · (2 sinh(a/2) + 2 cosh(a/2))`. -/
theorem norm_deriv_weilTest_le {a : ℝ} (ha : 1 ≤ a) (x : ℝ) :
    HasDerivAt (weilTest (Narrow.testFnN a) (Narrow.testFnN a))
      ((deriv (Narrow.testFnN a) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] tilde (Narrow.testFnN a)) x) x
    ∧ ‖(deriv (Narrow.testFnN a) ⋆[ContinuousLinearMap.mul ℝ ℂ, volume] tilde (Narrow.testFnN a)) x‖
      ≤ Real.cosh (a / 2) * (2 * Real.sinh (a / 2) + 2 * Real.cosh (a / 2)) := by
  set f := Narrow.testFnN a with hf
  have hf2 : ContDiff ℝ 2 f := Narrow.contDiff_testFnN a
  have hfs : HasCompactSupport f := Narrow.hasCompactSupport_testFnN a
  have hdf : ∀ t, deriv f t = ((deriv (Narrow.testFN a) t : ℝ) : ℂ) := fun t => by
    rw [(Narrow.hasDerivAt_testFN a t).deriv]
    exact ((Narrow.hasDerivAt_testFN a t).ofReal_comp).deriv
  refine ⟨?_, ?_⟩
  · have := hfs.hasDerivAt_convolution_left (ContinuousLinearMap.mul ℝ ℂ) (μ := volume)
      (hf2.of_le (by norm_num)) (continuous_tilde hf2.continuous).locallyIntegrable x
    simpa [weilTest] using this
  · rw [MeasureTheory.convolution_def]
    refine (norm_integral_le_integral_norm _).trans ?_
    have hderI : Integrable (fun t => |deriv (Narrow.testFN a) t|) := by
      have hc : Continuous (deriv (Narrow.testFN a)) :=
        (Narrow.contDiff_testFN a).continuous_deriv (by norm_num)
      exact (hc.abs).integrable_of_hasCompactSupport (Narrow.hasCompactSupport_testFN a).deriv.abs
    have hpt : ∀ t, ‖(ContinuousLinearMap.mul ℝ ℂ) (deriv f t) (tilde f (x - t))‖
        ≤ Real.cosh (a / 2) * |deriv (Narrow.testFN a) t| := by
      intro t
      rw [ContinuousLinearMap.mul_apply', norm_mul, hdf, Complex.norm_real, Real.norm_eq_abs]
      have : ‖tilde f (x - t)‖ ≤ Real.cosh (a / 2) := by
        simp only [tilde, hf, Narrow.testFnN, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (Narrow.testFN_nonneg a _)]
        exact testFN_le_cosh_half _
      nlinarith [abs_nonneg (deriv (Narrow.testFN a) t)]
    calc ∫ t, ‖(ContinuousLinearMap.mul ℝ ℂ) (deriv f t) (tilde f (x - t))‖
        ≤ ∫ t, Real.cosh (a / 2) * |deriv (Narrow.testFN a) t| :=
          integral_mono_of_nonneg (Filter.Eventually.of_forall fun t => norm_nonneg _)
            (hderI.const_mul _) (Filter.Eventually.of_forall hpt)
      _ = Real.cosh (a / 2) * ∫ t, |deriv (Narrow.testFN a) t| := integral_const_mul _ _
      _ ≤ Real.cosh (a / 2) * (2 * Real.sinh (a / 2) + 2 * Real.cosh (a / 2)) :=
          mul_le_mul_of_nonneg_left (Narrow.integral_abs_deriv_testFN_le ha) (Real.cosh_pos _).le

/-- **Lipschitz bound.** `Re k(0) − Re k(u) ≤ C |u|`. -/
theorem re_k_zero_sub_le {a : ℝ} (ha : 1 ≤ a) (u : ℝ) :
    (weilTest (Narrow.testFnN a) (Narrow.testFnN a) 0).re
      - (weilTest (Narrow.testFnN a) (Narrow.testFnN a) u).re
      ≤ Real.cosh (a / 2) * (2 * Real.sinh (a / 2) + 2 * Real.cosh (a / 2)) * |u| := by
  set k := weilTest (Narrow.testFnN a) (Narrow.testFnN a)
  set C := Real.cosh (a / 2) * (2 * Real.sinh (a / 2) + 2 * Real.cosh (a / 2))
  have hC0 : 0 ≤ C := by
    have : 0 ≤ Real.sinh (a / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
    have := Real.cosh_pos (a / 2)
    positivity
  have hdiff : Differentiable ℝ k := fun x => (norm_deriv_weilTest_le ha x).1.differentiableAt
  have hbound : ∀ x, ‖deriv k x‖₊ ≤ C.toNNReal := by
    intro x
    rw [← NNReal.coe_le_coe, coe_nnnorm, Real.coe_toNNReal _ hC0,
      (norm_deriv_weilTest_le ha x).1.deriv]
    exact (norm_deriv_weilTest_le ha x).2
  have hlip := lipschitzWith_of_nnnorm_deriv_le hdiff hbound
  have := hlip.dist_le_mul 0 u
  rw [dist_eq_norm, dist_eq_norm, zero_sub, norm_neg, Real.norm_eq_abs] at this
  have hre : (k 0).re - (k u).re ≤ ‖k 0 - k u‖ := by
    rw [← Complex.sub_re]; exact Complex.re_le_norm _
  rw [Real.coe_toNNReal _ hC0] at this
  exact hre.trans this

end Bach

namespace Bach

/-- Concavity of `1 − e^{−x}`: `min(x/t, 1) ≤ (1 − e^{−x})/(1 − e^{−t})` for `x ≥ 0`, `t > 0`. -/
theorem min_le_one_sub_exp {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    min (x / t) 1 * (1 - Real.exp (-t)) ≤ 1 - Real.exp (-x) := by
  have het : Real.exp (-t) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  rcases le_or_gt t x with h | h
  · rw [min_eq_right ((one_le_div ht).mpr h), one_mul]
    have : Real.exp (-x) ≤ Real.exp (-t) := Real.exp_le_exp.mpr (by linarith)
    linarith
  · rw [min_eq_left ((div_le_one ht).mpr h.le)]
    -- convexity of exp on [-t, 0]
    have hb : 0 ≤ 1 - x / t := by rw [sub_nonneg, div_le_one ht]; exact h.le
    have hconv := convexOn_exp.2 (Set.mem_univ (-t)) (Set.mem_univ 0)
      (div_nonneg hx ht.le) hb (by ring)
    simp only [smul_eq_mul, mul_zero, add_zero, Real.exp_zero, mul_one] at hconv
    have e : x / t * -t = -x := by field_simp
    rw [e] at hconv
    nlinarith

/-- Telescoping majorant: `Σₙ 1/(n+w)² ≤ 1/w² + 1/w` (as a `HasSum` majorant). -/
def sqMaj (w : ℝ) (n : ℕ) : ℝ := if n = 0 then 1 / w ^ 2 else 1 / ((n : ℝ) + w - 1) - 1 / ((n : ℝ) + w)

theorem inv_sq_le_sqMaj {w : ℝ} (hw : 0 < w) (hw1 : w ≤ 1) (n : ℕ) :
    1 / ((n : ℝ) + w) ^ 2 ≤ sqMaj w n := by
  unfold sqMaj
  split_ifs with h
  · subst h; simp
  · have hn : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have h1 : 0 < (n : ℝ) + w - 1 := by linarith
    have h2 : 0 < (n : ℝ) + w := by linarith
    rw [div_sub_div _ _ h1.ne' h2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith

theorem hasSum_sqMaj {w : ℝ} (hw : 0 < w) : HasSum (sqMaj w) (1 / w ^ 2 + 1 / w) := by
  rw [← hasSum_nat_add_iff' 1]
  have htel : HasSum (fun n : ℕ => 1 / ((n : ℝ) + w) - 1 / ((n : ℝ) + 1 + w)) (1 / w) := by
    set g : ℕ → ℝ := fun n => 1 / ((n : ℝ) + w) with hg
    have hnn : ∀ n : ℕ, 0 ≤ g n - g (n + 1) := by
      intro n; simp only [hg]; push_cast
      rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
    have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (g n - g (n + 1)) = 1 / w - g N := by
      intro N; rw [Finset.sum_range_sub']; simp [hg]
    have hlim : Filter.Tendsto (fun N : ℕ => 1 / w - g N) Filter.atTop (nhds (1 / w)) := by
      have : Filter.Tendsto g Filter.atTop (nhds 0) := by
        simp only [hg]
        exact tendsto_const_nhds.div_atTop
          (Filter.tendsto_atTop_add_const_right _ w tendsto_natCast_atTop_atTop)
      simpa using (tendsto_const_nhds (x := 1 / w)).sub this
    have := (hasSum_iff_tendsto_nat_of_nonneg hnn (1 / w)).mpr (by simpa [hpart] using hlim)
    refine this.congr_fun (fun n => ?_)
    simp only [hg]; push_cast; ring
  have hfun : (fun n : ℕ => sqMaj w (n + 1)) = fun n : ℕ => 1 / ((n : ℝ) + w) - 1 / ((n : ℝ) + 1 + w) := by
    funext n; simp [sqMaj]; ring_nf
  rw [hfun]
  simpa [sqMaj] using htel

end Bach

namespace Bach

theorem hasSum_telescope_real {x : ℝ} (hx : 0 < x) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + x) - 1 / ((n : ℝ) + 1 + x)) (1 / x) := by
  set g : ℕ → ℝ := fun n => 1 / ((n : ℝ) + x) with hg
  have hnn : ∀ n : ℕ, 0 ≤ g n - g (n + 1) := by
    intro n; simp only [hg]; push_cast
    rw [sub_nonneg]; exact one_div_le_one_div_of_le (by positivity) (by linarith)
  have hpart : ∀ N : ℕ, ∑ n ∈ Finset.range N, (g n - g (n + 1)) = 1 / x - g N := by
    intro N; rw [Finset.sum_range_sub']; simp [hg]
  have hlim : Filter.Tendsto (fun N : ℕ => 1 / x - g N) Filter.atTop (nhds (1 / x)) := by
    have : Filter.Tendsto g Filter.atTop (nhds 0) := by
      simp only [hg]
      exact tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ x tendsto_natCast_atTop_atTop)
    simpa using (tendsto_const_nhds (x := 1 / x)).sub this
  have := (hasSum_iff_tendsto_nat_of_nonneg hnn (1 / x)).mpr (by simpa [hpart] using hlim)
  refine this.congr_fun (fun n => ?_)
  simp only [hg]; push_cast; ring

/-- `Σₙ (1/(n+x) − 1/(n+x+m)) = Σ_{j<m} 1/(x+j)`. -/
theorem hasSum_shift_telescope {x : ℝ} (hx : 0 < x) (m : ℕ) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + x) - 1 / ((n : ℝ) + x + m))
      (∑ j ∈ Finset.range m, 1 / (x + j)) := by
  induction m with
  | zero => simpa using hasSum_zero
  | succ m ih =>
    have h2 := hasSum_telescope_real (x := x + m) (by positivity)
    have := ih.add h2
    rw [Finset.sum_range_succ]
    refine this.congr_fun (fun n => ?_)
    push_cast; ring_nf

theorem sum_range_inv_le {x : ℝ} (hx : 0 < x) (m : ℕ) :
    ∑ j ∈ Finset.range (m + 1), 1 / (x + j) ≤ 1 / x + (1 + Real.log m) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, add_zero]
  have h1 : ∑ j ∈ Finset.range m, 1 / (x + ((j + 1 : ℕ) : ℝ)) ≤ ∑ j ∈ Finset.range m, (1 / ((j : ℝ) + 1)) :=
    Finset.sum_le_sum (fun j _ => one_div_le_one_div_of_le (by positivity) (by push_cast; linarith))
  have h2 : ∑ j ∈ Finset.range m, (1 / ((j : ℝ) + 1)) = (harmonic m : ℝ) := by
    rw [harmonic]; push_cast; simp only [one_div]
  have h3 := harmonic_le_one_add_log m
  linarith

end Bach

namespace Bach

open GRHMiller

/-- Shorthands for the narrow test function. -/
def kk (a u : ℝ) : ℝ := (weilTest (Narrow.testFnN a) (Narrow.testFnN a) u).re
def Acoef (a : ℝ) : ℝ := Real.exp (a - 1 / 64) / 2
def Gcoef (a : ℝ) : ℝ := Real.sinh a - Acoef a + 1 / 2 + 1 / 64

theorem kk_neg (a u : ℝ) : kk a (-u) = kk a u := by
  unfold kk; rw [weilTest_self_neg, Complex.conj_re]

theorem kk_abs (a u : ℝ) : kk a |u| = kk a u := by
  rcases le_or_gt 0 u with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, kk_neg]

/-- `k0 − k(v) ≤ A(1 − e^{−v/2}) + G + min(v/2, a)` for `v ≥ 0`. -/
theorem kk_bound_far {a v : ℝ} (ha : 1 ≤ a) (hv : 0 ≤ v) :
    kk a 0 - kk a v ≤ Acoef a * (1 - Real.exp (-(v / 2))) + Gcoef a + min (v / 2) a := by
  have hk0 : kk a 0 ≤ Real.sinh a + a := Narrow.weilTest_testFnN_zero_le (by linarith)
  set b := a - 1 / 64 with hb
  have hA : Acoef a = Real.exp b / 2 := rfl
  unfold Gcoef
  rw [hA]
  rcases le_or_gt v (2 * b) with hvb | hvb
  · have hL := re_weilTest_testFnN_ge_plateau (a := a) hv hvb
    change Real.sinh (b - v / 2) + (b - v / 2) * Real.cosh (v / 2) ≤ kk a v at hL
    have hsinh : Real.sinh (b - v / 2) = Real.exp b / 2 * Real.exp (-(v / 2))
        - Real.exp (-b) / 2 * Real.exp (v / 2) := by
      rw [Real.sinh_eq, show b - v / 2 = b + -(v / 2) by ring, show -(b + -(v / 2)) = -b + v / 2 by ring,
        Real.exp_add, Real.exp_add]; ring
    have he : Real.exp (-b) * Real.exp (v / 2) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
    have hc1 : 1 ≤ Real.cosh (v / 2) := Real.one_le_cosh _
    have hbv : 0 ≤ b - v / 2 := by linarith
    have hmin : a - (b - v / 2) * Real.cosh (v / 2) ≤ 1 / 64 + min (v / 2) a := by
      rcases le_total (v / 2) a with h | h
      · rw [min_eq_left h]; nlinarith [mul_le_mul_of_nonneg_left hc1 hbv]
      · rw [min_eq_right h]; nlinarith [mul_nonneg hbv (le_trans zero_le_one hc1)]
    nlinarith [hsinh, he, hmin, hL, hk0]
  · have hk := Narrow.weilTest_testFnN_re_nonneg a v
    change 0 ≤ kk a v at hk
    have he : Real.exp b * Real.exp (-(v / 2)) ≤ 1 := by
      rw [← Real.exp_add]; exact Real.exp_le_one_iff.mpr (by linarith)
    have hmin : a - 1 / 64 ≤ min (v / 2) a := le_min (by linarith) (by linarith)
    nlinarith [he, hmin, hk, hk0]

/-- The combined pointwise majorant `φ`. -/
theorem kk_bound_phi {a u : ℝ} (ha : 1 ≤ a) {m : ℕ}
    (hm : 3 * (Real.exp a + 1) ≤ 2 * m * Gcoef a) :
    kk a 0 - kk a u ≤ Acoef a * (1 - Real.exp (-(1 / 2 * |u|)))
      + a / (1 - Real.exp (-(1 / 4))) * (1 - Real.exp (-(1 / (8 * a) * |u|)))
      + Gcoef a / (1 - Real.exp (-3)) * (1 - Real.exp (-((2 * m) * |u|))) := by
  set v := |u| with hvdef
  have hv : 0 ≤ v := abs_nonneg u
  rw [← kk_abs a u]
  have ha0 : 0 < a := by linarith
  -- Lipschitz
  have hC : Real.cosh (a / 2) * (2 * Real.sinh (a / 2) + 2 * Real.cosh (a / 2)) = Real.exp a + 1 := by
    have h1 : Real.sinh a = 2 * Real.sinh (a / 2) * Real.cosh (a / 2) := by
      rw [← Real.sinh_two_mul]; ring_nf
    have h2 : Real.cosh a = 2 * Real.cosh (a / 2) ^ 2 - 1 := by
      have e := Real.cosh_two_mul (a / 2)
      rw [show 2 * (a / 2) = a by ring] at e
      have := Real.cosh_sq_sub_sinh_sq (a / 2)
      linarith
    rw [← Real.cosh_add_sinh a]; nlinarith [h1, h2]
  have hlip := re_k_zero_sub_le ha v
  rw [hC, abs_of_nonneg hv] at hlip
  change kk a 0 - kk a v ≤ (Real.exp a + 1) * v at hlip
  have hfar := kk_bound_far ha hv
  have hG0 : 0 ≤ Gcoef a := by
    unfold Gcoef Acoef
    have : Real.exp (a - 1 / 64) ≤ Real.exp a := Real.exp_le_exp.mpr (by linarith)
    have : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.sinh_eq]; nlinarith
  have hA0 : 0 ≤ Acoef a * (1 - Real.exp (-(v / 2))) := by
    unfold Acoef
    have : Real.exp (-(v / 2)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have := Real.exp_pos (a - 1 / 64); nlinarith
  have hcomb : kk a 0 - kk a v ≤ Acoef a * (1 - Real.exp (-(v / 2))) + min (v / 2) a
      + min ((Real.exp a + 1) * v) (Gcoef a) := by
    rcases le_total ((Real.exp a + 1) * v) (Gcoef a) with h | h
    · rw [min_eq_left h]
      have : 0 ≤ min (v / 2) a := le_min (by linarith) ha0.le
      linarith
    · rw [min_eq_right h]; linarith
  -- dominate the two `min` terms
  have hd1 : min (v / 2) a ≤ a / (1 - Real.exp (-(1 / 4))) * (1 - Real.exp (-(1 / (8 * a) * v))) := by
    set x := 1 / (8 * a) * v with hx
    have h := min_le_one_sub_exp (x := x) (t := 1 / 4) (by positivity) (by norm_num)
    have hpos : 0 < 1 - Real.exp (-(1 / 4)) := by
      rw [sub_pos]; exact Real.exp_lt_one_iff.mpr (by norm_num)
    have hxt : x / (1 / 4) = v / 2 / a := by rw [hx]; field_simp; ring
    have hmin : min (v / 2) a = a * min (x / (1 / 4)) 1 := by
      rw [hxt]
      rcases le_total (v / 2) a with h1 | h1
      · rw [min_eq_left h1, min_eq_left ((div_le_one ha0).mpr h1)]; field_simp
      · rw [min_eq_right h1, min_eq_right ((one_le_div ha0).mpr h1), mul_one]
    calc min (v / 2) a = a * min (x / (1 / 4)) 1 := hmin
      _ ≤ a * ((1 - Real.exp (-x)) / (1 - Real.exp (-(1 / 4)))) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ hpos).mpr h) ha0.le
      _ = a / (1 - Real.exp (-(1 / 4))) * (1 - Real.exp (-x)) := by ring
  have hd2 : min ((Real.exp a + 1) * v) (Gcoef a)
      ≤ Gcoef a / (1 - Real.exp (-3)) * (1 - Real.exp (-((2 * m) * v))) := by
    set x := (2 * (m : ℝ)) * v with hx
    have h := min_le_one_sub_exp (x := x) (t := 3) (by positivity) (by norm_num)
    have hpos : 0 < 1 - Real.exp (-3) := by
      rw [sub_pos]; exact Real.exp_lt_one_iff.mpr (by norm_num)
    have hle : min ((Real.exp a + 1) * v) (Gcoef a) ≤ Gcoef a * min (x / 3) 1 := by
      rcases le_total (x / 3) 1 with h1 | h1
      · rw [min_eq_left h1]
        refine (min_le_left _ _).trans ?_
        rw [hx]
        nlinarith [mul_le_mul_of_nonneg_right hm hv]
      · rw [min_eq_right h1, mul_one]; exact min_le_right _ _
    calc min ((Real.exp a + 1) * v) (Gcoef a) ≤ Gcoef a * min (x / 3) 1 := hle
      _ ≤ Gcoef a * ((1 - Real.exp (-x)) / (1 - Real.exp (-3))) :=
          mul_le_mul_of_nonneg_left ((le_div_iff₀ hpos).mpr h) hG0
      _ = Gcoef a / (1 - Real.exp (-3)) * (1 - Real.exp (-x)) := by ring
  have e1 : Real.exp (-(v / 2)) = Real.exp (-(1 / 2 * v)) := by ring_nf
  rw [e1] at hcomb
  linarith

end Bach

namespace Bach

open GRHMiller

theorem physTerm_eq_integral {a : ℝ} {w : ℝ} (hw : 0 < w) (n : ℕ) :
    physTerm (Narrow.testFnN a) w n
      = ∫ u : ℝ, (kk a 0 - kk a u) * Real.exp (-((2 * (n + w)) * |u|)) := by
  have hl : 0 < 2 * ((n : ℝ) + w) := by positivity
  have hkI : Integrable (fun u : ℝ => kk a u * Real.exp (-((2 * (n + w)) * |u|))) := by
    obtain ⟨hkc, hki, -⟩ := kprops (Narrow.contDiff_testFnN a) (Narrow.hasCompactSupport_testFnN a)
    refine (hki.re.mul_bdd (c := 1) ((integrable_exp_abs hl).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun u => ?_))
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg u])
  simp_rw [sub_mul]
  rw [integral_sub ((integrable_exp_abs hl).const_mul _) hkI, integral_const_mul,
    integral_exp_abs hl, physTerm]
  unfold kk
  field_simp

theorem integral_phi_mul_exp {a w : ℝ} (ha : 0 < a) (hw : 0 < w) (n m : ℕ) (cA c2 c3 : ℝ) :
    ∫ u : ℝ, (cA * (1 - Real.exp (-(1 / 2 * |u|))) + c2 * (1 - Real.exp (-(1 / (8 * a) * |u|)))
        + c3 * (1 - Real.exp (-((2 * m) * |u|)))) * Real.exp (-((2 * (n + w)) * |u|))
      = cA * (1 / (n + w) - 1 / (n + w + 1 / 4))
        + c2 * (1 / (n + w) - 1 / (n + w + 1 / (16 * a)))
        + c3 * (1 / (n + w) - 1 / (n + w + m)) := by
  have hl : 0 < 2 * ((n : ℝ) + w) := by positivity
  have I1 := integral_one_sub_exp_mul_exp hl (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  have I2 := integral_one_sub_exp_mul_exp hl (show (0 : ℝ) ≤ 1 / (8 * a) by positivity)
  have I3 := integral_one_sub_exp_mul_exp hl (show (0 : ℝ) ≤ 2 * m by positivity)
  have hint : ∀ β : ℝ, 0 ≤ β → Integrable (fun u : ℝ =>
      (1 - Real.exp (-(β * |u|))) * Real.exp (-((2 * (n + w)) * |u|))) := by
    intro β hβ
    refine ((integrable_exp_abs hl).sub (integrable_exp_abs (show 0 < 2 * ((n : ℝ) + w) + β by linarith))).congr
      (Filter.Eventually.of_forall fun u => ?_)
    simp only [Pi.sub_apply]; rw [sub_mul, one_mul, ← Real.exp_add]; congr 2; ring
  have e : ∀ u : ℝ, (cA * (1 - Real.exp (-(1 / 2 * |u|))) + c2 * (1 - Real.exp (-(1 / (8 * a) * |u|)))
        + c3 * (1 - Real.exp (-((2 * m) * |u|)))) * Real.exp (-((2 * (n + w)) * |u|))
      = cA * ((1 - Real.exp (-(1 / 2 * |u|))) * Real.exp (-((2 * (n + w)) * |u|)))
        + c2 * ((1 - Real.exp (-(1 / (8 * a) * |u|))) * Real.exp (-((2 * (n + w)) * |u|)))
        + c3 * ((1 - Real.exp (-((2 * m) * |u|))) * Real.exp (-((2 * (n + w)) * |u|))) := fun u => by ring
  simp_rw [e]
  set X : ℝ → ℝ := fun u => (1 - Real.exp (-(1 / 2 * |u|))) * Real.exp (-((2 * (n + w)) * |u|))
  set Y : ℝ → ℝ := fun u => (1 - Real.exp (-(1 / (8 * a) * |u|))) * Real.exp (-((2 * (n + w)) * |u|))
  set Z : ℝ → ℝ := fun u => (1 - Real.exp (-((2 * m) * |u|))) * Real.exp (-((2 * (n + w)) * |u|))
  have iX : Integrable X := hint _ (by norm_num)
  have iY : Integrable Y := hint _ (by positivity)
  have iZ : Integrable Z := hint _ (by positivity)
  have iXY : Integrable (fun u => cA * X u + c2 * Y u) := (iX.const_mul cA).add (iY.const_mul c2)
  have hnw : 0 < (n : ℝ) + w := by positivity
  calc ∫ u, cA * X u + c2 * Y u + c3 * Z u
      = (∫ u, cA * X u + c2 * Y u) + ∫ u, c3 * Z u := integral_add iXY (iZ.const_mul c3)
    _ = ((∫ u, cA * X u) + ∫ u, c2 * Y u) + ∫ u, c3 * Z u := by
        rw [integral_add (iX.const_mul cA) (iY.const_mul c2)]
    _ = _ := by
        rw [integral_const_mul, integral_const_mul, integral_const_mul]
        simp only [X, Y, Z]
        rw [I1, I2, I3]
        field_simp
        ring

end Bach

namespace Bach

open GRHMiller

/-- The main-term sum for `w = 1/4 + κ/2` and the sign of `ψ(w + 1/4)`. -/
theorem digamma_pair {κ : ℕ} (hκ : κ ≤ 1) :
    HasSum (fun n : ℕ => 1 / ((n : ℝ) + (1 / 4 + κ / 2)) - 1 / ((n : ℝ) + (1 / 4 + κ / 2) + 1 / 4))
      ((Complex.digamma ((1 / 4 + κ / 2 + 1 / 4 : ℝ) : ℂ)).re
        - (Complex.digamma ((1 / 4 + κ / 2 : ℝ) : ℂ)).re)
    ∧ (Complex.digamma ((1 / 4 + κ / 2 + 1 / 4 : ℝ) : ℂ)).re ≤ 0 := by
  have hγ := Real.one_half_lt_eulerMascheroniConstant
  interval_cases κ
  · have hw : ((1 / 4 + ((0 : ℕ) : ℝ) / 2 : ℝ) : ℂ) ∈ Complex.integerComplement := by
      simpa using quarter_mem (m := 1) (by norm_num)
    have hv : ((1 / 4 + ((0 : ℕ) : ℝ) / 2 + 1 / 4 : ℝ) : ℂ) ∈ Complex.integerComplement := by
      convert half_mem using 2; push_cast; ring
    have h1 := hasSum_inv_sub_inv_one_real hw (by norm_num)
    have h2 := hasSum_inv_sub_inv_one_real hv (by norm_num)
    refine ⟨(h1.sub h2).congr_fun (fun n => ?_) |>.trans_eq ?_ |> id, ?_⟩
    · ring_nf
    · ring
    · have : ((1 / 4 + ((0 : ℕ) : ℝ) / 2 + 1 / 4 : ℝ) : ℂ) = 1 / 2 := by push_cast; ring
      rw [this, Complex.digamma_one_half]
      simp only [Complex.sub_re, Complex.mul_re, Complex.neg_re, Complex.ofReal_re]
      have hl := Real.log_pos (show (1 : ℝ) < 2 by norm_num)
      norm_num [Complex.log_re] at *
      nlinarith
  · have hw : ((1 / 4 + ((1 : ℕ) : ℝ) / 2 : ℝ) : ℂ) ∈ Complex.integerComplement := by
      convert quarter_mem (m := 3) (by norm_num) using 2; push_cast; ring
    have h1 := hasSum_inv_sub_inv_one_real hw (by norm_num)
    have h2 := hasSum_inv_sub_inv_one_at_one
    have e1 : (1 / 4 + ((1 : ℕ) : ℝ) / 2 + 1 / 4 : ℝ) = 1 := by push_cast; ring
    refine ⟨?_, ?_⟩
    · rw [e1]
      refine (h1.sub h2).congr_fun (fun n => ?_) |>.trans_eq ?_ |> id
      · push_cast; ring_nf
      · ring
    · rw [e1]; simp [Complex.digamma_one]; linarith

end Bach

namespace Bach

open GRHMiller

set_option maxHeartbeats 1000000 in
/-- **Explicit bound for the Gamma term** for the narrow test function. -/
theorem gamma_arch_le {a : ℝ} (ha : 1 ≤ a) {κ : ℕ} (hκ : κ ≤ 1) {m : ℕ}
    (hm : 3 * (Real.exp a + 1) ≤ 2 * m * Gcoef a) :
    (1 / (2 * π)) * ∫ r : ℝ, ‖paperFT (Narrow.testFnN a) (r : ℂ)‖ ^ 2
        * (Complex.digamma (1 / 4 + (κ : ℂ) / 2 + I * r / 2)).re
      ≤ Acoef a * (Complex.digamma ((1 / 4 + κ / 2 + 1 / 4 : ℝ) : ℂ)).re
        + 1 / (16 * (1 - Real.exp (-(1 / 4)))) * (1 / (1 / 4 + κ / 2) ^ 2 + 1 / (1 / 4 + κ / 2))
        + Gcoef a / (1 - Real.exp (-3)) * ∑ j ∈ Finset.range m, 1 / ((1 / 4 + (κ : ℝ) / 2) + (j : ℝ)) := by
  set w : ℝ := 1 / 4 + κ / 2 with hwdef
  have hκ' : (κ : ℝ) ≤ 1 := by exact_mod_cast hκ
  have hw0 : 0 < w := by positivity
  have hw1 : w ≤ 1 := by rw [hwdef]; linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨hsum, heq⟩ := gamma_physical (Narrow.contDiff_testFnN a)
    (Narrow.hasCompactSupport_testFnN a) hκ
  rw [heq]
  obtain ⟨hd1, hψ⟩ := digamma_pair hκ
  set c2 := a / (1 - Real.exp (-(1 / 4))) with hc2
  set c3 := Gcoef a / (1 - Real.exp (-3)) with hc3
  have hpos4 : 0 < 1 - Real.exp (-(1 / 4)) := by
    rw [sub_pos]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hpos3 : 0 < 1 - Real.exp (-3) := by
    rw [sub_pos]; exact Real.exp_lt_one_iff.mpr (by norm_num)
  have hG0 : 0 ≤ Gcoef a := by
    unfold Gcoef Acoef
    have : Real.exp (a - 1 / 64) ≤ Real.exp a := Real.exp_le_exp.mpr (by linarith)
    have : Real.exp (-a) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    rw [Real.sinh_eq]; nlinarith
  have hc20 : 0 ≤ c2 := div_nonneg ha0.le hpos4.le
  have hc30 : 0 ≤ c3 := div_nonneg hG0 hpos3.le
  set b : ℕ → ℝ := fun n => Acoef a * (1 / ((n : ℝ) + w) - 1 / ((n : ℝ) + w + 1 / 4))
      + c2 * (1 / (16 * a) * sqMaj w n) + c3 * (1 / ((n : ℝ) + w) - 1 / ((n : ℝ) + w + m)) with hb
  -- termwise bound
  have hterm : ∀ n, physTerm (Narrow.testFnN a) w n ≤ b n := by
    intro n
    have hnw : 0 < (n : ℝ) + w := by positivity
    have hl : 0 < 2 * ((n : ℝ) + w) := by positivity
    rw [physTerm_eq_integral hw0 n]
    have hphiI : Integrable (fun u : ℝ => (Acoef a * (1 - Real.exp (-(1 / 2 * |u|)))
        + c2 * (1 - Real.exp (-(1 / (8 * a) * |u|))) + c3 * (1 - Real.exp (-((2 * m) * |u|))))
        * Real.exp (-((2 * (n + w)) * |u|))) := by
      refine (integrable_exp_abs hl).bdd_mul (c := |Acoef a| + |c2| + |c3|) ?_ ?_
      · exact (by fun_prop : Continuous fun u : ℝ => Acoef a * (1 - Real.exp (-(1 / 2 * |u|)))
          + c2 * (1 - Real.exp (-(1 / (8 * a) * |u|))) + c3 * (1 - Real.exp (-((2 * m) * |u|))))
          |>.aestronglyMeasurable
      · refine Filter.Eventually.of_forall fun u => ?_
        have e1 : |1 - Real.exp (-(1 / 2 * |u|))| ≤ 1 := by
          rw [abs_le]; constructor <;> [nlinarith [Real.exp_pos (-(1 / 2 * |u|)),
            Real.exp_le_one_iff.mpr (show -(1 / 2 * |u|) ≤ 0 by nlinarith [abs_nonneg u])];
            nlinarith [Real.exp_pos (-(1 / 2 * |u|))]]
        have e2 : |1 - Real.exp (-(1 / (8 * a) * |u|))| ≤ 1 := by
          have : -(1 / (8 * a) * |u|) ≤ 0 := by
            have : 0 ≤ 1 / (8 * a) * |u| := by positivity
            linarith
          rw [abs_le]; constructor <;> [nlinarith [Real.exp_pos (-(1 / (8 * a) * |u|)),
            Real.exp_le_one_iff.mpr this]; nlinarith [Real.exp_pos (-(1 / (8 * a) * |u|))]]
        have e3 : |1 - Real.exp (-((2 * m) * |u|))| ≤ 1 := by
          have : -((2 * (m : ℝ)) * |u|) ≤ 0 := by
            have : 0 ≤ (2 * (m : ℝ)) * |u| := by positivity
            linarith
          rw [abs_le]; constructor <;> [nlinarith [Real.exp_pos (-((2 * m) * |u|)),
            Real.exp_le_one_iff.mpr this]; nlinarith [Real.exp_pos (-((2 * m) * |u|))]]
        rw [Real.norm_eq_abs]
        calc |Acoef a * (1 - Real.exp (-(1 / 2 * |u|))) + c2 * (1 - Real.exp (-(1 / (8 * a) * |u|)))
              + c3 * (1 - Real.exp (-((2 * m) * |u|)))|
            ≤ |Acoef a| * |1 - Real.exp (-(1 / 2 * |u|))| + |c2| * |1 - Real.exp (-(1 / (8 * a) * |u|))|
              + |c3| * |1 - Real.exp (-((2 * m) * |u|))| := by
              rw [← abs_mul, ← abs_mul, ← abs_mul]
              exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
          _ ≤ |Acoef a| * 1 + |c2| * 1 + |c3| * 1 := by gcongr
          _ = |Acoef a| + |c2| + |c3| := by ring
    have hkI : Integrable (fun u : ℝ => (kk a 0 - kk a u) * Real.exp (-((2 * (n + w)) * |u|))) := by
      obtain ⟨hkc, hki, -⟩ := kprops (Narrow.contDiff_testFnN a) (Narrow.hasCompactSupport_testFnN a)
      have h1 := (integrable_exp_abs hl).const_mul (kk a 0)
      have h2 : Integrable (fun u : ℝ => kk a u * Real.exp (-((2 * (n + w)) * |u|))) :=
        hki.re.mul_bdd (c := 1) (integrable_exp_abs hl).aestronglyMeasurable
          (Filter.Eventually.of_forall fun u => by
            rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
            exact Real.exp_le_one_iff.mpr (by nlinarith [abs_nonneg u]))
      exact (h1.sub h2).congr (Filter.Eventually.of_forall fun u => by simp only [Pi.sub_apply]; ring)
    have hmono := integral_mono hkI hphiI (fun u => mul_le_mul_of_nonneg_right
      (kk_bound_phi ha hm) (Real.exp_pos _).le)
    rw [integral_phi_mul_exp ha0 hw0 n m] at hmono
    refine hmono.trans ?_
    simp only [hb]
    have hd2 : 1 / ((n : ℝ) + w) - 1 / ((n : ℝ) + w + 1 / (16 * a)) ≤ 1 / (16 * a) * sqMaj w n := by
      have hδ : 0 < 1 / (16 * a) := by positivity
      have h := inv_sq_le_sqMaj hw0 hw1 n
      have step : 1 / ((n : ℝ) + w) - 1 / ((n : ℝ) + w + 1 / (16 * a))
          ≤ 1 / (16 * a) * (1 / ((n : ℝ) + w) ^ 2) := by
        set x := (n : ℝ) + w
        set δ := 1 / (16 * a)
        have e : 1 / x - 1 / (x + δ) = δ / (x * (x + δ)) := by field_simp; ring
        rw [e, show δ * (1 / x ^ 2) = δ / x ^ 2 by ring]
        exact div_le_div_of_nonneg_left hδ.le (by positivity) (by nlinarith)
      exact step.trans (mul_le_mul_of_nonneg_left h hδ.le)
    nlinarith [mul_le_mul_of_nonneg_left hd2 hc20]
  -- sum of the majorant
  have hbsum : HasSum b (Acoef a * ((Complex.digamma ((1 / 4 + κ / 2 + 1 / 4 : ℝ) : ℂ)).re
        - (Complex.digamma ((1 / 4 + κ / 2 : ℝ) : ℂ)).re)
      + c2 * (1 / (16 * a) * (1 / w ^ 2 + 1 / w)) + c3 * ∑ j ∈ Finset.range m, 1 / (w + j)) := by
    refine ((hd1.mul_left (Acoef a)).add (((hasSum_sqMaj hw0).mul_left (1 / (16 * a))).mul_left c2)).add
      ((hasSum_shift_telescope hw0 m).mul_left c3) |>.congr_fun (fun n => ?_)
    simp only [hb, hwdef]
  have hle := hasSum_le hterm hsum.hasSum hbsum
  -- sign facts
  have hA0 : 0 ≤ Acoef a := by unfold Acoef; positivity
  have hk0A : Acoef a ≤ kk a 0 := by
    have h := re_weilTest_testFnN_ge_plateau (a := a) (u := 0) le_rfl (by linarith)
    change _ ≤ kk a 0 at h
    simp only [zero_div, sub_zero, Real.cosh_zero, mul_one] at h
    unfold Acoef
    have hs : Real.sinh (a - 1 / 64) = Real.exp (a - 1 / 64) / 2 - Real.exp (-(a - 1 / 64)) / 2 := by
      rw [Real.sinh_eq]; ring
    have : Real.exp (-(a - 1 / 64)) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    linarith
  have hd1nn : 0 ≤ (Complex.digamma ((1 / 4 + κ / 2 + 1 / 4 : ℝ) : ℂ)).re
      - (Complex.digamma ((1 / 4 + κ / 2 : ℝ) : ℂ)).re := by
    refine hd1.nonneg (fun n => ?_)
    have h0 : 0 < (n : ℝ) + (1 / 4 + κ / 2) := by positivity
    rw [sub_nonneg]; exact one_div_le_one_div_of_le h0 (by linarith)
  have hc2e : c2 * (1 / (16 * a) * (1 / w ^ 2 + 1 / w))
      = 1 / (16 * (1 - Real.exp (-(1 / 4)))) * (1 / w ^ 2 + 1 / w) := by
    rw [hc2]; field_simp
  change kk a 0 * _ + _ ≤ _
  have hψw : (Complex.digamma ((1 / 4 + κ / 2 : ℝ) : ℂ)).re ≤ 0 := by linarith
  have hprod : (kk a 0 - Acoef a) * (Complex.digamma ((1 / 4 + κ / 2 : ℝ) : ℂ)).re ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) hψw
  rw [hc2e] at hle
  simp only [hwdef] at hle ⊢
  nlinarith [hle, hprod]

end Bach
