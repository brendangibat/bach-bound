/-
Portions adapted from Zeta23 (Copyright (c) 2026 Anthropic, PBC) and GRHMiller.
SPDX-License-Identifier: Apache-2.0
See LICENSE and NOTICE.md for source revisions and modifications.
-/
module

public import Mathlib

/-!
Conditional Bach bounds with explicit analytic hypotheses.
Four former TODO leaves are proved; three analytic interfaces are named hypothesis
structures, never new axioms. Imports/ExplicitFormula.lean and Imports/Bounds.lean
discharge EF and the prime interface under imported GRH. Imports/GRH.lean also
connects a proved upstream GRH; Imports/UnitLarge.lean and the finite certificates
discharge the unit-only constant-3 input for every modulus q ≥ 2.
-/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators
set_option autoImplicit false

namespace BachBound

/-- Only primitive Dirichlet characters are needed by the explicit formula. -/
def PrimitiveGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive →
    ∀ s : ℂ, 0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

/-- The stronger interface exported by GRHMiller.Hypothesis. -/
def AllCharacterGRH : Prop :=
  ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (s : ℂ),
    0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2

theorem primitiveGRH_of_all (h : AllCharacterGRH) : PrimitiveGRH :=
  fun q _ χ _ s h0 h1 hz => h q χ s h0 h1 hz

/-- Natural logarithm; real, strict cutoff, with no implicit rounding. -/
def cutoff (C : ℝ) (q : ℕ) : ℝ := C * Real.log (q : ℝ) ^ 2

theorem cutoff_pos {C : ℝ} {q : ℕ} (hC : 0 < C) (hq : 1 < q) :
    0 < cutoff C q := by
  have hlog : 0 < Real.log (q : ℝ) := Real.log_pos (by exact_mod_cast hq)
  exact mul_pos hC (sq_pos_of_pos hlog)

theorem cutoff_mono_constant {C D : ℝ} (hCD : C ≤ D) (q : ℕ) :
    cutoff C q ≤ cutoff D q :=
  mul_le_mul_of_nonneg_right hCD (sq_nonneg _)

theorem cutoff_mono_modulus {C : ℝ} {c q : ℕ}
    (hC : 0 ≤ C) (hc : 1 ≤ c) (hcq : c ≤ q) : cutoff C c ≤ cutoff C q := by
  have h0 : 0 ≤ Real.log (c : ℝ) := Real.log_nonneg (by exact_mod_cast hc)
  have hle : Real.log (c : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < c)) (by exact_mod_cast hcq)
  exact mul_le_mul_of_nonneg_left (by nlinarith) hC

/-- Membership uses an actual unit, so zero/nonunits cannot witness escape. -/
def InSubgroup {q : ℕ} (H : Subgroup (ZMod q)ˣ) (n : ℕ) : Prop :=
  ∃ u : (ZMod q)ˣ, (u : ZMod q) = (n : ZMod q) ∧ u ∈ H

theorem inSubgroup_one {q : ℕ} (H : Subgroup (ZMod q)ˣ) : InSubgroup H 1 :=
  ⟨1, by simp, H.one_mem⟩

theorem not_inSubgroup_of_character {q n : ℕ} (H : Subgroup (ZMod q)ˣ)
    (χ : DirichletCharacter ℂ q) (hH : ∀ u ∈ H, χ (u : ZMod q) = 1)
    (hn : χ (n : ZMod q) ≠ 1) : ¬ InSubgroup H n := by
  rintro ⟨u, hu, hmem⟩
  exact hn (hu ▸ hH u hmem)

/-- Every non-residue is at least 2; excludes the artificial witnesses 0 and 1. -/
theorem two_le_of_nonresidue {p n : ℕ} (hn : ¬ IsSquare (n : ZMod p)) : 2 ≤ n := by
  by_contra h
  have : n = 0 ∨ n = 1 := by omega
  rcases this with rfl | rfl <;> simp at hn

/-- The exceptional prime really has no quadratic non-residues. -/
theorem all_squares_mod_two (a : ZMod 2) : IsSquare a := by
  exact FiniteField.isSquare_of_char_two (ringChar.eq (ZMod 2) 2) a

/-- A reusable least-witness wrapper; no analytic input or hidden cutoff assumption. -/
theorem least_of_bounded_witness (P : ℕ → Prop) (B : ℝ)
    (h : ∃ n, P n ∧ (n : ℝ) < B) :
    ∃ n, P n ∧ (n : ℝ) < B ∧ ∀ m, P m → n ≤ m := by
  classical
  have hex : ∃ n, P n := by obtain ⟨n, hn, _⟩ := h; exact ⟨n, hn⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_, fun m hm => Nat.find_min' hex hm⟩
  obtain ⟨n, hn, hB⟩ := h
  exact lt_of_le_of_lt (by exact_mod_cast Nat.find_min' hex hn) hB

/-! ## Explicit formula with a specified Fourier normalization and multiplicities -/

abbrev NontrivialZero {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :=
  {ρ : ℂ // χ.LFunction ρ = 0 ∧ 0 < ρ.re ∧ ρ.re < 1}

def zeroMultiplicity {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (ρ : NontrivialZero χ) : ℕ := analyticOrderNatAt χ.LFunction (ρ : ℂ)

/-- Matches Zeta23's positive-exponent `paperFT`, not Mathlib's 2π normalization. -/
def fourier (k : ℝ → ℂ) (z : ℂ) : ℂ :=
  ∫ u : ℝ, k u * Complex.exp (Complex.I * z * (u : ℂ))

def ordinate (ρ : ℂ) : ℂ := (ρ - 1 / 2) / Complex.I

theorem ordinate_eq_im {ρ : ℂ} (hρ : ρ.re = 1 / 2) :
    ordinate ρ = (ρ.im : ℂ) := by
  apply Complex.ext <;> simp [ordinate, hρ]

def autocorrelation (f : ℝ → ℂ) (u : ℝ) : ℂ :=
  ∫ t : ℝ, f t * (starRingEnd ℂ) (f (t - u))

structure TestFunction where
  toFun : ℝ → ℂ
  smooth : ContDiff ℝ 2 toFun
  compact : HasCompactSupport toFun

def parity {q : ℕ} (χ : DirichletCharacter ℂ q) : ℕ :=
  if χ (-1) = -1 then 1 else 0

def primeSide {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℝ → ℂ) : ℂ :=
  ∑' n : ℕ, ((ArithmeticFunction.vonMangoldt n / Real.sqrt n : ℝ) : ℂ) *
    (χ (n : ZMod q) * k (Real.log n) +
      (starRingEnd ℂ) (χ (n : ZMod q)) * k (-Real.log n))

def gammaSide {q : ℕ} (χ : DirichletCharacter ℂ q) (k : ℝ → ℂ) : ℂ :=
  (1 / (2 * Real.pi) : ℂ) * ∫ r : ℝ, fourier k (r : ℂ) *
    (((Complex.digamma (1 / 4 + (parity χ : ℂ) / 2 + Complex.I * r / 2)).re +
      Real.log ((q : ℝ) / Real.pi) : ℝ) : ℂ)

def zeroTerm {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (k : ℝ → ℂ)
    (ρ : NontrivialZero χ) : ℂ :=
  (zeroMultiplicity χ ρ : ℂ) * fourier k (ordinate (ρ : ℂ))

/-- EF interface, including absolute convergence and the exact normalization.
Imports/ExplicitFormula.lean supplies a proof from Zeta23, without a global axiom.
No pole term: the conductor is > 1 and the character is primitive. -/
structure ExplicitFormulaHypothesis : Prop where
  formula : ∀ {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q),
    1 < q → χ.IsPrimitive → ∀ k : TestFunction,
    Summable (zeroTerm χ k.toFun) ∧
      (∑' ρ, zeroTerm χ k.toFun ρ) = -primeSide χ k.toFun + gammaSide χ k.toFun

theorem explicit_formula (hEF : ExplicitFormulaHypothesis)
    {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hq : 1 < q) (hχ : χ.IsPrimitive) (k : TestFunction) :
    Summable (zeroTerm χ k.toFun) ∧
      (∑' ρ, zeroTerm χ k.toFun ρ) = -primeSide χ k.toFun + gammaSide χ k.toFun := by
  exact hEF.formula χ hq hχ k

/-- Reflection and conjugation used in the autocorrelation convolution. -/
def reflected (f : ℝ → ℂ) (u : ℝ) : ℂ := (starRingEnd ℂ) (f (-u))

theorem continuous_reflected {f : ℝ → ℂ} (hf : Continuous f) :
    Continuous (reflected f) :=
  Complex.continuous_conj.comp (hf.comp continuous_neg)

theorem compact_reflected {f : ℝ → ℂ} (hf : HasCompactSupport f) :
    HasCompactSupport (reflected f) :=
  (hf.comp_homeomorph (Homeomorph.neg ℝ)).comp_left (map_zero (starRingEnd ℂ))

open scoped Convolution FourierTransform in
theorem autocorrelation_eq_convolution (f : ℝ → ℂ) :
    autocorrelation f = f ⋆[ContinuousLinearMap.mul ℝ ℂ] reflected f := by
  funext u
  simp only [autocorrelation, convolution_def, ContinuousLinearMap.mul_apply',
    reflected, neg_sub]

/-- C² regularity and compact support follow from Mathlib's convolution calculus. -/
theorem autocorrelation_regular (f : TestFunction) :
    ContDiff ℝ 2 (autocorrelation f.toFun) ∧ HasCompactSupport (autocorrelation f.toFun) := by
  rw [autocorrelation_eq_convolution]
  exact ⟨f.compact.contDiff_convolution_left (L := ContinuousLinearMap.mul ℝ ℂ)
    f.smooth (continuous_reflected f.smooth.continuous).locallyIntegrable,
    f.compact.convolution _ (compact_reflected f.compact)⟩

open scoped FourierTransform in
/-- Dictionary from the positive-exponent convention to Mathlib's Fourier transform. -/
theorem fourier_eq_mathlib (f : ℝ → ℂ) (r : ℝ) :
    fourier f (r : ℂ) = 𝓕 f (-r / (2 * Real.pi)) := by
  rw [Real.fourier_real_eq_integral_exp_smul]
  unfold fourier
  congr 1 with u
  rw [smul_eq_mul, mul_comm (f u)]
  congr 1
  congr 1
  push_cast
  field_simp

/-- Reflection-conjugation identity, including complex Fourier arguments. -/
theorem fourier_reflected (f : ℝ → ℂ) (z : ℂ) :
    fourier (reflected f) z =
      (starRingEnd ℂ) (fourier f ((starRingEnd ℂ) z)) := by
  unfold fourier reflected
  rw [← integral_conj, ← integral_neg_eq_self]
  apply integral_congr_ae
  filter_upwards [] with u
  simp only [map_mul, ← Complex.exp_conj, Complex.conj_conj, Complex.conj_I,
    Complex.conj_ofReal, Complex.ofReal_neg, neg_neg]
  ring_nf

open scoped FourierTransform Convolution in
/-- The convolution theorem in the positive-exponent Fourier convention. -/
theorem fourier_autocorrelation (f : TestFunction) (r : ℝ) :
    fourier (autocorrelation f.toFun) (r : ℂ) =
      ((‖fourier f.toFun (r : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
  have hi : Integrable f.toFun := f.smooth.continuous.integrable_of_hasCompactSupport f.compact
  have hr : Integrable (reflected f.toFun) :=
    (continuous_reflected f.smooth.continuous).integrable_of_hasCompactSupport
    (compact_reflected f.compact)
  have hconv : autocorrelation f.toFun =
      f.toFun ⋆[ContinuousLinearMap.mul ℂ ℂ] reflected f.toFun := by
    funext u
    simp only [autocorrelation, convolution_def, ContinuousLinearMap.mul_apply',
      reflected, neg_sub]
  rw [fourier_eq_mathlib, hconv, Real.fourier_mul_convolution_eq hi hr,
    ← fourier_eq_mathlib, ← fourier_eq_mathlib, fourier_reflected,
    Complex.conj_ofReal, Complex.mul_conj, Complex.normSq_eq_norm_sq]

/-- Pure positivity leaf, independent of the analytic hypotheses and of GRH. -/
theorem weighted_norm_sum_nonneg {ι : Type*} (m : ι → ℕ) (F : ι → ℂ) :
    0 ≤ ∑' i, (m i : ℝ) * ‖F i‖ ^ 2 := by
  exact tsum_nonneg fun i => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- This is where GRH changes the zero side into a sum of nonnegative real terms. -/
theorem zero_sum_nonneg (hGRH : PrimitiveGRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ.IsPrimitive) (f : TestFunction) :
    0 ≤ (∑' ρ, zeroTerm χ (autocorrelation f.toFun) ρ).re := by
  have heq : ∀ ρ : NontrivialZero χ,
      zeroTerm χ (autocorrelation f.toFun) ρ =
        (((zeroMultiplicity χ ρ : ℝ) * ‖fourier f.toFun ((ρ : ℂ).im : ℂ)‖ ^ 2 : ℝ) : ℂ) := by
    intro ρ
    have hre := hGRH q χ hχ ρ ρ.property.2.1 ρ.property.2.2 ρ.property.1
    simp only [zeroTerm, ordinate_eq_im hre, fourier_autocorrelation]
    push_cast
    rfl
  rw [tsum_congr heq, ← Complex.ofReal_tsum, Complex.ofReal_re]
  exact weighted_norm_sum_nonneg _ _

theorem primeSide_le_gammaSide (hEF : ExplicitFormulaHypothesis)
    (hGRH : PrimitiveGRH) {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hq : 1 < q) (hχ : χ.IsPrimitive) (f : TestFunction) :
    (primeSide χ (autocorrelation f.toFun)).re ≤
      (gammaSide χ (autocorrelation f.toFun)).re := by
  obtain ⟨hs, hc⟩ := autocorrelation_regular f
  have hef := (explicit_formula hEF χ hq hχ ⟨autocorrelation f.toFun, hs, hc⟩).2
  have hz := zero_sum_nonneg hGRH χ hχ f
  rw [hef, Complex.add_re, Complex.neg_re] at hz
  linarith

/-! ## Proved arithmetic and explicitly assumed numerical estimates -/

/-- A nonprincipal character obtained from the finite abelian quotient by H. -/
theorem separating_character {q : ℕ} [NeZero q] (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ χ : DirichletCharacter ℂ q, χ ≠ 1 ∧ ∀ u ∈ H, χ (u : ZMod q) = 1 := by
  obtain ⟨g, hg⟩ : ∃ g : (ZMod q)ˣ, g ∉ H := by
    by_contra h
    push Not at h
    exact hH (eq_top_iff.mpr fun g _ => h g)
  have hg' : (QuotientGroup.mk g : (ZMod q)ˣ ⧸ H) ≠ 1 := by
    rwa [ne_eq, QuotientGroup.eq_one_iff]
  have hexp := Monoid.exponent_ne_zero_of_finite (G := (ZMod q)ˣ ⧸ H)
  have : NeZero ((Monoid.exponent ((ZMod q)ˣ ⧸ H) : ℕ) : ℂ) :=
    ⟨by exact_mod_cast hexp⟩
  obtain ⟨φ, hφ⟩ :=
    CommGroup.exists_apply_ne_one_of_hasEnoughRootsOfUnity ((ZMod q)ˣ ⧸ H) ℂ hg'
  let χ : DirichletCharacter ℂ q := MulChar.ofUnitHom (φ.comp (QuotientGroup.mk' H))
  refine ⟨χ, fun h1 => hφ ?_, fun u hu => ?_⟩
  · have h := congrArg (fun ψ : DirichletCharacter ℂ q => ψ (g : ZMod q)) h1
    simp only [χ, MulChar.ofUnitHom_coe, MulChar.one_apply_coe] at h
    exact Units.ext (by simpa using h)
  · simp only [χ, MulChar.ofUnitHom_coe, MonoidHom.coe_comp, Function.comp_apply,
      QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff u).mpr hu, map_one, Units.val_one]

/-- Conductor reduction; retain agreement only on units modulo q. -/
theorem primitive_reduction {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ (c : ℕ) (ψ : DirichletCharacter ℂ c), 1 < c ∧ c ∣ q ∧ ψ.IsPrimitive ∧
      ∀ n : ℕ, Nat.Coprime n q → ψ (n : ZMod c) = χ (n : ZMod q) := by
  have hc0 := χ.conductor_ne_zero
  have hc1 : χ.conductor ≠ 1 := fun h =>
    hχ (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr h)
  refine ⟨χ.conductor, χ.primitiveCharacter, by omega, χ.conductor_dvd_level,
    χ.primitiveCharacter_isPrimitive, ?_⟩
  intro n hn
  simpa using χ.primitiveCharacter_apply_of_isCoprime (Nat.isCoprime_iff_coprime.mpr hn)

/-- The complex quadratic character, nonprincipal for an odd prime. -/
theorem quadratic_character (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ χ : DirichletCharacter ℂ p, χ ≠ 1 ∧
      ∀ n : ℕ, Nat.Coprime n p → (χ (n : ZMod p) = 1 ↔ IsSquare (n : ZMod p)) := by
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp
  let χ : DirichletCharacter ℂ p :=
    (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
  refine ⟨χ, ?_, ?_⟩
  · intro h1
    apply quadraticChar_ne_one hF
    refine MulChar.ext fun a => ?_
    have h := congrArg (fun ψ : DirichletCharacter ℂ p => ψ a) h1
    simp only [χ, MulChar.ringHomComp_apply, MulChar.one_apply_coe] at h
    rw [MulChar.one_apply_coe]
    rw [eq_intCast, Int.cast_eq_one] at h
    exact h
  · intro n hn
    have hu := (ZMod.isUnit_iff_coprime n p).mpr hn
    change ((quadraticChar (ZMod p) (n : ZMod p) : ℤ) : ℂ) = 1 ↔ _
    rw [Int.cast_eq_one]
    exact quadraticChar_one_iff_isSquare hu.ne_zero

/-- The unresolved unit-only numerical estimate at constant 3.
This includes losses at primes dividing the ORIGINAL modulus q, even when they
do not divide c, and all small moduli. No instance is postulated. -/
structure UnitSeparationHypothesis : Prop where
  separation : ∀ {q c : ℕ} [NeZero q] [NeZero c],
    2 ≤ q → 1 < c → c ∣ q →
    ∀ (ψ : DirichletCharacter ℂ c), ψ.IsPrimitive →
    (∀ n : ℕ, 0 < n → (n : ℝ) < cutoff 3 q →
      Nat.Coprime n q → ψ (n : ZMod c) = 1) →
    ∃ f : TestFunction, (gammaSide ψ (autocorrelation f.toFun)).re <
      (primeSide ψ (autocorrelation f.toFun)).re

/-- The prime-modulus numerical interface at constant 2.
The strict cutoff, coprimality restriction and all odd primes are part of the
obligation. Imports/Bounds.lean discharges it under GRHMiller's GRH, using a unit
representative when the cutoff reaches p and Bach's bound otherwise. -/
structure PrimeSeparationHypothesis : Prop where
  separation : ∀ {p c : ℕ} [Fact p.Prime] [NeZero c],
    p ≠ 2 → 1 < c → c ∣ p →
    ∀ (ψ : DirichletCharacter ℂ c), ψ.IsPrimitive →
    (∀ n : ℕ, 0 < n → (n : ℝ) < cutoff 2 p →
      Nat.Coprime n p → ψ (n : ZMod c) = 1) →
    ∃ f : TestFunction, (gammaSide ψ (autocorrelation f.toFun)).re <
      (primeSide ψ (autocorrelation f.toFun)).re

theorem separating_test_three (hNUM3 : UnitSeparationHypothesis)
    {q c : ℕ} [NeZero q] [NeZero c]
    (hq : 2 ≤ q) (hc : 1 < c) (hcq : c ∣ q)
    (ψ : DirichletCharacter ℂ c) (hψ : ψ.IsPrimitive)
    (hsmall : ∀ n : ℕ, 0 < n → (n : ℝ) < cutoff 3 q →
      Nat.Coprime n q → ψ (n : ZMod c) = 1) :
    ∃ f : TestFunction, (gammaSide ψ (autocorrelation f.toFun)).re <
      (primeSide ψ (autocorrelation f.toFun)).re :=
  hNUM3.separation hq hc hcq ψ hψ hsmall

theorem separating_test_two (hNUM2 : PrimeSeparationHypothesis)
    {p c : ℕ} [Fact p.Prime] [NeZero c]
    (hp : p ≠ 2) (hc : 1 < c) (hcp : c ∣ p)
    (ψ : DirichletCharacter ℂ c) (hψ : ψ.IsPrimitive)
    (hsmall : ∀ n : ℕ, 0 < n → (n : ℝ) < cutoff 2 p →
      Nat.Coprime n p → ψ (n : ZMod c) = 1) :
    ∃ f : TestFunction, (gammaSide ψ (autocorrelation f.toFun)).re <
      (primeSide ψ (autocorrelation f.toFun)).re :=
  hNUM2.separation hp hc hcp ψ hψ hsmall

/-! ## Main targets, conditional on the explicitly named analytic hypotheses -/

theorem exists_character_witness_three (hEF : ExplicitFormulaHypothesis)
    (hNUM3 : UnitSeparationHypothesis) (hGRH : PrimitiveGRH) {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < cutoff 3 q ∧ Nat.Coprime n q ∧ χ (n : ZMod q) ≠ 1 := by
  by_contra h
  push Not at h
  obtain ⟨c, ψ, hc, hcq, hψ, hagree⟩ := primitive_reduction χ hχ
  let : NeZero c := ⟨by omega⟩
  obtain ⟨f, hf⟩ := separating_test_three hNUM3 hq hc hcq ψ hψ (by
    intro n hn hB hcop
    rw [hagree n hcop]
    exact h n hn hB hcop)
  exact (not_lt_of_ge (primeSide_le_gammaSide hEF hGRH ψ hc hψ f)) hf

/-- The general unit-subgroup target, with Bach's constant 3. -/
theorem exists_small_not_mem (hEF : ExplicitFormulaHypothesis)
    (hNUM3 : UnitSeparationHypothesis) (hGRH : PrimitiveGRH) {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  obtain ⟨χ, hχ, htriv⟩ := separating_character H hH
  obtain ⟨n, hn, hB, hcop, hne⟩ := exists_character_witness_three hEF hNUM3 hGRH hq χ hχ
  exact ⟨n, hn, hB, hcop, not_inSubgroup_of_character H χ htriv hne⟩

/-- The sharp odd-prime quadratic non-residue target. -/
theorem exists_small_nonresidue (hEF : ExplicitFormulaHypothesis)
    (hNUM2 : PrimeSeparationHypothesis) (hGRH : PrimitiveGRH) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 2 * Real.log (p : ℝ) ^ 2 ∧ ¬ IsSquare (n : ZMod p) := by
  by_contra h
  push Not at h
  obtain ⟨χ, hχ, hsquare⟩ := quadratic_character p hp
  obtain ⟨c, ψ, hc, hcp, hψ, hagree⟩ := primitive_reduction χ hχ
  let : NeZero c := ⟨by omega⟩
  obtain ⟨f, hf⟩ := separating_test_two hNUM2 hp hc hcp ψ hψ (by
    intro n hn hB hcop
    rw [hagree n hcop]
    exact (hsquare n hcop).mpr (h n hn hB))
  exact (not_lt_of_ge (primeSide_le_gammaSide hEF hGRH ψ hc hψ f)) hf

/-- Literal least non-residue statement, rather than just an arbitrary witness. -/
theorem least_nonresidue_lt (hEF : ExplicitFormulaHypothesis)
    (hNUM2 : PrimeSeparationHypothesis) (hGRH : PrimitiveGRH) (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ n : ℕ, ¬ IsSquare (n : ZMod p) ∧ (n : ℝ) < 2 * Real.log (p : ℝ) ^ 2 ∧
      ∀ m : ℕ, ¬ IsSquare (m : ZMod p) → n ≤ m := by
  apply least_of_bounded_witness
  obtain ⟨n, _, hB, hn⟩ := exists_small_nonresidue hEF hNUM2 hGRH p hp
  exact ⟨n, hn, hB⟩

end BachBound

-- Completed leaves: standard axioms only (some use a strict subset of the three).
#print axioms BachBound.primitiveGRH_of_all
#print axioms BachBound.cutoff_pos
#print axioms BachBound.cutoff_mono_constant
#print axioms BachBound.cutoff_mono_modulus
#print axioms BachBound.inSubgroup_one
#print axioms BachBound.not_inSubgroup_of_character
#print axioms BachBound.two_le_of_nonresidue
#print axioms BachBound.all_squares_mod_two
#print axioms BachBound.least_of_bounded_witness
#print axioms BachBound.ordinate_eq_im
#print axioms BachBound.weighted_norm_sum_nonneg
#print axioms BachBound.primitive_reduction

-- Conditional targets: standard axioms only; hypotheses remain visible in their types.
#print axioms BachBound.exists_small_not_mem
#print axioms BachBound.exists_small_nonresidue
#print axioms BachBound.least_nonresidue_lt

#print axioms BachBound.continuous_reflected
#print axioms BachBound.compact_reflected
#print axioms BachBound.autocorrelation_eq_convolution
#print axioms BachBound.autocorrelation_regular
#print axioms BachBound.fourier_eq_mathlib
#print axioms BachBound.fourier_reflected
#print axioms BachBound.fourier_autocorrelation
#print axioms BachBound.explicit_formula
#print axioms BachBound.zero_sum_nonneg
#print axioms BachBound.primeSide_le_gammaSide
#print axioms BachBound.separating_character
#print axioms BachBound.quadratic_character
#print axioms BachBound.separating_test_two
#print axioms BachBound.separating_test_three
#print axioms BachBound.exists_character_witness_three
