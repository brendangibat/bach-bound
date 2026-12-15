-- MODIFIED 2026-12-14 (Apache-2.0 section 4(b)): changed to build on Lean v4.37.0-rc1 / Mathlib 31ce06ea; see NOTICE.
import Mathlib

/-!
# Small moduli for Bach's bound

A kernel-checked computation: for every `3 ≤ m < 49152` and every nontrivial Dirichlet
character `χ` mod `m`, there is `1 ≤ w < 2 (log m)^2` with `χ w ≠ 1`. The witness is either a
divisor `w ≥ 2` of `m` (so `χ w = 0`) or a primitive root `w` (so `χ w = 1` would force `χ = 1`).
Primitive roots are certified by `w^(m-1) ≡ 1` and `w^((m-1)/p) ≢ 1` for every prime `p ∣ m-1`,
checked by scanning all divisor pairs `(d, (m-1)/d)` with `d ≤ √(m-1)`.
-/

namespace Bach.Small

/-- scan divisors `d` with `d*d ≤ n`, starting at `d`, with fuel. -/
def scan (w m n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, d =>
    if n < d * d then true
    else
      (if n % d == 0 then
        (d == 1 || w ^ (n / d) % m != 1) && w ^ d % m != 1
      else true) && scan w m n fuel (d + 1)

def primRoot (w m : Nat) : Bool :=
  w ^ (m - 1) % m == 1 && scan w m (m - 1) (m - 1) 1

/-- `w < 2 L(m)^2` with `L(m) = 0.6931 k + (m - 2^k)/m`, `k = log2 m`. -/
def small (w m : Nat) : Bool :=
  let k := Nat.log2 m
  let N := 6931 * k * m + 10000 * (m - 2 ^ k)
  w * (10000 * m) ^ 2 < 2 * N ^ 2

def findW (m : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel + 1, w =>
    small w m && (m % w == 0 || primRoot w m || findW m fuel (w + 1))

def checkOne (m : Nat) : Bool := findW m 300 2

def checkRange (lo : Nat) : Nat → Bool
  | 0 => true
  | len + 1 => checkOne (lo + len) && checkRange lo len

/-! ### Soundness -/

theorem scan_sound {w m n : ℕ} : ∀ (fuel d : ℕ), scan w m n fuel d = true →
    ∀ e, d ≤ e → e * e ≤ n → e ∣ n → (e = 1 ∨ w ^ (n / e) % m ≠ 1) ∧ w ^ e % m ≠ 1 := by
  intro fuel
  induction fuel with
  | zero => intro d h; simp [scan] at h
  | succ fuel ih =>
    intro d h e hde hee hen
    simp only [scan] at h
    by_cases hnd : n < d * d
    · exact absurd (le_trans (Nat.mul_le_mul hde hde) hee) (by omega)
    · rw [if_neg hnd, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · have hmod : n % d = 0 := Nat.mod_eq_zero_of_dvd hen
        simp only [hmod, beq_self_eq_true, if_true, Bool.and_eq_true, Bool.or_eq_true,
          beq_iff_eq, bne_iff_ne, ne_eq] at h1
        exact ⟨h1.1, h1.2⟩
      · exact ih (d + 1) h2 e hlt hee hen

theorem zmod_pow_eq_one_iff {m w k : ℕ} (hm : 2 ≤ m) :
    ((w : ZMod m)) ^ k = 1 ↔ w ^ k % m = 1 := by
  haveI : Fact (1 < m) := ⟨by omega⟩
  rw [← Nat.cast_pow, ← ZMod.val_injective m |>.eq_iff, ZMod.val_natCast, ZMod.val_one]

theorem primRoot_sound {w m : ℕ} (hm : 2 ≤ m) (h : primRoot w m = true)
    (χ : DirichletCharacter ℂ m) (hχw : χ w = 1) : χ = 1 := by
  haveI : NeZero m := ⟨by omega⟩
  simp only [primRoot, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hpow, hscan⟩ := h
  set n := m - 1 with hndef
  have hn : 0 < n := by omega
  have hx : (w : ZMod m) ^ n = 1 := (zmod_pow_eq_one_iff hm).mpr hpow
  have hsc := scan_sound (m - 1) 1 hscan
  have hord : orderOf (w : ZMod m) = n := by
    refine orderOf_eq_of_pow_and_pow_div_prime hx (fun p hp hpn => ?_)
    rw [Ne, zmod_pow_eq_one_iff hm]
    by_cases hpp : p * p ≤ n
    · rcases (hsc p hp.one_lt.le hpp hpn).1 with h1 | h1
      · exact absurd h1 hp.one_lt.ne'
      · exact h1
    · obtain ⟨c, hc⟩ := hpn
      have hc0 : 0 < c := by
        rcases Nat.eq_zero_or_pos c with h0 | h0
        · simp [h0] at hc; omega
        · exact h0
      have hdiv : n / p = c := by rw [hc, Nat.mul_div_cancel_left _ hp.pos]
      have hcp : c < p := by
        by_contra hcp; push_neg at hcp
        exact hpp (hc ▸ Nat.mul_le_mul_left p hcp)
      have hcc : c * c ≤ n := by rw [hc, mul_comm p]; exact Nat.mul_le_mul_left c hcp.le
      rw [hdiv]
      exact (hsc c hc0 hcc ⟨p, by rw [hc, mul_comm]⟩).2
  have hu : IsUnit (w : ZMod m) := by
    refine IsUnit.of_mul_eq_one ((w : ZMod m) ^ (n - 1)) ?_
    rw [← pow_succ', Nat.sub_add_cancel hn, hx]
  set u := hu.unit with hudef
  have hordu : orderOf u = n := by rw [← orderOf_units, hudef, IsUnit.unit_spec, hord]
  have hcard : Nat.card (ZMod m)ˣ = Nat.totient m := by
    rw [Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  have hdvd : orderOf u ∣ Nat.card (ZMod m)ˣ := orderOf_dvd_natCard u
  have htot : Nat.totient m < m := Nat.totient_lt m (by omega)
  have htot0 : 0 < Nat.totient m := Nat.totient_pos.mpr (by omega)
  have heq : Nat.card (Subgroup.zpowers u) = Nat.card (ZMod m)ˣ := by
    rw [Nat.card_zpowers, hordu, hcard]
    rw [hcard, hordu] at hdvd
    exact le_antisymm (Nat.le_of_dvd htot0 hdvd) (by omega)
  have htop := Subgroup.eq_top_of_card_eq _ heq
  have hχu : χ.toUnitHom u = 1 := by
    ext; rw [MulChar.coe_toUnitHom, hudef, IsUnit.unit_spec, Units.val_one]; exact hχw
  refine MulChar.eq_one_iff.mpr (fun a => ?_)
  have ha : a ∈ Subgroup.zpowers u := by rw [htop]; trivial
  obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.mp ha
  rw [← MulChar.coe_toUnitHom, map_zpow, hχu, one_zpow, Units.val_one]

theorem small_sound {w m : ℕ} (hm : 0 < m) (h : small w m = true) :
    (w : ℝ) < 2 * Real.log m ^ 2 := by
  simp only [small, decide_eq_true_eq] at h
  set k := Nat.log2 m with hk
  have hkm : 2 ^ k ≤ m := ((Nat.log2_eq_iff hm.ne').mp hk.symm).1
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hN : ((6931 * k * m + 10000 * (m - 2 ^ k) : ℕ) : ℝ)
      = 6931 * k * m + 10000 * (m - 2 ^ k : ℝ) := by
    push_cast [Nat.cast_sub hkm]; ring
  have hR : (w : ℝ) * (10000 * m) ^ 2 < 2 * (6931 * k * m + 10000 * (m - 2 ^ k : ℝ)) ^ 2 := by
    rw [← hN]; exact_mod_cast h
  -- lower bound for log m
  have h2k : (0 : ℝ) < 2 ^ k := by positivity
  have hlog : (6931 * k * m + 10000 * (m - 2 ^ k : ℝ)) / (10000 * m) ≤ Real.log m := by
    have e1 : Real.log m = k * Real.log 2 + Real.log (m / 2 ^ k) := by
      rw [Real.log_div hm'.ne' h2k.ne', Real.log_pow]; ring
    have e2 : 1 - (m / 2 ^ k : ℝ)⁻¹ ≤ Real.log (m / 2 ^ k) := Real.one_sub_inv_le_log_of_pos (by positivity)
    have e3 : (0.6931 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    have e4 : (6931 * k * m + 10000 * (m - 2 ^ k : ℝ)) / (10000 * m)
        = 0.6931 * k + (1 - (m / 2 ^ k : ℝ)⁻¹) := by field_simp; ring
    rw [e4, e1]
    have : (0.6931 : ℝ) * k ≤ k * Real.log 2 := by
      rw [mul_comm]; exact mul_le_mul_of_nonneg_left e3 (Nat.cast_nonneg k)
    linarith
  have hpos : 0 ≤ (6931 * k * m + 10000 * (m - 2 ^ k : ℝ)) / (10000 * m) := by
    have : (2 : ℝ) ^ k ≤ m := by exact_mod_cast hkm
    positivity
  have hw : (w : ℝ) < 2 * ((6931 * k * m + 10000 * (m - 2 ^ k : ℝ)) / (10000 * m)) ^ 2 := by
    rw [div_pow, ← mul_div_assoc, lt_div_iff₀ (by positivity)]; exact hR
  calc (w : ℝ) < _ := hw
    _ ≤ 2 * Real.log m ^ 2 := by gcongr

theorem findW_sound {m : ℕ} : ∀ fuel w, findW m fuel w = true →
    ∃ w', w ≤ w' ∧ small w' m = true ∧ (m % w' = 0 ∨ primRoot w' m = true) := by
  intro fuel
  induction fuel with
  | zero => intro w h; simp [findW] at h
  | succ fuel ih =>
    intro w h
    simp only [findW, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
    obtain ⟨hs, (hd | hp) | hr⟩ := h
    · exact ⟨w, le_rfl, hs, Or.inl hd⟩
    · exact ⟨w, le_rfl, hs, Or.inr hp⟩
    · obtain ⟨w', hw', h1, h2⟩ := ih (w + 1) hr
      exact ⟨w', by omega, h1, h2⟩

theorem checkOne_sound {m : ℕ} (hm : 2 ≤ m) (h : checkOne m = true)
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) :
    ∃ w : ℕ, 0 < w ∧ (w : ℝ) < 2 * Real.log m ^ 2 ∧ χ w ≠ 1 := by
  obtain ⟨w, hw2, hs, hd | hp⟩ := findW_sound 300 2 h
  · refine ⟨w, by omega, small_sound (by omega) hs, ?_⟩
    have hnu : ¬ IsUnit (w : ZMod m) := by
      rw [ZMod.isUnit_iff_coprime]
      intro hc
      have : w ∣ Nat.gcd w m := Nat.dvd_gcd dvd_rfl (Nat.dvd_of_mod_eq_zero hd)
      rw [hc] at this; have := Nat.le_of_dvd one_pos this; omega
    rw [χ.map_nonunit hnu]; exact zero_ne_one
  · exact ⟨w, by omega, small_sound (by omega) hs, fun h1 => hχ (primRoot_sound hm hp χ h1)⟩

theorem checkRange_sound {lo : ℕ} : ∀ len, checkRange lo len = true →
    ∀ m, lo ≤ m → m < lo + len → checkOne m = true := by
  intro len
  induction len with
  | zero => intro _ m h1 h2; omega
  | succ len ih =>
    intro h m h1 h2
    simp only [checkRange, Bool.and_eq_true] at h
    rcases Nat.lt_or_ge m (lo + len) with hl | hl
    · exact ih h.2 m h1 hl
    · have : m = lo + len := by omega
      subst this; exact h.1

end Bach.Small
