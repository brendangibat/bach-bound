import GRHMiller.Bach.Close
import GRHMiller.Bach.SmallData

/-!
# Bach's bound (Theorem 2 of Bach 1990, character form)

Under GRH: if `χ` is a nontrivial Dirichlet character mod `m` and `χ(n) = 1` for every
`0 < n < x`, then `x < 2 (log m)^2`.
-/

open Zeta23 Zeta23.ThmE GRHMiller

noncomputable section
namespace Bach

theorem eq_one_of_le_two {m : ℕ} [NeZero m] (hm : m ≤ 2) (χ : DirichletCharacter ℂ m) :
    χ = 1 := by
  refine MulChar.eq_one_iff.mpr (fun a => ?_)
  have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr (NeZero.ne m)
  have hcard : Fintype.card (ZMod m)ˣ ≤ 1 := by
    rw [ZMod.card_units_eq_totient]
    interval_cases m <;> decide
  haveI := Fintype.card_le_one_iff_subsingleton.mp hcard
  rw [Subsingleton.elim a 1, Units.val_one, MulChar.map_one]

theorem log_49152_ge : 10.8 ≤ Real.log 49152 := by
  have e : Real.log 49152 = 14 * Real.log 2 + Real.log 3 := by
    rw [show (49152 : ℝ) = 2 ^ 14 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]; push_cast; ring
  have := log_two_bounds.1; have := log_three_ge'; linarith

/-- **Bach's Theorem 2 (character form), under GRH.** -/
theorem bach_char (hGRH : DirichletLZerosOnLine) {m : ℕ} [NeZero m]
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) {x : ℝ}
    (h : ∀ n : ℕ, 0 < n → (n : ℝ) < x → χ n = 1) : x < 2 * Real.log m ^ 2 := by
  by_contra hx
  push_neg at hx
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · exact hχ (eq_one_of_le_two (by omega) χ)
  rcases Nat.lt_or_ge m 49152 with hsm | hlg
  · obtain ⟨w, hw0, hwlt, hwχ⟩ := Small.exists_small_ne_one_small hm3 hsm χ hχ
    exact hwχ (h w hw0 (by linarith))
  -- large m: pass to the primitive character
  set c := χ.conductor with hc_def
  have hcq : c ∣ m := χ.conductor_dvd_level
  have hc0 : c ≠ 0 := fun h0 ↦ NeZero.ne m (Nat.eq_zero_of_zero_dvd (h0 ▸ hcq))
  haveI : NeZero c := ⟨hc0⟩
  have hc1 : 1 < c := by
    rcases Nat.lt_or_ge 1 c with h1 | h1
    · exact h1
    · exfalso; interval_cases c
      · exact hc0 rfl
      · exact hχ ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hc_def.symm)
  have hprim : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have htransfer : ∀ n : ℕ, IsUnit (n : ZMod m) → χ n = χ.primitiveCharacter n := by
    intro n hu
    have hcop : IsCoprime (n : ℤ) (m : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime n m).mp hu)
    have := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter hcq hcop
    rw [DirichletCharacter.changeLevel_primitiveCharacter] at this
    simpa using this
  set y := Real.log m with hy
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hy108 : 10.8 ≤ y :=
    log_49152_ge.trans (Real.log_le_log (by norm_num) (by exact_mod_cast hlg))
  have hlogc : Real.log c ≤ y :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < c))
      (by exact_mod_cast Nat.le_of_dvd (by omega) hcq)
  refine analytic_contra hGRH hc1 hprim hy108 hlogc (fun n hn0 hnle => ?_)
  have hnx : (n : ℝ) < x := by linarith
  have h1 := h n hn0 hnx
  have hu : IsUnit (n : ZMod m) := by
    by_contra hnu; rw [χ.map_nonunit hnu] at h1; exact zero_ne_one h1
  rw [← htransfer n hu]; exact h1

end Bach
