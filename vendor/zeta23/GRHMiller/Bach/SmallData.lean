import GRHMiller.Bach.Small

/-! Kernel-checked data: `checkOne m = true` for all `3 ≤ m < 49155` (24 chunks of 2048). -/

namespace Bach.Small

theorem chunk0 : checkRange 3 2048 = true := by decide +kernel
theorem chunk1 : checkRange 2051 2048 = true := by decide +kernel
theorem chunk2 : checkRange 4099 2048 = true := by decide +kernel
theorem chunk3 : checkRange 6147 2048 = true := by decide +kernel
theorem chunk4 : checkRange 8195 2048 = true := by decide +kernel
theorem chunk5 : checkRange 10243 2048 = true := by decide +kernel
theorem chunk6 : checkRange 12291 2048 = true := by decide +kernel
theorem chunk7 : checkRange 14339 2048 = true := by decide +kernel
theorem chunk8 : checkRange 16387 2048 = true := by decide +kernel
theorem chunk9 : checkRange 18435 2048 = true := by decide +kernel
theorem chunk10 : checkRange 20483 2048 = true := by decide +kernel
theorem chunk11 : checkRange 22531 2048 = true := by decide +kernel
theorem chunk12 : checkRange 24579 2048 = true := by decide +kernel
theorem chunk13 : checkRange 26627 2048 = true := by decide +kernel
theorem chunk14 : checkRange 28675 2048 = true := by decide +kernel
theorem chunk15 : checkRange 30723 2048 = true := by decide +kernel
theorem chunk16 : checkRange 32771 2048 = true := by decide +kernel
theorem chunk17 : checkRange 34819 2048 = true := by decide +kernel
theorem chunk18 : checkRange 36867 2048 = true := by decide +kernel
theorem chunk19 : checkRange 38915 2048 = true := by decide +kernel
theorem chunk20 : checkRange 40963 2048 = true := by decide +kernel
theorem chunk21 : checkRange 43011 2048 = true := by decide +kernel
theorem chunk22 : checkRange 45059 2048 = true := by decide +kernel
theorem chunk23 : checkRange 47107 2048 = true := by decide +kernel

theorem checkOne_of_lt {m : ℕ} (h3 : 3 ≤ m) (h : m < 49155) : checkOne m = true := by
  have key : ∀ i < 24, ∀ m, 3 + 2048 * i ≤ m → m < 3 + 2048 * i + 2048 → checkOne m = true := by
    intro i hi
    interval_cases i
    · exact checkRange_sound 2048 chunk0
    · exact checkRange_sound 2048 chunk1
    · exact checkRange_sound 2048 chunk2
    · exact checkRange_sound 2048 chunk3
    · exact checkRange_sound 2048 chunk4
    · exact checkRange_sound 2048 chunk5
    · exact checkRange_sound 2048 chunk6
    · exact checkRange_sound 2048 chunk7
    · exact checkRange_sound 2048 chunk8
    · exact checkRange_sound 2048 chunk9
    · exact checkRange_sound 2048 chunk10
    · exact checkRange_sound 2048 chunk11
    · exact checkRange_sound 2048 chunk12
    · exact checkRange_sound 2048 chunk13
    · exact checkRange_sound 2048 chunk14
    · exact checkRange_sound 2048 chunk15
    · exact checkRange_sound 2048 chunk16
    · exact checkRange_sound 2048 chunk17
    · exact checkRange_sound 2048 chunk18
    · exact checkRange_sound 2048 chunk19
    · exact checkRange_sound 2048 chunk20
    · exact checkRange_sound 2048 chunk21
    · exact checkRange_sound 2048 chunk22
    · exact checkRange_sound 2048 chunk23
  exact key ((m - 3) / 2048) (by omega) m (by omega) (by omega)

/-- **Small moduli.** For `3 ≤ m < 49152` and every nontrivial character `χ` mod `m`, some
`1 ≤ w < 2 (log m)^2` has `χ w ≠ 1`. -/
theorem exists_small_ne_one_small {m : ℕ} (h3 : 3 ≤ m) (h : m < 49152)
    (χ : DirichletCharacter ℂ m) (hχ : χ ≠ 1) :
    ∃ w : ℕ, 0 < w ∧ (w : ℝ) < 2 * Real.log m ^ 2 ∧ χ w ≠ 1 :=
  checkOne_sound (by omega) (checkOne_of_lt h3 (by omega)) χ hχ

end Bach.Small
