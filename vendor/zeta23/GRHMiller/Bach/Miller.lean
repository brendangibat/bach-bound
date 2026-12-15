import GRHMiller.Bach.Theorem

/-!
# Miller's test with Bach's constant (GRH)

Every odd composite `n` has a Miller–Rabin witness `a < 2 (log n)^2` (and `a < n`); hence an odd
`n > 1` is prime iff no `0 < a < min(n, 2 (log n)^2)` is a witness.
-/

open Zeta23 Zeta23.ThmE GRHMiller

noncomputable section
namespace Bach

theorem isMillerWitness_of_not_isUnit {n a : ℕ} (h1 : 1 < n) (ha : ¬ IsUnit (a : ZMod n)) :
    IsMillerWitness n a := by
  rw [isMillerWitness_iff]
  intro hl
  have hpow := pow_sub_one_of_liar hl
  apply ha
  refine IsUnit.of_mul_eq_one ((a : ZMod n) ^ (n - 2)) ?_
  rw [← pow_succ', show n - 2 + 1 = n - 1 by omega, hpow]

/-- **Bach (1990), Miller's test, under GRH.** Every odd composite `n > 1` has a Miller–Rabin
witness `0 < a < n` with `a < 2 (log n)^2`. -/
theorem exists_miller_witness_lt (hGRH : DirichletLZerosOnLine) {n : ℕ} (hodd : Odd n)
    (h1 : 1 < n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ a < n ∧ (a : ℝ) < 2 * Real.log n ^ 2 ∧ IsMillerWitness n a := by
  haveI : NeZero n := ⟨by omega⟩
  obtain ⟨H, hH, hliar⟩ := exists_proper_subgroup_of_liars hodd h1 hnp
  obtain ⟨χ, hχ1, hχH⟩ := exists_dirichletCharacter_ne_one_trivial_on n H hH
  -- Bach's theorem with x = 2 (log n)^2: some `0 < a < x` has `χ a ≠ 1`
  obtain ⟨a, ha0, hax, hχa⟩ : ∃ a : ℕ, 0 < a ∧ (a : ℝ) < 2 * Real.log n ^ 2 ∧ χ a ≠ 1 := by
    by_contra hall
    push_neg at hall
    exact lt_irrefl _ (bach_char hGRH χ hχ1 (x := 2 * Real.log n ^ 2) hall)
  haveI : Fact (1 < n) := ⟨h1⟩
  by_cases hu : IsUnit (a : ZMod n)
  · -- a unit outside H: reduce mod n
    set a' := a % n with ha'
    have hcast : ((a' : ℕ) : ZMod n) = (a : ZMod n) := ZMod.natCast_mod a n
    have ha'0 : 0 < a' := by
      rcases Nat.eq_zero_or_pos a' with h0 | h0
      · exfalso; rw [h0, Nat.cast_zero] at hcast; rw [← hcast] at hu; exact not_isUnit_zero hu
      · exact h0
    refine ⟨a', ha'0, Nat.mod_lt _ (by omega), ?_, ?_⟩
    · exact lt_of_le_of_lt (by exact_mod_cast Nat.mod_le a n) hax
    · rw [isMillerWitness_iff, hcast]
      intro hl
      exact hχa (by
        have := hχH hu.unit (hliar hu.unit (by rw [IsUnit.unit_spec]; exact hl))
        rwa [IsUnit.unit_spec] at this)
  · -- a non-unit: the least prime factor of n is a smaller non-unit
    set p := n.minFac with hp
    have hpp : p.Prime := Nat.minFac_prime (by omega)
    have hgcd : ¬ Nat.Coprime a n := fun hc => hu ((ZMod.isUnit_iff_coprime a n).mpr hc)
    obtain ⟨r, hr, hra, hrn⟩ := Nat.Prime.not_coprime_iff_dvd.mp hgcd
    have hpr : p ≤ r := Nat.minFac_le_of_dvd hr.two_le hrn
    have hra' : r ≤ a := Nat.le_of_dvd ha0 hra
    have hpn : p < n := by
      have hle : p ≤ n := Nat.minFac_le (by omega)
      have hne : p ≠ n := fun h => hnp (Nat.prime_def_minFac.mpr ⟨by omega, h⟩)
      omega
    refine ⟨p, hpp.pos, hpn, lt_of_le_of_lt (by exact_mod_cast hpr.trans hra') hax, ?_⟩
    refine isMillerWitness_of_not_isUnit h1 (fun hpu => ?_)
    rw [ZMod.isUnit_iff_coprime] at hpu
    have : p ∣ Nat.gcd p n := Nat.dvd_gcd dvd_rfl (Nat.minFac_dvd n)
    rw [hpu] at this
    exact hpp.one_lt.ne' (Nat.dvd_one.mp this)

/-- **Deterministic Miller criterion with Bach's constant (GRH).** An odd `n > 1` is prime iff
no `0 < a < n` with `a < 2 (log n)^2` is a Miller–Rabin witness. -/
theorem prime_iff_no_miller_witness_lt (hGRH : DirichletLZerosOnLine) {n : ℕ} (hodd : Odd n)
    (h1 : 1 < n) :
    n.Prime ↔ ∀ a : ℕ, 0 < a → a < n → (a : ℝ) < 2 * Real.log n ^ 2 → ¬ IsMillerWitness n a := by
  refine ⟨fun hp a ha0 han _ => ?_, fun hno => ?_⟩
  · haveI : Fact n.Prime := ⟨hp⟩
    rw [isMillerWitness_iff, not_not]
    refine isMillerLiar_of_prime ?_
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact fun hd => absurd (Nat.le_of_dvd ha0 hd) (by omega)
  · by_contra hnp
    obtain ⟨a, ha0, han, hax, hw⟩ := exists_miller_witness_lt hGRH hodd h1 hnp
    exact hno a ha0 han hax hw

end Bach
