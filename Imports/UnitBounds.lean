import Imports.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Monotone

noncomputable section

namespace BachBound.Imported

/-- Separate the missing terms at conductor primes from the possibly negative
terms at primes of the original modulus outside the conductor. The latter
cost twice their weight, rather than once. -/
theorem weighted_character_sum_ge {q c : ℕ} (hcq : c ∣ q)
    (ψ : DirichletCharacter ℂ c) (s : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ n ∈ s, 0 ≤ w n)
    (hψ : ∀ n ∈ s, Nat.Coprime n q → ψ n = 1) :
    (∑ n ∈ s, w n)
        - (∑ n ∈ s with ¬ Nat.Coprime n c, w n)
        - 2 * (∑ n ∈ s with Nat.Coprime n c ∧ ¬ Nat.Coprime n q, w n)
      ≤ ∑ n ∈ s, w n * (ψ n).re := by
  classical
  rw [Finset.sum_filter, Finset.sum_filter, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro n hn
  by_cases hnc : Nat.Coprime n c
  · by_cases hnq : Nat.Coprime n q
    · simp [hnc, hnq, hψ n hn hnq]
    · have hre : -1 ≤ (ψ n).re := by
        have hnorm := DirichletCharacter.norm_le_one ψ (n : ZMod c)
        have habs := Complex.abs_re_le_norm (ψ (n : ZMod c))
        have hneg := neg_abs_le (ψ (n : ZMod c)).re
        linarith
      simp only [ite_eq_right (not_not.mpr hnc), ite_eq_left (And.intro hnc hnq), sub_zero]
      nlinarith [mul_le_mul_of_nonneg_left hre (hw n hn)]
  · have hnq : ¬ Nat.Coprime n q := fun h => hnc (h.of_dvd_right hcq)
    have hz : ψ (n : ZMod c) = 0 := ψ.map_nonunit
      (fun hu => hnc ((ZMod.isUnit_iff_coprime n c).mp hu))
    simp [hnc, hnq, hz]

/-- The finite weighted sum is exactly the prime side for a real Hermitian
kernel. Compact support makes the endpoint explicit. -/
theorem primeSide_eq_weighted_sum {c : ℕ} (ψ : DirichletCharacter ℂ c)
    {k : ℝ → ℂ} {L : ℝ}
    (hherm : ∀ u, k (-u) = (starRingEnd ℂ) (k u))
    (hreal : ∀ u, (k u).im = 0) (hks : tsupport k ⊆ Set.Icc (-L) L) :
    (primeSide ψ k).re =
      ∑ n ∈ Finset.Ioc 0 ⌊Real.exp L⌋₊,
        (ArithmeticFunction.vonMangoldt n / Real.sqrt n * (2 * (k (Real.log n)).re)) *
          (ψ n).re := by
  rw [primeSide, tsum_eq_sum (s := Finset.Ioc 0 ⌊Real.exp L⌋₊)
    (fun n hn => Zeta23.ThmE.prime_summand_chi_eq_zero
      (c := fun n : ℕ => ψ (n : ZMod c)) hks hn), Complex.re_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [hherm, ← map_mul, Complex.add_conj, ← Complex.ofReal_mul, Complex.ofReal_re,
    Complex.mul_re, hreal, mul_zero, sub_zero]
  ring

/-- The unit-only premise yields a prime-side lower bound with both conductor
losses. The strict support margin avoids assuming triviality at the cutoff. -/
theorem primeSide_ge_conductor_losses {q c : ℕ} (hcq : c ∣ q)
    (ψ : DirichletCharacter ℂ c) {k : ℝ → ℂ} {L : ℝ}
    (hherm : ∀ u, k (-u) = (starRingEnd ℂ) (k u))
    (hreal : ∀ u, (k u).im = 0) (hnonneg : ∀ u, 0 ≤ (k u).re)
    (hks : tsupport k ⊆ Set.Icc (-L) L)
    (hL : Real.exp L < cutoff 3 q)
    (hsmall : ∀ n : ℕ, 0 < n → (n : ℝ) < cutoff 3 q →
      Nat.Coprime n q → ψ n = 1) :
    let s := Finset.Ioc 0 ⌊Real.exp L⌋₊
    let w := fun n : ℕ =>
      ArithmeticFunction.vonMangoldt n / Real.sqrt n * (2 * (k (Real.log n)).re)
    (∑ n ∈ s, w n)
        - (∑ n ∈ s with ¬ Nat.Coprime n c, w n)
        - 2 * (∑ n ∈ s with Nat.Coprime n c ∧ ¬ Nat.Coprime n q, w n)
      ≤ (primeSide ψ k).re := by
  dsimp only
  rw [primeSide_eq_weighted_sum ψ hherm hreal hks]
  apply weighted_character_sum_ge hcq
  · intro n _
    exact mul_nonneg
      (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num) (hnonneg _))
  · intro n hn hcop
    obtain ⟨hn0, hnN⟩ := Finset.mem_Ioc.mp hn
    exact hsmall n hn0
      (((Nat.cast_le.mpr hnN).trans (Nat.floor_le (Real.exp_pos L).le)).trans_lt hL) hcop

/-- Unit representatives prove the strict target whenever the cutoff reaches
the modulus, including equality at the cutoff. No GRH is needed. -/
theorem character_witness_three_of_le_cutoff {q : ℕ} [NeZero q]
    (hq : (q : ℝ) ≤ cutoff 3 q) (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < cutoff 3 q ∧ Nat.Coprime n q ∧ χ n ≠ 1 := by
  obtain ⟨n, hn, hnq, hu, hne⟩ := GRHMiller.exists_unit_lt_ne_one q χ hχ
  exact ⟨n, hn, lt_of_lt_of_le (by exact_mod_cast hnq) hq,
    (ZMod.isUnit_iff_coprime n q).mp hu, hne⟩

theorem exists_small_not_mem_three_of_le_cutoff {q : ℕ} [NeZero q]
    (hq : (q : ℝ) ≤ cutoff 3 q) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  obtain ⟨χ, hχ, htriv⟩ := separating_character H hH
  obtain ⟨n, hn, hB, hcop, hne⟩ := character_witness_three_of_le_cutoff hq χ hχ
  exact ⟨n, hn, hB, hcop, not_inSubgroup_of_character H χ htriv hne⟩

/-- A numeric interval proof, with no enumeration of moduli or subgroups. -/
theorem le_cutoff_three_of_le_forty {q : ℕ} (hq : 3 ≤ q) (hq40 : q ≤ 40) :
    (q : ℝ) ≤ cutoff 3 q := by
  have hl2 := Bach.log_two_bounds.1
  have hl3 := Bach.log_three_ge'
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlog0 := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast (by omega : 1 ≤ q))
  unfold cutoff
  by_cases hq8 : q < 8
  · by_cases hq4 : q < 4
    · have hq3 : q = 3 := by omega
      subst q
      norm_num only [Nat.cast_ofNat]
      nlinarith
    · by_cases hq6 : q < 6
      · have hlog4 : Real.log 4 = 2 * Real.log 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
          norm_num
        have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 4)
          (show (4 : ℝ) ≤ q by exact_mod_cast (by omega : 4 ≤ q))
        have hq5 : (q : ℝ) ≤ 5 := by exact_mod_cast (by omega : q ≤ 5)
        rw [hlog4] at hlog
        nlinarith
      · have hlog6 : Real.log 6 = Real.log 2 + Real.log 3 := by
          rw [show (6 : ℝ) = 2 * 3 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
        have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 6)
          (show (6 : ℝ) ≤ q by exact_mod_cast (by omega : 6 ≤ q))
        have hq7 : (q : ℝ) ≤ 7 := by exact_mod_cast (by omega : q ≤ 7)
        rw [hlog6] at hlog
        nlinarith
  · have hexp : Real.exp 2 ≤ 8 := by
      have he := Real.exp_one_lt_d9
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      nlinarith [Real.exp_pos 1]
    have hq8' : (8 : ℝ) ≤ q := by exact_mod_cast (by omega : 8 ≤ q)
    have hlog40 : (3.67 : ℝ) ≤ Real.log 40 := by
      have hlog5 := Bach.log_five_ge
      have heq : Real.log 40 = 3 * Real.log 2 + Real.log 5 := by
        rw [show (40 : ℝ) = 2 ^ 3 * 5 by norm_num,
          Real.log_mul (by norm_num) (by norm_num), Real.log_pow]
        norm_num
      linarith
    have hratio := Real.log_div_sqrt_antitoneOn
      (hexp.trans hq8') (hexp.trans (by norm_num : (8 : ℝ) ≤ 40))
      (show (q : ℝ) ≤ 40 by exact_mod_cast hq40)
    have hsq0 := Real.sqrt_pos.mpr hq0
    have hs40 : 0 < Real.sqrt 40 := Real.sqrt_pos.mpr (by norm_num)
    have hcross := (div_le_div_iff₀ hs40 hsq0).mp hratio
    have hprod : 3.67 * Real.sqrt q ≤ Real.log q * Real.sqrt 40 :=
      (mul_le_mul_of_nonneg_right hlog40 hsq0.le).trans hcross
    have hsquare := mul_self_le_mul_self (by positivity : 0 ≤ 3.67 * Real.sqrt q) hprod
    have hsqq := Real.sq_sqrt hq0.le
    have hsq40 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 40)
    nlinarith [sq_nonneg (Real.log (q : ℝ))]

theorem subgroup_mod_two_eq_top (H : Subgroup (ZMod 2)ˣ) : H = ⊤ := by
  have hcard : Fintype.card (ZMod 2)ˣ ≤ 1 := by
    rw [ZMod.card_units_eq_totient, Nat.totient_prime (by norm_num : Nat.Prime 2)]
  have : Subsingleton (ZMod 2)ˣ := Fintype.card_le_one_iff_subsingleton.mp hcard
  apply eq_top_iff.mpr
  intro u _
  rw [Subsingleton.elim u 1]
  exact H.one_mem

/-- The constant-3 subgroup target for every modulus from 2 through 40.
At 2 there is no proper subgroup; all other cases use numeric inequalities. -/
theorem exists_small_not_mem_three_of_le_forty {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hq40 : q ≤ 40) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  by_cases hq2 : q = 2
  · subst q
    exact (hH (subgroup_mod_two_eq_top H)).elim
  · exact exists_small_not_mem_three_of_le_cutoff
      (le_cutoff_three_of_le_forty (by omega) hq40) H hH

/-- For odd moduli, representatives below half the modulus, together with 2,
detect every nontrivial character. If 2 and `(q-1)/2` are trivial, so is -1;
then a representative above half the modulus can be reflected. -/
theorem character_witness_three_of_odd_half_cutoff {q : ℕ} [NeZero q]
    (hq : 5 ≤ q) (hodd : Odd q) (hhalf : (q : ℝ) / 2 ≤ cutoff 3 q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < cutoff 3 q ∧ Nat.Coprime n q ∧ χ n ≠ 1 := by
  by_contra hall
  push Not at hall
  have htwo : Nat.Coprime 2 q := by
    exact Nat.coprime_two_left.mpr hodd
  have hχtwo : χ (2 : ZMod q) = 1 := hall 2 (by omega)
    (by
      have : (5 : ℝ) ≤ q := by exact_mod_cast hq
      norm_num only [Nat.cast_ofNat]
      linarith) htwo
  obtain ⟨m, hm⟩ := hodd
  have hqm : q = 2 * m + 1 := by omega
  have hm0 : 0 < m := by omega
  have hmhalf : (m : ℝ) < (q : ℝ) / 2 := by
    have : (2 : ℝ) * m < q := by exact_mod_cast (by omega : 2 * m < q)
    linarith
  have hmcop : Nat.Coprime m q := by
    rw [hqm]
    simp
  have hχm := hall m hm0 (hmhalf.trans_le hhalf) hmcop
  have hcast : (2 : ZMod q) * (m : ZMod q) = -1 := by
    have hz := congrArg (fun k : ℕ ↦ (k : ZMod q)) hqm
    push_cast at hz
    simp only [ZMod.natCast_self] at hz
    exact eq_neg_of_add_eq_zero_left hz.symm
  have hneg : χ (-1) = 1 := by
    rw [← hcast, map_mul, hχtwo, hχm, one_mul]
  obtain ⟨n, hn0, hnq, hu, hne⟩ := GRHMiller.exists_unit_lt_ne_one q χ hχ
  have hcop := (ZMod.isUnit_iff_coprime n q).mp hu
  by_cases hn : (n : ℝ) < cutoff 3 q
  · exact hne (hall n hn0 hn hcop)
  · have hnlarge : (q : ℝ) / 2 ≤ n := hhalf.trans (le_of_not_gt hn)
    have hreflect : ((q - n : ℕ) : ZMod q) = -(n : ZMod q) := by
      rw [Nat.cast_sub hnq.le]
      simp
    have hsmall : ((q - n : ℕ) : ℝ) < cutoff 3 q := by
      rw [Nat.cast_sub hnq.le]
      have hnneq : (q : ℝ) / 2 ≠ n := by
        intro heq
        have : q = 2 * n := by exact_mod_cast (show (q : ℝ) = 2 * n by linarith)
        omega
      have hnstrict := lt_of_le_of_ne hnlarge hnneq
      linarith
    have hχreflect := hall (q - n) (by omega) hsmall
      ((Nat.coprime_self_sub_left hnq.le).mpr hcop)
    rw [hreflect, ← neg_one_mul, map_mul, hneg, one_mul] at hχreflect
    exact hne hχreflect

/-- Half the modulus lies below the constant-3 cutoff throughout [40,128].
This is a monotonicity argument, not an enumeration of moduli. -/
theorem half_le_cutoff_three_of_le_128 {q : ℕ} (hq : 40 ≤ q) (hq128 : q ≤ 128) :
    (q : ℝ) / 2 ≤ cutoff 3 q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlog0 := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast (by omega : 1 ≤ q))
  have hexp : Real.exp 2 ≤ 40 := by
    have he := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hlog128 : (4.85 : ℝ) ≤ Real.log 128 := by
    rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow]
    have := Bach.log_two_bounds.1
    norm_num only [Nat.cast_ofNat]
    linarith
  have hratio := Real.log_div_sqrt_antitoneOn
    (hexp.trans (by exact_mod_cast hq))
    (hexp.trans (by norm_num : (40 : ℝ) ≤ 128))
    (show (q : ℝ) ≤ 128 by exact_mod_cast hq128)
  have hsq0 := Real.sqrt_pos.mpr hq0
  have hs128 : 0 < Real.sqrt 128 := Real.sqrt_pos.mpr (by norm_num)
  have hcross := (div_le_div_iff₀ hs128 hsq0).mp hratio
  have hprod : 4.85 * Real.sqrt q ≤ Real.log q * Real.sqrt 128 :=
    (mul_le_mul_of_nonneg_right hlog128 hsq0.le).trans hcross
  have hsquare := mul_self_le_mul_self (by positivity : 0 ≤ 4.85 * Real.sqrt q) hprod
  have hsqq := Real.sq_sqrt hq0.le
  have hsq128 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 128)
  unfold cutoff
  nlinarith [sq_nonneg (Real.log (q : ℝ))]

/-- Every odd modulus through 128 satisfies the strict subgroup bound without
GRH. This includes composite moduli beyond the full-representative cutoff. -/
theorem exists_small_not_mem_three_of_odd_le_128 {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hodd : Odd q) (hq128 : q ≤ 128)
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  by_cases hq40 : q ≤ 40
  · exact exists_small_not_mem_three_of_le_forty hq hq40 H hH
  · obtain ⟨χ, hχ, htriv⟩ := separating_character H hH
    obtain ⟨n, hn, hB, hcop, hne⟩ := character_witness_three_of_odd_half_cutoff
      (by omega) hodd (half_le_cutoff_three_of_le_128 (by omega) hq128) χ hχ
    exact ⟨n, hn, hB, hcop, not_inSubgroup_of_character H χ htriv hne⟩

/-- A strict half-modulus cutoff on [40,150]. The endpoint uses
log(150/144) ≥ 1 - 144/150 and the factorization 144 = 2^4 * 3^2. -/
theorem half_lt_cutoff_three_of_le_150 {q : ℕ} (hq : 40 ≤ q) (hq150 : q ≤ 150) :
    (q : ℝ) / 2 < cutoff 3 q := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hlog0 := Real.log_nonneg (show (1 : ℝ) ≤ q by exact_mod_cast (by omega : 1 ≤ q))
  have hexp : Real.exp 2 ≤ 40 := by
    have he := Real.exp_one_lt_d9
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos 1]
  have hlog150 : (5.009 : ℝ) ≤ Real.log 150 := by
    have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 150 / 144)
    rw [Real.log_div (by norm_num) (by norm_num),
      show (144 : ℝ) = 2 ^ 4 * 3 ^ 2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at h
    have := Bach.log_two_bounds.1
    have := Bach.log_three_ge'
    norm_num at h
    linarith
  have hratio := Real.log_div_sqrt_antitoneOn
    (hexp.trans (by exact_mod_cast hq))
    (hexp.trans (by norm_num : (40 : ℝ) ≤ 150))
    (show (q : ℝ) ≤ 150 by exact_mod_cast hq150)
  have hsq0 := Real.sqrt_pos.mpr hq0
  have hs150 : 0 < Real.sqrt 150 := Real.sqrt_pos.mpr (by norm_num)
  have hcross := (div_le_div_iff₀ hs150 hsq0).mp hratio
  have hprod : 5.009 * Real.sqrt q ≤ Real.log q * Real.sqrt 150 :=
    (mul_le_mul_of_nonneg_right hlog150 hsq0.le).trans hcross
  have hsquare := mul_self_le_mul_self (by positivity : 0 ≤ 5.009 * Real.sqrt q) hprod
  have hsqq := Real.sq_sqrt hq0.le
  have hsq150 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 150)
  unfold cutoff
  nlinarith

/-- Reflection detects a nontrivial character once -1 is trivial and the
strict cutoff exceeds half the modulus. This applies to either parity. -/
theorem character_witness_three_of_neg_one {q : ℕ} [NeZero q]
    (hhalf : (q : ℝ) / 2 < cutoff 3 q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (hneg : χ (-1) = 1) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < cutoff 3 q ∧ Nat.Coprime n q ∧ χ n ≠ 1 := by
  obtain ⟨n, hn0, hnq, hu, hne⟩ := GRHMiller.exists_unit_lt_ne_one q χ hχ
  have hcop := (ZMod.isUnit_iff_coprime n q).mp hu
  by_cases hn : (n : ℝ) < cutoff 3 q
  · exact ⟨n, hn0, hn, hcop, hne⟩
  · have hreflect : ((q - n : ℕ) : ZMod q) = -(n : ZMod q) := by
      rw [Nat.cast_sub hnq.le]
      simp
    have hsmall : ((q - n : ℕ) : ℝ) < cutoff 3 q := by
      rw [Nat.cast_sub hnq.le]
      linarith [le_of_not_gt hn]
    refine ⟨q - n, by omega, hsmall, (Nat.coprime_self_sub_left hnq.le).mpr hcop, ?_⟩
    rw [hreflect, ← neg_one_mul, map_mul, hneg, one_mul]
    exact hne

/-- A product certificate for -1 converts small-unit triviality into a
reflection argument. Each factor and the final witness obey the strict cutoff. -/
theorem character_witness_three_of_neg_one_product {q : ℕ} [NeZero q]
    (hhalf : (q : ℝ) / 2 < cutoff 3 q)
    (a b c : ℕ)
    (ha : 0 < a ∧ 2 * a < q ∧ Nat.Coprime a q)
    (hb : 0 < b ∧ 2 * b < q ∧ Nat.Coprime b q)
    (hc : 0 < c ∧ 2 * c < q ∧ Nat.Coprime c q)
    (habc : q ∣ a * b * c + 1)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < cutoff 3 q ∧ Nat.Coprime n q ∧ χ n ≠ 1 := by
  by_contra hall
  push Not at hall
  have htriv : ∀ d : ℕ, 0 < d ∧ 2 * d < q ∧ Nat.Coprime d q → χ d = 1 := by
    intro d hd
    apply hall d hd.1 _ hd.2.2
    have : (2 : ℝ) * d < q := by exact_mod_cast hd.2.1
    linarith
  have hcast : (a : ZMod q) * (b : ZMod q) * (c : ZMod q) = -1 := by
    have hz := (ZMod.natCast_eq_zero_iff (a * b * c + 1) q).mpr habc
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hneg : χ (-1) = 1 := by
    rw [← hcast, map_mul, map_mul, htriv a ha, htriv b hb, htriv c hc, one_mul, one_mul]
  obtain ⟨n, hn, hB, hcop, hne⟩ := character_witness_three_of_neg_one hhalf χ hχ hneg
  exact hne (hall n hn hB hcop)

/-- Kernel-checked arithmetic certificates for the 55 even moduli in [42,150].
All factors are positive units strictly below half the modulus. -/
theorem neg_one_product_of_even_le_150 {q : ℕ} (hq : 42 ≤ q) (hq150 : q ≤ 150)
    (heven : Even q) :
    ∃ a b c : ℕ, (0 < a ∧ 2 * a < q ∧ Nat.Coprime a q) ∧
      (0 < b ∧ 2 * b < q ∧ Nat.Coprime b q) ∧
      (0 < c ∧ 2 * c < q ∧ Nat.Coprime c q) ∧ q ∣ a * b * c + 1 := by
  obtain ⟨k, rfl⟩ := heven
  have hklo : 21 ≤ k := by omega
  have hkhi : k ≤ 75 := by omega
  interval_cases k
  · exact ⟨1, 11, 19, by norm_num⟩
  · exact ⟨3, 9, 13, by norm_num⟩
  · exact ⟨1, 3, 15, by norm_num⟩
  · exact ⟨1, 5, 19, by norm_num⟩
  · exact ⟨1, 7, 7, by norm_num⟩
  · exact ⟨1, 3, 17, by norm_num⟩
  · exact ⟨1, 7, 23, by norm_num⟩
  · exact ⟨1, 5, 11, by norm_num⟩
  · exact ⟨1, 3, 19, by norm_num⟩
  · exact ⟨1, 7, 17, by norm_num⟩
  · exact ⟨1, 13, 19, by norm_num⟩
  · exact ⟨1, 3, 21, by norm_num⟩
  · exact ⟨1, 5, 13, by norm_num⟩
  · exact ⟨1, 5, 27, by norm_num⟩
  · exact ⟨1, 3, 23, by norm_num⟩
  · exact ⟨1, 11, 13, by norm_num⟩
  · exact ⟨1, 7, 21, by norm_num⟩
  · exact ⟨1, 3, 25, by norm_num⟩
  · exact ⟨1, 5, 31, by norm_num⟩
  · exact ⟨1, 11, 29, by norm_num⟩
  · exact ⟨1, 3, 27, by norm_num⟩
  · exact ⟨5, 11, 29, by norm_num⟩
  · exact ⟨1, 5, 17, by norm_num⟩
  · exact ⟨1, 3, 29, by norm_num⟩
  · exact ⟨1, 17, 37, by norm_num⟩
  · exact ⟨1, 7, 13, by norm_num⟩
  · exact ⟨1, 3, 31, by norm_num⟩
  · exact ⟨1, 5, 19, by norm_num⟩
  · exact ⟨1, 5, 39, by norm_num⟩
  · exact ⟨1, 3, 33, by norm_num⟩
  · exact ⟨1, 7, 29, by norm_num⟩
  · exact ⟨1, 9, 23, by norm_num⟩
  · exact ⟨1, 3, 35, by norm_num⟩
  · exact ⟨1, 5, 43, by norm_num⟩
  · exact ⟨1, 7, 47, by norm_num⟩
  · exact ⟨1, 3, 37, by norm_num⟩
  · exact ⟨1, 11, 31, by norm_num⟩
  · exact ⟨1, 5, 23, by norm_num⟩
  · exact ⟨1, 3, 39, by norm_num⟩
  · exact ⟨1, 7, 17, by norm_num⟩
  · exact ⟨1, 9, 27, by norm_num⟩
  · exact ⟨1, 3, 41, by norm_num⟩
  · exact ⟨1, 5, 25, by norm_num⟩
  · exact ⟨1, 5, 51, by norm_num⟩
  · exact ⟨1, 3, 43, by norm_num⟩
  · exact ⟨1, 17, 31, by norm_num⟩
  · exact ⟨1, 7, 19, by norm_num⟩
  · exact ⟨1, 3, 45, by norm_num⟩
  · exact ⟨1, 5, 55, by norm_num⟩
  · exact ⟨1, 9, 31, by norm_num⟩
  · exact ⟨1, 3, 47, by norm_num⟩
  · exact ⟨1, 7, 41, by norm_num⟩
  · exact ⟨1, 5, 29, by norm_num⟩
  · exact ⟨1, 3, 49, by norm_num⟩
  · exact ⟨1, 13, 23, by norm_num⟩

/-- Every modulus through 150 satisfies the strict constant-3 subgroup bound,
unconditionally. Odd moduli use the structural half-modulus argument; even
moduli above 40 use the small product certificates for -1. -/
theorem exists_small_not_mem_three_of_le_150 {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hq150 : q ≤ 150) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  by_cases hq40 : q ≤ 40
  · exact exists_small_not_mem_three_of_le_forty hq hq40 H hH
  · obtain ⟨χ, hχ, htriv⟩ := separating_character H hH
    have hhalf := half_lt_cutoff_three_of_le_150 (q := q) (by omega) hq150
    have hw : ∃ n : ℕ, 0 < n ∧ (n : ℝ) < cutoff 3 q ∧ Nat.Coprime n q ∧ χ n ≠ 1 := by
      rcases Nat.even_or_odd q with heven | hodd
      · obtain ⟨a, b, c, ha, hb, hc, habc⟩ :=
          neg_one_product_of_even_le_150 (q := q)
            (by obtain ⟨k, hk⟩ := heven; omega) hq150 heven
        exact character_witness_three_of_neg_one_product hhalf a b c ha hb hc habc χ hχ
      · exact character_witness_three_of_odd_half_cutoff (by omega) hodd hhalf.le χ hχ
    obtain ⟨n, hn, hB, hcop, hne⟩ := hw
    exact ⟨n, hn, hB, hcop, not_inSubgroup_of_character H χ htriv hne⟩

/-- Every prime modulus satisfies the requested subgroup bound under the
imported GRH, for arbitrary proper subgroups (not only quadratic residues). -/
theorem exists_small_not_mem_three_of_prime (hGRH : GRHMiller.DirichletLZerosOnLine)
    (p : ℕ) [Fact p.Prime] (H : Subgroup (ZMod p)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (p : ℝ) ^ 2 ∧
      Nat.Coprime n p ∧ ¬ InSubgroup H n := by
  obtain ⟨χ, hχ, htriv⟩ := separating_character H hH
  obtain ⟨n, hn, hB, hcop, hne⟩ := prime_character_witness hGRH p χ hχ
  exact ⟨n, hn, hB.trans_le (cutoff_mono_constant (by norm_num) p), hcop,
    not_inSubgroup_of_character H χ htriv hne⟩

end BachBound.Imported
