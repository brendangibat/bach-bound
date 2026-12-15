import Imports.UnitBounds

/-! Prime-power losses for the unit-only Bach argument. The geometric sum
retains the prime denominator before applying the tapered-kernel decay bound.
These estimates do not assert the remaining strict analytic comparison. -/

noncomputable section

namespace BachBound.Imported

open Finset ArithmeticFunction

/-- The radical divides the modulus, so its logarithm is at most `log q`. -/
theorem sum_log_primeFactors_le (q : ℕ) [NeZero q] :
    ∑ p ∈ q.primeFactors, Real.log p ≤ Real.log q := by
  rw [← Real.log_prod (fun p hp ↦ by
    exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero), ← Nat.cast_prod]
  exact Real.log_le_log
    (by exact_mod_cast (Finset.prod_pos fun p hp ↦
      (Nat.prime_of_mem_primeFactors hp).pos))
    (by exact_mod_cast (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q))
      (Nat.prod_primeFactors_dvd q)))

/-- Retain the full geometric-series denominator for each bad prime.
Unlike the coarser `≤ log q` bound, large prime factors have small cost. -/
theorem sum_vonMangoldt_div_nonunit_le_primeFactors (q N : ℕ) [NeZero q] :
    ∑ n ∈ (Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q), Λ n / (n : ℝ)
      ≤ ∑ p ∈ q.primeFactors, Real.log p / (p - 1) := by
  classical
  let S := (Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q)
  let P := q.primeFactors ×ˢ Icc 1 N
  let T := P.image (fun pk : ℕ × ℕ ↦ pk.1 ^ pk.2)
  let g : ℕ → ℝ := fun n ↦ Λ n / (n : ℝ)
  have hg0 : ∀ n, 0 ≤ g n := fun _ ↦ div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hmem : ∀ n ∈ S, g n ≠ 0 → n ∈ T := by
    intro n hn hgn
    have hΛ : Λ n ≠ 0 := fun h ↦ hgn (by simp [g, h])
    obtain ⟨hnI, hnu⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hnI
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hΛ)
    rw [Nat.coprime_pow_left_iff hk] at hnu
    have hpq : p ∣ q := by
      by_contra h
      exact hnu ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
    exact mem_image.mpr ⟨(p, k), mem_product.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hpq, NeZero.ne q⟩,
        mem_Icc.mpr ⟨hk, (Nat.lt_pow_self hp.one_lt).le.trans hnN⟩⟩, rfl⟩
  have hp_bound : ∀ p ∈ q.primeFactors,
      ∑ j ∈ Icc 1 N, g (p ^ j) ≤ Real.log p / (p - 1) := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    let r : ℝ := (p : ℝ)⁻¹
    have hr0 : 0 ≤ r := inv_nonneg.mpr (by linarith)
    have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hp1
    have hterm : ∀ j ∈ Icc 1 N, g (p ^ j) = Real.log p * r ^ j := by
      intro j hj
      have hj0 : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
      simp only [g, vonMangoldt_apply_pow hj0, vonMangoldt_apply_prime hpp,
        Nat.cast_pow, r, inv_pow, div_eq_mul_inv]
    rw [sum_congr rfl hterm, ← mul_sum]
    have hgeom : ∑ j ∈ Icc 1 N, r ^ j ≤ 1 / ((p : ℝ) - 1) := by
      change ∑ j ∈ Ico 1 (N + 1), r ^ j ≤ _
      refine (geom_sum_Ico_le_of_lt_one hr0 hr1).trans_eq ?_
      dsimp [r]
      rw [pow_one]
      field_simp
    calc Real.log p * ∑ j ∈ Icc 1 N, r ^ j
        ≤ Real.log p * (1 / ((p : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_left hgeom (Real.log_nonneg hp1.le)
      _ = Real.log p / (p - 1) := by ring
  calc ∑ n ∈ S, g n = ∑ n ∈ S.filter (· ∈ T), g n :=
        (sum_filter_of_ne fun n hn h ↦ hmem n hn h).symm
    _ ≤ ∑ n ∈ T, g n :=
        sum_le_sum_of_subset_of_nonneg (fun _ hn ↦ (mem_filter.mp hn).2) fun n _ _ ↦ hg0 n
    _ ≤ ∑ pk ∈ P, g (pk.1 ^ pk.2) := sum_image_le_of_nonneg fun n _ ↦ hg0 n
    _ = ∑ p ∈ q.primeFactors, ∑ j ∈ Icc 1 N, g (p ^ j) := sum_product _ _ _
    _ ≤ ∑ p ∈ q.primeFactors, Real.log p / (p - 1) := sum_le_sum hp_bound

/-- Split the prime cost at an arbitrary real threshold. Only the small primes
are paid individually; the tail costs at most `log q / (B - 1)`. -/
theorem primeFactors_cost_le_split (q : ℕ) [NeZero q] {B : ℝ} (hB : 1 < B) :
    ∑ p ∈ q.primeFactors, Real.log p / (p - 1)
      ≤ (∑ p ∈ q.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < B), Real.log p / (p - 1))
        + Real.log q / (B - 1) := by
  classical
  have htail : ∑ p ∈ q.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) < B), Real.log p / (p - 1)
      ≤ Real.log q / (B - 1) := by
    calc _ ≤ ∑ p ∈ q.primeFactors.filter (fun p : ℕ ↦ ¬ (p : ℝ) < B), Real.log p / (B - 1) := by
          apply sum_le_sum
          intro p hp
          obtain ⟨hp, hpB⟩ := mem_filter.mp hp
          exact div_le_div_of_nonneg_left
            (Real.log_nonneg (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le))
            (by linarith) (by linarith [le_of_not_gt hpB])
      _ ≤ ∑ p ∈ q.primeFactors, Real.log p / (B - 1) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p hp _ ↦
            div_nonneg (Real.log_nonneg
              (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).one_lt.le)) (by linarith)
      _ = (∑ p ∈ q.primeFactors, Real.log p) / (B - 1) := (sum_div _ _ _).symm
      _ ≤ Real.log q / (B - 1) := div_le_div_of_nonneg_right
          (sum_log_primeFactors_le q) (by linarith)
  have hsplit := sum_filter_add_sum_filter_not q.primeFactors
    (fun p : ℕ ↦ (p : ℝ) < B) (fun p : ℕ ↦ Real.log p / ((p : ℝ) - 1))
  linarith

/-- A fully numerical version of the split, using `log p ≤ p-1` for the
small-prime part. The threshold is free and can be chosen for a closing bound. -/
theorem primeFactors_cost_le_threshold (q B : ℕ) [NeZero q] (hB : 2 ≤ B) :
    ∑ p ∈ q.primeFactors, Real.log p / (p - 1)
      ≤ B + Real.log q / (B - 1) := by
  classical
  have hB' : (1 : ℝ) < B := by exact_mod_cast (by omega : 1 < B)
  have hsmall : ∑ p ∈ q.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < B), Real.log p / (p - 1)
      ≤ (B : ℝ) := by
    let S : Finset ℕ := q.primeFactors.filter (fun p : ℕ ↦ (p : ℝ) < B)
    have hsub : S ⊆ range B := by
      intro p hp
      exact mem_range.mpr (by exact_mod_cast (mem_filter.mp hp).2)
    calc ∑ p ∈ S, Real.log p / (p - 1) ≤ ∑ _p ∈ S, (1 : ℝ) := by
          apply sum_le_sum
          intro p hp
          have hp1 : (1 : ℝ) < p := by
            exact_mod_cast (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).one_lt
          rw [div_le_one (by linarith)]
          exact Real.log_le_sub_one_of_pos (by linarith)
      _ = (S.card : ℝ) := by simp
      _ ≤ B := by exact_mod_cast (card_le_card hsub).trans_eq (card_range B)
  exact (primeFactors_cost_le_split q hB').trans (add_le_add hsmall le_rfl)

/-- An elementary prime-count bound sufficient for the polynomial-in-`a`
remainder of the tapered-kernel loss. -/
theorem primeFactors_card_le_log (q : ℕ) [NeZero q] :
    (q.primeFactors.card : ℝ) ≤ Real.log q / Real.log 2 := by
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [le_div_iff₀ hl2]
  calc (q.primeFactors.card : ℝ) * Real.log 2
      = ∑ _p ∈ q.primeFactors, Real.log 2 := by simp
    _ ≤ ∑ p ∈ q.primeFactors, Real.log p := by
      apply sum_le_sum
      intro p hp
      exact Real.log_le_log (by norm_num)
        (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le)
    _ ≤ Real.log q := sum_log_primeFactors_le q

open Zeta23 Zeta23.EF Zeta23.ThmE GRHMiller

/-- Pointwise tapered-kernel loss. This exports the decay step used internally
by `ankeny_N_decay4`, without replacing the prime-dependent sum by `log q`. -/
theorem tapered_weight_le {a : ℝ} {n : ℕ} (hn : 0 < n)
    (hnx : (n : ℝ) ≤ Real.exp (2 * a)) :
    Λ n / Real.sqrt n *
        (2 * ‖weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)‖)
      ≤ Real.exp a * (Λ n / (n : ℝ)) + 2 * a * Λ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hu0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hu2 : Real.log n ≤ 2 * a := by
    rw [← Real.log_exp (2 * a)]
    exact Real.log_le_log hn0 hnx
  have hk := norm_weilTest_testFnN_le_decay (a := a) hu2
  let u := Real.log n
  let s := Real.exp (u / 2)
  have hs0 : 0 < s := Real.exp_pos _
  have hsq : Real.sqrt n = s := by dsimp [s, u]; rw [exp_log_div_two hn0]
  have hn_eq : (n : ℝ) = s ^ 2 := by
    dsimp [s]
    rw [sq, ← Real.exp_add, show u / 2 + u / 2 = u by ring, Real.exp_log hn0]
  have hea : Real.exp (a - u / 2) = Real.exp a / s := by dsimp [s]; rw [Real.exp_sub]
  have hΛ := vonMangoldt_nonneg (n := n)
  have hsh : 2 * Real.sinh (a - u / 2) ≤ Real.exp (a - u / 2) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos (-(a - u / 2))]
  have hch : Real.cosh (u / 2) ≤ s := by
    dsimp [s]
    rw [Real.cosh_eq]
    have : Real.exp (-(u / 2)) ≤ Real.exp (u / 2) := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hau : 0 ≤ a - u / 2 := by linarith
  have h2k : 2 * ‖weilTest (Narrow.testFnN a) (Narrow.testFnN a) u‖
      ≤ Real.exp a / s + 2 * a * s := by
    have : (a - u / 2) * Real.cosh (u / 2) ≤ a * s := by
      have := mul_le_mul_of_nonneg_left hch hau
      nlinarith [hs0]
    rw [← hea]
    linarith
  rw [hsq]
  calc Λ n / s * (2 * ‖weilTest (Narrow.testFnN a) (Narrow.testFnN a) u‖)
      ≤ Λ n / s * (Real.exp a / s + 2 * a * s) :=
        mul_le_mul_of_nonneg_left h2k (div_nonneg hΛ hs0.le)
    _ = Real.exp a * (Λ n / (n : ℝ)) + 2 * a * Λ n := by
        rw [hn_eq]
        field_simp

/-- A finite, prime-dependent bound for the actual bad-prime kernel weights. -/
theorem tapered_nonunit_loss_le (q : ℕ) [NeZero q] {a : ℝ} (ha : 0 ≤ a) :
    ∑ n ∈ (Ioc 0 ⌊Real.exp (2 * a)⌋₊).filter (fun n ↦ ¬ Nat.Coprime n q),
      Λ n / Real.sqrt n *
        (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re)
      ≤ Real.exp a * (∑ p ∈ q.primeFactors, Real.log p / (p - 1))
        + 4 * a ^ 2 * (q.primeFactors.card : ℝ) := by
  classical
  let N := ⌊Real.exp (2 * a)⌋₊
  let S := (Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q)
  have hlogN : Real.log (N : ℝ) ≤ 2 * a := by
    rcases Nat.eq_zero_or_pos N with h0 | h0
    · rw [h0]; simp; linarith
    · exact (Real.log_le_log (by exact_mod_cast h0)
        (Nat.floor_le (Real.exp_pos _).le)).trans (Real.log_exp _).le
  have hB : ∑ n ∈ S, Λ n ≤ (q.primeFactors.card : ℝ) * (2 * a) := by
    have hB := sum_vonMangoldt_nonunit_le_omega q N
    simp only [ZMod.isUnit_iff_coprime] at hB
    exact hB.trans (mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg _))
  calc ∑ n ∈ S, Λ n / Real.sqrt n *
        (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re)
      ≤ ∑ n ∈ S, (Real.exp a * (Λ n / (n : ℝ)) + 2 * a * Λ n) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hnI, _⟩ := mem_filter.mp hn
        obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hnI
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num))
          (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _))).trans
          (tapered_weight_le hn0
            ((Nat.cast_le.mpr hnN).trans (Nat.floor_le (Real.exp_pos _).le)))
    _ = Real.exp a * (∑ n ∈ S, Λ n / (n : ℝ)) + 2 * a * (∑ n ∈ S, Λ n) := by
        rw [sum_add_distrib, mul_sum, mul_sum]
    _ ≤ Real.exp a * (∑ p ∈ q.primeFactors, Real.log p / (p - 1))
        + 2 * a * ((q.primeFactors.card : ℝ) * (2 * a)) :=
      add_le_add (mul_le_mul_of_nonneg_left
        (sum_vonMangoldt_div_nonunit_le_primeFactors q N) (Real.exp_pos a).le)
        (mul_le_mul_of_nonneg_left hB (by positivity))
    _ = _ := by ring

/-- Summing the declining prime-power weights costs at most one square,
rather than bounding every summand by its value at the left endpoint. -/
theorem prime_power_triangle_le (a l : ℝ) (m : ℕ) :
    ∑ j ∈ Icc 1 m, l * (a - j * l / 2) ≤ a ^ 2 := by
  have heq : ∑ j ∈ Icc 1 m, l * (a - j * l / 2) =
      m * a * l - l ^ 2 * m * (m + 1) / 4 := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [sum_Icc_succ_top (by omega : 1 ≤ m + 1), ih]
      push_cast
      ring
  rw [heq]
  nlinarith [sq_nonneg (a - m * l / 2),
    mul_nonneg (sq_nonneg l) (Nat.cast_nonneg (α := ℝ) m)]

/-- The triangular nonunit sum, with the prime powers counted exactly. -/
theorem nonunit_triangle_le (q : ℕ) [NeZero q] {a : ℝ} (ha : 0 ≤ a) :
    ∑ n ∈ (Ioc 0 ⌊Real.exp (2 * a)⌋₊).filter (fun n ↦ ¬ Nat.Coprime n q),
      Λ n * (a - Real.log n / 2) ≤ a ^ 2 * (q.primeFactors.card : ℝ) := by
  classical
  let N := ⌊Real.exp (2 * a)⌋₊
  let S := (Ioc 0 N).filter (fun n ↦ ¬ Nat.Coprime n q)
  let P := q.primeFactors.sigma (fun p ↦ Icc 1 (Nat.log p N))
  let T := P.image (fun pk : (_ : ℕ) × ℕ ↦ pk.1 ^ pk.2)
  let g : ℕ → ℝ := fun n ↦ Λ n * max 0 (a - Real.log n / 2)
  have hg0 : ∀ n, 0 ≤ g n := fun n ↦ mul_nonneg vonMangoldt_nonneg (le_max_left _ _)
  have hlog : ∀ n : ℕ, 0 < n → n ≤ N → Real.log n ≤ 2 * a := by
    intro n hn hnN
    exact (Real.log_le_log (by exact_mod_cast hn)
      ((Nat.cast_le.mpr hnN).trans (Nat.floor_le (Real.exp_pos _).le))).trans
      (Real.log_exp _).le
  have hmem : ∀ n ∈ S, g n ≠ 0 → n ∈ T := by
    intro n hn hgn
    have hΛ : Λ n ≠ 0 := fun h ↦ hgn (by simp [g, h])
    obtain ⟨hnI, hnu⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hnI
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hΛ)
    rw [Nat.coprime_pow_left_iff hk] at hnu
    have hpq : p ∣ q := by
      by_contra h
      exact hnu ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
    exact mem_image.mpr ⟨⟨p, k⟩, mem_sigma.mpr
      ⟨Nat.mem_primeFactors.mpr ⟨hp, hpq, NeZero.ne q⟩,
        mem_Icc.mpr ⟨hk, Nat.le_log_of_pow_le hp.one_lt hnN⟩⟩, rfl⟩
  have hp_bound : ∀ p ∈ q.primeFactors,
      ∑ j ∈ Icc 1 (Nat.log p N), g (p ^ j) ≤ a ^ 2 := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hN : N ≠ 0 := by
      have : 1 ≤ N := Nat.le_floor (by simpa using Real.one_le_exp (by linarith : 0 ≤ 2 * a))
      omega
    have hterm : ∀ j ∈ Icc 1 (Nat.log p N),
        g (p ^ j) = Real.log p * (a - j * Real.log p / 2) := by
      intro j hj
      obtain ⟨hj0, hjN⟩ := mem_Icc.mp hj
      have hpn : p ^ j ≤ N := (Nat.pow_le_pow_right hpp.pos hjN).trans (Nat.pow_log_le_self p hN)
      have hl := hlog (p ^ j) (pow_pos hpp.pos _) hpn
      dsimp only [g]
      rw [max_eq_right (by linarith : 0 ≤ a - Real.log (p ^ j : ℕ) / 2)]
      simp only [vonMangoldt_apply_pow (by omega : j ≠ 0), vonMangoldt_apply_prime hpp,
        Nat.cast_pow, Real.log_pow]
    rw [sum_congr rfl hterm]
    exact prime_power_triangle_le _ _ _
  calc ∑ n ∈ S, Λ n * (a - Real.log n / 2) = ∑ n ∈ S, g n := by
        apply sum_congr rfl
        intro n hn
        have hnI := mem_Ioc.mp (mem_filter.mp hn).1
        have := hlog n hnI.1 hnI.2
        simp [g, max_eq_right (by linarith : 0 ≤ a - Real.log n / 2)]
    _ = ∑ n ∈ S.filter (· ∈ T), g n :=
        (sum_filter_of_ne fun n hn h ↦ hmem n hn h).symm
    _ ≤ ∑ n ∈ T, g n :=
        sum_le_sum_of_subset_of_nonneg (fun _ hn ↦ (mem_filter.mp hn).2) fun n _ _ ↦ hg0 n
    _ ≤ ∑ pk ∈ P, g (pk.1 ^ pk.2) := sum_image_le_of_nonneg fun n _ ↦ hg0 n
    _ = ∑ p ∈ q.primeFactors, ∑ j ∈ Icc 1 (Nat.log p N), g (p ^ j) := sum_sigma _ _ _
    _ ≤ ∑ _p ∈ q.primeFactors, a ^ 2 := sum_le_sum hp_bound
    _ = _ := by simp [mul_comm]

/-- Retain the declining weight and the exact cosh expression. -/
theorem tapered_weight_le_triangle {a : ℝ} {n : ℕ} (hn : 0 < n)
    (hnx : (n : ℝ) ≤ Real.exp (2 * a)) :
    Λ n / Real.sqrt n *
        (2 * ‖weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)‖)
      ≤ (Real.exp a + a) * (Λ n / (n : ℝ)) + Λ n * (a - Real.log n / 2) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hu0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hu2 : Real.log n ≤ 2 * a :=
    (Real.log_le_log hn0 hnx).trans (Real.log_exp _).le
  let u := Real.log n
  let s := Real.exp (u / 2)
  have hs0 : 0 < s := Real.exp_pos _
  have hsq : Real.sqrt n = s := by dsimp [s, u]; rw [exp_log_div_two hn0]
  have hn_eq : (n : ℝ) = s ^ 2 := by
    dsimp [s]
    rw [sq, ← Real.exp_add, show u / 2 + u / 2 = u by ring, Real.exp_log hn0]
  have hea : Real.exp (a - u / 2) = Real.exp a / s := by dsimp [s]; rw [Real.exp_sub]
  have hch : 2 * Real.cosh (u / 2) = s + s⁻¹ := by
    rw [Real.cosh_eq, Real.exp_neg]; dsimp [s]; ring
  have hsh : 2 * Real.sinh (a - u / 2) ≤ Real.exp a / s := by
    rw [← hea, Real.sinh_eq]
    linarith [Real.exp_pos (-(a - u / 2))]
  have hk := norm_weilTest_testFnN_le_decay (a := a) hu2
  have h2k : 2 * ‖weilTest (Narrow.testFnN a) (Narrow.testFnN a) u‖
      ≤ Real.exp a / s + (a - u / 2) * (s + s⁻¹) := by
    rw [← hch]
    nlinarith only [hk, hsh]
  have hbound := mul_le_mul_of_nonneg_left h2k (div_nonneg (vonMangoldt_nonneg (n := n)) hs0.le)
  rw [hsq]
  have heq : Λ n / s * (Real.exp a / s + (a - u / 2) * (s + s⁻¹)) =
      (Real.exp a + a) * (Λ n / (n : ℝ)) + Λ n * (a - u / 2) -
        (Λ n / (n : ℝ)) * (u / 2) := by
    rw [hn_eq]; field_simp; ring
  rw [heq] at hbound
  have hnn : 0 ≤ (Λ n / (n : ℝ)) * (u / 2) :=
    mul_nonneg (div_nonneg vonMangoldt_nonneg hn0.le) (by dsimp [u]; linarith)
  linarith only [hbound, hnn]

/-- A sharper nonunit loss: the polynomial remainder has coefficient one. -/
theorem tapered_nonunit_loss_le_triangle (q : ℕ) [NeZero q] {a : ℝ} (ha : 0 ≤ a) :
    ∑ n ∈ (Ioc 0 ⌊Real.exp (2 * a)⌋₊).filter (fun n ↦ ¬ Nat.Coprime n q),
      Λ n / Real.sqrt n *
        (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re)
      ≤ (Real.exp a + a) * (∑ p ∈ q.primeFactors, Real.log p / (p - 1))
        + a ^ 2 * (q.primeFactors.card : ℝ) := by
  classical
  let S := (Ioc 0 ⌊Real.exp (2 * a)⌋₊).filter (fun n ↦ ¬ Nat.Coprime n q)
  calc ∑ n ∈ S, Λ n / Real.sqrt n *
        (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re)
      ≤ ∑ n ∈ S, ((Real.exp a + a) * (Λ n / (n : ℝ)) + Λ n * (a - Real.log n / 2)) := by
        apply sum_le_sum
        intro n hn
        obtain ⟨hn0, hnN⟩ := mem_Ioc.mp (mem_filter.mp hn).1
        exact (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Complex.re_le_norm _) (by norm_num))
          (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _))).trans
          (tapered_weight_le_triangle hn0
            ((Nat.cast_le.mpr hnN).trans (Nat.floor_le (Real.exp_pos _).le)))
    _ = (Real.exp a + a) * (∑ n ∈ S, Λ n / (n : ℝ)) +
        ∑ n ∈ S, Λ n * (a - Real.log n / 2) := by rw [sum_add_distrib, mul_sum]
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left
        (sum_vonMangoldt_div_nonunit_le_primeFactors q _) (by positivity))
        (nonunit_triangle_le q ha)

/-- The two disjoint conductor losses together cost at most twice the loss
at primes of the original modulus. The sharper separated bound remains usable. -/
theorem conductor_losses_le_twice_nonunit {q c : ℕ} (hcq : c ∣ q)
    (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ s, 0 ≤ w n) :
    (∑ n ∈ s with ¬ Nat.Coprime n c, w n)
        + 2 * (∑ n ∈ s with Nat.Coprime n c ∧ ¬ Nat.Coprime n q, w n)
      ≤ 2 * (∑ n ∈ s with ¬ Nat.Coprime n q, w n) := by
  classical
  simp only [sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have himp : Nat.Coprime n q → Nat.Coprime n c := fun h ↦ h.of_dvd_right hcq
  have hnonneg := hw n hn
  split_ifs <;> grind

/-- Only the primes missing from the conductor need the second loss.
They divide q/c, so their cost can be charged against the conductor saving. -/
theorem conductor_losses_le_nonunit_add_quotient {q c : ℕ} (hcq : c ∣ q)
    (s : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ n ∈ s, 0 ≤ w n) :
    (∑ n ∈ s with ¬ Nat.Coprime n c, w n)
        + 2 * (∑ n ∈ s with Nat.Coprime n c ∧ ¬ Nat.Coprime n q, w n)
      ≤ (∑ n ∈ s with ¬ Nat.Coprime n q, w n)
        + (∑ n ∈ s with ¬ Nat.Coprime n (q / c), w n) := by
  classical
  simp only [sum_filter, mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  intro n hn
  have himp : Nat.Coprime n q → Nat.Coprime n c := fun h ↦ h.of_dvd_right hcq
  have hmul : Nat.Coprime n c → Nat.Coprime n (q / c) → Nat.Coprime n q := by
    intro hc hr
    rw [← Nat.div_mul_cancel hcq, Nat.coprime_mul_iff_right]
    exact ⟨hr, hc⟩
  have hnonneg := hw n hn
  split_ifs <;> grind

/-- The prime-side lower bound with a numerical loss majorant for the tapered
test. It consumes the new loss estimate in the unit-only character argument. -/
theorem primeSide_tapered_ge {q c : ℕ} [NeZero q] (hcq : c ∣ q)
    (ψ : DirichletCharacter ℂ c) {a : ℝ} (ha : 0 ≤ a)
    (hmargin : Real.exp (2 * a) < cutoff 3 q)
    (hsmall : ∀ n : ℕ, 0 < n → (n : ℝ) < cutoff 3 q → Nat.Coprime n q → ψ n = 1) :
    (∑ n ∈ Ioc 0 ⌊Real.exp (2 * a)⌋₊,
        Λ n / Real.sqrt n *
          (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re))
        - 2 * (Real.exp a * (∑ p ∈ q.primeFactors, Real.log p / (p - 1))
          + 4 * a ^ 2 * (q.primeFactors.card : ℝ))
      ≤ (primeSide ψ (weilTest (Narrow.testFnN a) (Narrow.testFnN a))).re := by
  let f := Narrow.testFnN a
  have hfL : tsupport f ⊆ Set.Icc (-(2 * a / 2)) (2 * a / 2) := by
    rw [show 2 * a / 2 = a by ring]
    exact Narrow.tsupport_testFnN_subset a
  have hreal : ∀ u, (weilTest f f u).im = 0 := by
    intro u
    rw [Narrow.weilTest_testFnN]
    exact Complex.ofReal_im _
  have hw : ∀ n ∈ Ioc 0 ⌊Real.exp (2 * a)⌋₊,
      0 ≤ Λ n / Real.sqrt n * (2 * (weilTest f f (Real.log n)).re) := by
    intro n _
    exact mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num) (Narrow.weilTest_testFnN_re_nonneg a _))
  have hlow := primeSide_ge_conductor_losses hcq ψ (weilTest_self_neg f) hreal
    (Narrow.weilTest_testFnN_re_nonneg a) (tsupport_weilTest_subset hfL hfL) hmargin hsmall
  have hloss := conductor_losses_le_twice_nonunit hcq _ _ hw
  have hbound := tapered_nonunit_loss_le q ha
  dsimp only at hlow
  linarith

/-- The unit-only character argument with the triangular loss estimate. -/
theorem primeSide_tapered_ge_triangle {q c : ℕ} [NeZero q] (hcq : c ∣ q)
    (ψ : DirichletCharacter ℂ c) {a : ℝ} (ha : 0 ≤ a)
    (hmargin : Real.exp (2 * a) < cutoff 3 q)
    (hsmall : ∀ n : ℕ, 0 < n → (n : ℝ) < cutoff 3 q → Nat.Coprime n q → ψ n = 1) :
    (∑ n ∈ Ioc 0 ⌊Real.exp (2 * a)⌋₊,
        Λ n / Real.sqrt n *
          (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re))
        - 2 * ((Real.exp a + a) * (∑ p ∈ q.primeFactors, Real.log p / (p - 1))
          + a ^ 2 * (q.primeFactors.card : ℝ))
      ≤ (primeSide ψ (weilTest (Narrow.testFnN a) (Narrow.testFnN a))).re := by
  let f := Narrow.testFnN a
  have hfL : tsupport f ⊆ Set.Icc (-(2 * a / 2)) (2 * a / 2) := by
    rw [show 2 * a / 2 = a by ring]
    exact Narrow.tsupport_testFnN_subset a
  have hreal : ∀ u, (weilTest f f u).im = 0 := by
    intro u
    rw [Narrow.weilTest_testFnN]
    exact Complex.ofReal_im _
  have hw : ∀ n ∈ Ioc 0 ⌊Real.exp (2 * a)⌋₊,
      0 ≤ Λ n / Real.sqrt n * (2 * (weilTest f f (Real.log n)).re) := by
    intro n _
    exact mul_nonneg (div_nonneg vonMangoldt_nonneg (Real.sqrt_nonneg _))
      (mul_nonneg (by norm_num) (Narrow.weilTest_testFnN_re_nonneg a _))
  have hlow := primeSide_ge_conductor_losses hcq ψ (weilTest_self_neg f) hreal
    (Narrow.weilTest_testFnN_re_nonneg a) (tsupport_weilTest_subset hfL hfL) hmargin hsmall
  have hloss := conductor_losses_le_twice_nonunit hcq _ _ hw
  have hbound := tapered_nonunit_loss_le_triangle q ha
  dsimp only at hlow
  linarith

/-- The same prime-side estimate with no factorization-dependent quantities.
In particular the leading loss coefficient can be reduced by increasing B. -/
theorem primeSide_tapered_ge_threshold {q c : ℕ} [NeZero q] (hcq : c ∣ q)
    (ψ : DirichletCharacter ℂ c) {a : ℝ} (ha : 0 ≤ a)
    (B : ℕ) (hB : 2 ≤ B) (hmargin : Real.exp (2 * a) < cutoff 3 q)
    (hsmall : ∀ n : ℕ, 0 < n → (n : ℝ) < cutoff 3 q → Nat.Coprime n q → ψ n = 1) :
    (∑ n ∈ Ioc 0 ⌊Real.exp (2 * a)⌋₊,
        Λ n / Real.sqrt n *
          (2 * (weilTest (Narrow.testFnN a) (Narrow.testFnN a) (Real.log n)).re))
        - 2 * (Real.exp a * (B + Real.log q / (B - 1))
          + 4 * a ^ 2 * (Real.log q / Real.log 2))
      ≤ (primeSide ψ (weilTest (Narrow.testFnN a) (Narrow.testFnN a))).re := by
  have hlow := primeSide_tapered_ge hcq ψ ha hmargin hsmall
  have hcost := mul_le_mul_of_nonneg_left (primeFactors_cost_le_threshold q B hB)
    (Real.exp_pos a).le
  have hcard := mul_le_mul_of_nonneg_left (primeFactors_card_le_log q)
    (show 0 ≤ 4 * a ^ 2 by positivity)
  linarith

end BachBound.Imported
