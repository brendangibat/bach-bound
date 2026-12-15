import Mathlib

open ArithmeticFunction Finset Real
open scoped Nat

noncomputable section
namespace Bach

/-- `log M! = Σ_{d ≤ M} Λ(d) ⌊M/d⌋`. -/
theorem log_factorial_eq_sum (M : ℕ) :
    Real.log (M ! : ℝ) = ∑ d ∈ Ioc 0 M, Λ d * ((M / d : ℕ) : ℝ) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), ih]
    have hsplit : ∑ d ∈ Ioc 0 (M + 1), Λ d * (((M + 1) / d : ℕ) : ℝ)
        = ∑ d ∈ Ioc 0 (M + 1), Λ d * ((M / d : ℕ) : ℝ)
          + ∑ d ∈ Ioc 0 (M + 1), Λ d * (if d ∣ M + 1 then 1 else 0) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl (fun d hd => ?_)
      rw [Nat.succ_div]
      split_ifs <;> push_cast <;> try ring
    have hext : ∑ d ∈ Ioc 0 (M + 1), Λ d * ((M / d : ℕ) : ℝ) = ∑ d ∈ Ioc 0 M, Λ d * ((M / d : ℕ) : ℝ) := by
      rw [show Ioc 0 (M + 1) = insert (M + 1) (Ioc 0 M) by
        ext x; simp [Nat.lt_succ_iff]; omega, sum_insert (by simp)]
      simp [Nat.div_eq_of_lt (Nat.lt_succ_self M)]
    have hdiv : ∑ d ∈ Ioc 0 (M + 1), Λ d * (if d ∣ M + 1 then 1 else 0) = Real.log ((M + 1 : ℕ) : ℝ) := by
      rw [← vonMangoldt_sum]
      simp only [mul_ite, mul_one, mul_zero]
      rw [← sum_filter]
      congr 1
    rw [hsplit, hext, hdiv]
    push_cast; ring

/-- Chebyshev's weight `⌊M⌋ − ⌊M/2⌋ − ⌊M/3⌋ − ⌊M/5⌋ + ⌊M/30⌋ ≤ 1`. -/
theorem cheb_weight_le_one (M : ℕ) :
    (M : ℤ) - (M / 2 : ℕ) - (M / 3 : ℕ) - (M / 5 : ℕ) + (M / 30 : ℕ) ≤ 1 := by
  obtain ⟨q, r, hr, rfl⟩ : ∃ q r, r < 30 ∧ M = 30 * q + r := ⟨M / 30, M % 30, Nat.mod_lt _ (by norm_num),
    (Nat.div_add_mod M 30).symm⟩
  have h2 : (30 * q + r) / 2 = 15 * q + r / 2 := by omega
  have h3 : (30 * q + r) / 3 = 10 * q + r / 3 := by omega
  have h5 : (30 * q + r) / 5 = 6 * q + r / 5 := by omega
  have h30 : (30 * q + r) / 30 = q + r / 30 := by omega
  rw [h2, h3, h5, h30]
  push_cast
  have : (r : ℤ) - (r : ℤ) / 2 - (r : ℤ) / 3 - (r : ℤ) / 5 + (r : ℤ) / 30 ≤ 1 := by
    interval_cases r <;> decide
  linarith

end Bach

namespace Bach

theorem log_factorial_div_eq_sum (N k : ℕ) :
    Real.log ((N / k) ! : ℝ) = ∑ d ∈ Ioc 0 N, Λ d * (((N / d) / k : ℕ) : ℝ) := by
  rw [log_factorial_eq_sum]
  have hsub : Ioc 0 (N / k) ⊆ Ioc 0 N := Ioc_subset_Ioc_right (Nat.div_le_self N k)
  rw [← sum_subset hsub (fun d hd hnot => by
    simp only [mem_Ioc, not_and, not_le] at hd hnot
    rw [show N / d / k = N / k / d by rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm],
      Nat.div_eq_of_lt (hnot hd.1)]
    simp)]
  refine sum_congr rfl (fun d _ => ?_)
  rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm k d, mul_comm]

/-- **Chebyshev's lower bound, combinatorial form.** -/
theorem psi_ge_combo (N : ℕ) :
    Real.log (N ! : ℝ) - Real.log ((N / 2) ! : ℝ) - Real.log ((N / 3) ! : ℝ)
      - Real.log ((N / 5) ! : ℝ) + Real.log ((N / 30) ! : ℝ) ≤ ∑ n ∈ Ioc 0 N, Λ n := by
  rw [log_factorial_eq_sum N, log_factorial_div_eq_sum N 2, log_factorial_div_eq_sum N 3,
    log_factorial_div_eq_sum N 5, log_factorial_div_eq_sum N 30, ← sum_sub_distrib,
    ← sum_sub_distrib, ← sum_sub_distrib, ← sum_add_distrib]
  refine sum_le_sum (fun d _ => ?_)
  have hw := cheb_weight_le_one (N / d)
  have hwR : (((N / d : ℕ) : ℝ) - ((N / d / 2 : ℕ) : ℝ) - ((N / d / 3 : ℕ) : ℝ) - ((N / d / 5 : ℕ) : ℝ)
      + ((N / d / 30 : ℕ) : ℝ)) ≤ 1 := by
    have := (Int.cast_le (R := ℝ)).mpr hw
    simp only [Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_one] at this
    linarith
  have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
  nlinarith [mul_le_mul_of_nonneg_left hwR hΛ]

end Bach

namespace Bach

theorem log_factorial_le_stirling {n : ℕ} (hn : n ≠ 0) :
    Real.log (n ! : ℝ) ≤ n * Real.log n - n + Real.log n / 2 + 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hanti := Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  simp only [Function.comp, Nat.succ_eq_add_one, zero_add] at hanti
  rw [Stirling.stirlingSeq_one] at hanti
  have hpos : 0 < √(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1) := by positivity
  have hfac : ((m + 1) ! : ℝ) ≤ Real.exp 1 / √2 * (√(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1)) := by
    have := hanti
    unfold Stirling.stirlingSeq at this
    rwa [div_le_iff₀ hpos] at this
  have hm : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  calc Real.log ((m + 1) ! : ℝ)
      ≤ Real.log (Real.exp 1 / √2 * (√(2 * ((m + 1 : ℕ) : ℝ)) * (((m + 1 : ℕ) : ℝ) / Real.exp 1) ^ (m + 1))) :=
        Real.log_le_log (by positivity) hfac
    _ = _ := by
        rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity), Real.log_exp, Real.log_sqrt (by norm_num),
          Real.log_sqrt (by positivity), Real.log_mul (by norm_num) hm.ne', Real.log_pow,
          Real.log_div hm.ne' (by positivity), Real.log_exp]
        push_cast; ring

/-- `F(y) = y log y − y` is monotone on `[1, ∞)`. -/
theorem F_mono {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    x * Real.log x - x ≤ y * Real.log y - y := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := by linarith
  have h1 : 1 - x / y ≤ Real.log (y / x) := by
    have := Real.add_one_le_exp (Real.log (y / x))
    have h := Real.log_le_sub_one_of_pos (show 0 < x / y by positivity)
    rw [Real.log_div hx0.ne' hy0.ne'] at h
    rw [Real.log_div hy0.ne' hx0.ne']
    linarith
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  rw [Real.log_div hy0.ne' hx0.ne'] at h1
  have : y * (1 - x / y) = y - x := by field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 hy0.le, mul_nonneg (sub_nonneg.mpr hxy) hlx]

/-- `F(y) − F(y−1) ≤ log y` for `y ≥ 2`. -/
theorem F_sub_one_ge {y : ℝ} (hy : 2 ≤ y) :
    y * Real.log y - y - Real.log y ≤ (y - 1) * Real.log (y - 1) - (y - 1) := by
  have hy1 : 0 < y - 1 := by linarith
  have h := Real.log_le_sub_one_of_pos (show 0 < y / (y - 1) by positivity)
  rw [Real.log_div (by linarith) hy1.ne'] at h
  have : (y - 1) * (y / (y - 1) - 1) = 1 := by field_simp; ring
  nlinarith [mul_le_mul_of_nonneg_left h hy1.le]

end Bach

namespace Bach

theorem log_three_ge : 84 / 53 * Real.log 2 ≤ Real.log 3 := by
  have h : ((2 : ℝ) ^ 84) ≤ (3 : ℝ) ^ 53 := by norm_num
  have := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this; linarith

theorem log_five_ge : 30 / 13 * Real.log 2 ≤ Real.log 5 := by
  have h : ((2 : ℝ) ^ 30) ≤ (5 : ℝ) ^ 13 := by norm_num
  have := Real.log_le_log (by positivity) h
  rw [Real.log_pow, Real.log_pow] at this
  push_cast at this; linarith

theorem log_two_pi_ge : 1.8 ≤ Real.log (2 * π) := by
  have hπ := Real.pi_gt_d2
  have h : (6.28 : ℝ) ≤ 2 * π := by linarith
  refine le_trans ?_ (Real.log_le_log (by norm_num) h)
  rw [Real.le_log_iff_exp_le (by norm_num)]
  have := Real.exp_one_lt_d9
  have h2 : Real.exp 1.8 = Real.exp 1 * Real.exp 1 * Real.exp (-0.2) := by
    rw [← Real.exp_add, ← Real.exp_add]; norm_num
  have h3 : Real.exp (-0.2) ≤ 1 / 1.2 := by
    have h0 := Real.add_one_le_exp (0.2 : ℝ)
    rw [Real.exp_neg, one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  have he : Real.exp 1 * Real.exp 1 ≤ 7.3891 := by nlinarith [Real.exp_pos 1]
  rw [h2]
  nlinarith [Real.exp_pos (-0.2), Real.exp_pos 1, mul_pos (Real.exp_pos 1) (Real.exp_pos 1)]

/-- **Chebyshev's explicit lower bound.** `ψ(N) ≥ 0.9196 N − 2 log N + 3.85` for `N ≥ 60`. -/
theorem psi_ge_explicit {N : ℕ} (hN : 60 ≤ N) :
    0.9196 * (N : ℝ) - 2 * Real.log N + 3.85 ≤ ∑ n ∈ Ioc 0 N, Λ n := by
  refine le_trans ?_ (psi_ge_combo N)
  have hNR : (60 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  set x : ℝ := (N : ℝ) with hx
  -- T(N)
  have hT : x * Real.log x - x + Real.log x / 2 + Real.log (2 * π) / 2 ≤ Real.log (N ! : ℝ) :=
    Stirling.le_log_factorial_stirling (by omega)
  -- T(N/k) upper bounds
  have hTk : ∀ k : ℕ, 1 ≤ k → k ≤ 5 →
      Real.log ((N / k) ! : ℝ) ≤ (x / k) * Real.log (x / k) - x / k + Real.log (x / k) / 2 + 1 := by
    intro k hk1 hk5
    have hnk : 1 ≤ N / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
    have hnkR : (1 : ℝ) ≤ ((N / k : ℕ) : ℝ) := by exact_mod_cast hnk
    have hle : ((N / k : ℕ) : ℝ) ≤ x / k := by
      rw [hx]; exact Nat.cast_div_le
    have h1 := log_factorial_le_stirling (n := N / k) (by omega)
    have h2 := F_mono hnkR hle
    have h3 : Real.log ((N / k : ℕ) : ℝ) ≤ Real.log (x / k) := Real.log_le_log (by linarith) hle
    linarith
  have h2 := hTk 2 (by norm_num) (by norm_num)
  have h3 := hTk 3 (by norm_num) (by norm_num)
  have h5 := hTk 5 (by norm_num) (by norm_num)
  -- T(N/30) lower bound
  have hT30 : x / 30 * Real.log (x / 30) - x / 30 - Real.log (x / 30) + Real.log (2 * π) / 2
      ≤ Real.log ((N / 30) ! : ℝ) := by
    have hn : 1 ≤ N / 30 := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega)
    have hlow : x / 30 - 1 ≤ ((N / 30 : ℕ) : ℝ) := by
      have := Nat.div_add_mod N 30
      have hr := Nat.mod_lt N (show 30 > 0 by norm_num)
      have : (N : ℝ) = 30 * ((N / 30 : ℕ) : ℝ) + ((N % 30 : ℕ) : ℝ) := by exact_mod_cast this.symm
      have : ((N % 30 : ℕ) : ℝ) ≤ 29 := by exact_mod_cast (by omega : N % 30 ≤ 29)
      rw [hx]; linarith
    have hS := Stirling.le_log_factorial_stirling (n := N / 30) (by omega)
    have hn1 : (1 : ℝ) ≤ ((N / 30 : ℕ) : ℝ) := by exact_mod_cast hn
    have hmono := F_mono (x := x / 30 - 1) (y := ((N / 30 : ℕ) : ℝ)) (by linarith) hlow
    have hstep := F_sub_one_ge (y := x / 30) (by linarith)
    have hlogn : 0 ≤ Real.log ((N / 30 : ℕ) : ℝ) := Real.log_nonneg hn1
    linarith
  -- algebra
  have hl2 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
  have hl3 := log_three_ge
  have hl5 := log_five_ge
  have hl2p := log_two_pi_ge
  have hdiv : ∀ k : ℝ, 0 < k → Real.log (x / k) = Real.log x - Real.log k := fun k hk =>
    Real.log_div hN0.ne' hk.ne'
  simp only [Nat.cast_ofNat] at h2 h3 h5
  rw [hdiv 2 (by norm_num)] at h2
  rw [hdiv 3 (by norm_num)] at h3
  rw [hdiv 5 (by norm_num)] at h5
  rw [hdiv 30 (by norm_num)] at hT30
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul (by norm_num) (by norm_num), ← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [h30] at hT30
  nlinarith [hT, h2, h3, h5, hT30, hl2, hl3, hl5, hl2p, Real.log_nonneg (show (1:ℝ) ≤ x by linarith)]

end Bach
