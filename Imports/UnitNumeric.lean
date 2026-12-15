import Imports.UnitLosses

noncomputable section
namespace BachBound.Imported
open Finset

/-- Charge the tail against the logarithm of the radical, and pay only the
excess cost of a fixed finite set of small primes. -/
theorem primeFactors_sum_le_affine (q : ℕ) [NeZero q] (S : Finset ℕ)
    (f : ℕ → ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hsmall : ∀ p ∈ S, 0 ≤ f p - d * Real.log p)
    (htail : ∀ p : ℕ, p.Prime → p ∉ S → f p ≤ d * Real.log p) :
    ∑ p ∈ q.primeFactors, f p ≤ d * Real.log q + ∑ p ∈ S, (f p - d * Real.log p) := by
  classical
  have hres : ∑ p ∈ q.primeFactors, (f p - d * Real.log p)
      ≤ ∑ p ∈ S, (f p - d * Real.log p) := by
    calc _ ≤ ∑ p ∈ q.primeFactors, if p ∈ S then f p - d * Real.log p else 0 := by
          apply sum_le_sum
          intro p hp
          split_ifs with h
          · exact le_rfl
          · linarith [htail p (Nat.prime_of_mem_primeFactors hp) h]
      _ = ∑ p ∈ q.primeFactors.filter (· ∈ S), (f p - d * Real.log p) := by rw [sum_filter]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg
          (fun p hp ↦ (mem_filter.mp hp).2) (fun p hp _ ↦ hsmall p hp)
  have hlog := mul_le_mul_of_nonneg_left (sum_log_primeFactors_le q) hd
  rw [sum_sub_distrib, ← mul_sum] at hres
  linarith

/-- The small primes used by both numerical loss estimates. -/
def lossPrimes : Finset ℕ := {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31}

theorem prime_mem_lossPrimes {p : ℕ} (hp : p.Prime) (h : p < 32) : p ∈ lossPrimes := by
  interval_cases p <;> norm_num [lossPrimes] at *

/-- A finite tangent certificate for logarithms; all arithmetic is rational. -/
theorem log_le_dyadic_tangent {x : ℝ} (hx : 0 < x) (k : ℕ) :
    Real.log x ≤ k * Real.log 2 + x / 2 ^ k - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx (by positivity : (0 : ℝ) < 2 ^ k))
  rw [Real.log_div hx.ne' (by positivity), Real.log_pow] at h
  linarith

/-- The exact eleven-prime correction costs less than 2.34. -/
theorem lossPrimes_cost :
    ∑ p ∈ lossPrimes, (Real.log p / (p - 1) - (1 / 31) * Real.log p) ≤ (117 / 50 : ℝ) := by
  have h2 := Bach.log_two_bounds.2
  have h3 := log_le_dyadic_tangent (by norm_num : (0 : ℝ) < 3) 2
  have h5 := log_le_dyadic_tangent (by norm_num : (0 : ℝ) < 5) 2
  have h7 := log_le_dyadic_tangent (by norm_num : (0 : ℝ) < 7) 3
  have h11 := log_le_dyadic_tangent (by norm_num : (0 : ℝ) < 11) 3
  have h13 := log_le_dyadic_tangent (by norm_num : (0 : ℝ) < 13) 4
  have h17 := log_le_dyadic_tangent (by norm_num : (0 : ℝ) < 17) 4
  have h19 := log_le_dyadic_tangent (by norm_num : (0 : ℝ) < 19) 4
  have h23 := log_le_dyadic_tangent (by norm_num : (0 : ℝ) < 23) 5
  have h29 := log_le_dyadic_tangent (by norm_num : (0 : ℝ) < 29) 5
  have h31 := log_le_dyadic_tangent (by norm_num : (0 : ℝ) < 31) 5
  norm_num [lossPrimes] at *
  linarith

/-- Small-prime correction plus a radical tail, with no factorization of q. -/
theorem primeFactors_cost_le_affine (q : ℕ) [NeZero q] :
    ∑ p ∈ q.primeFactors, Real.log p / (p - 1) ≤ 117 / 50 + Real.log q / 31 := by
  have h := primeFactors_sum_le_affine q lossPrimes
    (fun p ↦ Real.log p / (p - 1)) (d := 1 / 31) (by norm_num)
    (by
      intro p hp
      have hp2 : 2 ≤ p := by unfold lossPrimes at hp; fin_cases hp <;> norm_num
      have hp31 : p ≤ 31 := by unfold lossPrimes at hp; fin_cases hp <;> norm_num
      have hp2' : (2 : ℝ) ≤ p := by exact_mod_cast hp2
      have hp31' : (p : ℝ) ≤ 31 := by exact_mod_cast hp31
      have hl : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
      have := div_le_div_of_nonneg_left hl (by linarith : (0 : ℝ) < p - 1)
        (by linarith : (p : ℝ) - 1 ≤ 31)
      linarith)
    (by
      intro p hp hnot
      have hp32 : 32 ≤ p := by by_contra h; exact hnot (prime_mem_lossPrimes hp (by omega))
      have hp32' : (32 : ℝ) ≤ p := by exact_mod_cast hp32
      have := div_le_div_of_nonneg_left (Real.log_nonneg (by linarith : (1 : ℝ) ≤ p))
        (by norm_num : (0 : ℝ) < 31) (by linarith : (31 : ℝ) ≤ p - 1)
      linarith)
  linarith [lossPrimes_cost]

/-- The radical of the eleven small primes exceeds 2^(75/2). This gives
a much sharper omega bound than charging log 2 for every prime factor. -/
theorem lossPrimes_card_correction :
    ∑ p ∈ lossPrimes, (1 - (1 / Real.log 32) * Real.log p) ≤ (7 / 2 : ℝ) := by
  have hl : 0 < Real.log 32 := Real.log_pos (by norm_num)
  have hprod : (2 : ℝ) ^ 75 ≤ (∏ p ∈ lossPrimes, (p : ℝ)) ^ 2 := by norm_num [lossPrimes]
  have hlog := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 75) hprod
  rw [Real.log_pow, Real.log_pow, Real.log_prod] at hlog
  · have heq : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
    rw [sum_sub_distrib, ← mul_sum]
    have hlogBound : (15 / 2 : ℝ) * Real.log 32 ≤ ∑ p ∈ lossPrimes, Real.log p := by
      norm_num only [Nat.cast_ofNat] at hlog
      nlinarith only [hlog, heq]
    have hdiv := (le_div_iff₀ hl).mpr hlogBound
    norm_num [lossPrimes] at hlog ⊢
    norm_num [lossPrimes, div_eq_mul_inv] at hdiv
    linarith only [hdiv]
  · intro p hp
    unfold lossPrimes at hp
    fin_cases hp <;> norm_num

/-- A finite primorial correction, valid for every nonzero modulus. -/
theorem primeFactors_card_le_affine (q : ℕ) [NeZero q] :
    (q.primeFactors.card : ℝ) ≤ 7 / 2 + Real.log q / Real.log 32 := by
  have hl : 0 < Real.log 32 := Real.log_pos (by norm_num)
  have h := primeFactors_sum_le_affine q lossPrimes (fun _ ↦ 1)
    (d := 1 / Real.log 32) (by positivity)
    (by
      intro p hp
      have hp0 : 0 < p := by unfold lossPrimes at hp; fin_cases hp <;> norm_num
      have hp32 : p ≤ 32 := by unfold lossPrimes at hp; fin_cases hp <;> norm_num
      have hlog := Real.log_le_log (by exact_mod_cast hp0) (by exact_mod_cast hp32 : (p : ℝ) ≤ 32)
      rw [one_div, ← div_eq_inv_mul]
      have := (div_le_one hl).mpr hlog
      linarith)
    (by
      intro p hp hnot
      have hp32 : 32 ≤ p := by by_contra h; exact hnot (prime_mem_lossPrimes hp (by omega))
      have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 32) (by exact_mod_cast hp32 : (32 : ℝ) ≤ p)
      rw [one_div, ← div_eq_inv_mul]
      exact (one_le_div hl).mpr hlog)
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  have hc := lossPrimes_card_correction
  simp only [div_eq_mul_inv] at h hc ⊢
  linarith

/-- All primes at least five are absorbed by the saved conductor logarithm.
Only 2 and 3 leave an excess. Retain the negative log(3) contribution
and the certified log(2) coefficient instead of rounding both upwards. -/
theorem primeFactors_conductor_budget_tight (r : ℕ) [NeZero r] {E a : ℝ}
    (hE : 0 ≤ E) (ha : 2.7 ≤ a) (ha2 : a ^ 2 ≤ 0.39 * E) :
    (E + a) * (∑ p ∈ r.primeFactors, Real.log p / (p - 1))
        + a ^ 2 * (r.primeFactors.card : ℝ)
      ≤ (E / 2 + a) * Real.log r + 0.346574 * E + 2 * a ^ 2 - 0.54925 * a := by
  have ha0 : 0 ≤ a := by linarith
  have h3u : Real.log 3 ≤ 1.5 := by
    have := log_le_dyadic_tangent (by norm_num : (0 : ℝ) < 3) 2
    have := Bach.log_two_bounds.2
    norm_num at *
    linarith
  have h5l : 1.59 ≤ Real.log 5 := by
    have := Bach.log_five_ge
    have := Bach.log_two_bounds.1
    linarith
  have h := primeFactors_sum_le_affine r {2, 3}
    (fun p ↦ (E + a) * (Real.log p / (p - 1)) + a ^ 2)
    (d := E / 2 + a) (by positivity)
    (by
      intro p hp
      simp only [mem_insert, mem_singleton] at hp
      rcases hp with rfl | rfl
      · norm_num
        nlinarith [mul_nonneg hE (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))]
      · norm_num
        nlinarith [mul_le_mul_of_nonneg_right h3u ha0])
    (by
      intro p hp hnot
      have hp5 : 5 ≤ p := by
        by_contra h
        interval_cases p <;> norm_num at *
      have hp5R : (5 : ℝ) ≤ p := by exact_mod_cast hp5
      have hl := h5l.trans (Real.log_le_log (by norm_num) hp5R)
      have hd := div_le_div_of_nonneg_left (by linarith : 0 ≤ Real.log p)
        (by norm_num : (0 : ℝ) < 4) (by linarith : (4 : ℝ) ≤ p - 1)
      have hdM := mul_le_mul_of_nonneg_left hd (by linarith : 0 ≤ E + a)
      have hEl := mul_le_mul_of_nonneg_left hl hE
      have hal := mul_nonneg ha0 (by linarith : 0 ≤ Real.log p)
      nlinarith)
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at h
  norm_num at h
  have h2 := mul_le_mul_of_nonneg_left Bach.log_two_bounds.2 hE
  have h3 := mul_le_mul_of_nonneg_left Bach.log_three_ge' ha0
  nlinarith

/-- The original, coarser conductor budget remains available. -/
theorem primeFactors_conductor_budget (r : ℕ) [NeZero r] {E a : ℝ}
    (hE : 0 ≤ E) (ha : 2.7 ≤ a) (ha2 : a ^ 2 ≤ 0.39 * E) :
    (E + a) * (∑ p ∈ r.primeFactors, Real.log p / (p - 1))
        + a ^ 2 * (r.primeFactors.card : ℝ)
      ≤ (E / 2 + a) * Real.log r + 0.35 * E + 2 * a ^ 2 := by
  have h := primeFactors_conductor_budget_tight r hE ha ha2
  nlinarith

/-- Integer-power certificates at the smaller direct-comparison endpoint. -/
theorem log_conductor_endpoint_bounds :
    3.639 ≤ Real.log 38.09 ∧ Real.log 38.09 ≤ 3.641 := by
  have hlo := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 21)
    (by norm_num : (2 : ℝ) ^ 21 ≤ 38.09 ^ 4)
  have hup := Real.log_le_log (by positivity : (0 : ℝ) < 38.09 ^ 91)
    (by
      rw [show (478 : ℕ) = 239 * 2 by norm_num, pow_mul]
      norm_num : (38.09 : ℝ) ^ 91 ≤ 2 ^ 478)
  rw [Real.log_pow, Real.log_pow] at hlo hup
  norm_num only [Nat.cast_ofNat] at hlo hup
  obtain ⟨h2l, h2u⟩ := Bach.log_two_bounds
  constructor <;> linarith

/-- Uniform bounds for the two logarithmic errors from the endpoint 38.09. -/
theorem log_bounds_of_conductor_endpoint {E : ℝ} (hE : 38.09 ≤ E) :
    3.639 ≤ Real.log E ∧ Real.log E ≤ 0.0956 * E ∧ Real.log E ^ 2 ≤ 0.3481 * E := by
  have hE0 : 0 < E := by linarith
  have he1 : Real.exp 1 ≤ 38.09 := by linarith [Real.exp_one_lt_d9]
  have he2 : Real.exp 2 ≤ 38.09 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  obtain ⟨hlo, hup⟩ := log_conductor_endpoint_bounds
  have hlow := hlo.trans (Real.log_le_log (by norm_num) hE)
  refine ⟨hlow, ?_, ?_⟩
  · have h := Real.log_div_self_antitoneOn he1 (he1.trans hE) hE
    have he := (div_le_iff₀ hE0).mp h
    have hend : Real.log 38.09 / 38.09 ≤ (0.0956 : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 38.09)]
      linarith
    exact he.trans (mul_le_mul_of_nonneg_right hend hE0.le)
  · have h := Real.log_div_sqrt_antitoneOn he2 (he2.trans hE) hE
    have hs0 : 0 < Real.sqrt 38.09 := Real.sqrt_pos.mpr (by norm_num)
    have hsE0 : 0 < Real.sqrt E := Real.sqrt_pos.mpr hE0
    have hcross := (div_le_div_iff₀ hsE0 hs0).mp h
    have hprod : Real.log E * Real.sqrt 38.09 ≤ 3.641 * Real.sqrt E :=
      hcross.trans (mul_le_mul_of_nonneg_right hup hsE0.le)
    have hsq := mul_self_le_mul_self (mul_nonneg (by linarith : 0 ≤ Real.log E) hs0.le) hprod
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 38.09)
    have hsE := Real.sq_sqrt hE0.le
    nlinarith

/-- Keeping the conductor saving brings the certified threshold to log q = 22. -/
theorem tapered_conductor_budget {E L : ℝ} (hL : 22 ≤ L) (hEL : 1.7314 * L ≤ E) :
    (L - 1.0985) * (E / 2 + Real.log E)
        + ((E + Real.log E) * (117 / 50 + L / 31)
          + Real.log E ^ 2 * (7 / 2 + L / Real.log 32))
        + 0.35 * E + 2 * Real.log E ^ 2
      < 0.445 * E ^ 2 + (1.968 * Real.log E - 2.213) * E
          - 2 * Real.log E ^ 2 - 1.038 * Real.log E - 31.15 := by
  have hE : 38.09 ≤ E := by linarith
  have hE0 : 0 ≤ E := by linarith
  have hL0 : 0 ≤ L := by linarith
  obtain ⟨hal, hau, ha2⟩ := log_bounds_of_conductor_endpoint hE
  have hl32 : 0 < Real.log 32 := Real.log_pos (by norm_num)
  have hdiv : L / Real.log 32 ≤ 0.289 * L := by
    rw [div_le_iff₀ hl32]
    have heq : Real.log 32 = 5 * Real.log 2 := by
      rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]; norm_num
    have := mul_le_mul_of_nonneg_right Bach.log_two_bounds.1 hL0
    rw [heq]
    nlinarith
  have hcost := mul_le_mul_of_nonneg_left hdiv (sq_nonneg (Real.log E))
  have hsqL := mul_le_mul_of_nonneg_right ha2 hL0
  have haL := mul_le_mul_of_nonneg_right hau hL0
  have haE := mul_le_mul_of_nonneg_right hal hE0
  have hEE := mul_le_mul_of_nonneg_right hEL hE0
  have hLE := mul_le_mul_of_nonneg_right hL hE0
  nlinarith only [hcost, hsqL, haL, haE, hEE, hLE, ha2, hau, hE]

end BachBound.Imported
