import Imports.UnitIntervals

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

noncomputable section
namespace BachBound.Imported
open ArithmeticFunction Finset
open scoped Nat

/-- Certified logarithm for interval 0. -/
theorem interval_parameter_0 : 3.090055 ≤ Real.log 21.979 ∧ Real.log 21.979 ≤ 3.090733 := by
  apply interval_log_certificate (k := 4565) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (4565 : ℕ) = 128 * 35 + 85 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (4565 + 1 : ℕ) = 128 * 35 + 86 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [12.69, 12.7], with a = log 21.979. -/
def interval_0 : TaperedInterval 12.69 12.7 where
  E := 21.979
  N := 450
  S := intervalPowers450
  m := 5.539658
  pl := 452.277137
  ph := 452.420734
  t := 2326.203175
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_0.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers450 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := interval_moments_450
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_0
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_0.1 interval_parameter_0.2 (by norm_num) (by norm_num)

/-- Certified logarithm for interval 1. -/
theorem interval_parameter_1 : 3.090732 ≤ Real.log 21.997 ∧ Real.log 21.997 ≤ 3.09141 := by
  apply interval_log_certificate (k := 4566) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (4566 : ℕ) = 128 * 35 + 86 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (4566 + 1 : ℕ) = 128 * 35 + 87 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [12.7, 12.712], with a = log 21.997. -/
def interval_1 : TaperedInterval 12.7 12.712 where
  E := 21.997
  N := 450
  S := intervalPowers450
  m := 5.539658
  pl := 452.277137
  ph := 452.420734
  t := 2326.203175
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_1.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers450 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := interval_moments_450
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_1
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_1.1 interval_parameter_1.2 (by norm_num) (by norm_num)

/-- Certified logarithm for interval 2. -/
theorem interval_parameter_2 : 3.091409 ≤ Real.log 22.017 ∧ Real.log 22.017 ≤ 3.092087 := by
  apply interval_log_certificate (k := 4567) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (4567 : ℕ) = 128 * 35 + 87 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (4567 + 1 : ℕ) = 128 * 35 + 88 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [12.712, 12.724], with a = log 22.017. -/
def interval_2 : TaperedInterval 12.712 12.724 where
  E := 22.017
  N := 450
  S := intervalPowers450
  m := 5.539658
  pl := 452.277137
  ph := 452.420734
  t := 2326.203175
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_2.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers450 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := interval_moments_450
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_2
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_2.1 interval_parameter_2.2 (by norm_num) (by norm_num)

/-- Certified logarithm for interval 3. -/
theorem interval_parameter_3 : 3.092763 ≤ Real.log 22.038 ∧ Real.log 22.038 ≤ 3.093441 := by
  apply interval_log_certificate (k := 4569) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (4569 : ℕ) = 128 * 35 + 89 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (4569 + 1 : ℕ) = 128 * 35 + 90 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [12.724, 12.751], with a = log 22.038. -/
def interval_3 : TaperedInterval 12.724 12.751 where
  E := 22.038
  N := 450
  S := intervalPowers450
  m := 5.539658
  pl := 452.277137
  ph := 452.420734
  t := 2326.203175
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_3.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers450 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := interval_moments_450
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_3
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_3.1 interval_parameter_3.2 (by norm_num) (by norm_num)

/-- Certified logarithm for interval 4. -/
theorem interval_parameter_4 : 3.094793 ≤ Real.log 22.085 ∧ Real.log 22.085 ≤ 3.095471 := by
  apply interval_log_certificate (k := 4572) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (4572 : ℕ) = 128 * 35 + 92 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (4572 + 1 : ℕ) = 128 * 35 + 93 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [12.751, 12.789], with a = log 22.085. -/
def interval_4 : TaperedInterval 12.751 12.789 where
  E := 22.085
  N := 450
  S := intervalPowers450
  m := 5.539658
  pl := 452.277137
  ph := 452.420734
  t := 2326.203175
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_4.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers450 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := interval_moments_450
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_4
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_4.1 interval_parameter_4.2 (by norm_num) (by norm_num)

/-- Certified logarithm for interval 5. -/
theorem interval_parameter_5 : 3.097501 ≤ Real.log 22.151 ∧ Real.log 22.151 ≤ 3.098179 := by
  apply interval_log_certificate (k := 4576) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (4576 : ℕ) = 128 * 35 + 96 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (4576 + 1 : ℕ) = 128 * 35 + 97 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [12.789, 12.838], with a = log 22.151. -/
def interval_5 : TaperedInterval 12.789 12.838 where
  E := 22.151
  N := 450
  S := intervalPowers450
  m := 5.539658
  pl := 452.277137
  ph := 452.420734
  t := 2326.203175
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_5.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers450 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := interval_moments_450
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_5
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_5.1 interval_parameter_5.2 (by norm_num) (by norm_num)

/-- Certified logarithm for interval 6. -/
theorem interval_parameter_6 : 3.101562 ≤ Real.log 22.236 ∧ Real.log 22.236 ≤ 3.10224 := by
  apply interval_log_certificate (k := 4582) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (4582 : ℕ) = 128 * 35 + 102 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (4582 + 1 : ℕ) = 128 * 35 + 103 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [12.838, 12.914], with a = log 22.236. -/
def interval_6 : TaperedInterval 12.838 12.914 where
  E := 22.236
  N := 450
  S := intervalPowers450
  m := 5.539658
  pl := 452.277137
  ph := 452.420734
  t := 2326.203175
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_6.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers450 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := interval_moments_450
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_6
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_6.1 interval_parameter_6.2 (by norm_num) (by norm_num)

/-- Certified logarithm for interval 7. -/
theorem interval_parameter_7 : 3.106978 ≤ Real.log 22.367 ∧ Real.log 22.367 ≤ 3.107655 := by
  apply interval_log_certificate (k := 4590) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (4590 : ℕ) = 128 * 35 + 110 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (4590 + 1 : ℕ) = 128 * 35 + 111 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [12.914, 13.047], with a = log 22.367. -/
def interval_7 : TaperedInterval 12.914 13.047 where
  E := 22.367
  N := 480
  S := intervalPowers480
  m := 5.605659
  pl := 482.988158
  ph := 483.138528
  t := 2514.921004
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_7.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers480 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := interval_moments_480
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_7
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_7.1 interval_parameter_7.2 (by norm_num) (by norm_num)

/-- Certified logarithm for interval 8. -/
theorem interval_parameter_8 : 3.117808 ≤ Real.log 22.598 ∧ Real.log 22.598 ≤ 3.118486 := by
  apply interval_log_certificate (k := 4606) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (4606 : ℕ) = 128 * 35 + 126 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (4606 + 1 : ℕ) = 128 * 35 + 127 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [13.047, 13.263], with a = log 22.598. -/
def interval_8 : TaperedInterval 13.047 13.263 where
  E := 22.598
  N := 480
  S := intervalPowers480
  m := 5.605659
  pl := 482.988158
  ph := 483.138528
  t := 2514.921004
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_8.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers480 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := interval_moments_480
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_8
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_8.1 interval_parameter_8.2 (by norm_num) (by norm_num)

/-- Certified logarithm for interval 9. -/
theorem interval_parameter_9 : 3.134054 ≤ Real.log 22.972 ∧ Real.log 22.972 ≤ 3.134732 := by
  apply interval_log_certificate (k := 4630) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (4630 : ℕ) = 128 * 36 + 22 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (4630 + 1 : ℕ) = 128 * 36 + 23 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [13.263, 13.576], with a = log 22.972. -/
def interval_9 : TaperedInterval 13.263 13.576 where
  E := 22.972
  N := 480
  S := intervalPowers480
  m := 5.605659
  pl := 482.988158
  ph := 483.138528
  t := 2514.921004
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_9.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers480 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := interval_moments_480
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_9
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_9.1 interval_parameter_9.2 (by norm_num) (by norm_num)

/-- Certified logarithm for interval 10. -/
theorem interval_parameter_10 : 3.157068 ≤ Real.log 23.514 ∧ Real.log 23.514 ≤ 3.157746 := by
  apply interval_log_certificate (k := 4664) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (4664 : ℕ) = 128 * 36 + 56 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (4664 + 1 : ℕ) = 128 * 36 + 57 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [13.576, 14.002], with a = log 23.514. -/
def interval_10 : TaperedInterval 13.576 14.002 where
  E := 23.514
  N := 480
  S := intervalPowers480
  m := 5.605659
  pl := 482.988158
  ph := 483.138528
  t := 2514.921004
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_10.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers480 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := interval_moments_480
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_10
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_10.1 interval_parameter_10.2 (by norm_num) (by norm_num)

/-- Certified logarithm for interval 11. -/
theorem interval_parameter_11 : 3.188206 ≤ Real.log 24.252 ∧ Real.log 24.252 ≤ 3.188884 := by
  apply interval_log_certificate (k := 4710) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (4710 : ℕ) = 128 * 36 + 102 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (4710 + 1 : ℕ) = 128 * 36 + 103 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [14.002, 14.549], with a = log 24.252. -/
def interval_11 : TaperedInterval 14.002 14.549 where
  E := 24.252
  N := 480
  S := intervalPowers480
  m := 5.605659
  pl := 482.988158
  ph := 483.138528
  t := 2514.921004
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_11.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers480 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := interval_moments_480
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_11
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_11.1 interval_parameter_11.2 (by norm_num) (by norm_num)

/-- Certified logarithm for interval 12. -/
theorem interval_parameter_12 : 3.226789 ≤ Real.log 25.199 ∧ Real.log 25.199 ≤ 3.227467 := by
  apply interval_log_certificate (k := 4767) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (4767 : ℕ) = 128 * 37 + 31 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (4767 + 1 : ℕ) = 128 * 37 + 32 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [14.549, 15.18], with a = log 25.199. -/
def interval_12 : TaperedInterval 14.549 15.18 where
  E := 25.199
  N := 480
  S := intervalPowers480
  m := 5.605659
  pl := 482.988158
  ph := 483.138528
  t := 2514.921004
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_12.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers480 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := interval_moments_480
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_12
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_12.1 interval_parameter_12.2 (by norm_num) (by norm_num)

/-- Certified logarithm for interval 13. -/
theorem interval_parameter_13 : 3.268757 ≤ Real.log 26.292 ∧ Real.log 26.292 ≤ 3.269435 := by
  apply interval_log_certificate (k := 4829) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (4829 : ℕ) = 128 * 37 + 93 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (4829 + 1 : ℕ) = 128 * 37 + 94 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [15.18, 15.806], with a = log 26.292. -/
def interval_13 : TaperedInterval 15.18 15.806 where
  E := 26.292
  N := 480
  S := intervalPowers480
  m := 5.605659
  pl := 482.988158
  ph := 483.138528
  t := 2514.921004
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_13.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers480 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := interval_moments_480
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_13
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_13.1 interval_parameter_13.2 (by norm_num) (by norm_num)

/-- Certified logarithm for interval 14. -/
theorem interval_parameter_14 : 3.309371 ≤ Real.log 27.376 ∧ Real.log 27.376 ≤ 3.310049 := by
  apply interval_log_certificate (k := 4889) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (4889 : ℕ) = 128 * 38 + 25 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (4889 + 1 : ℕ) = 128 * 38 + 26 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [15.806, 16.361], with a = log 27.376. -/
def interval_14 : TaperedInterval 15.806 16.361 where
  E := 27.376
  N := 480
  S := intervalPowers480
  m := 5.605659
  pl := 482.988158
  ph := 483.138528
  t := 2514.921004
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_14.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers480 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := interval_moments_480
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_14
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_14.1 interval_parameter_14.2 (by norm_num) (by norm_num)

/-- Certified logarithm for interval 15. -/
theorem interval_parameter_15 : 3.343893 ≤ Real.log 28.338 ∧ Real.log 28.338 ≤ 3.344571 := by
  apply interval_log_certificate (k := 4940) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (4940 : ℕ) = 128 * 38 + 76 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (4940 + 1 : ℕ) = 128 * 38 + 77 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [16.361, 16.794], with a = log 28.338. -/
def interval_15 : TaperedInterval 16.361 16.794 where
  E := 28.338
  N := 480
  S := intervalPowers480
  m := 5.605659
  pl := 482.988158
  ph := 483.138528
  t := 2514.921004
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_15.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers480 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := interval_moments_480
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_15
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_15.1 interval_parameter_15.2 (by norm_num) (by norm_num)

/-- Certified logarithm for interval 16. -/
theorem interval_parameter_16 : 3.370292 ≤ Real.log 29.088 ∧ Real.log 29.088 ≤ 3.37097 := by
  apply interval_log_certificate (k := 4979) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (4979 : ℕ) = 128 * 38 + 115 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (4979 + 1 : ℕ) = 128 * 38 + 116 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [16.794, 19.037], with a = log 29.088. -/
def interval_16 : TaperedInterval 16.794 19.037 where
  E := 29.088
  N := 800
  S := intervalPowers800
  m := 6.099447
  pl := 792.62456
  ph := 792.844024
  t := 4512.990674
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_16.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers800 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := by convert interval_moments_800 using 1; norm_num
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_16
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_16.1 interval_parameter_16.2 (by norm_num) (by norm_num)

/-- Certified logarithm for interval 17. -/
theorem interval_parameter_17 : 3.495519 ≤ Real.log 32.973 ∧ Real.log 32.973 ≤ 3.496197 := by
  apply interval_log_certificate (k := 5164) (m := 1024) (by norm_num) (by norm_num)
  · rw [show (5164 : ℕ) = 128 * 40 + 44 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · rw [show (5164 + 1 : ℕ) = 128 * 40 + 45 by norm_num, pow_add, pow_mul,
      show (1024 : ℕ) = 128 * 8 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- The box [19.037, 19.34], with a = log 32.973. -/
def interval_17 : TaperedInterval 19.037 19.34 where
  E := 32.973
  N := 800
  S := intervalPowers800
  m := 6.099447
  pl := 792.62456
  ph := 792.844024
  t := 4512.990674
  E_pos := by norm_num
  L_pos := by norm_num
  a_min := by linarith [interval_parameter_17.1]
  support := by norm_num
  S_support := by
    intro n hn
    unfold intervalPowers800 at hn
    fin_cases hn <;> norm_num
  N_support := by norm_num
  m_nonneg := by norm_num
  ph_nonneg := by norm_num
  moments := by convert interval_moments_800 using 1; norm_num
  conductor := by
    obtain ⟨hl, hu⟩ := interval_parameter_17
    nlinarith
  budget := by
    intro x hx hy
    exact interval_budget_box (by norm_num) (by linarith) hy (by norm_num)
      interval_parameter_17.1 interval_parameter_17.2 (by norm_num) (by norm_num)

/-- The finite table covers every point, including all shared endpoints. -/
theorem interval_table_covers {x : ℝ} (hx : 12.69 ≤ x) (hy : x ≤ 19.34) :
    ∃ L U : ℝ, Nonempty (TaperedInterval L U) ∧ L ≤ x ∧ x ≤ U := by
  by_cases h0 : x ≤ 12.7
  · exact ⟨12.69, 12.7, ⟨interval_0⟩, by linarith, h0⟩
  by_cases h1 : x ≤ 12.712
  · exact ⟨12.7, 12.712, ⟨interval_1⟩, by linarith, h1⟩
  by_cases h2 : x ≤ 12.724
  · exact ⟨12.712, 12.724, ⟨interval_2⟩, by linarith, h2⟩
  by_cases h3 : x ≤ 12.751
  · exact ⟨12.724, 12.751, ⟨interval_3⟩, by linarith, h3⟩
  by_cases h4 : x ≤ 12.789
  · exact ⟨12.751, 12.789, ⟨interval_4⟩, by linarith, h4⟩
  by_cases h5 : x ≤ 12.838
  · exact ⟨12.789, 12.838, ⟨interval_5⟩, by linarith, h5⟩
  by_cases h6 : x ≤ 12.914
  · exact ⟨12.838, 12.914, ⟨interval_6⟩, by linarith, h6⟩
  by_cases h7 : x ≤ 13.047
  · exact ⟨12.914, 13.047, ⟨interval_7⟩, by linarith, h7⟩
  by_cases h8 : x ≤ 13.263
  · exact ⟨13.047, 13.263, ⟨interval_8⟩, by linarith, h8⟩
  by_cases h9 : x ≤ 13.576
  · exact ⟨13.263, 13.576, ⟨interval_9⟩, by linarith, h9⟩
  by_cases h10 : x ≤ 14.002
  · exact ⟨13.576, 14.002, ⟨interval_10⟩, by linarith, h10⟩
  by_cases h11 : x ≤ 14.549
  · exact ⟨14.002, 14.549, ⟨interval_11⟩, by linarith, h11⟩
  by_cases h12 : x ≤ 15.18
  · exact ⟨14.549, 15.18, ⟨interval_12⟩, by linarith, h12⟩
  by_cases h13 : x ≤ 15.806
  · exact ⟨15.18, 15.806, ⟨interval_13⟩, by linarith, h13⟩
  by_cases h14 : x ≤ 16.361
  · exact ⟨15.806, 16.361, ⟨interval_14⟩, by linarith, h14⟩
  by_cases h15 : x ≤ 16.794
  · exact ⟨16.361, 16.794, ⟨interval_15⟩, by linarith, h15⟩
  by_cases h16 : x ≤ 19.037
  · exact ⟨16.794, 19.037, ⟨interval_16⟩, by linarith, h16⟩
  exact ⟨19.037, 19.34, ⟨interval_17⟩, by linarith, hy⟩

end BachBound.Imported
