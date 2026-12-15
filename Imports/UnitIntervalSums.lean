import Imports.UnitLarge

set_option maxRecDepth 4096
set_option maxHeartbeats 16000000

noncomputable section
namespace BachBound.Imported
open MeasureTheory Complex Zeta23 Zeta23.EF Zeta23.ThmE ArithmeticFunction Finset
open GRHMiller Bach
open scoped Real Nat

/-- A finite logarithm certificate, reduced to integer powers. -/
theorem interval_log_certificate {x l u : ℝ} {k m : ℕ}
    (hx : 0 < x) (hm : 0 < m)
    (hlo : (2 : ℝ) ^ k ≤ x ^ m) (hup : x ^ m ≤ 2 ^ (k + 1))
    (hl : l * m ≤ k * 0.6931471803)
    (hu : (k + 1 : ℕ) * (0.6931471808 : ℝ) ≤ u * m) :
    l ≤ Real.log x ∧ Real.log x ≤ u := by
  have h1 := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ k) hlo
  have h2 := Real.log_le_log (pow_pos hx m) hup
  simp only [Real.log_pow] at h1 h2
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have h3 := mul_le_mul_of_nonneg_left Bach.log_two_bounds.1 (Nat.cast_nonneg k)
  have h4 := mul_le_mul_of_nonneg_left Bach.log_two_bounds.2 (Nat.cast_nonneg (k + 1))
  constructor <;> nlinarith

theorem interval_log_2 : 0.693147 ≤ Real.log 2 ∧ Real.log 2 ≤ 0.694501 := by
  obtain ⟨hl, hu⟩ := Bach.log_two_bounds
  constructor <;> linarith

theorem interval_log_3 : 1.097934 ≤ Real.log 3 ∧ Real.log 3 ≤ 1.099289 := by
  apply interval_log_certificate (k := 811) (m := 512) (by norm_num) (by norm_num)
  · rw [show (811 : ℕ) = 128 * 6 + 43 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (811 + 1 : ℕ) = 128 * 6 + 44 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_5 : 1.608318 ≤ Real.log 5 ∧ Real.log 5 ≤ 1.609672 := by
  apply interval_log_certificate (k := 1188) (m := 512) (by norm_num) (by norm_num)
  · rw [show (1188 : ℕ) = 128 * 9 + 36 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (1188 + 1 : ℕ) = 128 * 9 + 37 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_7 : 1.945415 ≤ Real.log 7 ∧ Real.log 7 ≤ 1.946769 := by
  apply interval_log_certificate (k := 1437) (m := 512) (by norm_num) (by norm_num)
  · rw [show (1437 : ℕ) = 128 * 11 + 29 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (1437 + 1 : ℕ) = 128 * 11 + 30 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_11 : 2.397585 ≤ Real.log 11 ∧ Real.log 11 ≤ 2.398940 := by
  apply interval_log_certificate (k := 1771) (m := 512) (by norm_num) (by norm_num)
  · rw [show (1771 : ℕ) = 128 * 13 + 107 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (1771 + 1 : ℕ) = 128 * 13 + 108 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_13 : 2.564103 ≤ Real.log 13 ∧ Real.log 13 ≤ 2.565457 := by
  apply interval_log_certificate (k := 1894) (m := 512) (by norm_num) (by norm_num)
  · rw [show (1894 : ℕ) = 128 * 14 + 102 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (1894 + 1 : ℕ) = 128 * 14 + 103 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_17 : 2.832156 ≤ Real.log 17 ∧ Real.log 17 ≤ 2.833510 := by
  apply interval_log_certificate (k := 2092) (m := 512) (by norm_num) (by norm_num)
  · rw [show (2092 : ℕ) = 128 * 16 + 44 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (2092 + 1 : ℕ) = 128 * 16 + 45 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_19 : 2.943167 ≤ Real.log 19 ∧ Real.log 19 ≤ 2.944522 := by
  apply interval_log_certificate (k := 2174) (m := 512) (by norm_num) (by norm_num)
  · rw [show (2174 : ℕ) = 128 * 16 + 126 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (2174 + 1 : ℕ) = 128 * 16 + 127 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_23 : 3.135407 ≤ Real.log 23 ∧ Real.log 23 ≤ 3.136762 := by
  apply interval_log_certificate (k := 2316) (m := 512) (by norm_num) (by norm_num)
  · rw [show (2316 : ℕ) = 128 * 18 + 12 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (2316 + 1 : ℕ) = 128 * 18 + 13 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_29 : 3.366908 ≤ Real.log 29 ∧ Real.log 29 ≤ 3.368263 := by
  apply interval_log_certificate (k := 2487) (m := 512) (by norm_num) (by norm_num)
  · rw [show (2487 : ℕ) = 128 * 19 + 55 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (2487 + 1 : ℕ) = 128 * 19 + 56 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_31 : 3.433244 ≤ Real.log 31 ∧ Real.log 31 ≤ 3.434599 := by
  apply interval_log_certificate (k := 2536) (m := 512) (by norm_num) (by norm_num)
  · rw [show (2536 : ℕ) = 128 * 19 + 104 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (2536 + 1 : ℕ) = 128 * 19 + 105 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_37 : 3.610592 ≤ Real.log 37 ∧ Real.log 37 ≤ 3.611947 := by
  apply interval_log_certificate (k := 2667) (m := 512) (by norm_num) (by norm_num)
  · rw [show (2667 : ℕ) = 128 * 20 + 107 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (2667 + 1 : ℕ) = 128 * 20 + 108 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_41 : 3.713481 ≤ Real.log 41 ∧ Real.log 41 ≤ 3.714836 := by
  apply interval_log_certificate (k := 2743) (m := 512) (by norm_num) (by norm_num)
  · rw [show (2743 : ℕ) = 128 * 21 + 55 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (2743 + 1 : ℕ) = 128 * 21 + 56 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_43 : 3.760864 ≤ Real.log 43 ∧ Real.log 43 ≤ 3.762219 := by
  apply interval_log_certificate (k := 2778) (m := 512) (by norm_num) (by norm_num)
  · rw [show (2778 : ℕ) = 128 * 21 + 90 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (2778 + 1 : ℕ) = 128 * 21 + 91 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_47 : 3.848862 ≤ Real.log 47 ∧ Real.log 47 ≤ 3.850216 := by
  apply interval_log_certificate (k := 2843) (m := 512) (by norm_num) (by norm_num)
  · rw [show (2843 : ℕ) = 128 * 22 + 27 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (2843 + 1 : ℕ) = 128 * 22 + 28 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_53 : 3.969350 ≤ Real.log 53 ∧ Real.log 53 ≤ 3.970705 := by
  apply interval_log_certificate (k := 2932) (m := 512) (by norm_num) (by norm_num)
  · rw [show (2932 : ℕ) = 128 * 22 + 116 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (2932 + 1 : ℕ) = 128 * 22 + 117 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_59 : 4.076301 ≤ Real.log 59 ∧ Real.log 59 ≤ 4.077655 := by
  apply interval_log_certificate (k := 3011) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3011 : ℕ) = 128 * 23 + 67 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3011 + 1 : ℕ) = 128 * 23 + 68 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_61 : 4.110146 ≤ Real.log 61 ∧ Real.log 61 ≤ 4.111500 := by
  apply interval_log_certificate (k := 3036) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3036 : ℕ) = 128 * 23 + 92 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3036 + 1 : ℕ) = 128 * 23 + 93 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_67 : 4.203558 ≤ Real.log 67 ∧ Real.log 67 ≤ 4.204913 := by
  apply interval_log_certificate (k := 3105) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3105 : ℕ) = 128 * 24 + 33 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3105 + 1 : ℕ) = 128 * 24 + 34 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_71 : 4.261772 ≤ Real.log 71 ∧ Real.log 71 ≤ 4.263126 := by
  apply interval_log_certificate (k := 3148) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3148 : ℕ) = 128 * 24 + 76 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3148 + 1 : ℕ) = 128 * 24 + 77 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_73 : 4.290201 ≤ Real.log 73 ∧ Real.log 73 ≤ 4.291556 := by
  apply interval_log_certificate (k := 3169) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3169 : ℕ) = 128 * 24 + 97 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3169 + 1 : ℕ) = 128 * 24 + 98 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_79 : 4.368722 ≤ Real.log 79 ∧ Real.log 79 ≤ 4.370077 := by
  apply interval_log_certificate (k := 3227) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3227 : ℕ) = 128 * 25 + 27 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3227 + 1 : ℕ) = 128 * 25 + 28 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_83 : 4.418813 ≤ Real.log 83 ∧ Real.log 83 ≤ 4.420168 := by
  apply interval_log_certificate (k := 3264) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3264 : ℕ) = 128 * 25 + 64 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3264 + 1 : ℕ) = 128 * 25 + 65 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_89 : 4.487857 ≤ Real.log 89 ∧ Real.log 89 ≤ 4.489212 := by
  apply interval_log_certificate (k := 3315) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3315 : ℕ) = 128 * 25 + 115 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3315 + 1 : ℕ) = 128 * 25 + 116 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_97 : 4.574500 ≤ Real.log 97 ∧ Real.log 97 ≤ 4.575855 := by
  apply interval_log_certificate (k := 3379) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3379 : ℕ) = 128 * 26 + 51 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3379 + 1 : ℕ) = 128 * 26 + 52 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_101 : 4.615114 ≤ Real.log 101 ∧ Real.log 101 ≤ 4.616469 := by
  apply interval_log_certificate (k := 3409) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3409 : ℕ) = 128 * 26 + 81 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3409 + 1 : ℕ) = 128 * 26 + 82 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_103 : 4.634067 ≤ Real.log 103 ∧ Real.log 103 ≤ 4.635422 := by
  apply interval_log_certificate (k := 3423) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3423 : ℕ) = 128 * 26 + 95 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3423 + 1 : ℕ) = 128 * 26 + 96 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_107 : 4.671974 ≤ Real.log 107 ∧ Real.log 107 ≤ 4.673329 := by
  apply interval_log_certificate (k := 3451) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3451 : ℕ) = 128 * 26 + 123 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3451 + 1 : ℕ) = 128 * 26 + 124 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_109 : 4.690927 ≤ Real.log 109 ∧ Real.log 109 ≤ 4.692282 := by
  apply interval_log_certificate (k := 3465) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3465 : ℕ) = 128 * 27 + 9 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3465 + 1 : ℕ) = 128 * 27 + 10 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_113 : 4.726126 ≤ Real.log 113 ∧ Real.log 113 ≤ 4.727481 := by
  apply interval_log_certificate (k := 3491) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3491 : ℕ) = 128 * 27 + 35 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3491 + 1 : ℕ) = 128 * 27 + 36 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_127 : 4.843907 ≤ Real.log 127 ∧ Real.log 127 ≤ 4.845262 := by
  apply interval_log_certificate (k := 3578) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3578 : ℕ) = 128 * 27 + 122 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3578 + 1 : ℕ) = 128 * 27 + 123 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_131 : 4.875044 ≤ Real.log 131 ∧ Real.log 131 ≤ 4.876399 := by
  apply interval_log_certificate (k := 3601) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3601 : ℕ) = 128 * 28 + 17 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3601 + 1 : ℕ) = 128 * 28 + 18 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_137 : 4.919720 ≤ Real.log 137 ∧ Real.log 137 ≤ 4.921075 := by
  apply interval_log_certificate (k := 3634) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3634 : ℕ) = 128 * 28 + 50 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3634 + 1 : ℕ) = 128 * 28 + 51 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_139 : 4.933258 ≤ Real.log 139 ∧ Real.log 139 ≤ 4.934613 := by
  apply interval_log_certificate (k := 3644) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3644 : ℕ) = 128 * 28 + 60 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3644 + 1 : ℕ) = 128 * 28 + 61 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_149 : 5.003656 ≤ Real.log 149 ∧ Real.log 149 ≤ 5.005011 := by
  apply interval_log_certificate (k := 3696) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3696 : ℕ) = 128 * 28 + 112 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3696 + 1 : ℕ) = 128 * 28 + 113 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_151 : 5.017194 ≤ Real.log 151 ∧ Real.log 151 ≤ 5.018549 := by
  apply interval_log_certificate (k := 3706) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3706 : ℕ) = 128 * 28 + 122 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3706 + 1 : ℕ) = 128 * 28 + 123 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_157 : 5.055100 ≤ Real.log 157 ∧ Real.log 157 ≤ 5.056455 := by
  apply interval_log_certificate (k := 3734) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3734 : ℕ) = 128 * 29 + 22 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3734 + 1 : ℕ) = 128 * 29 + 23 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_163 : 5.093007 ≤ Real.log 163 ∧ Real.log 163 ≤ 5.094362 := by
  apply interval_log_certificate (k := 3762) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3762 : ℕ) = 128 * 29 + 50 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3762 + 1 : ℕ) = 128 * 29 + 51 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_167 : 5.117375 ≤ Real.log 167 ∧ Real.log 167 ≤ 5.118730 := by
  apply interval_log_certificate (k := 3780) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3780 : ℕ) = 128 * 29 + 68 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3780 + 1 : ℕ) = 128 * 29 + 69 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_173 : 5.152574 ≤ Real.log 173 ∧ Real.log 173 ≤ 5.153929 := by
  apply interval_log_certificate (k := 3806) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3806 : ℕ) = 128 * 29 + 94 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3806 + 1 : ℕ) = 128 * 29 + 95 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_179 : 5.186419 ≤ Real.log 179 ∧ Real.log 179 ≤ 5.187774 := by
  apply interval_log_certificate (k := 3831) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3831 : ℕ) = 128 * 29 + 119 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3831 + 1 : ℕ) = 128 * 29 + 120 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_181 : 5.197250 ≤ Real.log 181 ∧ Real.log 181 ≤ 5.198604 := by
  apply interval_log_certificate (k := 3839) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3839 : ℕ) = 128 * 29 + 127 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3839 + 1 : ℕ) = 128 * 30 + 0 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_191 : 5.251402 ≤ Real.log 191 ∧ Real.log 191 ≤ 5.252756 := by
  apply interval_log_certificate (k := 3879) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3879 : ℕ) = 128 * 30 + 39 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3879 + 1 : ℕ) = 128 * 30 + 40 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_193 : 5.262232 ≤ Real.log 193 ∧ Real.log 193 ≤ 5.263587 := by
  apply interval_log_certificate (k := 3887) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3887 : ℕ) = 128 * 30 + 47 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3887 + 1 : ℕ) = 128 * 30 + 48 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_197 : 5.282539 ≤ Real.log 197 ∧ Real.log 197 ≤ 5.283894 := by
  apply interval_log_certificate (k := 3902) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3902 : ℕ) = 128 * 30 + 62 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3902 + 1 : ℕ) = 128 * 30 + 63 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_199 : 5.292016 ≤ Real.log 199 ∧ Real.log 199 ≤ 5.293371 := by
  apply interval_log_certificate (k := 3909) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3909 : ℕ) = 128 * 30 + 69 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3909 + 1 : ℕ) = 128 * 30 + 70 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_211 : 5.351583 ≤ Real.log 211 ∧ Real.log 211 ≤ 5.352938 := by
  apply interval_log_certificate (k := 3953) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3953 : ℕ) = 128 * 30 + 113 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3953 + 1 : ℕ) = 128 * 30 + 114 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_223 : 5.407089 ≤ Real.log 223 ∧ Real.log 223 ≤ 5.408444 := by
  apply interval_log_certificate (k := 3994) (m := 512) (by norm_num) (by norm_num)
  · rw [show (3994 : ℕ) = 128 * 31 + 26 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (3994 + 1 : ℕ) = 128 * 31 + 27 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_227 : 5.424688 ≤ Real.log 227 ∧ Real.log 227 ≤ 5.426043 := by
  apply interval_log_certificate (k := 4007) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4007 : ℕ) = 128 * 31 + 39 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4007 + 1 : ℕ) = 128 * 31 + 40 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_229 : 5.432811 ≤ Real.log 229 ∧ Real.log 229 ≤ 5.434166 := by
  apply interval_log_certificate (k := 4013) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4013 : ℕ) = 128 * 31 + 45 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4013 + 1 : ℕ) = 128 * 31 + 46 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_233 : 5.450411 ≤ Real.log 233 ∧ Real.log 233 ≤ 5.451766 := by
  apply interval_log_certificate (k := 4026) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4026 : ℕ) = 128 * 31 + 58 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4026 + 1 : ℕ) = 128 * 31 + 59 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_239 : 5.476133 ≤ Real.log 239 ∧ Real.log 239 ≤ 5.477488 := by
  apply interval_log_certificate (k := 4045) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4045 : ℕ) = 128 * 31 + 77 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4045 + 1 : ℕ) = 128 * 31 + 78 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_241 : 5.484256 ≤ Real.log 241 ∧ Real.log 241 ≤ 5.485611 := by
  apply interval_log_certificate (k := 4051) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4051 : ℕ) = 128 * 31 + 83 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4051 + 1 : ℕ) = 128 * 31 + 84 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_251 : 5.524870 ≤ Real.log 251 ∧ Real.log 251 ≤ 5.526225 := by
  apply interval_log_certificate (k := 4081) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4081 : ℕ) = 128 * 31 + 113 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4081 + 1 : ℕ) = 128 * 31 + 114 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_257 : 5.547885 ≤ Real.log 257 ∧ Real.log 257 ≤ 5.549239 := by
  apply interval_log_certificate (k := 4098) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4098 : ℕ) = 128 * 32 + 2 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4098 + 1 : ℕ) = 128 * 32 + 3 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_263 : 5.570899 ≤ Real.log 263 ∧ Real.log 263 ≤ 5.572254 := by
  apply interval_log_certificate (k := 4115) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4115 : ℕ) = 128 * 32 + 19 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4115 + 1 : ℕ) = 128 * 32 + 20 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_269 : 5.593914 ≤ Real.log 269 ∧ Real.log 269 ≤ 5.595269 := by
  apply interval_log_certificate (k := 4132) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4132 : ℕ) = 128 * 32 + 36 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4132 + 1 : ℕ) = 128 * 32 + 37 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_271 : 5.602037 ≤ Real.log 271 ∧ Real.log 271 ≤ 5.603391 := by
  apply interval_log_certificate (k := 4138) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4138 : ℕ) = 128 * 32 + 42 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4138 + 1 : ℕ) = 128 * 32 + 43 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_277 : 5.623698 ≤ Real.log 277 ∧ Real.log 277 ≤ 5.625052 := by
  apply interval_log_certificate (k := 4154) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4154 : ℕ) = 128 * 32 + 58 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4154 + 1 : ℕ) = 128 * 32 + 59 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_281 : 5.637236 ≤ Real.log 281 ∧ Real.log 281 ≤ 5.638590 := by
  apply interval_log_certificate (k := 4164) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4164 : ℕ) = 128 * 32 + 68 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4164 + 1 : ℕ) = 128 * 32 + 69 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_283 : 5.645358 ≤ Real.log 283 ∧ Real.log 283 ≤ 5.646713 := by
  apply interval_log_certificate (k := 4170) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4170 : ℕ) = 128 * 32 + 74 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4170 + 1 : ℕ) = 128 * 32 + 75 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_293 : 5.679203 ≤ Real.log 293 ∧ Real.log 293 ≤ 5.680558 := by
  apply interval_log_certificate (k := 4195) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4195 : ℕ) = 128 * 32 + 99 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4195 + 1 : ℕ) = 128 * 32 + 100 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_307 : 5.726587 ≤ Real.log 307 ∧ Real.log 307 ≤ 5.727941 := by
  apply interval_log_certificate (k := 4230) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4230 : ℕ) = 128 * 33 + 6 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4230 + 1 : ℕ) = 128 * 33 + 7 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_311 : 5.738771 ≤ Real.log 311 ∧ Real.log 311 ≤ 5.740126 := by
  apply interval_log_certificate (k := 4239) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4239 : ℕ) = 128 * 33 + 15 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4239 + 1 : ℕ) = 128 * 33 + 16 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_313 : 5.745540 ≤ Real.log 313 ∧ Real.log 313 ≤ 5.746895 := by
  apply interval_log_certificate (k := 4244) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4244 : ℕ) = 128 * 33 + 20 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4244 + 1 : ℕ) = 128 * 33 + 21 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_317 : 5.757724 ≤ Real.log 317 ∧ Real.log 317 ≤ 5.759079 := by
  apply interval_log_certificate (k := 4253) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4253 : ℕ) = 128 * 33 + 29 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4253 + 1 : ℕ) = 128 * 33 + 30 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_331 : 5.801046 ≤ Real.log 331 ∧ Real.log 331 ≤ 5.802401 := by
  apply interval_log_certificate (k := 4285) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4285 : ℕ) = 128 * 33 + 61 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4285 + 1 : ℕ) = 128 * 33 + 62 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_337 : 5.819999 ≤ Real.log 337 ∧ Real.log 337 ≤ 5.821354 := by
  apply interval_log_certificate (k := 4299) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4299 : ℕ) = 128 * 33 + 75 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4299 + 1 : ℕ) = 128 * 33 + 76 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_347 : 5.848429 ≤ Real.log 347 ∧ Real.log 347 ≤ 5.849784 := by
  apply interval_log_certificate (k := 4320) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4320 : ℕ) = 128 * 33 + 96 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4320 + 1 : ℕ) = 128 * 33 + 97 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_349 : 5.853844 ≤ Real.log 349 ∧ Real.log 349 ≤ 5.855199 := by
  apply interval_log_certificate (k := 4324) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4324 : ℕ) = 128 * 33 + 100 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4324 + 1 : ℕ) = 128 * 33 + 101 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_353 : 5.866028 ≤ Real.log 353 ∧ Real.log 353 ≤ 5.867383 := by
  apply interval_log_certificate (k := 4333) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4333 : ℕ) = 128 * 33 + 109 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4333 + 1 : ℕ) = 128 * 33 + 110 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_359 : 5.882274 ≤ Real.log 359 ∧ Real.log 359 ≤ 5.883629 := by
  apply interval_log_certificate (k := 4345) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4345 : ℕ) = 128 * 33 + 121 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4345 + 1 : ℕ) = 128 * 33 + 122 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_367 : 5.905289 ≤ Real.log 367 ∧ Real.log 367 ≤ 5.906643 := by
  apply interval_log_certificate (k := 4362) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4362 : ℕ) = 128 * 34 + 10 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4362 + 1 : ℕ) = 128 * 34 + 11 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_373 : 5.921534 ≤ Real.log 373 ∧ Real.log 373 ≤ 5.922889 := by
  apply interval_log_certificate (k := 4374) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4374 : ℕ) = 128 * 34 + 22 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4374 + 1 : ℕ) = 128 * 34 + 23 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_379 : 5.936426 ≤ Real.log 379 ∧ Real.log 379 ≤ 5.937781 := by
  apply interval_log_certificate (k := 4385) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4385 : ℕ) = 128 * 34 + 33 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4385 + 1 : ℕ) = 128 * 34 + 34 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_383 : 5.947256 ≤ Real.log 383 ∧ Real.log 383 ≤ 5.948611 := by
  apply interval_log_certificate (k := 4393) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4393 : ℕ) = 128 * 34 + 41 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4393 + 1 : ℕ) = 128 * 34 + 42 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_389 : 5.963502 ≤ Real.log 389 ∧ Real.log 389 ≤ 5.964857 := by
  apply interval_log_certificate (k := 4405) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4405 : ℕ) = 128 * 34 + 53 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4405 + 1 : ℕ) = 128 * 34 + 54 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_397 : 5.983809 ≤ Real.log 397 ∧ Real.log 397 ≤ 5.985164 := by
  apply interval_log_certificate (k := 4420) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4420 : ℕ) = 128 * 34 + 68 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4420 + 1 : ℕ) = 128 * 34 + 69 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_401 : 5.993286 ≤ Real.log 401 ∧ Real.log 401 ≤ 5.994641 := by
  apply interval_log_certificate (k := 4427) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4427 : ℕ) = 128 * 34 + 75 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4427 + 1 : ℕ) = 128 * 34 + 76 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_409 : 6.013593 ≤ Real.log 409 ∧ Real.log 409 ≤ 6.014948 := by
  apply interval_log_certificate (k := 4442) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4442 : ℕ) = 128 * 34 + 90 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4442 + 1 : ℕ) = 128 * 34 + 91 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_419 : 6.036607 ≤ Real.log 419 ∧ Real.log 419 ≤ 6.037962 := by
  apply interval_log_certificate (k := 4459) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4459 : ℕ) = 128 * 34 + 107 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4459 + 1 : ℕ) = 128 * 34 + 108 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_421 : 6.042023 ≤ Real.log 421 ∧ Real.log 421 ≤ 6.043377 := by
  apply interval_log_certificate (k := 4463) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4463 : ℕ) = 128 * 34 + 111 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4463 + 1 : ℕ) = 128 * 34 + 112 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_431 : 6.065037 ≤ Real.log 431 ∧ Real.log 431 ≤ 6.066392 := by
  apply interval_log_certificate (k := 4480) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4480 : ℕ) = 128 * 35 + 0 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4480 + 1 : ℕ) = 128 * 35 + 1 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_433 : 6.070453 ≤ Real.log 433 ∧ Real.log 433 ≤ 6.071807 := by
  apply interval_log_certificate (k := 4484) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4484 : ℕ) = 128 * 35 + 4 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4484 + 1 : ℕ) = 128 * 35 + 5 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_439 : 6.083991 ≤ Real.log 439 ∧ Real.log 439 ≤ 6.085345 := by
  apply interval_log_certificate (k := 4494) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4494 : ℕ) = 128 * 35 + 14 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4494 + 1 : ℕ) = 128 * 35 + 15 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_443 : 6.093467 ≤ Real.log 443 ∧ Real.log 443 ≤ 6.094822 := by
  apply interval_log_certificate (k := 4501) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4501 : ℕ) = 128 * 35 + 21 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4501 + 1 : ℕ) = 128 * 35 + 22 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_449 : 6.107005 ≤ Real.log 449 ∧ Real.log 449 ≤ 6.108360 := by
  apply interval_log_certificate (k := 4511) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4511 : ℕ) = 128 * 35 + 31 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4511 + 1 : ℕ) = 128 * 35 + 32 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_457 : 6.124605 ≤ Real.log 457 ∧ Real.log 457 ≤ 6.125959 := by
  apply interval_log_certificate (k := 4524) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4524 : ℕ) = 128 * 35 + 44 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4524 + 1 : ℕ) = 128 * 35 + 45 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_461 : 6.132727 ≤ Real.log 461 ∧ Real.log 461 ≤ 6.134082 := by
  apply interval_log_certificate (k := 4530) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4530 : ℕ) = 128 * 35 + 50 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4530 + 1 : ℕ) = 128 * 35 + 51 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_463 : 6.136789 ≤ Real.log 463 ∧ Real.log 463 ≤ 6.138144 := by
  apply interval_log_certificate (k := 4533) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4533 : ℕ) = 128 * 35 + 53 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4533 + 1 : ℕ) = 128 * 35 + 54 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_467 : 6.146266 ≤ Real.log 467 ∧ Real.log 467 ≤ 6.147620 := by
  apply interval_log_certificate (k := 4540) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4540 : ℕ) = 128 * 35 + 60 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4540 + 1 : ℕ) = 128 * 35 + 61 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_479 : 6.170634 ≤ Real.log 479 ∧ Real.log 479 ≤ 6.171989 := by
  apply interval_log_certificate (k := 4558) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4558 : ℕ) = 128 * 35 + 78 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4558 + 1 : ℕ) = 128 * 35 + 79 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_487 : 6.188233 ≤ Real.log 487 ∧ Real.log 487 ≤ 6.189588 := by
  apply interval_log_certificate (k := 4571) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4571 : ℕ) = 128 * 35 + 91 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4571 + 1 : ℕ) = 128 * 35 + 92 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_491 : 6.196356 ≤ Real.log 491 ∧ Real.log 491 ≤ 6.197711 := by
  apply interval_log_certificate (k := 4577) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4577 : ℕ) = 128 * 35 + 97 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4577 + 1 : ℕ) = 128 * 35 + 98 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_499 : 6.212602 ≤ Real.log 499 ∧ Real.log 499 ≤ 6.213957 := by
  apply interval_log_certificate (k := 4589) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4589 : ℕ) = 128 * 35 + 109 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4589 + 1 : ℕ) = 128 * 35 + 110 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_503 : 6.219371 ≤ Real.log 503 ∧ Real.log 503 ≤ 6.220726 := by
  apply interval_log_certificate (k := 4594) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4594 : ℕ) = 128 * 35 + 114 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4594 + 1 : ℕ) = 128 * 35 + 115 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_509 : 6.231555 ≤ Real.log 509 ∧ Real.log 509 ≤ 6.232910 := by
  apply interval_log_certificate (k := 4603) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4603 : ℕ) = 128 * 35 + 123 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4603 + 1 : ℕ) = 128 * 35 + 124 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_521 : 6.254570 ≤ Real.log 521 ∧ Real.log 521 ≤ 6.255925 := by
  apply interval_log_certificate (k := 4620) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4620 : ℕ) = 128 * 36 + 12 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4620 + 1 : ℕ) = 128 * 36 + 13 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_523 : 6.258631 ≤ Real.log 523 ∧ Real.log 523 ≤ 6.259986 := by
  apply interval_log_certificate (k := 4623) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4623 : ℕ) = 128 * 36 + 15 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4623 + 1 : ℕ) = 128 * 36 + 16 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_541 : 6.292476 ≤ Real.log 541 ∧ Real.log 541 ≤ 6.293831 := by
  apply interval_log_certificate (k := 4648) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4648 : ℕ) = 128 * 36 + 40 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4648 + 1 : ℕ) = 128 * 36 + 41 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_547 : 6.303307 ≤ Real.log 547 ∧ Real.log 547 ≤ 6.304661 := by
  apply interval_log_certificate (k := 4656) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4656 : ℕ) = 128 * 36 + 48 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4656 + 1 : ℕ) = 128 * 36 + 49 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_557 : 6.322260 ≤ Real.log 557 ∧ Real.log 557 ≤ 6.323615 := by
  apply interval_log_certificate (k := 4670) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4670 : ℕ) = 128 * 36 + 62 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4670 + 1 : ℕ) = 128 * 36 + 63 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_563 : 6.333090 ≤ Real.log 563 ∧ Real.log 563 ≤ 6.334445 := by
  apply interval_log_certificate (k := 4678) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4678 : ℕ) = 128 * 36 + 70 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4678 + 1 : ℕ) = 128 * 36 + 71 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_569 : 6.342567 ≤ Real.log 569 ∧ Real.log 569 ≤ 6.343922 := by
  apply interval_log_certificate (k := 4685) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4685 : ℕ) = 128 * 36 + 77 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4685 + 1 : ℕ) = 128 * 36 + 78 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_571 : 6.346628 ≤ Real.log 571 ∧ Real.log 571 ≤ 6.347983 := by
  apply interval_log_certificate (k := 4688) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4688 : ℕ) = 128 * 36 + 80 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4688 + 1 : ℕ) = 128 * 36 + 81 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_577 : 6.357459 ≤ Real.log 577 ∧ Real.log 577 ≤ 6.358814 := by
  apply interval_log_certificate (k := 4696) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4696 : ℕ) = 128 * 36 + 88 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4696 + 1 : ℕ) = 128 * 36 + 89 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_587 : 6.373704 ≤ Real.log 587 ∧ Real.log 587 ≤ 6.375059 := by
  apply interval_log_certificate (k := 4708) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4708 : ℕ) = 128 * 36 + 100 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4708 + 1 : ℕ) = 128 * 36 + 101 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_593 : 6.384535 ≤ Real.log 593 ∧ Real.log 593 ≤ 6.385890 := by
  apply interval_log_certificate (k := 4716) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4716 : ℕ) = 128 * 36 + 108 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4716 + 1 : ℕ) = 128 * 36 + 109 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_599 : 6.394011 ≤ Real.log 599 ∧ Real.log 599 ≤ 6.395366 := by
  apply interval_log_certificate (k := 4723) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4723 : ℕ) = 128 * 36 + 115 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4723 + 1 : ℕ) = 128 * 36 + 116 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_601 : 6.398073 ≤ Real.log 601 ∧ Real.log 601 ≤ 6.399428 := by
  apply interval_log_certificate (k := 4726) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4726 : ℕ) = 128 * 36 + 118 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4726 + 1 : ℕ) = 128 * 36 + 119 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_607 : 6.407550 ≤ Real.log 607 ∧ Real.log 607 ≤ 6.408904 := by
  apply interval_log_certificate (k := 4733) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4733 : ℕ) = 128 * 36 + 125 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4733 + 1 : ℕ) = 128 * 36 + 126 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_613 : 6.417026 ≤ Real.log 613 ∧ Real.log 613 ≤ 6.418381 := by
  apply interval_log_certificate (k := 4740) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4740 : ℕ) = 128 * 37 + 4 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4740 + 1 : ℕ) = 128 * 37 + 5 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_617 : 6.423795 ≤ Real.log 617 ∧ Real.log 617 ≤ 6.425150 := by
  apply interval_log_certificate (k := 4745) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4745 : ℕ) = 128 * 37 + 9 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4745 + 1 : ℕ) = 128 * 37 + 10 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_619 : 6.427857 ≤ Real.log 619 ∧ Real.log 619 ≤ 6.429211 := by
  apply interval_log_certificate (k := 4748) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4748 : ℕ) = 128 * 37 + 12 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4748 + 1 : ℕ) = 128 * 37 + 13 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_631 : 6.446810 ≤ Real.log 631 ∧ Real.log 631 ≤ 6.448165 := by
  apply interval_log_certificate (k := 4762) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4762 : ℕ) = 128 * 37 + 26 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4762 + 1 : ℕ) = 128 * 37 + 27 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_641 : 6.461702 ≤ Real.log 641 ∧ Real.log 641 ≤ 6.463056 := by
  apply interval_log_certificate (k := 4773) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4773 : ℕ) = 128 * 37 + 37 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4773 + 1 : ℕ) = 128 * 37 + 38 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_643 : 6.465763 ≤ Real.log 643 ∧ Real.log 643 ≤ 6.467118 := by
  apply interval_log_certificate (k := 4776) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4776 : ℕ) = 128 * 37 + 40 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4776 + 1 : ℕ) = 128 * 37 + 41 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_647 : 6.471178 ≤ Real.log 647 ∧ Real.log 647 ≤ 6.472533 := by
  apply interval_log_certificate (k := 4780) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4780 : ℕ) = 128 * 37 + 44 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4780 + 1 : ℕ) = 128 * 37 + 45 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_653 : 6.480655 ≤ Real.log 653 ∧ Real.log 653 ≤ 6.482010 := by
  apply interval_log_certificate (k := 4787) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4787 : ℕ) = 128 * 37 + 51 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4787 + 1 : ℕ) = 128 * 37 + 52 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_659 : 6.490131 ≤ Real.log 659 ∧ Real.log 659 ≤ 6.491486 := by
  apply interval_log_certificate (k := 4794) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4794 : ℕ) = 128 * 37 + 58 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4794 + 1 : ℕ) = 128 * 37 + 59 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_661 : 6.492839 ≤ Real.log 661 ∧ Real.log 661 ≤ 6.494194 := by
  apply interval_log_certificate (k := 4796) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4796 : ℕ) = 128 * 37 + 60 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4796 + 1 : ℕ) = 128 * 37 + 61 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_673 : 6.510439 ≤ Real.log 673 ∧ Real.log 673 ≤ 6.511793 := by
  apply interval_log_certificate (k := 4809) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4809 : ℕ) = 128 * 37 + 73 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4809 + 1 : ℕ) = 128 * 37 + 74 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_677 : 6.517208 ≤ Real.log 677 ∧ Real.log 677 ≤ 6.518562 := by
  apply interval_log_certificate (k := 4814) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4814 : ℕ) = 128 * 37 + 78 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4814 + 1 : ℕ) = 128 * 37 + 79 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_683 : 6.525330 ≤ Real.log 683 ∧ Real.log 683 ≤ 6.526685 := by
  apply interval_log_certificate (k := 4820) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4820 : ℕ) = 128 * 37 + 84 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4820 + 1 : ℕ) = 128 * 37 + 85 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_691 : 6.537515 ≤ Real.log 691 ∧ Real.log 691 ≤ 6.538869 := by
  apply interval_log_certificate (k := 4829) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4829 : ℕ) = 128 * 37 + 93 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4829 + 1 : ℕ) = 128 * 37 + 94 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_701 : 6.552406 ≤ Real.log 701 ∧ Real.log 701 ≤ 6.553761 := by
  apply interval_log_certificate (k := 4840) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4840 : ℕ) = 128 * 37 + 104 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4840 + 1 : ℕ) = 128 * 37 + 105 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_709 : 6.563237 ≤ Real.log 709 ∧ Real.log 709 ≤ 6.564592 := by
  apply interval_log_certificate (k := 4848) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4848 : ℕ) = 128 * 37 + 112 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4848 + 1 : ℕ) = 128 * 37 + 113 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_719 : 6.576775 ≤ Real.log 719 ∧ Real.log 719 ≤ 6.578130 := by
  apply interval_log_certificate (k := 4858) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4858 : ℕ) = 128 * 37 + 122 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4858 + 1 : ℕ) = 128 * 37 + 123 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_727 : 6.587605 ≤ Real.log 727 ∧ Real.log 727 ≤ 6.588960 := by
  apply interval_log_certificate (k := 4866) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4866 : ℕ) = 128 * 38 + 2 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4866 + 1 : ℕ) = 128 * 38 + 3 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_733 : 6.597082 ≤ Real.log 733 ∧ Real.log 733 ≤ 6.598437 := by
  apply interval_log_certificate (k := 4873) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4873 : ℕ) = 128 * 38 + 9 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4873 + 1 : ℕ) = 128 * 38 + 10 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_739 : 6.605205 ≤ Real.log 739 ∧ Real.log 739 ≤ 6.606560 := by
  apply interval_log_certificate (k := 4879) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4879 : ℕ) = 128 * 38 + 15 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4879 + 1 : ℕ) = 128 * 38 + 16 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_743 : 6.610620 ≤ Real.log 743 ∧ Real.log 743 ≤ 6.611975 := by
  apply interval_log_certificate (k := 4883) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4883 : ℕ) = 128 * 38 + 19 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4883 + 1 : ℕ) = 128 * 38 + 20 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_751 : 6.620097 ≤ Real.log 751 ∧ Real.log 751 ≤ 6.621451 := by
  apply interval_log_certificate (k := 4890) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4890 : ℕ) = 128 * 38 + 26 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4890 + 1 : ℕ) = 128 * 38 + 27 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_757 : 6.628219 ≤ Real.log 757 ∧ Real.log 757 ≤ 6.629574 := by
  apply interval_log_certificate (k := 4896) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4896 : ℕ) = 128 * 38 + 32 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4896 + 1 : ℕ) = 128 * 38 + 33 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_761 : 6.633635 ≤ Real.log 761 ∧ Real.log 761 ≤ 6.634989 := by
  apply interval_log_certificate (k := 4900) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4900 : ℕ) = 128 * 38 + 36 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4900 + 1 : ℕ) = 128 * 38 + 37 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_769 : 6.644465 ≤ Real.log 769 ∧ Real.log 769 ≤ 6.645820 := by
  apply interval_log_certificate (k := 4908) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4908 : ℕ) = 128 * 38 + 44 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4908 + 1 : ℕ) = 128 * 38 + 45 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_773 : 6.649880 ≤ Real.log 773 ∧ Real.log 773 ≤ 6.651235 := by
  apply interval_log_certificate (k := 4912) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4912 : ℕ) = 128 * 38 + 48 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4912 + 1 : ℕ) = 128 * 38 + 49 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_787 : 6.667480 ≤ Real.log 787 ∧ Real.log 787 ≤ 6.668835 := by
  apply interval_log_certificate (k := 4925) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4925 : ℕ) = 128 * 38 + 61 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4925 + 1 : ℕ) = 128 * 38 + 62 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

theorem interval_log_797 : 6.679664 ≤ Real.log 797 ∧ Real.log 797 ≤ 6.681019 := by
  apply interval_log_certificate (k := 4934) (m := 512) (by norm_num) (by norm_num)
  · rw [show (4934 : ℕ) = 128 * 38 + 70 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · rw [show (4934 + 1 : ℕ) = 128 * 38 + 71 by norm_num, pow_add, pow_mul,
      show (512 : ℕ) = 256 * 2 by norm_num, pow_mul]
    norm_num
  · norm_num
  · norm_num

/-- Four rational bounds for one certified prime power. -/
theorem prime_power_moments {p j : ℕ} (hp : p.Prime) (hj : j ≠ 0)
    {l u m t : ℝ} (hl : l ≤ Real.log p) (hu : Real.log p ≤ u)
    (hl0 : 0 ≤ l) (hm : m * (p ^ j : ℕ) ≤ l) (ht : j * u ^ 2 ≤ t) :
    m ≤ Λ (p ^ j) / (p ^ j : ℕ) ∧ l ≤ Λ (p ^ j) ∧ Λ (p ^ j) ≤ u ∧
      Λ (p ^ j) * Real.log (p ^ j : ℕ) ≤ t := by
  have hn0 : (0 : ℝ) < (p ^ j : ℕ) := by exact_mod_cast pow_pos hp.pos j
  rw [vonMangoldt_apply_pow hj, vonMangoldt_apply_prime hp]
  refine ⟨(le_div_iff₀ hn0).mpr (hm.trans hl), hl, hu, ?_⟩
  rw [Nat.cast_pow, Real.log_pow]
  have hsq := mul_self_le_mul_self (hl0.trans hl) hu
  have hmul := mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg j : (0 : ℝ) ≤ j)
  nlinarith only [hmul, ht]

/-- Rows contain the lower reciprocal moment, lower and upper mass,
and upper logarithmic moment; every entry is a rational number. -/
def intervalMoments : ℕ → ℝ × ℝ × ℝ × ℝ
  | 2 => (0.346573, 0.693147, 0.694501, 0.482332)
  | 3 => (0.365978, 1.097934, 1.099289, 1.208437)
  | 4 => (0.173286, 0.693147, 0.694501, 0.964664)
  | 5 => (0.321663, 1.608318, 1.609672, 2.591044)
  | 7 => (0.277916, 1.945415, 1.946769, 3.789910)
  | 8 => (0.086643, 0.693147, 0.694501, 1.446995)
  | 9 => (0.121992, 1.097934, 1.099289, 2.416873)
  | 11 => (0.217962, 2.397585, 2.398940, 5.754914)
  | 13 => (0.197238, 2.564103, 2.565457, 6.581570)
  | 16 => (0.043321, 0.693147, 0.694501, 1.929327)
  | 17 => (0.166597, 2.832156, 2.833510, 8.028779)
  | 19 => (0.154903, 2.943167, 2.944522, 8.670210)
  | 23 => (0.136322, 3.135407, 3.136762, 9.839276)
  | 25 => (0.064332, 1.608318, 1.609672, 5.182088)
  | 27 => (0.040664, 1.097934, 1.099289, 3.625309)
  | 29 => (0.116100, 3.366908, 3.368263, 11.345196)
  | 31 => (0.110749, 3.433244, 3.434599, 11.796471)
  | 32 => (0.021660, 0.693147, 0.694501, 2.411659)
  | 37 => (0.097583, 3.610592, 3.611947, 13.046162)
  | 41 => (0.090572, 3.713481, 3.714836, 13.800007)
  | 43 => (0.087461, 3.760864, 3.762219, 14.154292)
  | 47 => (0.081890, 3.848862, 3.850216, 14.824164)
  | 49 => (0.039702, 1.945415, 1.946769, 7.579820)
  | 53 => (0.074893, 3.969350, 3.970705, 15.766499)
  | 59 => (0.069089, 4.076301, 4.077655, 16.627271)
  | 61 => (0.067379, 4.110146, 4.111500, 16.904433)
  | 64 => (0.010830, 0.693147, 0.694501, 2.893990)
  | 67 => (0.062739, 4.203558, 4.204913, 17.681294)
  | 71 => (0.060024, 4.261772, 4.263126, 18.174244)
  | 73 => (0.058769, 4.290201, 4.291556, 18.417453)
  | 79 => (0.055300, 4.368722, 4.370077, 19.097573)
  | 81 => (0.013554, 1.097934, 1.099289, 4.833746)
  | 83 => (0.053238, 4.418813, 4.420168, 19.537886)
  | 89 => (0.050425, 4.487857, 4.489212, 20.153025)
  | 97 => (0.047159, 4.574500, 4.575855, 20.938449)
  | 101 => (0.045694, 4.615114, 4.616469, 21.311787)
  | 103 => (0.044990, 4.634067, 4.635422, 21.487138)
  | 107 => (0.043663, 4.671974, 4.673329, 21.840004)
  | 109 => (0.043036, 4.690927, 4.692282, 22.017511)
  | 113 => (0.041824, 4.726126, 4.727481, 22.349077)
  | 121 => (0.019814, 2.397585, 2.398940, 11.509827)
  | 125 => (0.012866, 1.608318, 1.609672, 7.773132)
  | 127 => (0.038141, 4.843907, 4.845262, 23.476564)
  | 128 => (0.005415, 0.693147, 0.694501, 3.376322)
  | 131 => (0.037214, 4.875044, 4.876399, 23.779268)
  | 137 => (0.035910, 4.919720, 4.921075, 24.216980)
  | 139 => (0.035491, 4.933258, 4.934613, 24.350406)
  | 149 => (0.033581, 5.003656, 5.005011, 25.050136)
  | 151 => (0.033226, 5.017194, 5.018549, 25.185835)
  | 157 => (0.032198, 5.055100, 5.056455, 25.567738)
  | 163 => (0.031245, 5.093007, 5.094362, 25.952525)
  | 167 => (0.030642, 5.117375, 5.118730, 26.201397)
  | 169 => (0.015172, 2.564103, 2.565457, 13.163140)
  | 173 => (0.029783, 5.152574, 5.153929, 26.562985)
  | 179 => (0.028974, 5.186419, 5.187774, 26.913000)
  | 181 => (0.028714, 5.197250, 5.198604, 27.025484)
  | 191 => (0.027494, 5.251402, 5.252756, 27.591446)
  | 193 => (0.027265, 5.262232, 5.263587, 27.705349)
  | 197 => (0.026814, 5.282539, 5.283894, 27.919536)
  | 199 => (0.026593, 5.292016, 5.293371, 28.019777)
  | 211 => (0.025362, 5.351583, 5.352938, 28.653946)
  | 223 => (0.024247, 5.407089, 5.408444, 29.251267)
  | 227 => (0.023897, 5.424688, 5.426043, 29.441943)
  | 229 => (0.023724, 5.432811, 5.434166, 29.530161)
  | 233 => (0.023392, 5.450411, 5.451766, 29.721753)
  | 239 => (0.022912, 5.476133, 5.477488, 30.002875)
  | 241 => (0.022756, 5.484256, 5.485611, 30.091929)
  | 243 => (0.004518, 1.097934, 1.099289, 6.042182)
  | 251 => (0.022011, 5.524870, 5.526225, 30.539163)
  | 256 => (0.002707, 0.693147, 0.694501, 3.858654)
  | 257 => (0.021587, 5.547885, 5.549239, 30.794054)
  | 263 => (0.021182, 5.570899, 5.572254, 31.050015)
  | 269 => (0.020795, 5.593914, 5.595269, 31.307036)
  | 271 => (0.020671, 5.602037, 5.603391, 31.397991)
  | 277 => (0.020302, 5.623698, 5.625052, 31.641211)
  | 281 => (0.020061, 5.637236, 5.638590, 31.793698)
  | 283 => (0.019948, 5.645358, 5.646713, 31.885368)
  | 289 => (0.009799, 2.832156, 2.833510, 16.057558)
  | 293 => (0.019382, 5.679203, 5.680558, 32.268740)
  | 307 => (0.018653, 5.726587, 5.727941, 32.809309)
  | 311 => (0.018452, 5.738771, 5.740126, 32.949047)
  | 313 => (0.018356, 5.745540, 5.746895, 33.026803)
  | 317 => (0.018163, 5.757724, 5.759079, 33.166991)
  | 331 => (0.017525, 5.801046, 5.802401, 33.667858)
  | 337 => (0.017270, 5.819999, 5.821354, 33.888163)
  | 343 => (0.005671, 1.945415, 1.946769, 11.369729)
  | 347 => (0.016854, 5.848429, 5.849784, 34.219973)
  | 349 => (0.016773, 5.853844, 5.855199, 34.283356)
  | 353 => (0.016617, 5.866028, 5.867383, 34.426184)
  | 359 => (0.016385, 5.882274, 5.883629, 34.617091)
  | 361 => (0.008152, 2.943167, 2.944522, 17.340420)
  | 367 => (0.016090, 5.905289, 5.906643, 34.888432)
  | 373 => (0.015875, 5.921534, 5.922889, 35.080615)
  | 379 => (0.015663, 5.936426, 5.937781, 35.257244)
  | 383 => (0.015528, 5.947256, 5.948611, 35.385973)
  | 389 => (0.015330, 5.963502, 5.964857, 35.579520)
  | 397 => (0.015072, 5.983809, 5.985164, 35.822189)
  | 401 => (0.014945, 5.993286, 5.994641, 35.935721)
  | 409 => (0.014703, 6.013593, 6.014948, 36.179600)
  | 419 => (0.014407, 6.036607, 6.037962, 36.456986)
  | 421 => (0.014351, 6.042023, 6.043377, 36.522406)
  | 431 => (0.014072, 6.065037, 6.066392, 36.801112)
  | 433 => (0.014019, 6.070453, 6.071807, 36.866841)
  | 439 => (0.013858, 6.083991, 6.085345, 37.031424)
  | 443 => (0.013755, 6.093467, 6.094822, 37.146856)
  | 449 => (0.013601, 6.107005, 6.108360, 37.312062)
  | 457 => (0.013401, 6.124605, 6.125959, 37.527374)
  | 461 => (0.013303, 6.132727, 6.134082, 37.626962)
  | 463 => (0.013254, 6.136789, 6.138144, 37.676812)
  | 467 => (0.013161, 6.146266, 6.147620, 37.793232)
  | 479 => (0.012882, 6.170634, 6.171989, 38.093449)
  | 487 => (0.012706, 6.188233, 6.189588, 38.311000)
  | 491 => (0.012619, 6.196356, 6.197711, 38.411622)
  | 499 => (0.012450, 6.212602, 6.213957, 38.613262)
  | 503 => (0.012364, 6.219371, 6.220726, 38.697432)
  | 509 => (0.012242, 6.231555, 6.232910, 38.849168)
  | 512 => (0.001353, 0.693147, 0.694501, 4.340985)
  | 521 => (0.012004, 6.254570, 6.255925, 39.136598)
  | 523 => (0.011966, 6.258631, 6.259986, 39.187425)
  | 529 => (0.005927, 3.135407, 3.136762, 19.678552)
  | 541 => (0.011631, 6.292476, 6.293831, 39.612309)
  | 547 => (0.011523, 6.303307, 6.304661, 39.748751)
  | 557 => (0.011350, 6.322260, 6.323615, 39.988107)
  | 563 => (0.011248, 6.333090, 6.334445, 40.125194)
  | 569 => (0.011146, 6.342567, 6.343922, 40.245347)
  | 571 => (0.011114, 6.346628, 6.347983, 40.296889)
  | 577 => (0.011018, 6.357459, 6.358814, 40.434516)
  | 587 => (0.010858, 6.373704, 6.375059, 40.641378)
  | 593 => (0.010766, 6.384535, 6.385890, 40.779592)
  | 599 => (0.010674, 6.394011, 6.395366, 40.900707)
  | 601 => (0.010645, 6.398073, 6.399428, 40.952679)
  | 607 => (0.010556, 6.407550, 6.408904, 41.074051)
  | 613 => (0.010468, 6.417026, 6.418381, 41.195615)
  | 617 => (0.010411, 6.423795, 6.425150, 41.282553)
  | 619 => (0.010384, 6.427857, 6.429211, 41.334755)
  | 625 => (0.002573, 1.608318, 1.609672, 10.364176)
  | 631 => (0.010216, 6.446810, 6.448165, 41.578832)
  | 641 => (0.010080, 6.461702, 6.463056, 41.771093)
  | 643 => (0.010055, 6.465763, 6.467118, 41.823616)
  | 647 => (0.010001, 6.471178, 6.472533, 41.893684)
  | 653 => (0.009924, 6.480655, 6.482010, 42.016454)
  | 659 => (0.009848, 6.490131, 6.491486, 42.139391)
  | 661 => (0.009822, 6.492839, 6.494194, 42.174556)
  | 673 => (0.009673, 6.510439, 6.511793, 42.403449)
  | 677 => (0.009626, 6.517208, 6.518562, 42.491651)
  | 683 => (0.009553, 6.525330, 6.526685, 42.597618)
  | 691 => (0.009460, 6.537515, 6.538869, 42.756808)
  | 701 => (0.009347, 6.552406, 6.553761, 42.951784)
  | 709 => (0.009257, 6.563237, 6.564592, 43.093869)
  | 719 => (0.009147, 6.576775, 6.578130, 43.271795)
  | 727 => (0.009061, 6.587605, 6.588960, 43.414394)
  | 729 => (0.001506, 1.097934, 1.099289, 7.250618)
  | 733 => (0.009000, 6.597082, 6.598437, 43.539371)
  | 739 => (0.008938, 6.605205, 6.606560, 43.646636)
  | 743 => (0.008897, 6.610620, 6.611975, 43.718214)
  | 751 => (0.008815, 6.620097, 6.621451, 43.843614)
  | 757 => (0.008755, 6.628219, 6.629574, 43.951252)
  | 761 => (0.008716, 6.633635, 6.634989, 44.023080)
  | 769 => (0.008640, 6.644465, 6.645820, 44.166924)
  | 773 => (0.008602, 6.649880, 6.651235, 44.238928)
  | 787 => (0.008472, 6.667480, 6.668835, 44.473361)
  | 797 => (0.008381, 6.679664, 6.681019, 44.636015)
  | _ => (0, 0, 0, 0)

def intervalPowers450 : Finset ℕ := {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449}

def intervalPowers480 : Finset ℕ := {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479}

def intervalPowers800 : Finset ℕ := {2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 512, 521, 523, 529, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 625, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 729, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797}

set_option maxHeartbeats 16000000 in
theorem interval_moment_rows (n : ℕ) (hn : n ∈ intervalPowers800) :
    (intervalMoments n).1 ≤ Λ n / n ∧ (intervalMoments n).2.1 ≤ Λ n ∧
      Λ n ≤ (intervalMoments n).2.2.1 ∧ Λ n * Real.log n ≤ (intervalMoments n).2.2.2 := by
  unfold intervalPowers800 at hn
  fin_cases hn
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 2) (j := 1) (m := 0.346573) (t := 0.482332)
        (by norm_num) (by norm_num) interval_log_2.1 interval_log_2.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 3) (j := 1) (m := 0.365978) (t := 1.208437)
        (by norm_num) (by norm_num) interval_log_3.1 interval_log_3.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 2) (j := 2) (m := 0.173286) (t := 0.964664)
        (by norm_num) (by norm_num) interval_log_2.1 interval_log_2.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 5) (j := 1) (m := 0.321663) (t := 2.591044)
        (by norm_num) (by norm_num) interval_log_5.1 interval_log_5.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 7) (j := 1) (m := 0.277916) (t := 3.789910)
        (by norm_num) (by norm_num) interval_log_7.1 interval_log_7.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 2) (j := 3) (m := 0.086643) (t := 1.446995)
        (by norm_num) (by norm_num) interval_log_2.1 interval_log_2.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 3) (j := 2) (m := 0.121992) (t := 2.416873)
        (by norm_num) (by norm_num) interval_log_3.1 interval_log_3.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 11) (j := 1) (m := 0.217962) (t := 5.754914)
        (by norm_num) (by norm_num) interval_log_11.1 interval_log_11.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 13) (j := 1) (m := 0.197238) (t := 6.581570)
        (by norm_num) (by norm_num) interval_log_13.1 interval_log_13.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 2) (j := 4) (m := 0.043321) (t := 1.929327)
        (by norm_num) (by norm_num) interval_log_2.1 interval_log_2.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 17) (j := 1) (m := 0.166597) (t := 8.028779)
        (by norm_num) (by norm_num) interval_log_17.1 interval_log_17.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 19) (j := 1) (m := 0.154903) (t := 8.670210)
        (by norm_num) (by norm_num) interval_log_19.1 interval_log_19.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 23) (j := 1) (m := 0.136322) (t := 9.839276)
        (by norm_num) (by norm_num) interval_log_23.1 interval_log_23.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 5) (j := 2) (m := 0.064332) (t := 5.182088)
        (by norm_num) (by norm_num) interval_log_5.1 interval_log_5.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 3) (j := 3) (m := 0.040664) (t := 3.625309)
        (by norm_num) (by norm_num) interval_log_3.1 interval_log_3.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 29) (j := 1) (m := 0.116100) (t := 11.345196)
        (by norm_num) (by norm_num) interval_log_29.1 interval_log_29.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 31) (j := 1) (m := 0.110749) (t := 11.796471)
        (by norm_num) (by norm_num) interval_log_31.1 interval_log_31.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 2) (j := 5) (m := 0.021660) (t := 2.411659)
        (by norm_num) (by norm_num) interval_log_2.1 interval_log_2.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 37) (j := 1) (m := 0.097583) (t := 13.046162)
        (by norm_num) (by norm_num) interval_log_37.1 interval_log_37.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 41) (j := 1) (m := 0.090572) (t := 13.800007)
        (by norm_num) (by norm_num) interval_log_41.1 interval_log_41.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 43) (j := 1) (m := 0.087461) (t := 14.154292)
        (by norm_num) (by norm_num) interval_log_43.1 interval_log_43.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 47) (j := 1) (m := 0.081890) (t := 14.824164)
        (by norm_num) (by norm_num) interval_log_47.1 interval_log_47.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 7) (j := 2) (m := 0.039702) (t := 7.579820)
        (by norm_num) (by norm_num) interval_log_7.1 interval_log_7.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 53) (j := 1) (m := 0.074893) (t := 15.766499)
        (by norm_num) (by norm_num) interval_log_53.1 interval_log_53.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 59) (j := 1) (m := 0.069089) (t := 16.627271)
        (by norm_num) (by norm_num) interval_log_59.1 interval_log_59.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 61) (j := 1) (m := 0.067379) (t := 16.904433)
        (by norm_num) (by norm_num) interval_log_61.1 interval_log_61.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 2) (j := 6) (m := 0.010830) (t := 2.893990)
        (by norm_num) (by norm_num) interval_log_2.1 interval_log_2.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 67) (j := 1) (m := 0.062739) (t := 17.681294)
        (by norm_num) (by norm_num) interval_log_67.1 interval_log_67.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 71) (j := 1) (m := 0.060024) (t := 18.174244)
        (by norm_num) (by norm_num) interval_log_71.1 interval_log_71.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 73) (j := 1) (m := 0.058769) (t := 18.417453)
        (by norm_num) (by norm_num) interval_log_73.1 interval_log_73.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 79) (j := 1) (m := 0.055300) (t := 19.097573)
        (by norm_num) (by norm_num) interval_log_79.1 interval_log_79.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 3) (j := 4) (m := 0.013554) (t := 4.833746)
        (by norm_num) (by norm_num) interval_log_3.1 interval_log_3.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 83) (j := 1) (m := 0.053238) (t := 19.537886)
        (by norm_num) (by norm_num) interval_log_83.1 interval_log_83.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 89) (j := 1) (m := 0.050425) (t := 20.153025)
        (by norm_num) (by norm_num) interval_log_89.1 interval_log_89.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 97) (j := 1) (m := 0.047159) (t := 20.938449)
        (by norm_num) (by norm_num) interval_log_97.1 interval_log_97.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 101) (j := 1) (m := 0.045694) (t := 21.311787)
        (by norm_num) (by norm_num) interval_log_101.1 interval_log_101.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 103) (j := 1) (m := 0.044990) (t := 21.487138)
        (by norm_num) (by norm_num) interval_log_103.1 interval_log_103.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 107) (j := 1) (m := 0.043663) (t := 21.840004)
        (by norm_num) (by norm_num) interval_log_107.1 interval_log_107.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 109) (j := 1) (m := 0.043036) (t := 22.017511)
        (by norm_num) (by norm_num) interval_log_109.1 interval_log_109.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 113) (j := 1) (m := 0.041824) (t := 22.349077)
        (by norm_num) (by norm_num) interval_log_113.1 interval_log_113.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 11) (j := 2) (m := 0.019814) (t := 11.509827)
        (by norm_num) (by norm_num) interval_log_11.1 interval_log_11.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 5) (j := 3) (m := 0.012866) (t := 7.773132)
        (by norm_num) (by norm_num) interval_log_5.1 interval_log_5.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 127) (j := 1) (m := 0.038141) (t := 23.476564)
        (by norm_num) (by norm_num) interval_log_127.1 interval_log_127.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 2) (j := 7) (m := 0.005415) (t := 3.376322)
        (by norm_num) (by norm_num) interval_log_2.1 interval_log_2.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 131) (j := 1) (m := 0.037214) (t := 23.779268)
        (by norm_num) (by norm_num) interval_log_131.1 interval_log_131.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 137) (j := 1) (m := 0.035910) (t := 24.216980)
        (by norm_num) (by norm_num) interval_log_137.1 interval_log_137.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 139) (j := 1) (m := 0.035491) (t := 24.350406)
        (by norm_num) (by norm_num) interval_log_139.1 interval_log_139.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 149) (j := 1) (m := 0.033581) (t := 25.050136)
        (by norm_num) (by norm_num) interval_log_149.1 interval_log_149.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 151) (j := 1) (m := 0.033226) (t := 25.185835)
        (by norm_num) (by norm_num) interval_log_151.1 interval_log_151.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 157) (j := 1) (m := 0.032198) (t := 25.567738)
        (by norm_num) (by norm_num) interval_log_157.1 interval_log_157.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 163) (j := 1) (m := 0.031245) (t := 25.952525)
        (by norm_num) (by norm_num) interval_log_163.1 interval_log_163.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 167) (j := 1) (m := 0.030642) (t := 26.201397)
        (by norm_num) (by norm_num) interval_log_167.1 interval_log_167.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 13) (j := 2) (m := 0.015172) (t := 13.163140)
        (by norm_num) (by norm_num) interval_log_13.1 interval_log_13.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 173) (j := 1) (m := 0.029783) (t := 26.562985)
        (by norm_num) (by norm_num) interval_log_173.1 interval_log_173.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 179) (j := 1) (m := 0.028974) (t := 26.913000)
        (by norm_num) (by norm_num) interval_log_179.1 interval_log_179.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 181) (j := 1) (m := 0.028714) (t := 27.025484)
        (by norm_num) (by norm_num) interval_log_181.1 interval_log_181.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 191) (j := 1) (m := 0.027494) (t := 27.591446)
        (by norm_num) (by norm_num) interval_log_191.1 interval_log_191.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 193) (j := 1) (m := 0.027265) (t := 27.705349)
        (by norm_num) (by norm_num) interval_log_193.1 interval_log_193.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 197) (j := 1) (m := 0.026814) (t := 27.919536)
        (by norm_num) (by norm_num) interval_log_197.1 interval_log_197.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 199) (j := 1) (m := 0.026593) (t := 28.019777)
        (by norm_num) (by norm_num) interval_log_199.1 interval_log_199.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 211) (j := 1) (m := 0.025362) (t := 28.653946)
        (by norm_num) (by norm_num) interval_log_211.1 interval_log_211.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 223) (j := 1) (m := 0.024247) (t := 29.251267)
        (by norm_num) (by norm_num) interval_log_223.1 interval_log_223.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 227) (j := 1) (m := 0.023897) (t := 29.441943)
        (by norm_num) (by norm_num) interval_log_227.1 interval_log_227.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 229) (j := 1) (m := 0.023724) (t := 29.530161)
        (by norm_num) (by norm_num) interval_log_229.1 interval_log_229.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 233) (j := 1) (m := 0.023392) (t := 29.721753)
        (by norm_num) (by norm_num) interval_log_233.1 interval_log_233.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 239) (j := 1) (m := 0.022912) (t := 30.002875)
        (by norm_num) (by norm_num) interval_log_239.1 interval_log_239.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 241) (j := 1) (m := 0.022756) (t := 30.091929)
        (by norm_num) (by norm_num) interval_log_241.1 interval_log_241.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 3) (j := 5) (m := 0.004518) (t := 6.042182)
        (by norm_num) (by norm_num) interval_log_3.1 interval_log_3.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 251) (j := 1) (m := 0.022011) (t := 30.539163)
        (by norm_num) (by norm_num) interval_log_251.1 interval_log_251.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 2) (j := 8) (m := 0.002707) (t := 3.858654)
        (by norm_num) (by norm_num) interval_log_2.1 interval_log_2.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 257) (j := 1) (m := 0.021587) (t := 30.794054)
        (by norm_num) (by norm_num) interval_log_257.1 interval_log_257.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 263) (j := 1) (m := 0.021182) (t := 31.050015)
        (by norm_num) (by norm_num) interval_log_263.1 interval_log_263.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 269) (j := 1) (m := 0.020795) (t := 31.307036)
        (by norm_num) (by norm_num) interval_log_269.1 interval_log_269.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 271) (j := 1) (m := 0.020671) (t := 31.397991)
        (by norm_num) (by norm_num) interval_log_271.1 interval_log_271.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 277) (j := 1) (m := 0.020302) (t := 31.641211)
        (by norm_num) (by norm_num) interval_log_277.1 interval_log_277.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 281) (j := 1) (m := 0.020061) (t := 31.793698)
        (by norm_num) (by norm_num) interval_log_281.1 interval_log_281.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 283) (j := 1) (m := 0.019948) (t := 31.885368)
        (by norm_num) (by norm_num) interval_log_283.1 interval_log_283.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 17) (j := 2) (m := 0.009799) (t := 16.057558)
        (by norm_num) (by norm_num) interval_log_17.1 interval_log_17.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 293) (j := 1) (m := 0.019382) (t := 32.268740)
        (by norm_num) (by norm_num) interval_log_293.1 interval_log_293.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 307) (j := 1) (m := 0.018653) (t := 32.809309)
        (by norm_num) (by norm_num) interval_log_307.1 interval_log_307.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 311) (j := 1) (m := 0.018452) (t := 32.949047)
        (by norm_num) (by norm_num) interval_log_311.1 interval_log_311.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 313) (j := 1) (m := 0.018356) (t := 33.026803)
        (by norm_num) (by norm_num) interval_log_313.1 interval_log_313.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 317) (j := 1) (m := 0.018163) (t := 33.166991)
        (by norm_num) (by norm_num) interval_log_317.1 interval_log_317.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 331) (j := 1) (m := 0.017525) (t := 33.667858)
        (by norm_num) (by norm_num) interval_log_331.1 interval_log_331.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 337) (j := 1) (m := 0.017270) (t := 33.888163)
        (by norm_num) (by norm_num) interval_log_337.1 interval_log_337.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 7) (j := 3) (m := 0.005671) (t := 11.369729)
        (by norm_num) (by norm_num) interval_log_7.1 interval_log_7.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 347) (j := 1) (m := 0.016854) (t := 34.219973)
        (by norm_num) (by norm_num) interval_log_347.1 interval_log_347.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 349) (j := 1) (m := 0.016773) (t := 34.283356)
        (by norm_num) (by norm_num) interval_log_349.1 interval_log_349.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 353) (j := 1) (m := 0.016617) (t := 34.426184)
        (by norm_num) (by norm_num) interval_log_353.1 interval_log_353.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 359) (j := 1) (m := 0.016385) (t := 34.617091)
        (by norm_num) (by norm_num) interval_log_359.1 interval_log_359.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 19) (j := 2) (m := 0.008152) (t := 17.340420)
        (by norm_num) (by norm_num) interval_log_19.1 interval_log_19.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 367) (j := 1) (m := 0.016090) (t := 34.888432)
        (by norm_num) (by norm_num) interval_log_367.1 interval_log_367.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 373) (j := 1) (m := 0.015875) (t := 35.080615)
        (by norm_num) (by norm_num) interval_log_373.1 interval_log_373.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 379) (j := 1) (m := 0.015663) (t := 35.257244)
        (by norm_num) (by norm_num) interval_log_379.1 interval_log_379.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 383) (j := 1) (m := 0.015528) (t := 35.385973)
        (by norm_num) (by norm_num) interval_log_383.1 interval_log_383.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 389) (j := 1) (m := 0.015330) (t := 35.579520)
        (by norm_num) (by norm_num) interval_log_389.1 interval_log_389.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 397) (j := 1) (m := 0.015072) (t := 35.822189)
        (by norm_num) (by norm_num) interval_log_397.1 interval_log_397.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 401) (j := 1) (m := 0.014945) (t := 35.935721)
        (by norm_num) (by norm_num) interval_log_401.1 interval_log_401.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 409) (j := 1) (m := 0.014703) (t := 36.179600)
        (by norm_num) (by norm_num) interval_log_409.1 interval_log_409.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 419) (j := 1) (m := 0.014407) (t := 36.456986)
        (by norm_num) (by norm_num) interval_log_419.1 interval_log_419.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 421) (j := 1) (m := 0.014351) (t := 36.522406)
        (by norm_num) (by norm_num) interval_log_421.1 interval_log_421.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 431) (j := 1) (m := 0.014072) (t := 36.801112)
        (by norm_num) (by norm_num) interval_log_431.1 interval_log_431.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 433) (j := 1) (m := 0.014019) (t := 36.866841)
        (by norm_num) (by norm_num) interval_log_433.1 interval_log_433.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 439) (j := 1) (m := 0.013858) (t := 37.031424)
        (by norm_num) (by norm_num) interval_log_439.1 interval_log_439.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 443) (j := 1) (m := 0.013755) (t := 37.146856)
        (by norm_num) (by norm_num) interval_log_443.1 interval_log_443.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 449) (j := 1) (m := 0.013601) (t := 37.312062)
        (by norm_num) (by norm_num) interval_log_449.1 interval_log_449.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 457) (j := 1) (m := 0.013401) (t := 37.527374)
        (by norm_num) (by norm_num) interval_log_457.1 interval_log_457.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 461) (j := 1) (m := 0.013303) (t := 37.626962)
        (by norm_num) (by norm_num) interval_log_461.1 interval_log_461.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 463) (j := 1) (m := 0.013254) (t := 37.676812)
        (by norm_num) (by norm_num) interval_log_463.1 interval_log_463.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 467) (j := 1) (m := 0.013161) (t := 37.793232)
        (by norm_num) (by norm_num) interval_log_467.1 interval_log_467.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 479) (j := 1) (m := 0.012882) (t := 38.093449)
        (by norm_num) (by norm_num) interval_log_479.1 interval_log_479.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 487) (j := 1) (m := 0.012706) (t := 38.311000)
        (by norm_num) (by norm_num) interval_log_487.1 interval_log_487.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 491) (j := 1) (m := 0.012619) (t := 38.411622)
        (by norm_num) (by norm_num) interval_log_491.1 interval_log_491.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 499) (j := 1) (m := 0.012450) (t := 38.613262)
        (by norm_num) (by norm_num) interval_log_499.1 interval_log_499.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 503) (j := 1) (m := 0.012364) (t := 38.697432)
        (by norm_num) (by norm_num) interval_log_503.1 interval_log_503.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 509) (j := 1) (m := 0.012242) (t := 38.849168)
        (by norm_num) (by norm_num) interval_log_509.1 interval_log_509.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 2) (j := 9) (m := 0.001353) (t := 4.340985)
        (by norm_num) (by norm_num) interval_log_2.1 interval_log_2.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 521) (j := 1) (m := 0.012004) (t := 39.136598)
        (by norm_num) (by norm_num) interval_log_521.1 interval_log_521.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 523) (j := 1) (m := 0.011966) (t := 39.187425)
        (by norm_num) (by norm_num) interval_log_523.1 interval_log_523.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 23) (j := 2) (m := 0.005927) (t := 19.678552)
        (by norm_num) (by norm_num) interval_log_23.1 interval_log_23.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 541) (j := 1) (m := 0.011631) (t := 39.612309)
        (by norm_num) (by norm_num) interval_log_541.1 interval_log_541.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 547) (j := 1) (m := 0.011523) (t := 39.748751)
        (by norm_num) (by norm_num) interval_log_547.1 interval_log_547.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 557) (j := 1) (m := 0.011350) (t := 39.988107)
        (by norm_num) (by norm_num) interval_log_557.1 interval_log_557.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 563) (j := 1) (m := 0.011248) (t := 40.125194)
        (by norm_num) (by norm_num) interval_log_563.1 interval_log_563.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 569) (j := 1) (m := 0.011146) (t := 40.245347)
        (by norm_num) (by norm_num) interval_log_569.1 interval_log_569.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 571) (j := 1) (m := 0.011114) (t := 40.296889)
        (by norm_num) (by norm_num) interval_log_571.1 interval_log_571.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 577) (j := 1) (m := 0.011018) (t := 40.434516)
        (by norm_num) (by norm_num) interval_log_577.1 interval_log_577.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 587) (j := 1) (m := 0.010858) (t := 40.641378)
        (by norm_num) (by norm_num) interval_log_587.1 interval_log_587.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 593) (j := 1) (m := 0.010766) (t := 40.779592)
        (by norm_num) (by norm_num) interval_log_593.1 interval_log_593.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 599) (j := 1) (m := 0.010674) (t := 40.900707)
        (by norm_num) (by norm_num) interval_log_599.1 interval_log_599.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 601) (j := 1) (m := 0.010645) (t := 40.952679)
        (by norm_num) (by norm_num) interval_log_601.1 interval_log_601.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 607) (j := 1) (m := 0.010556) (t := 41.074051)
        (by norm_num) (by norm_num) interval_log_607.1 interval_log_607.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 613) (j := 1) (m := 0.010468) (t := 41.195615)
        (by norm_num) (by norm_num) interval_log_613.1 interval_log_613.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 617) (j := 1) (m := 0.010411) (t := 41.282553)
        (by norm_num) (by norm_num) interval_log_617.1 interval_log_617.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 619) (j := 1) (m := 0.010384) (t := 41.334755)
        (by norm_num) (by norm_num) interval_log_619.1 interval_log_619.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 5) (j := 4) (m := 0.002573) (t := 10.364176)
        (by norm_num) (by norm_num) interval_log_5.1 interval_log_5.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 631) (j := 1) (m := 0.010216) (t := 41.578832)
        (by norm_num) (by norm_num) interval_log_631.1 interval_log_631.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 641) (j := 1) (m := 0.010080) (t := 41.771093)
        (by norm_num) (by norm_num) interval_log_641.1 interval_log_641.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 643) (j := 1) (m := 0.010055) (t := 41.823616)
        (by norm_num) (by norm_num) interval_log_643.1 interval_log_643.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 647) (j := 1) (m := 0.010001) (t := 41.893684)
        (by norm_num) (by norm_num) interval_log_647.1 interval_log_647.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 653) (j := 1) (m := 0.009924) (t := 42.016454)
        (by norm_num) (by norm_num) interval_log_653.1 interval_log_653.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 659) (j := 1) (m := 0.009848) (t := 42.139391)
        (by norm_num) (by norm_num) interval_log_659.1 interval_log_659.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 661) (j := 1) (m := 0.009822) (t := 42.174556)
        (by norm_num) (by norm_num) interval_log_661.1 interval_log_661.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 673) (j := 1) (m := 0.009673) (t := 42.403449)
        (by norm_num) (by norm_num) interval_log_673.1 interval_log_673.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 677) (j := 1) (m := 0.009626) (t := 42.491651)
        (by norm_num) (by norm_num) interval_log_677.1 interval_log_677.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 683) (j := 1) (m := 0.009553) (t := 42.597618)
        (by norm_num) (by norm_num) interval_log_683.1 interval_log_683.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 691) (j := 1) (m := 0.009460) (t := 42.756808)
        (by norm_num) (by norm_num) interval_log_691.1 interval_log_691.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 701) (j := 1) (m := 0.009347) (t := 42.951784)
        (by norm_num) (by norm_num) interval_log_701.1 interval_log_701.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 709) (j := 1) (m := 0.009257) (t := 43.093869)
        (by norm_num) (by norm_num) interval_log_709.1 interval_log_709.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 719) (j := 1) (m := 0.009147) (t := 43.271795)
        (by norm_num) (by norm_num) interval_log_719.1 interval_log_719.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 727) (j := 1) (m := 0.009061) (t := 43.414394)
        (by norm_num) (by norm_num) interval_log_727.1 interval_log_727.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 3) (j := 6) (m := 0.001506) (t := 7.250618)
        (by norm_num) (by norm_num) interval_log_3.1 interval_log_3.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 733) (j := 1) (m := 0.009000) (t := 43.539371)
        (by norm_num) (by norm_num) interval_log_733.1 interval_log_733.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 739) (j := 1) (m := 0.008938) (t := 43.646636)
        (by norm_num) (by norm_num) interval_log_739.1 interval_log_739.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 743) (j := 1) (m := 0.008897) (t := 43.718214)
        (by norm_num) (by norm_num) interval_log_743.1 interval_log_743.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 751) (j := 1) (m := 0.008815) (t := 43.843614)
        (by norm_num) (by norm_num) interval_log_751.1 interval_log_751.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 757) (j := 1) (m := 0.008755) (t := 43.951252)
        (by norm_num) (by norm_num) interval_log_757.1 interval_log_757.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 761) (j := 1) (m := 0.008716) (t := 44.023080)
        (by norm_num) (by norm_num) interval_log_761.1 interval_log_761.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 769) (j := 1) (m := 0.008640) (t := 44.166924)
        (by norm_num) (by norm_num) interval_log_769.1 interval_log_769.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 773) (j := 1) (m := 0.008602) (t := 44.238928)
        (by norm_num) (by norm_num) interval_log_773.1 interval_log_773.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 787) (j := 1) (m := 0.008472) (t := 44.473361)
        (by norm_num) (by norm_num) interval_log_787.1 interval_log_787.2
        (by norm_num) (by norm_num) (by norm_num))
  · simpa only [intervalMoments, Nat.reducePow, Nat.cast_ofNat, Prod.fst, Prod.snd] using
      (prime_power_moments (p := 797) (j := 1) (m := 0.008381) (t := 44.636015)
        (by norm_num) (by norm_num) interval_log_797.1 interval_log_797.2
        (by norm_num) (by norm_num) (by norm_num))

set_option maxHeartbeats 16000000 in
theorem interval_moments_480 :
    5.605659 ≤ ∑ n ∈ intervalPowers480, Λ n / n ∧
    482.988158 ≤ ∑ n ∈ intervalPowers480, Λ n ∧
    (∑ n ∈ intervalPowers480, Λ n) ≤ 483.138528 ∧
    (∑ n ∈ intervalPowers480, Λ n * Real.log n) ≤ 2514.921004 := by
  have hsub : intervalPowers480 ⊆ intervalPowers800 := by decide
  have h1 := sum_le_sum (fun n hn => (interval_moment_rows n (hsub hn)).1)
  have h2 := sum_le_sum (fun n hn => (interval_moment_rows n (hsub hn)).2.1)
  have h3 := sum_le_sum (fun n hn => (interval_moment_rows n (hsub hn)).2.2.1)
  have h4 := sum_le_sum (fun n hn => (interval_moment_rows n (hsub hn)).2.2.2)
  have e1 : (∑ n ∈ intervalPowers480, (intervalMoments n).1) = 5.605659 := by
    have heq : intervalPowers480 = ([2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479] : List ℕ).toFinset := by decide
    rw [heq, List.sum_toFinset _ (by decide)]
    norm_num (maxSteps := 1000000) [List.map, intervalMoments]
  rw [e1] at h1
  have e2 : (∑ n ∈ intervalPowers480, (intervalMoments n).2.1) = 482.988158 := by
    have heq : intervalPowers480 = ([2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479] : List ℕ).toFinset := by decide
    rw [heq, List.sum_toFinset _ (by decide)]
    norm_num (maxSteps := 1000000) [List.map, intervalMoments]
  rw [e2] at h2
  have e3 : (∑ n ∈ intervalPowers480, (intervalMoments n).2.2.1) = 483.138528 := by
    have heq : intervalPowers480 = ([2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479] : List ℕ).toFinset := by decide
    rw [heq, List.sum_toFinset _ (by decide)]
    norm_num (maxSteps := 1000000) [List.map, intervalMoments]
  rw [e3] at h3
  have e4 : (∑ n ∈ intervalPowers480, (intervalMoments n).2.2.2) = 2514.921004 := by
    have heq : intervalPowers480 = ([2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479] : List ℕ).toFinset := by decide
    rw [heq, List.sum_toFinset _ (by decide)]
    norm_num (maxSteps := 1000000) [List.map, intervalMoments]
  rw [e4] at h4
  exact ⟨h1, h2, h3, h4⟩

set_option maxHeartbeats 16000000 in
theorem interval_moments_800 :
    6.099447 ≤ ∑ n ∈ intervalPowers800, Λ n / n ∧
    792.624560 ≤ ∑ n ∈ intervalPowers800, Λ n ∧
    (∑ n ∈ intervalPowers800, Λ n) ≤ 792.844024 ∧
    (∑ n ∈ intervalPowers800, Λ n * Real.log n) ≤ 4512.990674 := by
  have hsub : intervalPowers800 ⊆ intervalPowers800 := by decide
  have h1 := sum_le_sum (fun n hn => (interval_moment_rows n (hsub hn)).1)
  have h2 := sum_le_sum (fun n hn => (interval_moment_rows n (hsub hn)).2.1)
  have h3 := sum_le_sum (fun n hn => (interval_moment_rows n (hsub hn)).2.2.1)
  have h4 := sum_le_sum (fun n hn => (interval_moment_rows n (hsub hn)).2.2.2)
  have e1 : (∑ n ∈ intervalPowers800, (intervalMoments n).1) = 6.099447 := by
    have heq : intervalPowers800 = ([2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 512, 521, 523, 529, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 625, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 729, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797] : List ℕ).toFinset := by decide
    rw [heq, List.sum_toFinset _ (by decide)]
    norm_num (maxSteps := 1000000) [List.map, intervalMoments]
  rw [e1] at h1
  have e2 : (∑ n ∈ intervalPowers800, (intervalMoments n).2.1) = 792.624560 := by
    have heq : intervalPowers800 = ([2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 512, 521, 523, 529, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 625, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 729, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797] : List ℕ).toFinset := by decide
    rw [heq, List.sum_toFinset _ (by decide)]
    norm_num (maxSteps := 1000000) [List.map, intervalMoments]
  rw [e2] at h2
  have e3 : (∑ n ∈ intervalPowers800, (intervalMoments n).2.2.1) = 792.844024 := by
    have heq : intervalPowers800 = ([2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 512, 521, 523, 529, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 625, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 729, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797] : List ℕ).toFinset := by decide
    rw [heq, List.sum_toFinset _ (by decide)]
    norm_num (maxSteps := 1000000) [List.map, intervalMoments]
  rw [e3] at h3
  have e4 : (∑ n ∈ intervalPowers800, (intervalMoments n).2.2.2) = 4512.990674 := by
    have heq : intervalPowers800 = ([2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 512, 521, 523, 529, 541, 547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 625, 631, 641, 643, 647, 653, 659, 661, 673, 677, 683, 691, 701, 709, 719, 727, 729, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797] : List ℕ).toFinset := by decide
    rw [heq, List.sum_toFinset _ (by decide)]
    norm_num (maxSteps := 1000000) [List.map, intervalMoments]
  rw [e4] at h4
  exact ⟨h1, h2, h3, h4⟩

set_option maxHeartbeats 16000000 in
theorem interval_moments_450 :
    5.539658 ≤ ∑ n ∈ intervalPowers450, Λ n / n ∧
    452.277137 ≤ ∑ n ∈ intervalPowers450, Λ n ∧
    (∑ n ∈ intervalPowers450, Λ n) ≤ 452.420734 ∧
    (∑ n ∈ intervalPowers450, Λ n * Real.log n) ≤ 2326.203175 := by
  have hsub : intervalPowers450 ⊆ intervalPowers800 := by decide
  have h1 := sum_le_sum (fun n hn => (interval_moment_rows n (hsub hn)).1)
  have h2 := sum_le_sum (fun n hn => (interval_moment_rows n (hsub hn)).2.1)
  have h3 := sum_le_sum (fun n hn => (interval_moment_rows n (hsub hn)).2.2.1)
  have h4 := sum_le_sum (fun n hn => (interval_moment_rows n (hsub hn)).2.2.2)
  have e1 : (∑ n ∈ intervalPowers450, (intervalMoments n).1) = 5.539658 := by
    have heq : intervalPowers450 = ([2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449] : List ℕ).toFinset := by decide
    rw [heq, List.sum_toFinset _ (by decide)]
    norm_num (maxSteps := 1000000) [List.map, intervalMoments]
  rw [e1] at h1
  have e2 : (∑ n ∈ intervalPowers450, (intervalMoments n).2.1) = 452.277137 := by
    have heq : intervalPowers450 = ([2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449] : List ℕ).toFinset := by decide
    rw [heq, List.sum_toFinset _ (by decide)]
    norm_num (maxSteps := 1000000) [List.map, intervalMoments]
  rw [e2] at h2
  have e3 : (∑ n ∈ intervalPowers450, (intervalMoments n).2.2.1) = 452.420734 := by
    have heq : intervalPowers450 = ([2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449] : List ℕ).toFinset := by decide
    rw [heq, List.sum_toFinset _ (by decide)]
    norm_num (maxSteps := 1000000) [List.map, intervalMoments]
  rw [e3] at h3
  have e4 : (∑ n ∈ intervalPowers450, (intervalMoments n).2.2.2) = 2326.203175 := by
    have heq : intervalPowers450 = ([2, 3, 4, 5, 7, 8, 9, 11, 13, 16, 17, 19, 23, 25, 27, 29, 31, 32, 37, 41, 43, 47, 49, 53, 59, 61, 64, 67, 71, 73, 79, 81, 83, 89, 97, 101, 103, 107, 109, 113, 121, 125, 127, 128, 131, 137, 139, 149, 151, 157, 163, 167, 169, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 243, 251, 256, 257, 263, 269, 271, 277, 281, 283, 289, 293, 307, 311, 313, 317, 331, 337, 343, 347, 349, 353, 359, 361, 367, 373, 379, 383, 389, 397, 401, 409, 419, 421, 431, 433, 439, 443, 449] : List ℕ).toFinset := by decide
    rw [heq, List.sum_toFinset _ (by decide)]
    norm_num (maxSteps := 1000000) [List.map, intervalMoments]
  rw [e4] at h4
  exact ⟨h1, h2, h3, h4⟩


end BachBound.Imported
