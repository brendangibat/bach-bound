import GRHMiller.Ankeny

/-!
# The explicit constant 270

For `q ≥ 2^14`: the Ankeny inequality `ankeny_N_decay4` (four prime-side steps; non-unit primes bounded using the decay of the test
function) with `E = 16.43 (log q + 1)` and `N ≈ E²` (`exists_small_ne_one_large`). For `q < 2^14`: the trivial
bound, since some unit `n < q` has `χ n ≠ 1` and `q ≤ 270 (log q + 1)²` there. Then the corollaries: subgroups, non-residues, Miller's criterion.
-/

noncomputable section

open Complex Zeta23 Zeta23.EF Zeta23.ThmE
open scoped Real

set_option autoImplicit false

namespace GRHMiller

section DecayLemmas
open MeasureTheory Finset ArithmeticFunction

/-- Decay of `k = weilTest F F` for the narrow test function: for `u ≤ 2a`,
`‖k(u)‖ ≤ sinh(a − u/2) + (a − u/2) cosh(u/2)` (the same integral for `cosh(t/2)·1_{[-a,a]}`). -/
theorem norm_weilTest_testFnN_le_decay {a u : ℝ} (hu : u ≤ 2 * a) :
    ‖weilTest (Narrow.testFnN a) (Narrow.testFnN a) u‖
      ≤ Real.sinh (a - u / 2) + (a - u / 2) * Real.cosh (u / 2) := by
  rw [Narrow.weilTest_testFnN, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (integral_nonneg fun t ↦ mul_nonneg (Narrow.testFN_nonneg a t)
      (Narrow.testFN_nonneg a _))]
  have hzero : ∀ t ∉ Set.Icc (u - a) a, Narrow.testFN a t * Narrow.testFN a (t - u) = 0 := by
    intro t ht
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at ht
    rcases ht with h | h
    · have : Narrow.testFN a (t - u) = 0 := by
        by_contra hne
        have := Narrow.support_testFN_subset a hne
        rw [Set.mem_Icc] at this; linarith [this.1]
      rw [this, mul_zero]
    · have : Narrow.testFN a t = 0 := by
        by_contra hne
        have := Narrow.support_testFN_subset a hne
        rw [Set.mem_Icc] at this; linarith [this.2]
      rw [this, zero_mul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hzero]
  have hc : Continuous (fun t : ℝ ↦ (Real.cosh (t - u / 2) + Real.cosh (u / 2)) / 2) := by fun_prop
  have hgc : Continuous (fun t ↦ Narrow.testFN a t * Narrow.testFN a (t - u)) :=
    (Narrow.contDiff_testFN a).continuous.mul
      ((Narrow.contDiff_testFN a).continuous.comp (continuous_id.sub continuous_const))
  calc ∫ t in Set.Icc (u - a) a, Narrow.testFN a t * Narrow.testFN a (t - u)
      ≤ ∫ t in Set.Icc (u - a) a, (Real.cosh (t - u / 2) + Real.cosh (u / 2)) / 2 :=
        setIntegral_mono_on hgc.integrableOn_Icc hc.integrableOn_Icc measurableSet_Icc fun t _ ↦ by
          have h1 := Narrow.testFN_le_cosh a t
          have h2 := Narrow.testFN_le_cosh a (t - u)
          have h0 := Narrow.testFN_nonneg a t
          have h0' := Narrow.testFN_nonneg a (t - u)
          have hid : Real.cosh (t / 2) * Real.cosh ((t - u) / 2)
              = (Real.cosh (t - u / 2) + Real.cosh (u / 2)) / 2 := by
            have e1 := Real.cosh_add (t / 2) ((t - u) / 2)
            have e2 := Real.cosh_sub (t / 2) ((t - u) / 2)
            rw [show t / 2 + (t - u) / 2 = t - u / 2 by ring] at e1
            rw [show t / 2 - (t - u) / 2 = u / 2 by ring] at e2
            linarith
          rw [← hid]
          exact mul_le_mul h1 h2 h0' (Real.cosh_pos _).le
    _ = Real.sinh (a - u / 2) + (a - u / 2) * Real.cosh (u / 2) := by
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith)]
        have hd : ∀ x, HasDerivAt (fun t : ℝ ↦ Real.sinh (t - u / 2)) (Real.cosh (x - u / 2)) x :=
          fun x ↦ by
            simpa using ((hasDerivAt_id x).sub_const (u / 2)).sinh
        have hci : Continuous (fun t : ℝ ↦ Real.cosh (t - u / 2)) := by fun_prop
        rw [intervalIntegral.integral_div, intervalIntegral.integral_add
          (hci.intervalIntegrable _ _) intervalIntegrable_const,
          intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
            (hci.intervalIntegrable _ _),
          intervalIntegral.integral_const, smul_eq_mul,
          show u - a - u / 2 = -(a - u / 2) by ring, Real.sinh_neg]
        ring

/-- `Σ_{n ≤ N, (n,Q) ≠ 1} Λ(n)/n ≤ log Q`. -/
theorem sum_vonMangoldt_div_nonunit_le (Q N : ℕ) [NeZero Q] :
    ∑ n ∈ (Ioc 0 N).filter (fun n : ℕ ↦ ¬ IsUnit (n : ZMod Q)), Λ n / (n : ℝ)
      ≤ Real.log Q := by
  classical
  set S := (Ioc 0 N).filter (fun n : ℕ ↦ ¬ IsUnit (n : ZMod Q))
  set P := Q.primeFactors ×ˢ Icc 1 N
  set T := P.image (fun pk : ℕ × ℕ ↦ pk.1 ^ pk.2)
  set g : ℕ → ℝ := fun n ↦ Λ n / (n : ℝ)
  have hg0 : ∀ n, 0 ≤ g n := fun n ↦ div_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _)
  have hmem : ∀ n ∈ S, g n ≠ 0 → n ∈ T := by
    intro n hn hgn
    have hΛ : Λ n ≠ 0 := fun h ↦ hgn (by simp [g, h])
    obtain ⟨hnI, hnu⟩ := mem_filter.mp hn
    obtain ⟨hn0, hnN⟩ := mem_Ioc.mp hnI
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp hΛ)
    have hncop : ¬ (p ^ k).Coprime Q := fun h ↦ hnu ((ZMod.isUnit_iff_coprime _ _).mpr h)
    rw [Nat.coprime_pow_left_iff hk] at hncop
    have hpq : p ∣ Q := by
      by_contra h; exact hncop ((Nat.Prime.coprime_iff_not_dvd hp).mpr h)
    have hkN : k ≤ N := (Nat.lt_pow_self hp.one_lt).le.trans hnN
    exact mem_image.mpr ⟨(p, k), mem_product.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpq, NeZero.ne Q⟩,
      mem_Icc.mpr ⟨hk, hkN⟩⟩, rfl⟩
  have hp_bound : ∀ p ∈ Q.primeFactors, ∑ j ∈ Icc 1 N, g (p ^ j) ≤ Real.log p := by
    intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    set r : ℝ := (p : ℝ)⁻¹
    have hr0 : 0 ≤ r := inv_nonneg.mpr (by linarith)
    have hr : r ≤ 1 / 2 := by
      calc r = (p : ℝ)⁻¹ := rfl
        _ ≤ (2 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hp2
        _ = 1 / 2 := by norm_num
    have hr1 : r < 1 := by linarith
    have hterm : ∀ j ∈ Icc 1 N, g (p ^ j) = Real.log p * r ^ j := by
      intro j hj
      have hj0 : j ≠ 0 := by have := (mem_Icc.mp hj).1; omega
      simp only [g, vonMangoldt_apply_pow hj0, vonMangoldt_apply_prime hpp, Nat.cast_pow, r,
        inv_pow, div_eq_mul_inv]
    rw [sum_congr rfl hterm, ← mul_sum]
    have hgeom : ∑ j ∈ Icc 1 N, r ^ j ≤ 1 := by
      have h1 : Icc 1 N = Ico 1 (N + 1) := rfl
      rw [h1]
      refine (geom_sum_Ico_le_of_lt_one hr0 hr1).trans ?_
      rw [pow_one, div_le_iff₀ (by linarith)]
      linarith
    have hlogp : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
    calc Real.log p * ∑ j ∈ Icc 1 N, r ^ j ≤ Real.log p * 1 := mul_le_mul_of_nonneg_left hgeom hlogp
      _ = Real.log p := by ring
  have hlog_sum : ∑ p ∈ Q.primeFactors, Real.log p ≤ Real.log Q := by
    rw [← Real.log_prod (fun p hp ↦ by
      exact_mod_cast (Nat.prime_of_mem_primeFactors hp).ne_zero)]
    rw [← Nat.cast_prod]
    have h1 : 0 < ∏ p ∈ Q.primeFactors, p :=
      Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
    have h2 : ∏ p ∈ Q.primeFactors, p ≤ Q :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne Q)) (Nat.prod_primeFactors_dvd Q)
    exact Real.log_le_log (by exact_mod_cast h1) (by exact_mod_cast h2)
  calc ∑ n ∈ S, g n = ∑ n ∈ S.filter (· ∈ T), g n :=
        (sum_filter_of_ne fun n hn h ↦ hmem n hn h).symm
    _ ≤ ∑ n ∈ T, g n :=
        sum_le_sum_of_subset_of_nonneg (fun n hn ↦ (mem_filter.mp hn).2) fun n _ _ ↦ hg0 n
    _ ≤ ∑ pk ∈ P, g (pk.1 ^ pk.2) := sum_image_le_of_nonneg fun n _ ↦ hg0 n
    _ = ∑ p ∈ Q.primeFactors, ∑ j ∈ Icc 1 N, g (p ^ j) := sum_product _ _ _
    _ ≤ ∑ p ∈ Q.primeFactors, Real.log p := sum_le_sum hp_bound
    _ ≤ Real.log Q := hlog_sum

end DecayLemmas

section DecayAnkeny
open MeasureTheory Set Filter Topology

/-- The explicit-formula inequality with four prime-side steps, the non-unit primes bounded via the
decay of the test function (`norm_weilTest_testFnN_le_decay`). -/
theorem ankeny_N_decay4 (hGRH : DirichletLZerosOnLine) {q Q : ℕ} [NeZero q] [NeZero Q]
    {χ : DirichletCharacter ℂ q} (hq : 1 < q) (hprim : χ.IsPrimitive) {a : ℝ}
    (ha : 2 ≤ a)
    (hχ : ∀ n : ℕ, n ∈ Finset.Ioc 0 ⌊Real.exp (2 * a)⌋₊ → IsUnit (n : ZMod Q) → χ n = 1) :
    (1 / 2) * ∑ n ∈ (Finset.Ioc 0 ⌊Real.exp (2 * a - 33 / 32)⌋₊).filter
          (fun n : ℕ ↦ IsUnit (n : ZMod Q)), ArithmeticFunction.vonMangoldt n
      + (1 / 2) * ∑ n ∈ (Finset.Ioc 0 ⌊Real.exp (2 * a - 65 / 32)⌋₊).filter
          (fun n : ℕ ↦ IsUnit (n : ZMod Q)), ArithmeticFunction.vonMangoldt n
      + (1 / 2) * ∑ n ∈ (Finset.Ioc 0 ⌊Real.exp (2 * a - 97 / 32)⌋₊).filter
          (fun n : ℕ ↦ IsUnit (n : ZMod Q)), ArithmeticFunction.vonMangoldt n
      + (1 / 2) * ∑ n ∈ (Finset.Ioc 0 ⌊Real.exp (2 * a - 129 / 32)⌋₊).filter
          (fun n : ℕ ↦ IsUnit (n : ZMod Q)), ArithmeticFunction.vonMangoldt n
      - (Real.exp a * Real.log Q + 4 * a ^ 2 * (Q.primeFactors.card : ℝ))
      ≤ (1 / (2 * π)) * ((4 * Real.sinh (a / 2)) ^ 2 + (2 * Real.sinh (a / 2) + 2 * Real.cosh (a / 2)) ^ 2)
          * (1 * Jconst + 0 * π) + (1 / 2 + Real.log q) * (Real.sinh a + a) := by
  classical
  have ha0 : 0 ≤ a := by linarith
  set f := Narrow.testFnN a with hfdef
  have hf : ContDiff ℝ 2 f := Narrow.contDiff_testFnN a
  have hfs : HasCompactSupport f := Narrow.hasCompactSupport_testFnN a
  have hfL : tsupport f ⊆ Set.Icc (-(2 * a / 2)) (2 * a / 2) := by
    rw [show 2 * a / 2 = a by ring]; exact Narrow.tsupport_testFnN_subset a
  have key := (primeSum_re_ge_of_trivial_mod (weilTest_self_neg f)
    (tsupport_weilTest_subset hfL hfL) hχ).trans (primeSide_re_le_inv_half hGRH hq hprim hf hfs)
  -- right side
  have hsupp : ∀ u, f u ≠ 0 → |u| ≤ a := by
    intro u hu
    have : Narrow.testFN a u ≠ 0 := fun h ↦ hu (by simp [hfdef, Narrow.testFnN, h])
    exact abs_le.mpr (Narrow.support_testFN_subset a this)
  have hfi : Integrable f := hf.continuous.integrable_of_hasCompactSupport hfs
  have hcont : Continuous (fun r : ℝ ↦ paperFT f (r : ℂ)) :=
    (WeilEF.differentiable_paperFT hf.continuous hfs).continuous.comp Complex.continuous_ofReal
  have h0 : ∀ r : ℝ, ‖paperFT f (r : ℂ)‖ ≤ 4 * Real.sinh (a / 2) := fun r ↦ by
    have := norm_paperFT_le hfi hsupp (r : ℂ)
    simp only [Complex.ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_mul] at this
    refine this.trans ?_
    have := Narrow.integral_testFN_le ha0
    simpa [hfdef, Narrow.testFnN, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Narrow.testFN_nonneg a _)] using this
  have h1 : ∀ r : ℝ, ‖paperFT f (r : ℂ)‖ * |r|
      ≤ 2 * Real.sinh (a / 2) + 2 * Real.cosh (a / 2) := fun r ↦ by
    have := Taper.norm_paperFT_mul_le (hf.of_le (by norm_num)) hsupp (r : ℂ)
    simp only [Complex.ofReal_im, abs_zero, zero_mul, Real.exp_zero, one_mul,
      Complex.norm_real, Real.norm_eq_abs] at this
    refine this.trans ?_
    have hd : ∀ t, deriv f t = ((deriv (Narrow.testFN a) t : ℝ) : ℂ) := fun t ↦ by
      rw [(Narrow.hasDerivAt_testFN a t).deriv]
      exact ((Narrow.hasDerivAt_testFN a t).ofReal_comp).deriv
    simpa [hd, Complex.norm_real, Real.norm_eq_abs] using
      Narrow.integral_abs_deriv_testFN_le (by linarith)
  have hRHS := integral_normSq_paperFT_mul_le (A := 1) (B := 0) zero_le_one le_rfl hcont h0 h1
  have hk0 : (weilTest f f 0).re ≤ Real.sinh a + a := Narrow.weilTest_testFnN_zero_le ha0
  have h13 : 0 ≤ 1 / 2 + Real.log q := by have := Real.log_natCast_nonneg q; linarith
  -- left side
  set S1 := (Finset.Ioc 0 ⌊Real.exp (2 * a - 33 / 32)⌋₊).filter (fun n : ℕ ↦ IsUnit (n : ZMod Q))
  set S2 := (Finset.Ioc 0 ⌊Real.exp (2 * a - 65 / 32)⌋₊).filter (fun n : ℕ ↦ IsUnit (n : ZMod Q))
  set S3 := (Finset.Ioc 0 ⌊Real.exp (2 * a - 97 / 32)⌋₊).filter (fun n : ℕ ↦ IsUnit (n : ZMod Q))
  set S4 := (Finset.Ioc 0 ⌊Real.exp (2 * a - 129 / 32)⌋₊).filter (fun n : ℕ ↦ IsUnit (n : ZMod Q))
  set Sbig := (Finset.Ioc 0 ⌊Real.exp (2 * a)⌋₊).filter (fun n : ℕ ↦ IsUnit (n : ZMod Q))
  set Sbad := (Finset.Ioc 0 ⌊Real.exp (2 * a)⌋₊).filter (fun n : ℕ ↦ ¬ IsUnit (n : ZMod Q))
  have hsub : ∀ {c : ℝ}, c ≤ 2 * a → (Finset.Ioc 0 ⌊Real.exp c⌋₊).filter
      (fun n : ℕ ↦ IsUnit (n : ZMod Q)) ⊆ Sbig := by
    intro c hc n hn
    simp only [Sbig, Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    exact ⟨⟨hn.1.1, hn.1.2.trans (Nat.floor_le_floor (Real.exp_le_exp.mpr hc))⟩, hn.2⟩
  have hsub1 : S1 ⊆ Sbig := hsub (by linarith)
  have hchain : ∀ {c c' : ℝ}, c ≤ c' → (Finset.Ioc 0 ⌊Real.exp (2 * a - c')⌋₊).filter
      (fun n : ℕ ↦ IsUnit (n : ZMod Q)) ⊆ (Finset.Ioc 0 ⌊Real.exp (2 * a - c)⌋₊).filter
      (fun n : ℕ ↦ IsUnit (n : ZMod Q)) := by
    intro c c' hcc n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn ⊢
    exact ⟨⟨hn.1.1, hn.1.2.trans (Nat.floor_le_floor (Real.exp_le_exp.mpr (by linarith)))⟩, hn.2⟩
  have hsub21 : S2 ⊆ S1 := hchain (by norm_num)
  have hsub32 : S3 ⊆ S2 := hchain (by norm_num)
  have hsub43 : S4 ⊆ S3 := hchain (by norm_num)
  have hmemlog : ∀ {c : ℝ} {n : ℕ}, n ∈ (Finset.Ioc 0 ⌊Real.exp (2 * a - c)⌋₊).filter
      (fun n : ℕ ↦ IsUnit (n : ZMod Q)) → Real.log n ≤ 2 * a - c := by
    intro c n hn
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1.1
    have : (n : ℝ) ≤ Real.exp (2 * a - c) :=
      (Nat.cast_le.mpr hn.1.2).trans (Nat.floor_le (Real.exp_pos _).le)
    rw [← Real.log_exp (2 * a - c)]; exact Real.log_le_log hn0 this
  set term : ℕ → ℝ := fun n ↦ ArithmeticFunction.vonMangoldt n / Real.sqrt n *
      (2 * (weilTest f f (Real.log n)).re)
  have hterm_nonneg : ∀ n, 0 ≤ term n := fun n ↦
    mul_nonneg (div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Real.sqrt_nonneg _))
      (mul_nonneg zero_le_two (Narrow.weilTest_testFnN_re_nonneg a _))
  -- term ≥ Λ (2a − 1/32 − log n)/2 for n ≤ e^{2a − 1/32}
  have hterm : ∀ n ∈ S1, ArithmeticFunction.vonMangoldt n / 2
      + (if n ∈ S2 then ArithmeticFunction.vonMangoldt n / 2 else 0)
      + (if n ∈ S3 then ArithmeticFunction.vonMangoldt n / 2 else 0)
      + (if n ∈ S4 then ArithmeticFunction.vonMangoldt n / 2 else 0) ≤ term n := by
    intro n hn
    have hn' := hn
    simp only [S1, Finset.mem_filter, Finset.mem_Ioc] at hn'
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn'.1.1
    have hlog : Real.log n ≤ 2 * a - 33 / 32 := hmemlog hn
    have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn'.1.1)
    have hk := Narrow.weilTest_testFnN_re_ge (a := a) hlog0 (by linarith)
    rw [exp_log_div_two hn0] at hk
    have hsq : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn0
    have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
    set I2 : ℝ := if n ∈ S2 then 1 else 0 with hI2
    set I3 : ℝ := if n ∈ S3 then 1 else 0 with hI3
    set I4 : ℝ := if n ∈ S4 then 1 else 0 with hI4
    have hw : 1 + I2 + I3 + I4 ≤ 2 * a - 1 / 32 - Real.log n := by
      by_cases h4 : n ∈ S4
      · have := hmemlog h4
        have : I2 ≤ 1 := by rw [hI2]; split_ifs <;> norm_num
        have : I3 ≤ 1 := by rw [hI3]; split_ifs <;> norm_num
        have : I4 ≤ 1 := by rw [hI4]; split_ifs <;> norm_num
        linarith
      by_cases h3 : n ∈ S3
      · have := hmemlog h3
        have : I2 ≤ 1 := by rw [hI2]; split_ifs <;> norm_num
        have : I3 ≤ 1 := by rw [hI3]; split_ifs <;> norm_num
        have : I4 = 0 := by rw [hI4]; simp [h4]
        linarith
      by_cases h2 : n ∈ S2
      · have := hmemlog h2
        have : I2 ≤ 1 := by rw [hI2]; split_ifs <;> norm_num
        have : I3 = 0 := by rw [hI3]; simp [h3]
        have : I4 = 0 := by rw [hI4]; simp [h4]
        linarith
      · have : I2 = 0 := by rw [hI2]; simp [h2]
        have : I3 = 0 := by rw [hI3]; simp [h3]
        have : I4 = 0 := by rw [hI4]; simp [h4]
        linarith
    have hk' : (1 + I2 + I3 + I4) * (Real.sqrt n / 4) ≤ (weilTest f f (Real.log n)).re :=
      le_trans (mul_le_mul_of_nonneg_right hw (by positivity)) hk
    have hite : ∀ (P : Prop) [Decidable P], (if P then ArithmeticFunction.vonMangoldt n / 2 else 0)
        = ArithmeticFunction.vonMangoldt n / 2 * (if P then (1 : ℝ) else 0) := by
      intro P _; split_ifs <;> ring
    rw [hite, hite, hite, ← hI2, ← hI3, ← hI4]
    simp only [term]
    rw [show ArithmeticFunction.vonMangoldt n / Real.sqrt n * (2 * (weilTest f f (Real.log n)).re)
        = ArithmeticFunction.vonMangoldt n * (2 * (weilTest f f (Real.log n)).re) / Real.sqrt n by ring,
      le_div_iff₀ hsq]
    have h2' : 0 ≤ I2 := by rw [hI2]; split_ifs <;> norm_num
    have h3' : 0 ≤ I3 := by rw [hI3]; split_ifs <;> norm_num
    have h4' : 0 ≤ I4 := by rw [hI4]; split_ifs <;> norm_num
    nlinarith [mul_le_mul_of_nonneg_left hk' hΛ]
  have hLHS : (1 / 2) * ∑ n ∈ S1, ArithmeticFunction.vonMangoldt n
      + (1 / 2) * ∑ n ∈ S2, ArithmeticFunction.vonMangoldt n
      + (1 / 2) * ∑ n ∈ S3, ArithmeticFunction.vonMangoldt n
      + (1 / 2) * ∑ n ∈ S4, ArithmeticFunction.vonMangoldt n ≤ ∑ n ∈ Sbig, term n := by
    have hs31 : S3 ⊆ S1 := hsub32.trans hsub21
    have hs41 : S4 ⊆ S1 := hsub43.trans hs31
    have e1 : ∑ n ∈ S1, (ArithmeticFunction.vonMangoldt n / 2
        + (if n ∈ S2 then ArithmeticFunction.vonMangoldt n / 2 else 0)
        + (if n ∈ S3 then ArithmeticFunction.vonMangoldt n / 2 else 0)
        + (if n ∈ S4 then ArithmeticFunction.vonMangoldt n / 2 else 0))
        = (1 / 2) * ∑ n ∈ S1, ArithmeticFunction.vonMangoldt n
          + (1 / 2) * ∑ n ∈ S2, ArithmeticFunction.vonMangoldt n
          + (1 / 2) * ∑ n ∈ S3, ArithmeticFunction.vonMangoldt n
          + (1 / 2) * ∑ n ∈ S4, ArithmeticFunction.vonMangoldt n := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
        Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.sum_ite_mem,
        Finset.inter_eq_right.mpr hsub21, Finset.inter_eq_right.mpr hs31,
        Finset.inter_eq_right.mpr hs41, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1; congr 1; congr 1
      all_goals refine Finset.sum_congr rfl fun n _ ↦ by ring
    rw [← e1]
    calc _ ≤ ∑ n ∈ S1, term n := Finset.sum_le_sum hterm
      _ ≤ ∑ n ∈ Sbig, term n :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub1 fun n _ _ ↦ hterm_nonneg n
  have hbad : ∑ n ∈ Sbad, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
      (2 * ‖weilTest f f (Real.log n)‖)
      ≤ Real.exp a * Real.log Q + 4 * a ^ 2 * (Q.primeFactors.card : ℝ) := by
    have hpt : ∀ n ∈ Sbad, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
        (2 * ‖weilTest f f (Real.log n)‖)
        ≤ Real.exp a * (ArithmeticFunction.vonMangoldt n / (n : ℝ))
          + 2 * a * ArithmeticFunction.vonMangoldt n := by
      intro n hn
      simp only [Sbad, Finset.mem_filter, Finset.mem_Ioc] at hn
      have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1.1
      have hnx : (n : ℝ) ≤ Real.exp (2 * a) :=
        (Nat.cast_le.mpr hn.1.2).trans (Nat.floor_le (Real.exp_pos _).le)
      have hu0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn.1.1)
      have hu2 : Real.log n ≤ 2 * a := by
        rw [← Real.log_exp (2 * a)]; exact Real.log_le_log hn0 hnx
      have hk := norm_weilTest_testFnN_le_decay (a := a) hu2
      set u := Real.log n with hu
      set s := Real.exp (u / 2) with hs
      have hs0 : 0 < s := Real.exp_pos _
      have hsq : Real.sqrt n = s := by rw [hs, hu, exp_log_div_two hn0]
      have hn_eq : (n : ℝ) = s ^ 2 := by
        rw [hs, sq, ← Real.exp_add, show u / 2 + u / 2 = u by ring, hu, Real.exp_log hn0]
      have hea : Real.exp (a - u / 2) = Real.exp a / s := by rw [hs, Real.exp_sub]
      have hΛ := ArithmeticFunction.vonMangoldt_nonneg (n := n)
      have hsh : 2 * Real.sinh (a - u / 2) ≤ Real.exp (a - u / 2) := by
        rw [Real.sinh_eq]; linarith [Real.exp_pos (-(a - u / 2))]
      have hch : Real.cosh (u / 2) ≤ s := by
        rw [Real.cosh_eq, hs]
        have : Real.exp (-(u / 2)) ≤ Real.exp (u / 2) := Real.exp_le_exp.mpr (by linarith)
        linarith
      have hau : 0 ≤ a - u / 2 := by linarith
      have h2k : 2 * ‖weilTest f f u‖ ≤ Real.exp a / s + 2 * a * s := by
        have : (a - u / 2) * Real.cosh (u / 2) ≤ a * s := by
          have := mul_le_mul_of_nonneg_left hch hau
          nlinarith [hs0]
        rw [← hea]; linarith
      rw [hsq]
      calc ArithmeticFunction.vonMangoldt n / s * (2 * ‖weilTest f f u‖)
          ≤ ArithmeticFunction.vonMangoldt n / s * (Real.exp a / s + 2 * a * s) :=
            mul_le_mul_of_nonneg_left h2k (div_nonneg hΛ hs0.le)
        _ = Real.exp a * (ArithmeticFunction.vonMangoldt n / (n : ℝ))
              + 2 * a * ArithmeticFunction.vonMangoldt n := by
            rw [hn_eq]; field_simp
    have hlogN : Real.log (⌊Real.exp (2 * a)⌋₊ : ℝ) ≤ 2 * a := by
      rcases Nat.eq_zero_or_pos ⌊Real.exp (2 * a)⌋₊ with h0 | h0
      · rw [h0]; simp; linarith
      · exact (Real.log_le_log (by exact_mod_cast h0) (Nat.floor_le (Real.exp_pos _).le)).trans
          (Real.log_exp _).le
    have hω0 : (0 : ℝ) ≤ Q.primeFactors.card := Nat.cast_nonneg _
    have hA := sum_vonMangoldt_div_nonunit_le Q ⌊Real.exp (2 * a)⌋₊
    have hB := sum_vonMangoldt_nonunit_le_omega Q ⌊Real.exp (2 * a)⌋₊
    calc ∑ n ∈ Sbad, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
          (2 * ‖weilTest f f (Real.log n)‖)
        ≤ ∑ n ∈ Sbad, (Real.exp a * (ArithmeticFunction.vonMangoldt n / (n : ℝ))
            + 2 * a * ArithmeticFunction.vonMangoldt n) := Finset.sum_le_sum hpt
      _ = Real.exp a * ∑ n ∈ Sbad, ArithmeticFunction.vonMangoldt n / (n : ℝ)
            + 2 * a * ∑ n ∈ Sbad, ArithmeticFunction.vonMangoldt n := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
      _ ≤ Real.exp a * Real.log Q + 2 * a * ((Q.primeFactors.card : ℝ) * (2 * a)) := by
          exact add_le_add (mul_le_mul_of_nonneg_left hA (Real.exp_pos a).le)
            (mul_le_mul_of_nonneg_left (hB.trans (mul_le_mul_of_nonneg_left hlogN hω0)) (by linarith))
      _ = Real.exp a * Real.log Q + 4 * a ^ 2 * (Q.primeFactors.card : ℝ) := by ring
  have hR : (1 / (2 * π)) * (∫ r : ℝ, ‖paperFT f (r : ℂ)‖ ^ 2 * (1 * Real.log (4 + |r|) + 0))
        + (1 / 2 + Real.log q) * (weilTest f f 0).re
      ≤ (1 / (2 * π)) * ((4 * Real.sinh (a / 2)) ^ 2 + (2 * Real.sinh (a / 2) + 2 * Real.cosh (a / 2)) ^ 2)
          * (1 * Jconst + 0 * π) + (1 / 2 + Real.log q) * (Real.sinh a + a) := by
    have := add_le_add (mul_le_mul_of_nonneg_left hRHS (by positivity : (0 : ℝ) ≤ 1 / (2 * π)))
      (mul_le_mul_of_nonneg_left hk0 h13)
    linarith
  have hkey : ∑ n ∈ Sbig, term n - ∑ n ∈ Sbad, ArithmeticFunction.vonMangoldt n / Real.sqrt n *
      (2 * ‖weilTest f f (Real.log n)‖) ≤ _ := key
  linarith [hLHS, hbad, hkey, hR]

end DecayAnkeny



theorem exp_97_32_le : Real.exp (97 / 32) ≤ 20.74 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := exp_one_div_32_le
  have e : Real.exp (97 / 32) = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp (1 / 32) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  rw [e]
  have h0 := Real.exp_pos 1
  have h3 : Real.exp 1 * Real.exp 1 * Real.exp 1 ≤ 20.0856 := by
    have : Real.exp 1 * Real.exp 1 ≤ 7.3891 := by nlinarith
    nlinarith [mul_pos h0 h0]
  nlinarith [Real.exp_pos (1 / 32), mul_pos (mul_pos h0 h0) h0]

theorem exp_129_32_le : Real.exp (129 / 32) ≤ 56.37 := by
  have h1 := Real.exp_one_lt_d9
  have h2 := exp_one_div_32_le
  have e : Real.exp (129 / 32) = (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) * Real.exp (1 / 32) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; norm_num
  rw [e]
  have h0 := Real.exp_pos 1
  have h3 : Real.exp 1 * Real.exp 1 ≤ 7.3891 := by nlinarith
  have h4 : (Real.exp 1 * Real.exp 1) * (Real.exp 1 * Real.exp 1) ≤ 54.6 := by
    nlinarith [mul_pos h0 h0]
  nlinarith [Real.exp_pos (1 / 32), mul_pos (mul_pos h0 h0) (mul_pos h0 h0)]

theorem exp_le_inv_one_sub {x : ℝ} (hx : x < 1) : Real.exp x ≤ 1 / (1 - x) := by
  have h := Real.add_one_le_exp (-x)
  have hp := Real.exp_pos x
  rw [le_div_iff₀ (by linarith)]
  have : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-x)]

theorem exp_103_div_20_le : Real.exp (103 / 20) ≤ 175 := by
  have h5 : Real.exp 1 ^ 5 ≤ (2.7182818286 : ℝ) ^ 5 :=
    pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 5
  have h015 := exp_le_inv_one_sub (show (3 / 20 : ℝ) < 1 by norm_num)
  have e : Real.exp (103 / 20) = Real.exp 1 ^ 5 * Real.exp (3 / 20) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]; norm_num
  rw [e]
  have h0 : 0 ≤ Real.exp 1 ^ 5 := by positivity
  calc Real.exp 1 ^ 5 * Real.exp (3 / 20) ≤ (2.7182818286 : ℝ) ^ 5 * (1 / (1 - 3 / 20)) :=
        mul_le_mul h5 h015 (Real.exp_pos _).le (by positivity)
    _ ≤ 175 := by norm_num

theorem sq_le_exp_of_ge'' {a : ℝ} (ha : 103 / 20 ≤ a) : a ^ 2 ≤ 0.16 * Real.exp a := by
  have hs := Real.sum_le_exp_of_nonneg (by linarith : (0 : ℝ) ≤ a) 14
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_mul,
    Nat.cast_one, Nat.succ_eq_add_one] at hs
  norm_num at hs
  set t := a - 103 / 20 with ht
  have ht0 : 0 ≤ t := by linarith
  have hat : a = t + 103 / 20 := by linarith
  rw [hat] at hs ⊢
  nlinarith [pow_nonneg ht0 2, pow_nonneg ht0 3, pow_nonneg ht0 4, pow_nonneg ht0 5,
    pow_nonneg ht0 6, pow_nonneg ht0 7, pow_nonneg ht0 8, pow_nonneg ht0 9, pow_nonneg ht0 10,
    pow_nonneg ht0 11, pow_nonneg ht0 12, pow_nonneg ht0 13]

theorem final_contra_270 (a y : ℝ) (hy : 10.7 ≤ y) (haU : a ≤ 4.29 + y / 11)
    (ha2 : a ^ 2 ≤ 0.16 * (16.43 * y))
    (hfin : ((16.43 * y) ^ 2 / 2.81 - 1) * 0.6931 + ((16.43 * y) ^ 2 / 7.65 - 1) * 0.6931
      + ((16.43 * y) ^ 2 / 20.74 - 1) * 0.6931 + ((16.43 * y) ^ 2 / 56.37 - 1) * 0.6931
      - 4 * (2 * a + 1) - 4 * ((y - 1) * 1.4428 * (2 * a))
      ≤ 2 * (7.65 * (16.43 * y) + (y - 1 / 2) * ((16.43 * y) / 2 + a)
        + ((16.43 * y) * (y - 1) + 4 * a ^ 2 * ((y - 1) * 1.4428)))) : False := by
  have hy1 : (0 : ℝ) ≤ y - 1 := by linarith
  have hq := mul_le_mul_of_nonneg_right ha2 hy1
  have hcoef : (0 : ℝ) ≤ 2 * y - 1 + 8 + 8 * 1.4428 * (y - 1) := by linarith
  have hprod := mul_le_mul_of_nonneg_right haU hcoef
  have e1 : ((16.43 * y) ^ 2 / 2.81 - 1) * 0.6931 = 16.43 ^ 2 * 0.6931 / 2.81 * y ^ 2 - 0.6931 := by ring
  have e2 : ((16.43 * y) ^ 2 / 7.65 - 1) * 0.6931 = 16.43 ^ 2 * 0.6931 / 7.65 * y ^ 2 - 0.6931 := by ring
  have e3 : ((16.43 * y) ^ 2 / 20.74 - 1) * 0.6931 = 16.43 ^ 2 * 0.6931 / 20.74 * y ^ 2 - 0.6931 := by ring
  have e4 : ((16.43 * y) ^ 2 / 56.37 - 1) * 0.6931 = 16.43 ^ 2 * 0.6931 / 56.37 * y ^ 2 - 0.6931 := by ring
  rw [e1, e2, e3, e4] at hfin
  nlinarith [hfin, hq, hprod, mul_le_mul_of_nonneg_left hy (by linarith : (0 : ℝ) ≤ y)]

section ExplicitBounds
open MeasureTheory Set Filter Topology

/-- A nontrivial character is `≠ 1` at some unit `0 < n < q`. -/
theorem exists_unit_lt_ne_one (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ n < q ∧ IsUnit (n : ZMod q) ∧ χ n ≠ 1 := by
  obtain ⟨u, hu⟩ : ∃ u : (ZMod q)ˣ, χ u ≠ 1 := by
    by_contra h
    push Not at h
    exact hχ1 (MulChar.ext fun u ↦ by rw [h u, MulChar.one_apply_coe])
  refine ⟨(u : ZMod q).val, ?_, ZMod.val_lt _, ?_, ?_⟩
  · rcases Nat.eq_zero_or_pos (u : ZMod q).val with h0 | h0
    · exfalso
      rw [ZMod.val_eq_zero] at h0
      have h01 : (0 : ZMod q) = 1 := isUnit_zero_iff.mp (h0 ▸ u.isUnit)
      have : Subsingleton (ZMod q) := subsingleton_of_zero_eq_one h01
      apply hu
      rw [Subsingleton.elim (u : ZMod q) 1, MulChar.map_one]
    · exact h0
  · rw [ZMod.natCast_zmod_val]; exact u.isUnit
  · rw [ZMod.natCast_zmod_val]; exact hu

/-- For `q < 2^14`, `q ≤ 270 (log q + 1)²`. -/
theorem le_270_of_lt_two_pow_14 (q : ℕ) (hq : 1 ≤ q) (h : q < 2 ^ 14) :
    (q : ℝ) ≤ 270 * (Real.log q + 1) ^ 2 := by
  set k := Nat.log 2 q with hk
  have h1 : q < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) q
  have h2 : 2 ^ k ≤ q := Nat.pow_log_le_self 2 (by omega)
  have hk15 : k ≤ 13 := by
    by_contra hc
    have : 2 ^ 14 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hlog : (k : ℝ) * Real.log 2 ≤ Real.log q := natLog_two_mul_log_two_le q
  have hl2 : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hA : (k : ℝ) * 0.6931 + 1 ≤ Real.log q + 1 := by nlinarith
  have hA0 : (0 : ℝ) ≤ (k : ℝ) * 0.6931 + 1 := by positivity
  have hsq := pow_le_pow_left₀ hA0 hA 2
  have hq1 : (q : ℝ) ≤ 2 ^ (k + 1) := by exact_mod_cast h1.le
  have hnum : (2 : ℝ) ^ (k + 1) ≤ 270 * ((k : ℝ) * 0.6931 + 1) ^ 2 := by
    interval_cases k <;> norm_num
  nlinarith

set_option maxHeartbeats 16000000 in
theorem exists_small_ne_one_large (hGRH : DirichletLZerosOnLine) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) (hq15 : 2 ^ 14 ≤ q) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ 270 * (Real.log q + 1) ^ 2 ∧ IsUnit (n : ZMod q) ∧ χ n ≠ 1 := by
  classical
  -- the primitive character inducing χ
  set c := χ.conductor with hc_def
  have hcq : c ∣ q := χ.conductor_dvd_level
  have hc0 : c ≠ 0 := fun h ↦ NeZero.ne q (Nat.eq_zero_of_zero_dvd (h ▸ hcq))
  have : NeZero c := ⟨hc0⟩
  have hc1 : 1 < c := by
    rcases Nat.lt_or_ge 1 c with h | h
    · exact h
    · exfalso; interval_cases c
      · exact hc0 rfl
      · exact hχ1 ((DirichletCharacter.eq_one_iff_conductor_eq_one).mpr hc_def.symm)
  have hq : 1 < q := lt_of_lt_of_le hc1 (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hcq)
  have hcle : (c : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hcq
  have hlogc : Real.log c ≤ Real.log q := Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero hc0) hcle
  have hprim : χ.primitiveCharacter.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have htransfer : ∀ n : ℕ, IsUnit (n : ZMod q) → χ n = χ.primitiveCharacter n := by
    intro n hu
    have hcop : IsCoprime (n : ℤ) (q : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((ZMod.isUnit_iff_coprime n q).mp hu)
    have := DirichletCharacter.changeLevel_eq_cast_of_dvd' χ.primitiveCharacter hcq hcop
    rw [DirichletCharacter.changeLevel_primitiveCharacter] at this
    simpa using this
  -- numerics
  have hl2 : (0.6931 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hl2u : Real.log 2 < 0.6932 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hlogq2 : Real.log 2 ≤ Real.log q := Real.log_le_log (by norm_num) hq2
  set y : ℝ := Real.log q + 1 with hy
  have hy0 : 1.6931 ≤ y := by simp only [hy]; linarith
  set E : ℝ := 16.43 * y with hE
  have hEpos : 0 < E := by simp only [hE]; linarith
  set a : ℝ := Real.log E with ha_def
  have hexpa : Real.exp a = E := Real.exp_log hEpos
  have ha : 2 ≤ a := by
    simp only [ha_def]; rw [← Real.log_exp 2]
    refine Real.log_le_log (Real.exp_pos 2) ?_
    have : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    rw [this]; nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
  have ha0 : 0 ≤ a := by linarith
  have he2a : Real.exp (2 * a) = E ^ 2 := by
    rw [show 2 * a = a + a by ring, Real.exp_add, hexpa]; ring
  by_contra hcon
  push Not at hcon
  have hχ' : ∀ n : ℕ, n ∈ Finset.Ioc 0 ⌊Real.exp (2 * a)⌋₊ → IsUnit (n : ZMod q) →
      χ.primitiveCharacter n = 1 := by
    intro n hn hu
    obtain ⟨hn0, hnN⟩ := Finset.mem_Ioc.mp hn
    rw [← htransfer n hu]
    refine hcon n hn0 ?_ hu
    have : (n : ℝ) ≤ Real.exp (2 * a) :=
      (Nat.cast_le.mpr hnN).trans (Nat.floor_le (Real.exp_pos _).le)
    rw [he2a] at this
    calc (n : ℝ) ≤ E ^ 2 := this
      _ ≤ 270 * (Real.log q + 1) ^ 2 := by simp only [hE, hy]; nlinarith [sq_nonneg (Real.log q + 1)]
  have hmain := ankeny_N_decay4 hGRH hc1 hprim ha hχ'
  -- right side bounds
  have hJ := Jconst_nonneg
  have hJ12 := Jconst_le_6
  have hsinh : Real.sinh a ≤ E / 2 := by
    rw [Real.sinh_eq, hexpa]; linarith [Real.exp_pos (-a)]
  have hsinh0 : 0 ≤ Real.sinh a := Real.sinh_nonneg_iff.mpr ha0
  have hs2 : (4 * Real.sinh (a / 2)) ^ 2 ≤ 4 * E := by
    have h1 : Real.sinh (a / 2) ≤ Real.exp (a / 2) / 2 := by
      rw [Real.sinh_eq]; linarith [Real.exp_pos (-(a / 2))]
    have h0 : 0 ≤ Real.sinh (a / 2) := Real.sinh_nonneg_iff.mpr (by linarith)
    have he : Real.exp (a / 2) ^ 2 = E := by rw [← Real.exp_nat_mul, ← hexpa]; ring_nf
    nlinarith [pow_le_pow_left₀ h0 h1 2]
  have hsc : (2 * Real.sinh (a / 2) + 2 * Real.cosh (a / 2)) ^ 2 = 4 * E := by
    rw [show 2 * Real.sinh (a / 2) + 2 * Real.cosh (a / 2) = 2 * Real.exp (a / 2) by
      rw [← Real.cosh_add_sinh]; ring, mul_pow, ← Real.exp_nat_mul, ← hexpa]
    ring_nf
  have hpi := Real.pi_gt_d2
  have hT1 : (1 / (2 * π)) * ((4 * Real.sinh (a / 2)) ^ 2 +
      (2 * Real.sinh (a / 2) + 2 * Real.cosh (a / 2)) ^ 2) * (1 * Jconst + 0 * π) ≤ 7.65 * E := by
    rw [hsc]
    have hS : (4 * Real.sinh (a / 2)) ^ 2 + 4 * E ≤ 8 * E := by linarith
    have hpos : 0 < 2 * π := by linarith
    rw [div_mul_eq_mul_div, one_mul, div_mul_eq_mul_div, div_le_iff₀ hpos]
    nlinarith [mul_le_mul hS hJ12 hJ (by linarith : (0 : ℝ) ≤ 8 * E)]
  have hsa : Real.sinh a + a ≤ E / 2 + a := by linarith
  have hsa0 : 0 ≤ Real.sinh a + a := by linarith
  have hlogq' : Real.log q = y - 1 := by simp only [hy]; ring
  have hω : (q.primeFactors.card : ℝ) ≤ (y - 1) * 1.4428 := by
    have h := card_primeFactors_mul_log_two_le q (NeZero.ne q)
    rw [← hlogq']
    have : (q.primeFactors.card : ℝ) ≤ Real.log q / Real.log 2 := by
      rw [le_div_iff₀ (by linarith)]; exact h
    refine this.trans ?_
    rw [div_le_iff₀ (by linarith)]
    have hlq0 : 0 ≤ Real.log q := by linarith
    nlinarith [mul_le_mul_of_nonneg_left hl2.le hlq0]
  have hR : (1 / 2) * ∑ n ∈ (Finset.Ioc 0 ⌊Real.exp (2 * a - 33 / 32)⌋₊).filter
          (fun n : ℕ ↦ IsUnit (n : ZMod q)), ArithmeticFunction.vonMangoldt n
      + (1 / 2) * ∑ n ∈ (Finset.Ioc 0 ⌊Real.exp (2 * a - 65 / 32)⌋₊).filter
          (fun n : ℕ ↦ IsUnit (n : ZMod q)), ArithmeticFunction.vonMangoldt n
      + (1 / 2) * ∑ n ∈ (Finset.Ioc 0 ⌊Real.exp (2 * a - 97 / 32)⌋₊).filter
          (fun n : ℕ ↦ IsUnit (n : ZMod q)), ArithmeticFunction.vonMangoldt n
      + (1 / 2) * ∑ n ∈ (Finset.Ioc 0 ⌊Real.exp (2 * a - 129 / 32)⌋₊).filter
          (fun n : ℕ ↦ IsUnit (n : ZMod q)), ArithmeticFunction.vonMangoldt n
      ≤ 7.65 * E + (y - 1 / 2) * (E / 2 + a)
        + (E * (y - 1) + 4 * a ^ 2 * ((y - 1) * 1.4428)) := by
    have h13 : 1 / 2 + Real.log c ≤ y - 1 / 2 := by linarith
    have h13p : 0 ≤ 1 / 2 + Real.log c := by have := Real.log_natCast_nonneg c; linarith
    have t2 : (1 / 2 + Real.log c) * (Real.sinh a + a) ≤ (y - 1 / 2) * (E / 2 + a) :=
      mul_le_mul h13 hsa hsa0 (by linarith)
    have t3 : Real.exp a * Real.log q + 4 * a ^ 2 * (q.primeFactors.card : ℝ)
        ≤ E * (y - 1) + 4 * a ^ 2 * ((y - 1) * 1.4428) := by
      rw [hexpa, hlogq']
      have := mul_le_mul_of_nonneg_left hω (by positivity : (0 : ℝ) ≤ 4 * a ^ 2)
      linarith
    nlinarith [hmain, hT1, t2, t3]
  -- left side bounds
  have hω0 : (0 : ℝ) ≤ q.primeFactors.card := Nat.cast_nonneg _
  have hE2 : E ^ 2 = 16.43 ^ 2 * y ^ 2 := by simp only [hE]; ring
  have hlowN : ∀ cst : ℝ, 0 < cst → cst ≤ 4.1 → ∀ K : ℝ, 0 < K → Real.exp cst ≤ K →
      let N := ⌊Real.exp (2 * a - cst)⌋₊
      E ^ 2 / K - 1 ≤ (N : ℝ) ∧ (N : ℝ) ≤ E ^ 2 ∧
      Real.log ((N : ℝ) + 1) ≤ 2 * a + 1 ∧ Real.log N ≤ 2 * a := by
    intro cst hc hc2 K hK hKc N
    have hY : Real.exp (2 * a - cst) = E ^ 2 / Real.exp cst := by
      rw [Real.exp_sub, he2a]
    have hYle : Real.exp (2 * a - cst) ≤ E ^ 2 := by
      rw [hY]; exact div_le_self (by positivity) (by linarith [Real.add_one_le_exp cst])
    have hYge : E ^ 2 / K ≤ Real.exp (2 * a - cst) := by
      rw [hY]; exact div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) hKc
    have hN1 : Real.exp (2 * a - cst) - 1 ≤ (N : ℝ) := by
      have := Nat.lt_floor_add_one (Real.exp (2 * a - cst)); linarith
    have hN2 : (N : ℝ) ≤ Real.exp (2 * a - cst) := Nat.floor_le (Real.exp_pos _).le
    have hE1 : 1 ≤ E ^ 2 := by nlinarith
    refine ⟨by linarith, hN2.trans hYle, ?_, ?_⟩
    · have : (N : ℝ) + 1 ≤ Real.exp (2 * a + 1) := by
        rw [Real.exp_add, he2a]; nlinarith [Real.add_one_le_exp (1 : ℝ)]
      calc Real.log ((N : ℝ) + 1) ≤ Real.log (Real.exp (2 * a + 1)) :=
            Real.log_le_log (by positivity) this
        _ = 2 * a + 1 := Real.log_exp _
    · rcases Nat.eq_zero_or_pos N with h0 | h0
      · rw [h0]; simp; linarith
      · calc Real.log N ≤ Real.log (Real.exp (2 * a)) :=
              Real.log_le_log (by exact_mod_cast h0) (by rw [he2a]; exact hN2.trans hYle)
          _ = 2 * a := Real.log_exp _
  obtain ⟨hA1, hA2, hA3, hA4⟩ := hlowN (33 / 32) (by norm_num) (by norm_num) 2.81 (by norm_num) exp_33_32_le
  obtain ⟨hB1, hB2, hB3, hB4⟩ := hlowN (65 / 32) (by norm_num) (by norm_num) 7.65 (by norm_num) exp_65_32_le
  obtain ⟨hC1, hC2, hC3, hC4⟩ := hlowN (97 / 32) (by norm_num) (by norm_num) 20.74 (by norm_num) exp_97_32_le
  obtain ⟨hD1, hD2, hD3, hD4⟩ := hlowN (129 / 32) (by norm_num) (by norm_num) 56.37 (by norm_num) exp_129_32_le
  have hS3 := sum_vonMangoldt_unit_ge_omega q ⌊Real.exp (2 * a - 97 / 32)⌋₊
  have hS4 := sum_vonMangoldt_unit_ge_omega q ⌊Real.exp (2 * a - 129 / 32)⌋₊
  have hS1 := sum_vonMangoldt_unit_ge_omega q ⌊Real.exp (2 * a - 33 / 32)⌋₊
  have hS2 := sum_vonMangoldt_unit_ge_omega q ⌊Real.exp (2 * a - 65 / 32)⌋₊
  set N1 : ℝ := (⌊Real.exp (2 * a - 33 / 32)⌋₊ : ℝ)
  set N2 : ℝ := (⌊Real.exp (2 * a - 65 / 32)⌋₊ : ℝ)
  set N3 : ℝ := (⌊Real.exp (2 * a - 97 / 32)⌋₊ : ℝ)
  set N4 : ℝ := (⌊Real.exp (2 * a - 129 / 32)⌋₊ : ℝ)
  have hlogN3 : 0 ≤ Real.log N3 := Real.log_natCast_nonneg _
  have hlogN4 : 0 ≤ Real.log N4 := Real.log_natCast_nonneg _
  have hωN3 : (q.primeFactors.card : ℝ) * Real.log N3 ≤ (y - 1) * 1.4428 * (2 * a) :=
    mul_le_mul hω hC4 hlogN3 (by nlinarith)
  have hωN4 : (q.primeFactors.card : ℝ) * Real.log N4 ≤ (y - 1) * 1.4428 * (2 * a) :=
    mul_le_mul hω hD4 hlogN4 (by nlinarith)
  have hN3l : (E ^ 2 / 20.74 - 1) * 0.6931 ≤ N3 * Real.log 2 := by
    have : 0 ≤ N3 := Nat.cast_nonneg _
    rcases le_or_gt (E ^ 2 / 20.74 - 1) 0 with h | h
    · nlinarith
    · exact mul_le_mul hC1 hl2.le (by norm_num) this
  have hN4l : (E ^ 2 / 56.37 - 1) * 0.6931 ≤ N4 * Real.log 2 := by
    have : 0 ≤ N4 := Nat.cast_nonneg _
    rcases le_or_gt (E ^ 2 / 56.37 - 1) 0 with h | h
    · nlinarith
    · exact mul_le_mul hD1 hl2.le (by norm_num) this
  have hlogN1 : 0 ≤ Real.log N1 := Real.log_natCast_nonneg _
  have hlogN2 : 0 ≤ Real.log N2 := Real.log_natCast_nonneg _
  have hωN1 : (q.primeFactors.card : ℝ) * Real.log N1 ≤ (y - 1) * 1.4428 * (2 * a) :=
    mul_le_mul hω hA4 hlogN1 (by nlinarith)
  have hωN2 : (q.primeFactors.card : ℝ) * Real.log N2 ≤ (y - 1) * 1.4428 * (2 * a) :=
    mul_le_mul hω hB4 hlogN2 (by nlinarith)
  have hN1l : (E ^ 2 / 2.81 - 1) * 0.6931 ≤ N1 * Real.log 2 := by
    have : 0 ≤ N1 := Nat.cast_nonneg _
    rcases le_or_gt (E ^ 2 / 2.81 - 1) 0 with h | h
    · nlinarith
    · exact mul_le_mul hA1 hl2.le (by norm_num) this
  have hN2l : (E ^ 2 / 7.65 - 1) * 0.6931 ≤ N2 * Real.log 2 := by
    have : 0 ≤ N2 := Nat.cast_nonneg _
    rcases le_or_gt (E ^ 2 / 7.65 - 1) 0 with h | h
    · nlinarith
    · exact mul_le_mul hB1 hl2.le (by norm_num) this
  -- y ≥ 10.7: q ≥ 2^14
  have hy11 : 10.7 ≤ y := by
    have h15 : (14 : ℝ) * Real.log 2 ≤ Real.log q := by
      have : ((2 : ℝ) ^ 14) ≤ q := by exact_mod_cast hq15
      calc (14 : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ 14) := by rw [Real.log_pow]; norm_num
        _ ≤ Real.log q := Real.log_le_log (by norm_num) this
    simp only [hy]; linarith
  -- a = log(16.43 y) ≤ 4.29 + y / 11
  have haU : a ≤ 4.29 + y / 11 := by
    simp only [ha_def, hE]
    rw [Real.log_mul (by norm_num) (by linarith)]
    have h18 : Real.log 16.43 ≤ 33 / 8 * Real.log 2 := by
      have e1 : Real.log ((2 : ℝ) ^ 33) = 33 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have e2 : Real.log ((17 : ℝ) ^ 8) = 8 * Real.log 17 := by rw [Real.log_pow]; norm_num
      have : Real.log ((17 : ℝ) ^ 8) ≤ Real.log ((2 : ℝ) ^ 33) :=
        Real.log_le_log (by norm_num) (by norm_num)
      have h1643 : Real.log 16.43 ≤ Real.log 17 := Real.log_le_log (by norm_num) (by norm_num)
      linarith
    have h12 : Real.log 11 ≤ 7 / 2 * Real.log 2 := by
      have e1 : Real.log ((2 : ℝ) ^ 35) = 35 * Real.log 2 := by rw [Real.log_pow]; norm_num
      have e2 : Real.log ((11 : ℝ) ^ 10) = 10 * Real.log 11 := by rw [Real.log_pow]; norm_num
      have : Real.log ((11 : ℝ) ^ 10) ≤ Real.log ((2 : ℝ) ^ 35) :=
        Real.log_le_log (by norm_num) (by norm_num)
      linarith
    have hly : Real.log y ≤ y / 11 + Real.log 11 - 1 := by
      have h := Real.log_le_sub_one_of_pos (show 0 < y / 11 by linarith)
      rw [Real.log_div (by linarith) (by norm_num)] at h
      linarith
    linarith
  -- a ≥ 103/20, hence a² ≤ 0.16 E
  have ha26 : 103 / 20 ≤ a := by
    calc (103 / 20 : ℝ) = Real.log (Real.exp (103 / 20)) := (Real.log_exp _).symm
      _ ≤ a := by
        rw [ha_def]
        exact Real.log_le_log (Real.exp_pos _) (by linarith [exp_103_div_20_le])
  have ha2 : a ^ 2 ≤ 0.16 * E := by
    have := sq_le_exp_of_ge'' ha26; rwa [hexpa] at this
  -- assemble
  have hfin : (E ^ 2 / 2.81 - 1) * 0.6931 + (E ^ 2 / 7.65 - 1) * 0.6931
      + (E ^ 2 / 20.74 - 1) * 0.6931 + (E ^ 2 / 56.37 - 1) * 0.6931
      - 4 * (2 * a + 1) - 4 * ((y - 1) * 1.4428 * (2 * a))
      ≤ 2 * (7.65 * E + (y - 1 / 2) * (E / 2 + a)
        + (E * (y - 1) + 4 * a ^ 2 * ((y - 1) * 1.4428))) := by
    nlinarith [hS1, hS2, hS3, hS4, hR, hN1l, hN2l, hN3l, hN4l, hA3, hB3, hC3, hD3, hωN1, hωN2, hωN3, hωN4]
  rw [hE] at hfin ha2
  exact final_contra_270 a y hy11 haU ha2 hfin


/-- **Ankeny's theorem, explicit (constant 270).** -/
theorem exists_small_ne_one (hGRH : DirichletLZerosOnLine) (q : ℕ) [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ1 : χ ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ 270 * (Real.log q + 1) ^ 2 ∧ IsUnit (n : ZMod q) ∧ χ n ≠ 1 := by
  rcases Nat.lt_or_ge q (2 ^ 14) with hs | hb
  · obtain ⟨n, hn0, hnq, hu, hne⟩ := exists_unit_lt_ne_one q χ hχ1
    refine ⟨n, hn0, ?_, hu, hne⟩
    have : (n : ℝ) ≤ q := by exact_mod_cast hnq.le
    exact this.trans (le_270_of_lt_two_pow_14 q (by omega) hs)
  · exact exists_small_ne_one_large hGRH q χ hχ1 hb

/-- **T3, explicit.** -/
theorem exists_small_not_mem (hGRH : DirichletLZerosOnLine) (q : ℕ) [NeZero q]
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ 270 * (Real.log q + 1) ^ 2 ∧
      ∃ u : (ZMod q)ˣ, (u : ZMod q) = n ∧ u ∉ H := by
  obtain ⟨χ, hχ1, hχH⟩ := exists_dirichletCharacter_ne_one_trivial_on q H hH
  obtain ⟨n, hn0, hnD, hu, hne⟩ := exists_small_ne_one hGRH q χ hχ1
  refine ⟨n, hn0, hnD, hu.unit, hu.unit_spec, fun hmem ↦ hne ?_⟩
  have := hχH _ hmem
  rwa [hu.unit_spec] at this

/-- **T4, explicit.** -/
theorem exists_small_nonresidue (hGRH : DirichletLZerosOnLine) (p : ℕ) [Fact p.Prime]
    (hp2 : p ≠ 2) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ 270 * (Real.log p + 1) ^ 2 ∧ ¬ IsSquare (n : ZMod p) := by
  have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; exact hp2
  set ψ : DirichletCharacter ℂ p := (quadraticChar (ZMod p)).ringHomComp (Int.castRingHom ℂ)
    with hψ
  have hψ1 : ψ ≠ 1 := by
    intro h1
    apply quadraticChar_ne_one hF
    refine MulChar.ext fun a ↦ ?_
    have := congrArg (fun χ : DirichletCharacter ℂ p ↦ χ a) h1
    simp only [hψ, MulChar.ringHomComp_apply, MulChar.one_apply_coe] at this
    rw [MulChar.one_apply_coe]
    rw [eq_intCast, Int.cast_eq_one] at this
    exact this
  obtain ⟨n, hn0, hnD, hu, hne⟩ := exists_small_ne_one hGRH p ψ hψ1
  refine ⟨n, hn0, hnD, fun hsq ↦ hne ?_⟩
  have h1 : quadraticChar (ZMod p) n = 1 := (quadraticChar_one_iff_isSquare hu.ne_zero).mpr hsq
  simp only [hψ, MulChar.ringHomComp_apply, h1, map_one]

/-- **T5, explicit (Miller).** -/
theorem exists_small_miller_witness (hGRH : DirichletLZerosOnLine) (n : ℕ) (hodd : Odd n)
    (h1 : 1 < n) (hnp : ¬ n.Prime) :
    ∃ a : ℕ, 0 < a ∧ (a : ℝ) ≤ 270 * (Real.log n + 1) ^ 2 ∧ a.Coprime n ∧
      IsMillerWitness n a := by
  have : NeZero n := ⟨by omega⟩
  obtain ⟨H, hH, hliar⟩ := exists_proper_subgroup_of_liars hodd h1 hnp
  obtain ⟨a, ha0, haD, u, hua, huH⟩ := exists_small_not_mem hGRH n H hH
  have hunit : IsUnit (a : ZMod n) := hua ▸ u.isUnit
  refine ⟨a, ha0, haD, (ZMod.isUnit_iff_coprime a n).mp hunit, ?_⟩
  rw [isMillerWitness_iff]
  intro hl
  exact huH (hliar u (by rw [hua]; exact hl))

/-- **Deterministic Miller primality criterion, explicit (GRH).** An odd `n > 1` is prime iff no
`a ≤ 270 (log n + 1)²` coprime to `n` is a Miller–Rabin witness. -/
theorem prime_iff_no_small_miller_witness (hGRH : DirichletLZerosOnLine) (n : ℕ)
    (hodd : Odd n) (h1 : 1 < n) :
    n.Prime ↔ ∀ a : ℕ, 0 < a → (a : ℝ) ≤ 270 * (Real.log n + 1) ^ 2 → a.Coprime n →
      ¬ IsMillerWitness n a := by
  refine ⟨fun hp a _ _ hcop ↦ ?_, fun hno ↦ ?_⟩
  · have : Fact n.Prime := ⟨hp⟩
    rw [isMillerWitness_iff, not_not]
    refine isMillerLiar_of_prime ?_
    intro h0
    have hu : IsUnit (a : ZMod n) := (ZMod.isUnit_iff_coprime a n).mpr hcop
    rw [h0] at hu
    exact not_isUnit_zero hu
  · by_contra hnp
    obtain ⟨a, ha0, haD, hcop, hw⟩ := exists_small_miller_witness hGRH n hodd h1 hnp
    exact hno a ha0 haD hcop hw

/-- **Computable integer cutoff** dominating `270 (log n + 1)²`. -/
def millerCutoff (n : ℕ) : ℕ := 270 * ((7 * (Nat.log 2 n + 1)) / 10 + 2) ^ 2

theorem bound_le_millerCutoff {n : ℕ} (hn : 1 ≤ n) :
    270 * (Real.log n + 1) ^ 2 ≤ (millerCutoff n : ℝ) := by
  set m := Nat.log 2 n + 1 with hm
  set k := (7 * m) / 10 with hk
  have h1 : n < 2 ^ m := Nat.lt_pow_succ_log_self (by norm_num) n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hlog : Real.log n ≤ m * Real.log 2 := by
    have : (n : ℝ) ≤ (2 : ℝ) ^ m := by exact_mod_cast h1.le
    calc Real.log n ≤ Real.log ((2 : ℝ) ^ m) := Real.log_le_log hn0 this
      _ = m * Real.log 2 := by rw [Real.log_pow]
  have hl2 : Real.log 2 ≤ 0.7 := by have := Real.log_two_lt_d9; linarith
  have hlog0 : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hdiv : 7 * m < 10 * (k + 1) := by
    have := Nat.div_add_mod (7 * m) 10
    have := Nat.mod_lt (7 * m) (by norm_num : 10 > 0)
    omega
  have hdivR : (7 : ℝ) * m < 10 * ((k : ℝ) + 1) := by exact_mod_cast hdiv
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hkey : Real.log n + 1 ≤ (k : ℝ) + 2 := by nlinarith
  have hsq : (Real.log n + 1) ^ 2 ≤ ((k : ℝ) + 2) ^ 2 := pow_le_pow_left₀ (by linarith) hkey 2
  simp only [millerCutoff]
  push_cast
  linarith

/-- **Deterministic Miller criterion with the computable cutoff (GRH).** For odd `n > 1`:
`n` is prime iff no `a ≤ millerCutoff n` coprime to `n` is a Miller–Rabin witness. -/
theorem prime_iff_no_miller_witness_le_cutoff (hGRH : DirichletLZerosOnLine) (n : ℕ)
    (hodd : Odd n) (h1 : 1 < n) :
    n.Prime ↔ ∀ a : ℕ, 0 < a → a ≤ millerCutoff n → a.Coprime n → ¬ IsMillerWitness n a := by
  refine ⟨fun hp a _ _ hcop ↦ ?_, fun hno ↦ ?_⟩
  · have : Fact n.Prime := ⟨hp⟩
    rw [isMillerWitness_iff, not_not]
    refine isMillerLiar_of_prime ?_
    intro h0
    have hu : IsUnit (a : ZMod n) := (ZMod.isUnit_iff_coprime a n).mpr hcop
    rw [h0] at hu
    exact not_isUnit_zero hu
  · by_contra hnp
    obtain ⟨a, ha0, haD, hcop, hw⟩ := exists_small_miller_witness hGRH n hodd h1 hnp
    have : (a : ℝ) ≤ millerCutoff n := haD.trans (bound_le_millerCutoff (by omega))
    exact hno a ha0 (by exact_mod_cast this) hcop hw


end ExplicitBounds

end GRHMiller
