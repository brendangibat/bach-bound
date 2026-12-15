import Imports.UnitIntervalTable

noncomputable section
namespace BachBound.Imported
open MeasureTheory Complex Zeta23 Zeta23.EF Zeta23.ThmE ArithmeticFunction Finset
open GRHMiller Bach
open scoped Real

/-- A certified finite box supplies the unit-only contradiction under explicit GRH. -/
theorem unit_analytic_contra_interval {L U : ℝ} (C : TaperedInterval L U) (hGRH : DirichletLZerosOnLine)
    {q c : ℕ} [NeZero q] [NeZero c] (hc : 1 < c) (hcq : c ∣ q)
    {χ : DirichletCharacter ℂ c} (hprim : χ.IsPrimitive)
    (hL : L ≤ Real.log q) (hU : Real.log q ≤ U)
    (hsmall : ∀ n : ℕ, 0 < n → (n : ℝ) < cutoff 3 q → Nat.Coprime n q → χ n = 1) :
    False := by
  have ha := C.a_min
  have hmargin : Real.exp (2 * Real.log C.E) < cutoff 3 q := by
    rw [show 2 * Real.log C.E = Real.log C.E + Real.log C.E by ring,
      Real.exp_add, Real.exp_log C.E_pos, ← sq]
    unfold cutoff
    nlinarith [C.support, C.L_pos]
  let a := Real.log C.E
  let f := Narrow.testFnN a
  have hκ : Zeta23.ThmE.parity χ ≤ 1 := by
    unfold Zeta23.ThmE.parity
    split_ifs <;> norm_num
  have hcompare := tapered_comparison_interval C
    (primitive_conductor_three_le hc hprim) hcq hκ hL hU
  have hfL : tsupport f ⊆ Set.Icc (-(2 * a / 2)) (2 * a / 2) := by
    rw [show 2 * a / 2 = a by ring]
    exact Narrow.tsupport_testFnN_subset a
  have hreal : ∀ u, (weilTest f f u).im = 0 := by
    intro u
    rw [Narrow.weilTest_testFnN]
    exact Complex.ofReal_im _
  have hprime := primeSide_ge_conductor_losses hcq χ (weilTest_self_neg f) hreal
    (Narrow.weilTest_testFnN_re_nonneg a) (tsupport_weilTest_subset hfL hfL) hmargin hsmall
  have hup := primeSide_le_exact hGRH hc hprim (Narrow.contDiff_testFnN a)
    (Narrow.hasCompactSupport_testFnN a)
  dsimp only at hcompare hprime
  dsimp only [BachBound.primeSide, Zeta23.ThmE.coeff] at hprime hup
  exact (not_lt_of_ge (hprime.trans hup)) hcompare

/-- Combine the finite interval cover with the existing unbounded tail. -/
theorem unit_analytic_contra_intervals (hGRH : DirichletLZerosOnLine)
    {q c : ℕ} [NeZero q] [NeZero c] (hc : 1 < c) (hcq : c ∣ q)
    {χ : DirichletCharacter ℂ c} (hprim : χ.IsPrimitive)
    (hqlog : 12.69 ≤ Real.log q)
    (hsmall : ∀ n : ℕ, 0 < n → (n : ℝ) < cutoff 3 q → Nat.Coprime n q → χ n = 1) :
    False := by
  by_cases hlarge : 19.34 ≤ Real.log q
  · exact unit_analytic_contra hGRH hc hcq hprim hlarge hsmall
  · obtain ⟨L, U, ⟨C⟩, hL, hU⟩ := interval_table_covers hqlog (by linarith)
    exact unit_analytic_contra_interval C hGRH hc hcq hprim hL hU hsmall

/-- Character separation for log q ≥ 12.69. -/
theorem character_witness_three_of_intervals (hGRH : DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (hqlog : 12.69 ≤ Real.log q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < cutoff 3 q ∧ Nat.Coprime n q ∧ χ n ≠ 1 := by
  by_contra h
  push Not at h
  obtain ⟨c, ψ, hc, hcq, hψ, hagree⟩ := primitive_reduction χ hχ
  let : NeZero c := ⟨by omega⟩
  apply unit_analytic_contra_intervals hGRH hc hcq hψ hqlog
  intro n hn hB hcop
  rw [hagree n hcop]
  exact h n hn hB hcop

/-- The constant-3 subgroup bound for `log q ≥ 12.69`. -/
theorem exists_small_not_mem_three_of_intervals (hGRH : DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (hqlog : 12.69 ≤ Real.log q)
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  obtain ⟨χ, hχ, htriv⟩ := separating_character H hH
  obtain ⟨n, hn, hB, hcop, hne⟩ := character_witness_three_of_intervals hGRH hqlog χ hχ
  exact ⟨n, hn, hB, hcop, not_inSubgroup_of_character H χ htriv hne⟩

/-- The same result with the explicit real threshold `Q₀ = exp(12.69)`. -/
theorem exists_small_not_mem_three_of_exp1269_le (hGRH : DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (hq : Real.exp 12.69 ≤ (q : ℝ))
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  apply exists_small_not_mem_three_of_intervals hGRH _ H hH
  have h := Real.log_le_log (Real.exp_pos 12.69) hq
  rwa [Real.log_exp] at h

end BachBound.Imported
