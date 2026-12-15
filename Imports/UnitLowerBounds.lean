import Imports.UnitIntervalBounds
import Imports.UnitLowerIntervals

noncomputable section
namespace BachBound.Imported
open GRHMiller

/-- Combine the finite interval cover with the existing unbounded tail. -/
theorem unit_analytic_contra_lower_intervals (hGRH : DirichletLZerosOnLine)
    {q c : ℕ} [NeZero q] [NeZero c] (hc : 1 < c) (hcq : c ∣ q)
    {χ : DirichletCharacter ℂ c} (hprim : χ.IsPrimitive)
    (hqlog : 11.92 ≤ Real.log q)
    (hsmall : ∀ n : ℕ, 0 < n → (n : ℝ) < cutoff 3 q → Nat.Coprime n q → χ n = 1) :
    False := by
  by_cases hlarge : 19.34 ≤ Real.log q
  · exact unit_analytic_contra hGRH hc hcq hprim hlarge hsmall
  · obtain ⟨L, U, ⟨C⟩, hL, hU⟩ := lower_interval_table_covers hqlog (by linarith)
    exact unit_analytic_contra_interval C hGRH hc hcq hprim hL hU hsmall

/-- Character separation for log q ≥ 11.92. -/
theorem character_witness_three_of_lower_intervals (hGRH : DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (hqlog : 11.92 ≤ Real.log q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < cutoff 3 q ∧ Nat.Coprime n q ∧ χ n ≠ 1 := by
  by_contra h
  push Not at h
  obtain ⟨c, ψ, hc, hcq, hψ, hagree⟩ := primitive_reduction χ hχ
  let : NeZero c := ⟨by omega⟩
  apply unit_analytic_contra_lower_intervals hGRH hc hcq hψ hqlog
  intro n hn hB hcop
  rw [hagree n hcop]
  exact h n hn hB hcop

/-- The constant-3 subgroup bound for `log q ≥ 11.92`. -/
theorem exists_small_not_mem_three_of_lower_intervals (hGRH : DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (hqlog : 11.92 ≤ Real.log q)
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  obtain ⟨χ, hχ, htriv⟩ := separating_character H hH
  obtain ⟨n, hn, hB, hcop, hne⟩ := character_witness_three_of_lower_intervals hGRH hqlog χ hχ
  exact ⟨n, hn, hB, hcop, not_inSubgroup_of_character H χ htriv hne⟩

/-- The same result with the explicit real threshold `Q₀ = exp(11.92)`. -/
theorem exists_small_not_mem_three_of_exp1192_le (hGRH : DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (hq : Real.exp 11.92 ≤ (q : ℝ))
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  apply exists_small_not_mem_three_of_lower_intervals hGRH _ H hH
  have h := Real.log_le_log (Real.exp_pos 11.92) hq
  rwa [Real.log_exp] at h

/-- info: 'BachBound.Imported.unit_analytic_contra_lower_intervals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unit_analytic_contra_lower_intervals

/-- info: 'BachBound.Imported.character_witness_three_of_lower_intervals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms character_witness_three_of_lower_intervals

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_lower_intervals' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_small_not_mem_three_of_lower_intervals

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_exp1192_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_small_not_mem_three_of_exp1192_le

end BachBound.Imported
