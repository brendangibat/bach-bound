import Imports.UnitCompressedComplete
import Imports.UnitLowerBounds

noncomputable section
namespace BachBound.Imported

/-- Exact integer powers certify overlap of the finite and analytic ranges. -/
theorem log_150528_ge : 11.92 ≤ Real.log 150528 := by
  have h := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ 4403)
    (by
      rw [show (4403 : ℕ) = 251 * 17 + 136 by norm_num, pow_add, pow_mul]
      norm_num : (2 : ℝ) ^ 4403 ≤ 150528 ^ 256)
  rw [Real.log_pow, Real.log_pow] at h
  norm_num only [Nat.cast_ofNat] at h
  linarith [Bach.log_two_bounds.1]

/-- Bach’s strict constant-3 bound for every modulus, with only imported GRH. -/
theorem exists_small_not_mem_three_of_grh (hGRH : GRHMiller.DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (hq : 2 ≤ q) (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  by_cases hfinite : q ≤ 150528
  · exact exists_small_not_mem_three_of_le_150528 hq hfinite H hH
  · apply exists_small_not_mem_three_of_lower_intervals hGRH _ H hH
    exact log_150528_ge.trans (Real.log_le_log (by norm_num)
      (by exact_mod_cast (by omega : 150528 ≤ q)))

/-- The full subgroup bound separates every nonprincipal character. -/
theorem character_witness_three_of_grh (hGRH : GRHMiller.DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (hq : 2 ≤ q)
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < cutoff 3 q ∧ Nat.Coprime n q ∧ χ n ≠ 1 := by
  have hker : χ.toUnitHom.ker ≠ ⊤ := by
    intro h
    apply hχ
    apply (DirichletCharacter.toUnitHom_inj χ 1).mp
    apply MonoidHom.ext
    intro u
    have hu : χ.toUnitHom u = 1 :=
      show u ∈ χ.toUnitHom.ker from h ▸ Subgroup.mem_top u
    apply Units.ext
    simpa using congrArg (fun z : ℂˣ => (z : ℂ)) hu
  obtain ⟨n, hn, hB, hcop, hout⟩ :=
    exists_small_not_mem_three_of_grh hGRH hq χ.toUnitHom.ker hker
  refine ⟨n, hn, hB, hcop, fun heq => hout ?_⟩
  refine ⟨ZMod.unitOfCoprime n hcop, ZMod.coe_unitOfCoprime n hcop, ?_⟩
  change χ.toUnitHom (ZMod.unitOfCoprime n hcop) = 1
  apply Units.ext
  simpa using heq

/-- Discharge the original numerical interface: its small-triviality premise
contradicts the complete character bound, including at proper conductors. -/
theorem unitSeparation (hGRH : GRHMiller.DirichletLZerosOnLine) :
    UnitSeparationHypothesis := by
  constructor
  intro q c _ _ hq hc hcq ψ hψ hsmall
  have hne : ψ.changeLevel hcq ≠ 1 := by
    simpa using Zeta23.ThmE.ne_one_of_primitive hc hψ
  obtain ⟨n, hn, hB, hcop, hne⟩ :=
    character_witness_three_of_grh hGRH hq (ψ.changeLevel hcq) hne
  apply (hne ?_).elim
  have hagree : (ψ.changeLevel hcq) (n : ZMod q) = ψ (n : ZMod c) := by
    simpa [ZMod.cast_natCast hcq] using
      ψ.changeLevel_eq_cast_of_dvd hcq (ZMod.unitOfCoprime n hcop)
  exact hagree.trans (hsmall n hn hB hcop)

/-- info: 'BachBound.Imported.log_150528_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms log_150528_ge

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_grh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_small_not_mem_three_of_grh

/-- info: 'BachBound.Imported.character_witness_three_of_grh' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms character_witness_three_of_grh

/-- info: 'BachBound.Imported.unitSeparation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unitSeparation

end BachBound.Imported
