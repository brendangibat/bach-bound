import Bach
import Imports.ExplicitFormula
import GRHMiller.Bach.Miller
import GRHMiller.Explicit

noncomputable section

namespace BachBound.Imported

/-- For a prime modulus, the all-integer Bach bound gives a unit witness.
If the cutoff exceeds the modulus, use a representative of a nontrivial unit;
otherwise every positive integer below the cutoff is already a unit. -/
theorem prime_character_witness (hGRH : GRHMiller.DirichletLZerosOnLine)
    (p : ℕ) [Fact p.Prime] (χ : DirichletCharacter ℂ p) (hχ : χ ≠ 1) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < cutoff 2 p ∧ Nat.Coprime n p ∧ χ n ≠ 1 := by
  by_cases hpB : (p : ℝ) ≤ cutoff 2 p
  · obtain ⟨n, hn, hnp, hu, hne⟩ := GRHMiller.exists_unit_lt_ne_one p χ hχ
    exact ⟨n, hn, lt_of_lt_of_le (by exact_mod_cast hnp) hpB,
      (ZMod.isUnit_iff_coprime n p).mp hu, hne⟩
  · obtain ⟨n, hn, hB, hne⟩ :
        ∃ n : ℕ, 0 < n ∧ (n : ℝ) < cutoff 2 p ∧ χ n ≠ 1 := by
      by_contra hall
      push_neg at hall
      exact lt_irrefl _ (Bach.bach_char hGRH χ hχ hall)
    have hnp : n < p := by exact_mod_cast hB.trans (lt_of_not_ge hpB)
    have hcop : Nat.Coprime n p := (Fact.out : p.Prime).coprime_iff_not_dvd.mpr
      (fun hd => (not_le_of_gt hnp) (Nat.le_of_dvd hn hd)) |>.symm
    exact ⟨n, hn, hB, hcop, hne⟩

/-- Transport the original NUM2 interface by contradicting its small-character
premise using Bach's proved bound. No numerical test-function assumption remains.
The imported GRH is needed here, unlike an independent analytic comparison. -/
theorem primeSeparation (hGRH : GRHMiller.DirichletLZerosOnLine) :
    PrimeSeparationHypothesis := by
  constructor
  intro p c _ _ _ hc hcp ψ hψ hsmall
  have hcp' : c = p := ((Fact.out : p.Prime).eq_one_or_self_of_dvd c hcp).resolve_left
    (by omega)
  subst c
  have hne : ψ ≠ 1 := Zeta23.ThmE.ne_one_of_primitive hc hψ
  obtain ⟨n, hn, hB, hcop, hne⟩ := prime_character_witness hGRH p ψ hne
  exact (hne (hsmall n hn hB hcop)).elim

/-- Bach's strict bound for every odd prime, under the imported GRH definition.
The explicit formula and the prime separation input are both discharged. -/
theorem exists_small_nonresidue_of_grh (hGRH : GRHMiller.DirichletLZerosOnLine)
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 2 * Real.log (p : ℝ) ^ 2 ∧
      ¬ IsSquare (n : ZMod p) :=
  BachBound.exists_small_nonresidue explicitFormula (primeSeparation hGRH)
    (primitiveGRH_of_all hGRH) p hp

/-- The exact least-nonresidue target, with only GRHMiller's GRH as hypothesis. -/
theorem least_nonresidue_lt_of_grh (hGRH : GRHMiller.DirichletLZerosOnLine)
    (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    ∃ n : ℕ, ¬ IsSquare (n : ZMod p) ∧ (n : ℝ) < 2 * Real.log (p : ℝ) ^ 2 ∧
      ∀ m : ℕ, ¬ IsSquare (m : ZMod p) → n ≤ m :=
  BachBound.least_nonresidue_lt explicitFormula (primeSeparation hGRH)
    (primitiveGRH_of_all hGRH) p hp

/-- Transport upstream unit membership to the local existential definition. -/
theorem unit_outside_iff {q n : ℕ} (u : (ZMod q)ˣ)
    (hu : (u : ZMod q) = (n : ZMod q)) (H : Subgroup (ZMod q)ˣ) :
    u ∉ H ↔ ¬ InSubgroup H n := by
  constructor
  · rintro h ⟨v, hv, hmem⟩
    have : v = u := Units.ext (hv.trans hu.symm)
    exact h (this ▸ hmem)
  · exact fun h hmem => h ⟨u, hu, hmem⟩

/-- The available upstream subgroup bound, with its exact constant and endpoint. -/
theorem subgroup_bound (hGRH : GRHMiller.DirichletLZerosOnLine)
    {q : ℕ} [NeZero q] (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) ≤ 270 * (Real.log (q : ℝ) + 1) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  obtain ⟨n, hn, hB, u, hu, hout⟩ := GRHMiller.exists_small_not_mem hGRH q H hH
  refine ⟨n, hn, hB, ?_, (unit_outside_iff u hu H).mp hout⟩
  exact (ZMod.isUnit_iff_coprime n q).mp (hu ▸ u.isUnit)

end BachBound.Imported
