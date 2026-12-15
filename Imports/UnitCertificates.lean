import Imports.UnitBounds

namespace BachBound.Imported

/-- A descent certificate in the full residue ring. Each unit is small or
is a small unit times a positive unit of strictly smaller certificate rank.
Rows are (predecessor, generator, rank), indexed by the full residue. -/
def ResidueCertificate (q K : ℕ) (rows : List (ℕ × ℕ × ℕ)) : Prop :=
  ∀ n : Fin q, Nat.Coprime n.val q → n.val < K ∨
    let r := rows[n.val]?.getD (0, 0, 0)
    0 < r.1 ∧ r.1 < q ∧ (rows[r.1]?.getD (0, 0, 0)).2.2 < r.2.2 ∧
      0 < r.2.1 ∧ r.2.1 < K ∧ Nat.Coprime r.1 q ∧ Nat.Coprime r.2.1 q ∧
      r.1 * r.2.1 % q = n.val

instance (q K : ℕ) (rows : List (ℕ × ℕ × ℕ)) : Decidable (ResidueCertificate q K rows) :=
  inferInstanceAs (Decidable (∀ _n : Fin q, _))

/-- Strong induction verifies genuine joint generation modulo q, without
assuming that surjectivity to separate CRT factors implies generation. -/
theorem character_eq_one_of_residueCertificate {q K : ℕ} [NeZero q]
    {rows : List (ℕ × ℕ × ℕ)} (hcert : ResidueCertificate q K rows)
    (χ : DirichletCharacter ℂ q)
    (hsmall : ∀ n : ℕ, 0 < n → n < K → Nat.Coprime n q → χ n = 1)
    {n : ℕ} (hn : 0 < n) (hnq : n < q) (hcop : Nat.Coprime n q) : χ n = 1 := by
  have hall : ∀ k n : ℕ, (rows[n]?.getD (0, 0, 0)).2.2 = k →
      0 < n → n < q → Nat.Coprime n q → χ n = 1 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro n hr hn hnq hcop
      rcases hcert ⟨n, hnq⟩ hcop with hlt | hstep
      · exact hsmall n hn hlt hcop
      · obtain ⟨hm0, hmq, hmr, hg0, hgK, hmc, hgc, heq⟩ := hstep
        have hm := ih _ (by simpa [hr] using hmr) _ rfl hm0 hmq hmc
        have hg := hsmall _ hg0 hgK hgc
        have hz := congrArg (fun k : ℕ => (k : ZMod q)) heq
        simp only [ZMod.natCast_mod, Nat.cast_mul] at hz
        rw [← hz, map_mul, hm, hg, one_mul]
  exact hall _ n rfl hn hnq hcop

/-- A checked certificate supplies a strict small unit outside any proper
subgroup. The analytic cutoff is kept separate from the natural certificate. -/
theorem exists_small_not_mem_of_residueCertificate {q K : ℕ} [NeZero q]
    {rows : List (ℕ × ℕ × ℕ)} (hcert : ResidueCertificate q K rows)
    (hK : (K : ℝ) ≤ 3 * Real.log (q : ℝ) ^ 2)
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  obtain ⟨χ, hχ, htriv⟩ := separating_character H hH
  by_contra h
  push Not at h
  have hall : ∀ n : ℕ, 0 < n → n < K → Nat.Coprime n q → χ n = 1 := by
    intro n hn hnK hcop
    obtain ⟨u, hu, hmem⟩ := h n hn (lt_of_lt_of_le (by exact_mod_cast hnK) hK) hcop
    rw [← hu]
    exact htriv u hmem
  obtain ⟨n, hn, hnq, hu, hne⟩ := GRHMiller.exists_unit_lt_ne_one q χ hχ
  exact hne (character_eq_one_of_residueCertificate hcert χ hall hn hnq
    ((ZMod.isUnit_iff_coprime n q).mp hu))

/-- A single conservative cutoff suffices throughout the generated range. -/
theorem seventy_le_cutoff_of_151_le {q : ℕ} (hq : 151 ≤ q) :
    (70 : ℝ) ≤ 3 * Real.log (q : ℝ) ^ 2 := by
  have hlog := Real.log_le_log (by norm_num : (0 : ℝ) < 128)
    (show (128 : ℝ) ≤ q by exact_mod_cast (by omega : 128 ≤ q))
  rw [show (128 : ℝ) = 2 ^ 7 by norm_num, Real.log_pow] at hlog
  have := Bach.log_two_bounds.1
  norm_num only [Nat.cast_ofNat] at hlog
  nlinarith

/-- info: 'BachBound.Imported.character_eq_one_of_residueCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms character_eq_one_of_residueCertificate

/-- info: 'BachBound.Imported.exists_small_not_mem_of_residueCertificate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_small_not_mem_of_residueCertificate

/-- info: 'BachBound.Imported.seventy_le_cutoff_of_151_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms seventy_le_cutoff_of_151_le

end BachBound.Imported
