import Bach
import Zeta23.ThmE.MainChi

noncomputable section

namespace BachBound.Imported

/-- The two parity conventions agree, including the even branch. -/
theorem parity_eq {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) :
    BachBound.parity χ = Zeta23.ThmE.parity χ := by
  rcases χ.even_or_odd with he | ho
  · have hn : χ (-1) ≠ -1 := by rw [he]; norm_num
    simp [BachBound.parity, Zeta23.ThmE.parity, he, hn]
  · have hn : ¬ χ.Even := by
      intro he
      have : (1 : ℂ) = -1 := he.symm.trans ho
      norm_num at this
    change χ (-1) = -1 at ho
    simp [BachBound.parity, Zeta23.ThmE.parity, ho, hn]

/-- Carrier, analytic multiplicity, Fourier normalization and gamma parity
transport the full upstream formula, including summability. -/
theorem explicitFormula : ExplicitFormulaHypothesis := by
  constructor
  intro q _ χ hq hχ k
  have h := Zeta23.ThmE.EF_lit_chi_L hq hχ k.toFun k.smooth k.compact
  refine ⟨?_, ?_⟩
  · exact h.1
  · simpa only [Zeta23.ThmE.literatureRHSchi,
      Zeta23.ThmE.LZeros, Zeta23.ThmE.IsNontrivialZeroL,
      Zeta23.ThmE.zeroMultL, Zeta23.ThmE.coeff, Set.coe_ofPred,
      NontrivialZero, zeroTerm, zeroMultiplicity, analyticOrderNatAt, primeSide, gammaSide,
      fourier, ordinate, Zeta23.paperFT, Zeta23.gammaOf, parity_eq] using h.2

end BachBound.Imported

/-- info: 'BachBound.Imported.explicitFormula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms BachBound.Imported.explicitFormula
