import Imports.UnitCertificate151_175
import Imports.UnitCertificate176_200
import Imports.UnitCertificate201_225
import Imports.UnitCertificate226_250
import Imports.UnitCertificate251_275
import Imports.UnitCertificate276_300
import Imports.UnitCertificate301_325
import Imports.UnitCertificate326_350
import Imports.UnitCertificate351_375
import Imports.UnitCertificate376_400
import Imports.UnitCertificate401_425
import Imports.UnitCertificate426_450
import Imports.UnitCertificate451_475
import Imports.UnitCertificate476_500
import Imports.UnitCertificate501_512

namespace BachBound.Imported

/-- Kernel-checked unconditional coverage through 512. -/
theorem exists_small_not_mem_three_of_le_512 {q : ℕ} [NeZero q]
    (hq : 2 ≤ q) (hmax : q ≤ 512)
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  by_cases h : q ≤ 150
  · exact exists_small_not_mem_three_of_le_150 hq h H hH
  by_cases h175 : q ≤ 175
  · exact exists_small_not_mem_three_of_151_175 (by omega) h175 H hH
  by_cases h200 : q ≤ 200
  · exact exists_small_not_mem_three_of_176_200 (by omega) h200 H hH
  by_cases h225 : q ≤ 225
  · exact exists_small_not_mem_three_of_201_225 (by omega) h225 H hH
  by_cases h250 : q ≤ 250
  · exact exists_small_not_mem_three_of_226_250 (by omega) h250 H hH
  by_cases h275 : q ≤ 275
  · exact exists_small_not_mem_three_of_251_275 (by omega) h275 H hH
  by_cases h300 : q ≤ 300
  · exact exists_small_not_mem_three_of_276_300 (by omega) h300 H hH
  by_cases h325 : q ≤ 325
  · exact exists_small_not_mem_three_of_301_325 (by omega) h325 H hH
  by_cases h350 : q ≤ 350
  · exact exists_small_not_mem_three_of_326_350 (by omega) h350 H hH
  by_cases h375 : q ≤ 375
  · exact exists_small_not_mem_three_of_351_375 (by omega) h375 H hH
  by_cases h400 : q ≤ 400
  · exact exists_small_not_mem_three_of_376_400 (by omega) h400 H hH
  by_cases h425 : q ≤ 425
  · exact exists_small_not_mem_three_of_401_425 (by omega) h425 H hH
  by_cases h450 : q ≤ 450
  · exact exists_small_not_mem_three_of_426_450 (by omega) h450 H hH
  by_cases h475 : q ≤ 475
  · exact exists_small_not_mem_three_of_451_475 (by omega) h475 H hH
  by_cases h500 : q ≤ 500
  · exact exists_small_not_mem_three_of_476_500 (by omega) h500 H hH
  exact exists_small_not_mem_three_of_501_512 (by omega) hmax H hH

/-- info: 'BachBound.Imported.exists_small_not_mem_three_of_le_512' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_small_not_mem_three_of_le_512

end BachBound.Imported
