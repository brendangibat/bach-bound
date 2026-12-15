import Imports.UnitCertificates
import Mathlib.RingTheory.ZMod.UnitsCyclic

namespace BachBound.Imported

/-- A list generates the full unit group, with membership witnessed by actual units. -/
def UnitBasis (q : ℕ) (gs : List ℕ) : Prop :=
  ∀ H : Subgroup (ZMod q)ˣ, (∀ g ∈ gs, InSubgroup H g) → H = ⊤

/-- Factorized totient evaluation avoids enumerating all residues. -/
def certificateTotient (q : ℕ) : ℕ :=
  q / (∏ p ∈ q.primeFactors, p) * ∏ p ∈ q.primeFactors, (p - 1)

private theorem certificateTotient_eq (q : ℕ) : certificateTotient q = q.totient := by
  exact (Nat.totient_eq_div_primeFactors_mul q).symm

/-- A cyclic basis is checked by its full order, using only prime divisors of φ(q). -/
def CyclicBasisCheck (q g : ℕ) : Prop :=
  0 < q ∧ Nat.Coprime g q ∧
    Nat.powMod g (certificateTotient q) q = 1 % q ∧
    ∀ p ∈ (certificateTotient q).primeFactors,
      Nat.powMod g (certificateTotient q / p) q ≠ 1 % q

instance (q g : ℕ) : Decidable (CyclicBasisCheck q g) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem unitBasis_cyclic {q g : ℕ} (h : CyclicBasisCheck q g) : UnitBasis q [g] := by
  obtain ⟨hq, hcop, hpow, hprimes⟩ := h
  rw [certificateTotient_eq] at hpow hprimes
  let : NeZero q := ⟨hq.ne'⟩
  let u := ZMod.unitOfCoprime g hcop
  have hval (k : ℕ) : ((u ^ k : (ZMod q)ˣ) : ZMod q).val = Nat.powMod g k q := by
    change ((g : ZMod q) ^ k).val = _
    rw [Nat.powMod_def]
    rw [← Nat.cast_pow, ZMod.val_natCast]
  have hord : orderOf u = q.totient := by
    apply orderOf_eq_of_pow_and_pow_div_prime
    · apply Units.ext
      apply ZMod.val_injective
      change ((u ^ q.totient : (ZMod q)ˣ) : ZMod q).val = (1 : ZMod q).val
      rw [hval, ← Nat.cast_one, ZMod.val_natCast]
      exact hpow
    · intro p hp hpd heq
      have := congrArg (fun v : (ZMod q)ˣ => (v : ZMod q).val) heq
      apply hprimes p (Nat.mem_primeFactors.mpr ⟨hp, hpd, (Nat.totient_pos.mpr hq).ne'⟩)
      change ((u ^ (q.totient / p) : (ZMod q)ˣ) : ZMod q).val = _ at this
      rw [hval] at this
      rw [Units.val_one, ZMod.val_one_eq_one_mod] at this
      exact this
  have htop : Subgroup.zpowers u = ⊤ := by
    apply (Subgroup.zpowers u).card_eq_iff_eq_top.mp
    rw [Nat.card_zpowers, hord, Nat.card_eq_fintype_card, ZMod.card_units_eq_totient]
  intro H hH
  obtain ⟨v, hv, hvm⟩ := hH g (by simp)
  have huv : u = v := Units.ext (by simpa [u] using hv.symm)
  apply top_unique
  rw [← htop]
  exact Subgroup.zpowers_le.mpr (huv ▸ hvm)

theorem unitBasis_twoPower (k : ℕ) : UnitBasis (2 ^ k) [2 ^ k - 1, 5] := by
  intro H hH
  obtain ⟨u, hu, hum⟩ := hH (2 ^ k - 1) (by simp)
  obtain ⟨v, hv, hvm⟩ := hH 5 (by simp)
  have hu' : u = -1 := by
    apply Units.ext
    rw [hu, Nat.cast_sub (Nat.one_le_pow k 2 (by decide))]
    simp
  have hv' : v = ZMod.unitFive := Units.ext hv
  have hneg : Subgroup.zpowers (-1 : (ZMod (2 ^ k))ˣ) ≤ H :=
    Subgroup.zpowers_le.mpr (hu' ▸ hum)
  have hfive : Subgroup.zpowers (ZMod.unitFive : (ZMod (2 ^ k))ˣ) ≤ H :=
    Subgroup.zpowers_le.mpr (hv' ▸ hvm)
  apply top_unique
  rw [← (ZMod.isComplement'_zpowers_unitFive_neg_one k).sup_eq_top]
  exact sup_le hfive hneg

/-- CRT requires isolated lifts: the other component must be one. -/
theorem unitBasis_crt {m n : ℕ} (hcop : m.Coprime n)
    {as bs xs ys : List ℕ} (ha : UnitBasis m as) (hb : UnitBasis n bs)
    (hx : ∀ a ∈ as, ∃ x ∈ xs, x % m = a % m ∧ x % n = 1 % n)
    (hy : ∀ b ∈ bs, ∃ y ∈ ys, y % m = 1 % m ∧ y % n = b % n) :
    UnitBasis (m * n) (xs ++ ys) := by
  intro H hH
  let e := (Units.mapEquiv (ZMod.chineseRemainder hcop).toMulEquiv).trans
    MulEquiv.prodUnits
  let f := e.symm.toMonoidHom.comp (MonoidHom.inl (ZMod m)ˣ (ZMod n)ˣ)
  let g := e.symm.toMonoidHom.comp (MonoidHom.inr (ZMod m)ˣ (ZMod n)ˣ)
  have he (u : (ZMod (m * n))ˣ) (x : ℕ) (hu : (u : ZMod (m * n)) = x) :
      ((e u).1 : ZMod m) = x ∧ ((e u).2 : ZMod n) = x := by
    change (ZMod.chineseRemainder hcop (u : ZMod (m * n))).1 = _ ∧
      (ZMod.chineseRemainder hcop (u : ZMod (m * n))).2 = _
    rw [hu, map_natCast]
    simp
  have hf : H.comap f = ⊤ := by
    apply ha
    intro a ham
    obtain ⟨x, hxs, hxm, hxn⟩ := hx a ham
    obtain ⟨u, hu, hum⟩ := hH x (List.mem_append_left _ hxs)
    obtain ⟨hem, hen⟩ := he u x hu
    have hm : ((e u).1 : ZMod m) = a := by
      rw [hem, ← ZMod.natCast_mod x m, hxm, ZMod.natCast_mod]
    have hn : (e u).2 = 1 := by
      apply Units.ext
      rw [hen, ← ZMod.natCast_mod x n, hxn, ZMod.natCast_mod, Nat.cast_one]
      rfl
    refine ⟨(e u).1, hm, ?_⟩
    change e.symm ((e u).1, 1) ∈ H
    rw [← hn, Prod.mk.eta, e.symm_apply_apply]
    exact hum
  have hg : H.comap g = ⊤ := by
    apply hb
    intro b hbm
    obtain ⟨y, hys, hym, hyn⟩ := hy b hbm
    obtain ⟨u, hu, hum⟩ := hH y (List.mem_append_right _ hys)
    obtain ⟨hem, hen⟩ := he u y hu
    have hm : (e u).1 = 1 := by
      apply Units.ext
      rw [hem, ← ZMod.natCast_mod y m, hym, ZMod.natCast_mod, Nat.cast_one]
      rfl
    have hn : ((e u).2 : ZMod n) = b := by
      rw [hen, ← ZMod.natCast_mod y n, hyn, ZMod.natCast_mod]
    refine ⟨(e u).2, hn, ?_⟩
    change e.symm (1, (e u).2) ∈ H
    rw [← hm, Prod.mk.eta, e.symm_apply_apply]
    exact hum
  apply H.eq_top_iff'.mpr
  intro u
  have hu : f (e u).1 * g (e u).2 = u := by
    change e.symm ((e u).1, 1) * e.symm (1, (e u).2) = u
    rw [← map_mul]
    simp
  rw [← hu]
  exact H.mul_mem (show (e u).1 ∈ H.comap f by rw [hf]; trivial)
    (show (e u).2 ∈ H.comap g by rw [hg]; trivial)

/-- Compact basis certificates: cyclic factors, powers of two, and isolated CRT lifts. -/
inductive UnitBasisCertificate where
  | cyclic (q g : ℕ)
  | twoPower (k : ℕ)
  | crt (a b : UnitBasisCertificate) (xs ys : List ℕ)
  deriving Repr

def UnitBasisCertificate.modulus : UnitBasisCertificate → ℕ
  | .cyclic q _ => q
  | .twoPower k => 2 ^ k
  | .crt a b _ _ => a.modulus * b.modulus

def UnitBasisCertificate.generators : UnitBasisCertificate → List ℕ
  | .cyclic _ g => [g]
  | .twoPower k => [2 ^ k - 1, 5]
  | .crt _ _ xs ys => xs ++ ys

/-- Every check is arithmetic on the short certificate, never a scan of all units. -/
def UnitBasisCertificate.check : UnitBasisCertificate → Bool
  | .cyclic q g => decide (CyclicBasisCheck q g)
  | .twoPower _ => true
  | .crt a b xs ys => a.check && b.check && decide (
      a.modulus.Coprime b.modulus ∧
      (∀ g ∈ a.generators, ∃ x ∈ xs,
        x % a.modulus = g % a.modulus ∧ x % b.modulus = 1 % b.modulus) ∧
      (∀ g ∈ b.generators, ∃ y ∈ ys,
        y % a.modulus = 1 % a.modulus ∧ y % b.modulus = g % b.modulus))

theorem UnitBasisCertificate.sound (c : UnitBasisCertificate) (h : c.check = true) :
    UnitBasis c.modulus c.generators := by
  induction c with
  | cyclic q g => exact unitBasis_cyclic (of_decide_eq_true h)
  | twoPower k => exact unitBasis_twoPower k
  | crt a b xs ys ia ib =>
    simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact unitBasis_crt h.2.1 (ia h.1.1) (ib h.1.2) h.2.2.1 h.2.2.2

/-- A word stores (small positive unit, exponent) pairs. -/
def unitWordValue (q : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 1 % q
  | (g, e) :: rest => Nat.powMod g e q * unitWordValue q rest % q

def SmallUnitWord (q K : ℕ) (w : List (ℕ × ℕ)) : Prop :=
  ∀ t ∈ w, 0 < t.1 ∧ t.1 < K ∧ t.1.Coprime q

instance (q K : ℕ) (w : List (ℕ × ℕ)) : Decidable (SmallUnitWord q K w) :=
  inferInstanceAs (Decidable (∀ _ ∈ w, _))

private theorem unitWord_mem {q K : ℕ} (H : Subgroup (ZMod q)ˣ)
    (hsmall : ∀ n, 0 < n → n < K → n.Coprime q → InSubgroup H n)
    (w : List (ℕ × ℕ)) (hw : SmallUnitWord q K w) :
    InSubgroup H (unitWordValue q w) := by
  induction w with
  | nil => exact ⟨1, by simp [unitWordValue], H.one_mem⟩
  | cons t rest ih =>
    obtain ⟨hg0, hgK, hcop⟩ := hw t (by simp)
    obtain ⟨u, hu, hum⟩ := hsmall t.1 hg0 hgK hcop
    obtain ⟨v, hv, hvm⟩ := ih (fun t ht => hw t (by simp [ht]))
    refine ⟨u ^ t.2 * v, ?_, H.mul_mem (H.pow_mem hum _) hvm⟩
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, hu, hv, unitWordValue,
      ZMod.natCast_mod, Nat.cast_mul, Nat.powMod_def, Nat.cast_pow]

/-- The basis and its expressions in small units are both consumed by the checker. -/
def CompressedUnitCheck (K : ℕ) (c : UnitBasisCertificate)
    (words : List (List (ℕ × ℕ))) : Bool :=
  c.check && decide (∀ g ∈ c.generators, ∃ w ∈ words,
    SmallUnitWord c.modulus K w ∧ unitWordValue c.modulus w = g % c.modulus)

theorem exists_small_not_mem_of_compressed {q K : ℕ}
    (c : UnitBasisCertificate) (words : List (List (ℕ × ℕ)))
    (hq : c.modulus = q) (hc : CompressedUnitCheck K c words = true)
    (hK : (K : ℝ) ≤ 3 * Real.log (q : ℝ) ^ 2)
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  subst q
  simp only [CompressedUnitCheck, Bool.and_eq_true, decide_eq_true_eq] at hc
  by_contra h
  push Not at h
  apply hH
  apply c.sound hc.1 H
  intro g hg
  obtain ⟨w, hw, hsmall, heq⟩ := hc.2 g hg
  have hm := unitWord_mem H (fun n hn hnK hcop =>
    h n hn (lt_of_lt_of_le (by exact_mod_cast hnK) hK) hcop) w hsmall
  obtain ⟨u, hu, hum⟩ := hm
  exact ⟨u, by simpa [heq] using hu, hum⟩

/-- One list check can certify a whole interval without a theorem per modulus. -/
def CompressedBatchCheck (lo count K : ℕ)
    (entries : List (UnitBasisCertificate × List (List (ℕ × ℕ)))) : Bool :=
  decide (entries.map (fun e => e.1.modulus) = List.range' lo count) &&
    entries.all (fun e => CompressedUnitCheck K e.1 e.2)

theorem exists_small_not_mem_of_compressedBatch {lo count K q : ℕ}
    (entries : List (UnitBasisCertificate × List (List (ℕ × ℕ))))
    (hc : CompressedBatchCheck lo count K entries = true)
    (hlo : lo ≤ q) (hhi : q < lo + count)
    (hK : (K : ℝ) ≤ 3 * Real.log (q : ℝ) ^ 2)
    (H : Subgroup (ZMod q)ˣ) (hH : H ≠ ⊤) :
    ∃ n : ℕ, 0 < n ∧ (n : ℝ) < 3 * Real.log (q : ℝ) ^ 2 ∧
      Nat.Coprime n q ∧ ¬ InSubgroup H n := by
  simp only [CompressedBatchCheck, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hc
  have hmem : q ∈ entries.map (fun e => e.1.modulus) := by
    rw [hc.1]
    exact List.mem_range'.mpr ⟨q - lo, by omega, by omega⟩
  obtain ⟨e, he, heq⟩ := List.mem_map.mp hmem
  exact exists_small_not_mem_of_compressed e.1 e.2 heq (hc.2 e he) hK H hH

/-- info: 'BachBound.Imported.unitBasis_cyclic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unitBasis_cyclic

/-- info: 'BachBound.Imported.unitBasis_twoPower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unitBasis_twoPower

/-- info: 'BachBound.Imported.unitBasis_crt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unitBasis_crt

/-- info: 'BachBound.Imported.UnitBasisCertificate.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms UnitBasisCertificate.sound

/-- info: 'BachBound.Imported.exists_small_not_mem_of_compressed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_small_not_mem_of_compressed

/-- info: 'BachBound.Imported.exists_small_not_mem_of_compressedBatch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_small_not_mem_of_compressedBatch

end BachBound.Imported
