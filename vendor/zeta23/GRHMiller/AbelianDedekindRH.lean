import Mathlib
import GRHMiller.Hypothesis
import GroundTheory.GlobalFields.AnalyticClassNumber.Quadratic

/-!
# The Riemann hypothesis for Dedekind zeta functions of abelian number fields

We show that GRH for Dirichlet L-functions, in the exact form `DirichletLZerosOnLine`
stated in Alpöge's `Statements.lean`, implies the Riemann hypothesis for the Dedekind zeta
function of every number field `L` that is Galois over `ℚ` with abelian Galois group.

Mathlib's `NumberField.dedekindZeta` is an `LSeries`, so it only has its intended meaning on
`1 < re s`. The statement is therefore phrased for an arbitrary analytic continuation `F` of it
to `ℂ \ {1}`. We also prove such a continuation exists, so the hypothesis is not vacuous.

Main results:
* `AbelianDedekindRH.dedekindZeta_eq_prod`: `ζ_L = ∏ L(s, χ_i)` on `1 < re s` for finitely
  many primitive Dirichlet characters `χ_i`.
* `AbelianDedekindRH.exists_continuation`: `ζ_L` extends holomorphically to `ℂ \ {1}`.
* `AbelianDedekindRH.dedekindZeta_RH_of_abelian`: zeros in `0 < re s < 1` lie on `re s = 1/2`.
-/

noncomputable section

open NumberField GroundTheory.Global

set_option autoImplicit false

namespace GRHMiller

section Characters

variable {G : Type*} [CommGroup G]

/-- An additive character of `Additive G`, viewed as a homomorphism `G →* ℂˣ`. -/
def toUnitsHom (ψ : AddChar (Additive G) ℂ) : G →* ℂˣ where
  toFun g :=
    { val := ψ (Additive.ofMul g)
      inv := ψ (Additive.ofMul g⁻¹)
      val_inv := by
        rw [← AddChar.map_add_eq_mul, ← ofMul_mul, mul_inv_cancel, ofMul_one,
          AddChar.map_zero_eq_one]
      inv_val := by
        rw [← AddChar.map_add_eq_mul, ← ofMul_mul, inv_mul_cancel, ofMul_one,
          AddChar.map_zero_eq_one] }
  map_one' := by
    ext
    simp
  map_mul' g h := by
    ext
    show ψ (Additive.ofMul (g * h)) = ψ (Additive.ofMul g) * ψ (Additive.ofMul h)
    rw [ofMul_mul, AddChar.map_add_eq_mul]

@[simp] theorem coe_toUnitsHom_apply (ψ : AddChar (Additive G) ℂ) (g : G) :
    ((toUnitsHom ψ g : ℂˣ) : ℂ) = ψ (Additive.ofMul g) := rfl

variable [Fintype G] [DecidableEq G]

/-- For a finite abelian group, the regular character is the sum of all linear characters. -/
theorem character_leftRegular_eq_sum :
    (Representation.leftRegular ℂ G).character =
      ∑ ψ : AddChar (Additive G) ℂ, fun g ↦ ((toUnitsHom ψ g : ℂˣ) : ℂ) := by
  funext g
  rw [GroundTheory.LocalField.character_leftRegular_apply, Finset.sum_apply]
  simp only [coe_toUnitsHom_apply]
  rw [AddChar.sum_apply_eq_ite (Additive.ofMul g)]
  simp only [ofMul_eq_zero, Fintype.card_congr (Additive.toMul : Additive G ≃ G)]

end Characters

variable (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]

/-- **Factorization.** For abelian `L/ℚ`, the Dedekind zeta function of `L` is a finite product
of Dirichlet L-functions of primitive characters on `1 < re s`. -/
theorem dedekindZeta_eq_prod (hab : ∀ a b : Gal(L/ℚ), a * b = b * a) :
    ∃ (ι : Type) (_ : Fintype ι) (N : ι → ℕ) (_ : ∀ i, NeZero (N i))
      (χ : ∀ i, DirichletCharacter ℂ (N i)), (∀ i, (χ i).IsPrimitive) ∧
      ∀ s : ℂ, 1 < s.re → dedekindZeta L s = ∏ i, DirichletCharacter.LFunction (χ i) s := by
  classical
  let _ : CommGroup Gal(L/ℚ) := { (inferInstance : Group Gal(L/ℚ)) with mul_comm := hab }
  have := Fintype.ofFinite Gal(L/ℚ)
  -- the primitive Dirichlet character attached to each linear character of the Galois group
  let d : AddChar (Additive Gal(L/ℚ)) ℂ → DirichletHecke.PrimitiveDirichletCharacter :=
    fun ψ ↦ DirichletHecke.finiteOrderEquiv.symm
      ⟨heckeCharacterOfChar (toUnitsHom ψ), isOfFinOrder_heckeCharacterOfChar _⟩
  refine ⟨AddChar (Additive Gal(L/ℚ)) ℂ, inferInstance, fun ψ ↦ ((d ψ).1 : ℕ),
    fun ψ ↦ ⟨(d ψ).1.ne_zero⟩, fun ψ ↦ (d ψ).2.1, fun ψ ↦ (d ψ).2.2, fun s hs ↦ ?_⟩
  rw [← Artin.artinL_leftRegular (K := ℚ) hs, character_leftRegular_eq_sum,
    artinL_sum _ _ hs]
  refine Finset.prod_congr rfl fun ψ _ ↦ ?_
  show _ = DirichletCharacter.LFunction (d ψ).2.1 s
  rw [artinL_eq_LFunction _ hs, ← DirichletHecke.LFunction_heckeCharacter _ (d ψ).2.2 hs,
    ← DirichletHecke.coe_finiteOrderEquiv_apply, Equiv.apply_symm_apply]

/-- **Continuation.** For abelian `L/ℚ`, `ζ_L` extends holomorphically to `ℂ \ {1}`. -/
theorem exists_continuation (hab : ∀ a b : Gal(L/ℚ), a * b = b * a) :
    ∃ F : ℂ → ℂ, DifferentiableOn ℂ F {1}ᶜ ∧ ∀ s : ℂ, 1 < s.re → F s = dedekindZeta L s := by
  obtain ⟨ι, _, N, _, χ, -, hprod⟩ := dedekindZeta_eq_prod L hab
  refine ⟨fun z ↦ ∏ i, DirichletCharacter.LFunction (χ i) z, fun z hz ↦ ?_,
    fun s hs ↦ (hprod s hs).symm⟩
  refine (DifferentiableAt.fun_finsetProd fun i _ ↦
    DirichletCharacter.differentiableAt_LFunction (χ i) z (Or.inl hz)).differentiableWithinAt

/-- **The Riemann hypothesis for abelian number fields, assuming GRH for Dirichlet L-functions.**
Let `L/ℚ` be Galois with abelian Galois group, and let `F` be any holomorphic continuation of
`dedekindZeta L` to `ℂ \ {1}`. Then every zero of `F` in the critical strip lies on the critical
line. Alpöge's `LFunction_eq_zero_re : DirichletLZerosOnLine` discharges `hGRH`. -/
theorem dedekindZeta_RH_of_abelian (hGRH : DirichletLZerosOnLine)
    (hab : ∀ a b : Gal(L/ℚ), a * b = b * a)
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F {1}ᶜ)
    (hFL : ∀ s : ℂ, 1 < s.re → F s = dedekindZeta L s)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) (hFs : F s = 0) : s.re = 1 / 2 := by
  obtain ⟨ι, _, N, _, χ, -, hprod⟩ := dedekindZeta_eq_prod L hab
  set P : ℂ → ℂ := fun z ↦ ∏ i, DirichletCharacter.LFunction (χ i) z with hPdef
  have hU : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hpc : IsPreconnected ({1}ᶜ : Set ℂ) :=
    DirichletHecke.isPreconnected_compl_of_countable (Set.countable_singleton 1)
  have hP : DifferentiableOn ℂ P {1}ᶜ := fun z hz ↦
    (DifferentiableAt.fun_finsetProd fun i _ ↦
      DirichletCharacter.differentiableAt_LFunction (χ i) z (Or.inl hz)).differentiableWithinAt
  have hs : s ∈ ({1}ᶜ : Set ℂ) := by
    intro h
    rw [Set.mem_singleton_iff] at h
    rw [h, Complex.one_re] at hs1
    exact lt_irrefl _ hs1
  have hEq : F s = P s := by
    refine (hF.analyticOnNhd hU).eqOn_of_preconnected_of_eventuallyEq (hP.analyticOnNhd hU) hpc
      (show (2 : ℂ) ∈ ({1}ᶜ : Set ℂ) by norm_num) ?_ hs
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    rw [hFL z hz, hprod z hz]
  rw [hEq, hPdef, Finset.prod_eq_zero_iff] at hFs
  obtain ⟨i, -, hi⟩ := hFs
  exact hGRH (N i) (χ i) s hs0 hs1 hi

/-! ### Corollaries: cyclotomic and quadratic fields -/

/-- **RH for the Dedekind zeta function of `ℚ(ζₙ)`**, assuming GRH for Dirichlet L-functions:
for any number field `L` that is an `n`-th cyclotomic extension of `ℚ`. -/
theorem cyclotomic_RH (hGRH : DirichletLZerosOnLine) (n : ℕ) [NeZero n]
    (L : Type) [Field L] [NumberField L] [IsCyclotomicExtension {n} ℚ L]
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F {1}ᶜ)
    (hFL : ∀ s : ℂ, 1 < s.re → F s = dedekindZeta L s)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) (hFs : F s = 0) : s.re = 1 / 2 := by
  have : IsGalois ℚ L := IsCyclotomicExtension.isGalois {n} ℚ L
  have hab : ∀ a b : Gal(L/ℚ), a * b = b * a := fun a b ↦ by
    let e := IsCyclotomicExtension.autEquivPow L
      (Polynomial.cyclotomic.irreducible_rat (Nat.pos_of_ne_zero (NeZero.ne n)))
    exact e.injective (by rw [map_mul, map_mul, mul_comm])
  exact dedekindZeta_RH_of_abelian L hGRH hab F hF hFL hs0 hs1 hFs

/-- **RH for the Dedekind zeta function of any quadratic field**, assuming GRH for Dirichlet
L-functions. -/
theorem quadratic_RH (hGRH : DirichletLZerosOnLine)
    (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
    (F : ℂ → ℂ) (hF : DifferentiableOn ℂ F {1}ᶜ)
    (hFL : ∀ s : ℂ, 1 < s.re → F s = dedekindZeta K s)
    {s : ℂ} (hs0 : 0 < s.re) (hs1 : s.re < 1) (hFs : F s = 0) : s.re = 1 / 2 := by
  have hcard : Nat.card Gal(K/ℚ) = 2 := by
    rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two]
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have : IsCyclic Gal(K/ℚ) := isCyclic_of_prime_card hcard
  have hab : ∀ a b : Gal(K/ℚ), a * b = b * a := fun a b ↦
    (IsCyclic.commGroup (α := Gal(K/ℚ))).mul_comm a b
  exact dedekindZeta_RH_of_abelian _ hGRH hab F hF hFL hs0 hs1 hFs

end GRHMiller

