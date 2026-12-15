-- MODIFIED 2026-12-14 (Apache-2.0 section 4(b)): changed to build on Lean v4.37.0-rc1 / Mathlib 31ce06ea; see NOTICE.
import GRHMiller.Explicit
import GRHMiller.Bach.Miller

/-!
# An executable deterministic Miller primality test, proved correct from GRH

`millerPrime n : Bool` is ordinary executable code (binary modular exponentiation, no `ZMod`, no
`noncomputable`). `millerPrime_iff` proves `millerPrime n = true ↔ n.Prime` for **every** `n`,
assuming `DirichletLZerosOnLine` (GRH for Dirichlet L-functions only); `Unconditional/Unconditional.lean`
discharges that hypothesis with Alpöge's `LFunction_eq_zero_re`.

* The cutoff is `bachCutoff n = 2 * (⌊7 (log₂ n + 1) / 10⌋ + 1)^2 ≥ 2 (log n)^2` (Bach's constant).
* If `n ≤ bachCutoff n` (only for small `n`) we use `Nat.minFac`.
* Otherwise `n` is prime iff it is odd and every base `1 ≤ a ≤ bachCutoff n` is coprime to `n` and
  is not a strong (Miller–Rabin) witness, by `Bach.exists_miller_witness_lt`.

This is a correctness theorem for a program, not a kernel proof of `Nat.Prime n` for a specific
large `n`: `#eval` runs compiled code. See `NOTES.md` for why a kernel-checked tactic built on
it is practical only for moderate sizes.
-/

namespace GRHMiller

/-- `b ^ e % n` by binary exponentiation; `k` is fuel (`e < 2 ^ k` suffices). -/
def powModFuel (n : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 1 % n
  | k + 1, b, e =>
    if e = 0 then 1 % n else
      let r := powModFuel n k (b * b % n) (e / 2)
      if e % 2 = 1 then b * r % n else r

/-- `b ^ e % n`. -/
def powMod (n b e : ℕ) : ℕ := powModFuel n (Nat.log2 e + 1) b e

theorem powModFuel_eq (n : ℕ) : ∀ k b e, e < 2 ^ k → powModFuel n k b e = b ^ e % n := by
  intro k
  induction k with
  | zero => intro b e he; simp at he; subst he; simp [powModFuel]
  | succ k ih =>
    intro b e he
    unfold powModFuel
    by_cases h0 : e = 0
    · subst h0; simp
    simp only [h0, if_false]
    have he2 : e / 2 < 2 ^ k := by
      rw [pow_succ] at he; omega
    rw [ih _ _ he2]
    have hsq : (b * b % n) ^ (e / 2) % n = b ^ (2 * (e / 2)) % n := by
      rw [← Nat.pow_mod, pow_mul, sq]
    rw [hsq]
    by_cases h1 : e % 2 = 1
    · simp only [h1, if_true]
      have he' : e = 2 * (e / 2) + 1 := by omega
      rw [Nat.mul_mod_mod]
      conv_rhs => rw [he', pow_succ, mul_comm]
    · simp only [h1, if_false]
      congr 1; congr 1; omega

theorem powMod_eq (n b e : ℕ) : powMod n b e = b ^ e % n :=
  powModFuel_eq n _ b e Nat.lt_log2_self

/-- Executable `millerS`: the 2-adic valuation of `n - 1`. -/
def millerSc (n : ℕ) : ℕ := padicValNat 2 (n - 1)

theorem millerSc_eq (n : ℕ) : millerSc n = millerS n := by
  unfold millerSc millerS; rw [Nat.factorization_def _ Nat.prime_two]; exact Nat.padicValNat_def

/-- Executable `millerD`. -/
def millerDc (n : ℕ) : ℕ := (n - 1) / 2 ^ millerSc n

theorem millerDc_eq (n : ℕ) : millerDc n = millerD n := by
  unfold millerDc millerD; rw [millerSc_eq]

/-- `chainOk n x k`: none of `x, x², x⁴, …, x^(2^(k-1))` (mod `n`) equals `n - 1`. -/
def chainOk (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => true
  | x, k + 1 => (x != n - 1) && chainOk n (x * x % n) k

theorem chainOk_iff (n : ℕ) : ∀ k x, x < n →
    (chainOk n x k = true ↔ ∀ r < k, x ^ (2 ^ r) % n ≠ n - 1) := by
  intro k
  induction k with
  | zero => intro x _; simp [chainOk]
  | succ k ih =>
    intro x hx
    have hn : 0 < n := by omega
    simp only [chainOk, Bool.and_eq_true, bne_iff_ne, ne_eq]
    rw [ih _ (Nat.mod_lt _ hn)]
    have hstep : ∀ r, (x * x % n) ^ (2 ^ r) % n = x ^ (2 ^ (r + 1)) % n := by
      intro r; rw [← Nat.pow_mod, pow_succ, mul_comm (2 ^ r) 2, pow_mul, sq]
    constructor
    · rintro ⟨h0, h⟩ r hr
      rcases r with _ | r
      · simpa [Nat.mod_eq_of_lt hx] using h0
      · rw [← hstep]; exact h r (by omega)
    · intro h
      refine ⟨?_, fun r hr ↦ ?_⟩
      · simpa [Nat.mod_eq_of_lt hx] using h 0 (by omega)
      · rw [hstep]; exact h (r + 1) (by omega)

/-- Executable strong-witness check. -/
def isWitnessB (n a : ℕ) : Bool :=
  let x := powMod n a (millerDc n)
  (x != 1 % n) && chainOk n x (millerSc n)

theorem natCast_neg_one_eq (n : ℕ) (hn : 0 < n) : (((n - 1 : ℕ) : ZMod n)) = -1 := by
  rw [Nat.cast_sub (by omega), ZMod.natCast_self]; simp

theorem isWitnessB_iff {n : ℕ} (hn : 1 < n) (a : ℕ) : isWitnessB n a = true ↔ IsMillerWitness n a := by
  have hn0 : 0 < n := by omega
  unfold isWitnessB IsMillerWitness
  simp only [Bool.and_eq_true, bne_iff_ne, ne_eq]
  rw [chainOk_iff n _ _ (by rw [powMod_eq]; exact Nat.mod_lt _ hn0), powMod_eq, millerDc_eq,
    millerSc_eq]
  have key : ∀ m : ℕ, ((a : ZMod n) ^ m = 1 ↔ a ^ m % n = 1 % n) := by
    intro m; rw [← Nat.cast_pow, ← Nat.cast_one, ZMod.natCast_eq_natCast_iff']
  have keyneg : ∀ m : ℕ, ((a : ZMod n) ^ m = -1 ↔ a ^ m % n = n - 1) := by
    intro m
    rw [← Nat.cast_pow, ← natCast_neg_one_eq n hn0, ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt (show n - 1 < n by omega)]
  rw [key]
  refine and_congr Iff.rfl (forall_congr' fun r ↦ forall_congr' fun _ ↦ ?_)
  rw [keyneg, ← Nat.pow_mod, ← pow_mul, mul_comm]

/-- **Computable integer cutoff** dominating Bach's bound `2 (log n)²`. -/
def bachCutoff (n : ℕ) : ℕ := 2 * ((7 * (Nat.log 2 n + 1)) / 10 + 1) ^ 2

theorem bach_bound_le_bachCutoff {n : ℕ} (hn : 1 ≤ n) :
    2 * Real.log n ^ 2 ≤ (bachCutoff n : ℝ) := by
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
  have hkey : Real.log n ≤ (k : ℝ) + 1 := by nlinarith
  have hsq : Real.log n ^ 2 ≤ ((k : ℝ) + 1) ^ 2 := pow_le_pow_left₀ hlog0 hkey 2
  simp only [bachCutoff]
  push_cast
  linarith

/-- **Executable deterministic primality test** (correct under GRH for Dirichlet L-functions,
hence unconditionally by Alpöge: see `Unconditional.lean`), with Bach's constant. -/
def millerPrime (n : ℕ) : Bool :=
  if n ≤ bachCutoff n then 2 ≤ n && n.minFac == n
  else n % 2 == 1 &&
    (List.range (bachCutoff n)).all fun i ↦ Nat.gcd (i + 1) n == 1 && !isWitnessB n (i + 1)

theorem millerPrime_iff (hGRH : DirichletLZerosOnLine) (n : ℕ) : millerPrime n = true ↔ n.Prime := by
  unfold millerPrime
  split_ifs with hsmall
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
    exact (Nat.prime_def_minFac).symm
  have hbig : bachCutoff n < n := by omega
  have h2 : 2 ≤ bachCutoff n := by
    unfold bachCutoff; have : 1 ≤ ((7 * (Nat.log 2 n + 1)) / 10 + 1) ^ 2 := Nat.one_le_pow _ _ (by omega)
    omega
  have h1 : 1 < n := by omega
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, List.mem_range, Bool.not_eq_true']
  constructor
  · rintro ⟨hodd2, hall⟩
    have hodd : Odd n := Nat.odd_iff.mpr hodd2
    by_contra hnp
    obtain ⟨a, ha0, han, hax, hw⟩ := Bach.exists_miller_witness_lt hGRH hodd h1 hnp
    have hale : a ≤ bachCutoff n := by
      have := hax.le.trans (bach_bound_le_bachCutoff (n := n) (by omega))
      exact_mod_cast this
    obtain ⟨-, hb⟩ := hall (a - 1) (by omega)
    rw [show a - 1 + 1 = a by omega] at hb
    exact absurd ((isWitnessB_iff h1 a).mpr hw) (by simp [hb])
  · intro hp
    have hodd : Odd n := hp.odd_of_ne_two (by omega)
    refine ⟨Nat.odd_iff.mp hodd, fun i hi ↦ ⟨?_, ?_⟩⟩
    · exact Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hp).mpr
        (fun hd => absurd (Nat.le_of_dvd (by omega) hd) (by omega)))
    · have : Fact n.Prime := ⟨hp⟩
      cases hb : isWitnessB n (i + 1)
      · rfl
      · have hw := (isWitnessB_iff h1 _).mp hb
        rw [isMillerWitness_iff] at hw
        exact absurd (isMillerLiar_of_prime (fun h0 => by
          rw [ZMod.natCast_eq_zero_iff] at h0
          exact absurd (Nat.le_of_dvd (by omega) h0) (by omega))) hw

end GRHMiller
