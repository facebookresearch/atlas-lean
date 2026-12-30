/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.PublicKey.Assumptions
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Logic.Function.Iterate
public import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Order.Floor.Div
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Int.ModEq
import Mathlib.Dynamics.PeriodicPts.Defs
import MathlibExt.Probability.ProbabilityMassFunction.Expectation

/-!
# Pollard's rho with Floyd cycle detection

Operation counts and factor extraction for one attempt, with expected bounds under
an explicit random-map model.
-/

@[expose] public section

namespace Cslib.Crypto.PollardRho

open Cslib.Crypto.PublicKey.Assumptions
open Cslib.Crypto.PublicKey.RSA

noncomputable section

/-- Polynomial iteration on the canonical representatives modulo `N`. -/
def step (f : Polynomial ℤ) (N a : ℕ) : ℕ :=
  (f.eval (a : ℤ) % (N : ℤ)).toNat

/-- The orbit of `step f N` from `seed % N`: its `i`-th term is `step f N` applied `i` times to
`seed % N`. -/
def orbit (f : Polynomial ℤ) (N seed i : ℕ) : ℕ :=
  (step f N)^[i] (seed % N)

/-- Slow value, fast value, last gcd, evaluation count, and gcd count after `i` steps.
The initial state performs no comparison. -/
def floydRun (f : Polynomial ℤ) (N seed : ℕ) : ℕ → ℕ × ℕ × ℕ × ℕ × ℕ
  | 0 => (seed % N, seed % N, 0, 0, 0)
  | i + 1 =>
    let (a, b, _, evaluations, gcds) := floydRun f N seed i
    let a' := step f N a
    let b' := step f N (step f N b)
    (a', b', Int.gcd ((b' : ℤ) - (a' : ℤ)) N, evaluations + 3, gcds + 1)

/-- The least index `j` with `x j = x i` for some `i < j` (`0` when no value repeats). -/
def firstRepeat (x : ℕ → ℕ) : ℕ :=
  sInf {j | ∃ i < j, x i = x j}

/-- The earlier occurrence of the first repeated value. -/
def cycleStart (x : ℕ → ℕ) : ℕ :=
  sInf {i | i < firstRepeat x ∧ x i = x (firstRepeat x)}

/-- First positive comparison at which Floyd's two iterates meet. -/
def meetingIndex (x : ℕ → ℕ) : ℕ :=
  sInf {i | 0 < i ∧ x i = x (2 * i)}

/-- The integer difference `x (2 * i) - x i` used by the gcd, computed in `ℤ` to avoid truncated
natural subtraction. -/
def difference (x : ℕ → ℕ) (i : ℕ) : ℤ :=
  (x (2 * i) : ℤ) - (x i : ℤ)

/-- First positive step with a gcd greater than one, including a failed gcd equal to `N`. -/
def factorIndex (N : ℕ) (x : ℕ → ℕ) : ℕ :=
  sInf {i | 0 < i ∧ 1 < Int.gcd (difference x i) N}

/-- Output of one rho attempt: `(d, N / d)` with `d = gcd(x (2 * j) - x j, N)` at
`j = factorIndex N x`; a simultaneous collision gives `d = N`, hence `(N, 1)`. -/
def factorOutput (N : ℕ) (x : ℕ → ℕ) : ℕ × ℕ :=
  let d := Int.gcd (difference x (factorIndex N x)) N
  (d, N / d)

/-- Expectation under uniformly distributed coins of a nonempty finite type. -/
def uniformMean (S : Type*) [Fintype S] (a : S → ℝ) : ℝ :=
  (∑ s, a s) / Fintype.card S

/-- Sample one function uniformly, then reuse it throughout the orbit from the fixed seed. -/
def randomMapLaw (p : ℕ) (seed : Fin p) : PMF (ℕ → ℕ) :=
  letI : Nonempty (Fin p → Fin p) := ⟨id⟩
  (Cslib.Probability.PMF.uniformOfFintype (Fin p → Fin p)).map
    fun g i => (g^[i] seed).val

private theorem before_repeat {x : ℕ → ℕ} {i j : ℕ} (hi : i < firstRepeat x)
    (hj : j < firstRepeat x) (he : x i = x j) : i = j := by
  rcases lt_trichotomy i j with h | h | h
  · exact (Nat.notMem_of_lt_sInf hj ⟨i, h, he⟩).elim
  · exact h
  · exact (Nat.notMem_of_lt_sInf hi ⟨j, h, he.symm⟩).elim

private theorem repeat_spec {p : ℕ} {x : ℕ → ℕ} (hx : ∀ i, x i < p) :
    cycleStart x < firstRepeat x ∧ x (cycleStart x) = x (firstRepeat x) ∧
      firstRepeat x ≤ p := by
  obtain ⟨i, j, hne, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (p + 1) => (⟨x i, hx i⟩ : Fin p)) (by simp)
  have he' : x i = x j := congrArg Fin.val he
  obtain ⟨k, hk, hr⟩ : ∃ k ≤ p, ∃ a < k, x a = x k := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨j, by omega, i, h, he'⟩
    · exact ⟨i, by omega, j, h, he'.symm⟩
  have hmem : ∃ a < firstRepeat x, x a = x (firstRepeat x) :=
    Nat.sInf_mem (s := {b | ∃ a < b, x a = x b}) ⟨k, hr⟩
  have hμ : cycleStart x < firstRepeat x ∧ x (cycleStart x) = x (firstRepeat x) :=
    Nat.sInf_mem (s := {a | a < firstRepeat x ∧ x a = x (firstRepeat x)}) hmem
  exact ⟨hμ.1, hμ.2, (Nat.sInf_le (s := {b | ∃ a < b, x a = x b}) hr).trans hk⟩

-- Reduce both indices to the initial segment on which the values are distinct.
private theorem meeting_iff {x g : ℕ → ℕ} (hs : ∀ i, x (i + 1) = g (x i))
    {μ d : ℕ} (hd : 0 < d) (hr : firstRepeat x = μ + d) (he : x μ = x (μ + d))
    (i : ℕ) : (0 < i ∧ x i = x (2 * i)) ↔ 0 < i ∧ μ ≤ i ∧ d ∣ i := by
  have iter (k : ℕ) : g^[k] (x μ) = x (μ + k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, ← Nat.add_assoc, hs]
  have hper : Function.IsPeriodicPt g d (x μ) := (iter d).trans he.symm
  have red (k : ℕ) : x (μ + k % d) = x (μ + k) := by
    rw [← iter, ← iter, hper.iterate_mod_apply]
  have bound (k : ℕ) : μ + k % d < firstRepeat x := by
    rw [hr]; exact Nat.add_lt_add_left (Nat.mod_lt k hd) μ
  constructor
  · rintro ⟨hi, h⟩
    have h2 : firstRepeat x ≤ 2 * i := Nat.sInf_le ⟨i, by omega, h⟩
    have hm : μ ≤ i := by
      by_contra! hlt
      have e := red (2 * i - μ)
      rw [Nat.add_sub_of_le (by omega : μ ≤ 2 * i)] at e
      have := before_repeat (by omega : i < firstRepeat x) (bound _) (h.trans e.symm)
      omega
    refine ⟨hi, hm, (Nat.left_modEq_add_iff (a := i - μ)).mp ?_⟩
    have h' : x (μ + (i - μ) % d) = x (μ + (i - μ + i) % d) := by
      rw [red, red, ← Nat.add_assoc, Nat.add_sub_of_le hm, ← two_mul, h]
    exact Nat.add_left_cancel (before_repeat (bound _) (bound _) h')
  · rintro ⟨hi, hm, hdiv⟩
    have heq : (i - μ) % d = (i - μ + i) % d := Nat.left_modEq_add_iff.mpr hdiv
    have h := congrArg (fun k => x (μ + k)) heq
    change x (μ + (i - μ) % d) = x (μ + (i - μ + i) % d) at h
    rw [red, red, ← Nat.add_assoc, Nat.add_sub_of_le hm, ← two_mul] at h
    exact ⟨hi, h⟩

private theorem meeting_spec {x : ℕ → ℕ} {μ d : ℕ} (hd : 0 < d)
    (h : ∀ i, (0 < i ∧ x i = x (2 * i)) ↔ 0 < i ∧ μ ≤ i ∧ d ∣ i) :
    0 < meetingIndex x ∧ x (meetingIndex x) = x (2 * meetingIndex x) ∧
      meetingIndex x = d * ((max μ 1 + d - 1) / d) ∧ meetingIndex x ≤ μ + d := by
  let q := (max μ 1 + d - 1) / d
  have hq (k : ℕ) : q ≤ k ↔ max μ 1 ≤ d * k := ceilDiv_le_iff_le_mul hd
  have hle := (hq q).mp le_rfl
  have hm := (h (d * q)).mpr ⟨by omega, by omega, dvd_mul_right _ _⟩
  have ht : 0 < meetingIndex x ∧ x (meetingIndex x) = x (2 * meetingIndex x) :=
    Nat.sInf_mem (s := {i | 0 < i ∧ x i = x (2 * i)}) ⟨_, hm⟩
  have hmin : meetingIndex x ≤ d * q := Nat.sInf_le hm
  obtain ⟨ht', hμ, k, hk⟩ := (h _).mp ht
  have hqk : q ≤ k := (hq k).mpr (by omega)
  refine ⟨ht.1, ht.2, le_antisymm hmin (hk.symm ▸ Nat.mul_le_mul_left d hqk), ?_⟩
  exact hmin.trans ((Nat.mul_div_le _ _).trans (by omega))

private theorem step_mod {N p : ℕ} (hN : 0 < N) (hpdiv : p ∣ N) (f : Polynomial ℤ)
    (a : ℕ) : step f N a % p = step f N (a % p) % p := by
  have hd := Int.natCast_dvd_natCast.mpr hpdiv
  have h : a ≡ a % p [MOD p] := (Nat.mod_modEq _ _).symm
  have e := Int.modEq_iff_dvd.mpr ((Nat.modEq_iff_dvd.mp h).trans
    (Polynomial.sub_dvd_eval_sub _ _ f))
  apply (Nat.cast_injective (R := ℤ))
  unfold step
  have cast (v : ℤ) : ((v % N).toNat : ℤ) = v % N :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  rw [Int.natCast_mod, Int.natCast_mod, cast, cast,
    Int.emod_emod_of_dvd _ hd, Int.emod_emod_of_dvd _ hd]
  exact e

private theorem run_spec (f : Polynomial ℤ) (N a i : ℕ) (hi : 0 < i) :
    floydRun f N a i = (orbit f N a i, orbit f N a (2 * i),
      Int.gcd (difference (orbit f N a) i) N, 3 * i, i) := by
  induction i with
  | zero => omega
  | succ i ih =>
    cases i with
    | zero => rfl
    | succ k =>
      rw [floydRun, ih (by omega)]
      simp only [difference, orbit, Nat.mul_succ, Function.iterate_succ_apply']

private theorem factor_iff {N : ℕ} {u : ℤ} (hN : 1 < N) (h : 1 < Int.gcd u N) :
    IsFactorization N (Int.gcd u N, N / Int.gcd u N) ↔ ¬ (N : ℤ) ∣ u := by
  have hd := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right u N)
  have he := Nat.mul_div_cancel' hd
  constructor
  · intro hf hu
    have eq := Nat.dvd_antisymm hd (Int.dvd_gcd hu (dvd_refl _))
    have hq : 1 < N / Int.gcd u N := hf.2.2
    rw [eq, Nat.div_self (by omega)] at hq
    omega
  · intro hu
    refine ⟨he, h, ?_⟩
    change 1 < N / Int.gcd u N
    by_contra! hq
    have hne : N / Int.gcd u N ≠ 0 := fun hz => by rw [hz, mul_zero] at he; omega
    rw [le_antisymm hq (Nat.pos_of_ne_zero hne), mul_one] at he
    exact hu (he ▸ Int.gcd_dvd_left u N)

-- A full collision at an earlier stopping step would already be a meeting modulo p.
private theorem stop_spec {N p : ℕ} {x : ℕ → ℕ} (hN : 1 < N) (hpdiv : p ∣ N)
    {t : ℕ} (ht : 0 < t) (hmin : t = meetingIndex (fun i => x i % p))
    (hg : 1 < Int.gcd (difference x t) N) :
    0 < factorIndex N x ∧ factorIndex N x ≤ t ∧
      (¬ (N : ℤ) ∣ difference x t → IsFactorization N (factorOutput N x)) := by
  let j := factorIndex N x
  have hj : 0 < j ∧ 1 < Int.gcd (difference x j) N :=
    Nat.sInf_mem (s := {i | 0 < i ∧ 1 < Int.gcd (difference x i) N}) ⟨t, ht, hg⟩
  have hle : j ≤ t := Nat.sInf_le ⟨ht, hg⟩
  refine ⟨hj.1, hle, fun h => (factor_iff hN hj.2).mpr ?_⟩
  intro hjN
  have hm : x j ≡ x (2 * j) [MOD p] := (Nat.modEq_iff_dvd.mpr hjN).of_dvd hpdiv
  have htj : t ≤ j := hmin.trans_le (Nat.sInf_le ⟨hj.1, hm⟩)
  exact h ((le_antisymm hle htj : j = t) ▸ hjN)

private def walk {p : ℕ} (z : Fin p) (g : Fin p → Fin p) (i : ℕ) : ℕ := (g^[i] z).val

-- Redirect the edge at time k to the vertex at time i. The new first repeat
-- recovers both marks, and recording the old target makes the edit reversible.
private theorem redirect {p : ℕ} (z : Fin p) (g : Fin p → Fin p) {i k : ℕ}
    (hi : i ≤ k) (hk : k < firstRepeat (walk z g)) :
    let h := Function.update g (g^[k] z) (g^[i] z)
    firstRepeat (walk z h) = k + 1 ∧ cycleStart (walk z h) = i ∧
      Function.update h (h^[k] z) (g (g^[k] z)) = g := by
  intro h
  have same (j : ℕ) (hj : j ≤ k) : h^[j] z = g^[j] z := by
    induction j with
    | zero => rfl
    | succ j ih =>
      have hne : g^[j] z ≠ g^[k] z := by
        intro he
        have := before_repeat (lt_of_le_of_lt (by omega : j ≤ k) hk) hk (congrArg Fin.val he)
        omega
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply' g, ih (by omega)]
      exact Function.update_of_ne hne _ _
  have inj {a b : ℕ} (ha : a ≤ k) (hb : b ≤ k) (he : walk z h a = walk z h b) : a = b := by
    apply before_repeat (lt_of_le_of_lt ha hk) (lt_of_le_of_lt hb hk)
    simpa only [walk, same a ha, same b hb] using he
  have loop : walk z h i = walk z h (k + 1) := by
    unfold walk
    rw [same i hi, Function.iterate_succ_apply', same k le_rfl]
    simp [h]
  obtain ⟨hlt, he, _⟩ := repeat_spec (x := walk z h) (p := p) (fun j => (h^[j] z).isLt)
  have hr : firstRepeat (walk z h) = k + 1 := by
    refine le_antisymm (Nat.sInf_le ⟨i, by omega, loop⟩) ?_
    by_contra! hl
    exact (ne_of_lt hlt) (inj (by omega) (by omega) he)
  rw [hr] at he hlt
  refine ⟨hr, inj (by omega) hi (he.trans loop.symm), ?_⟩
  rw [same k le_rfl]
  exact (Function.update_idem _ _ _).trans (Function.update_eq_self _ _)

-- Count ordered pairs of marked indices in the distinct prefix. Besides the
-- modified map and the old target, just one bit records the order of the marks.
private theorem repeat_second_moment {p : ℕ} (z : Fin p) :
    ∑ g : Fin p → Fin p, firstRepeat (walk z g) ^ 2 ≤
      Fintype.card (Fin p → Fin p) * (p * 2) := by
  let r := fun g => firstRepeat (walk z g)
  let code (g : Fin p → Fin p) (a b : ℕ) :=
    let v := g^[max a b] z
    (Function.update g v (g^[min a b] z), g v, decide (a ≤ b))
  let readMarks (c : (Fin p → Fin p) × Fin p × Bool) :=
    let k := firstRepeat (walk z c.1) - 1
    let i := cycleStart (walk z c.1)
    (Function.update c.1 (c.1^[k] z) c.2.1, if c.2.2 then (i, k) else (k, i))
  have recover (g : Fin p → Fin p) (a b : Fin (r g)) :
      readMarks (code g a b) = (g, (a.val, b.val)) := by
    have hk : max a.val b.val < firstRepeat (walk z g) := max_lt a.isLt b.isLt
    obtain ⟨hr, hi, hg⟩ := redirect z g (min_le_max ..) hk
    dsimp only [readMarks, code]
    rw [hr, Nat.add_sub_cancel, hi, hg]
    by_cases hab : a.val ≤ b.val
    · simp [hab]
    · have hba := le_of_not_ge hab
      simp [hab, min_eq_right hba, max_eq_left hba]
  let encode (x : Σ g, Fin (r g) × Fin (r g)) := code x.1 x.2.1 x.2.2
  have hinj : Function.Injective encode := by
    rintro ⟨g, a, b⟩ ⟨h, i, j⟩ he
    have e := (recover g a b).symm.trans ((congrArg readMarks he).trans (recover h i j))
    obtain ⟨rfl, hab⟩ := Prod.mk.inj e
    obtain ⟨ha, hb⟩ := Prod.mk.inj hab
    rw [Fin.ext ha, Fin.ext hb]
  simpa only [Fintype.card_sigma, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
    r, sq] using Fintype.card_le_of_injective encode hinj

open scoped ENNReal

private theorem mean_repeat {S : Type} [Fintype S] [Nonempty S] (y : S → ℕ → ℕ) :
    uniformMean S (fun s => firstRepeat (y s)) =
      (((Cslib.Probability.PMF.uniformOfFintype S).map y).expectENN
        (fun x => (firstRepeat x : ℝ≥0∞))).toReal := by
  rw [PMF.expectENN_map, PMF.expectENN_eq_sum]
  simp only [Function.comp_apply, Cslib.Probability.PMF.uniformOfFintype_apply,
    ← Finset.mul_sum, ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast,
    ← Nat.cast_sum, uniformMean, div_eq_inv_mul]

private theorem random_bound {p : ℕ} (z : Fin p) :
    uniformMean (Fin p → Fin p) (fun g => firstRepeat (walk z g)) ≤
      Real.sqrt 2 * Real.sqrt p := by
  let G := Fin p → Fin p
  let : Nonempty G := ⟨id⟩
  let r (g : G) : ℝ := firstRepeat (walk z g)
  have hc : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have h2 : (∑ g : G, r g ^ 2) ≤ (Fintype.card G : ℝ) * (p * 2) := by
    unfold r
    exact_mod_cast repeat_second_moment z
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ r (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hcs
  apply (div_le_iff₀ hc).mpr
  apply le_of_sq_le_sq _ (by positivity)
  calc
    (∑ g : G, r g) ^ 2 ≤ _ := hcs
    _ ≤ (Fintype.card G : ℝ) * (p * 2) * Fintype.card G :=
      mul_le_mul_of_nonneg_right h2 hc.le
    _ = (Real.sqrt 2 * Real.sqrt p * Fintype.card G) ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
      ring

private theorem mean_mono {S : Type} [Fintype S] {a b : S → ℕ} (h : ∀ s, a s ≤ b s) :
    uniformMean S (fun s => a s) ≤ uniformMean S (fun s => b s) :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => Nat.cast_le.mpr (h s))
    (Nat.cast_nonneg _)

-- Keep the wanted binder names `hN`, `hp`, `hpdiv` and `hpN`. The proof uses all four,
-- but the rest of the quantified statement does not refer to them.
set_option linter.unusedVariables false in
/-- **Pollard's rho with Floyd cycle detection.** For composite `N` and a prime divisor `p`,
the orbit modulo `p` has preperiod `μ` and cycle length `λ`. Its first positive Floyd meeting
is the least positive multiple of `λ` at least `μ`, at most `μ + λ`. Every Floyd step uses
three polynomial evaluations and one gcd. At a meeting the gcd is divisible by `p`; it is a
proper factor exactly when the difference is not divisible by all of `N`. Noncollision modulo
`N / p` is sufficient even for repeated prime factors, and is equivalent when `p` and `N / p`
are coprime. An attempt stops at the first gcd greater than one, possibly before this meeting.

The random-map model is equality of orbit laws with one uniformly sampled function on `Fin p`,
reused from a fixed seed. It is an explicit hypothesis on polynomial/seed pairs determined by
a coin sampled uniformly from a finite nonempty set, not an assertion about every fixed
polynomial. There is an absolute constant bounding the expected `μ + λ`, meeting index, and
attempt length by `C * sqrt p`. For `p ≤ sqrt N`, the attempt uses expected `O(N^(1/4))`
Floyd steps. If `N` does not divide the difference at the first meeting modulo `p`, the attempt
returns a proper factor. If this condition holds for every coin, the existing RSA factoring
experiment for any key with this modulus succeeds with probability one. Counts exclude bit
complexity and any cost of choosing the polynomial or restarting a failed attempt.

Sources: J. M. Pollard, "A Monte Carlo Method for Factorization", BIT Numerical Mathematics
15(3), 1975, pp. 331–334; D. E. Knuth, *The Art of Computer Programming*, Volume 2:
*Seminumerical Algorithms*, 3rd edition, Addison-Wesley, 1997, Section 4.5.4. -/
theorem pollardRhoFloyd :
    ∃ C : ℝ, 0 < C ∧
      ∀ (N p : ℕ) (hN : 1 < N) (hp : p.Prime) (hpdiv : p ∣ N) (hpN : p < N)
        (S : Type) [Fintype S] [Nonempty S] (f : S → Polynomial ℤ) (seed : S → ℕ),
      let x := fun s => orbit (f s) N (seed s)
      let y := fun s i => x s i % p
      let μ := fun s => cycleStart (y s)
      let period := fun s => firstRepeat (y s) - μ s
      let t := fun s => meetingIndex (y s)
      let j := fun s => factorIndex N (x s)
      let A := fun n s => factorOutput n (orbit (f s) n (seed s))
      (∀ s,
        0 < period s ∧ firstRepeat (y s) = μ s + period s ∧ μ s + period s ≤ p ∧
        (∀ i, (0 < i ∧ y s i = y s (2 * i)) ↔
          (0 < i ∧ μ s ≤ i ∧ period s ∣ i)) ∧
        0 < t s ∧ t s = period s * ((max (μ s) 1 + period s - 1) / period s) ∧
        t s ≤ μ s + period s ∧
        (∀ i, 0 < i →
          floydRun (f s) N (seed s) i =
            (x s i, x s (2 * i), Int.gcd (difference (x s) i) N, 3 * i, i)) ∧
        p ∣ Int.gcd (difference (x s) (t s)) N ∧
        (IsFactorization N
            (Int.gcd (difference (x s) (t s)) N,
              N / Int.gcd (difference (x s) (t s)) N) ↔
          ¬ (N : ℤ) ∣ difference (x s) (t s)) ∧
        (x s (2 * t s) % (N / p) ≠ x s (t s) % (N / p) →
          IsFactorization N (A N s)) ∧
        (p.Coprime (N / p) →
          ((¬ (N : ℤ) ∣ difference (x s) (t s)) ↔
            x s (2 * t s) % (N / p) ≠ x s (t s) % (N / p))) ∧
        0 < j s ∧ j s ≤ t s ∧
        ((¬ (N : ℤ) ∣ difference (x s) (t s)) → IsFactorization N (A N s))) ∧
      ((∀ s, ¬ (N : ℤ) ∣ difference (x s) (t s)) →
        ∀ (key : Key), key.n = N → factorGame (PMF.pure key) A = PMF.pure true) ∧
      (∀ (z : Fin p),
        (Cslib.Probability.PMF.uniformOfFintype S).map y = randomMapLaw p z →
        uniformMean S (fun s => (μ s + period s : ℕ)) ≤ C * Real.sqrt p ∧
        uniformMean S (fun s => t s) ≤ C * Real.sqrt p ∧
        uniformMean S (fun s => j s) ≤ C * Real.sqrt p ∧
        ((p : ℝ) ≤ Real.sqrt N →
          uniformMean S (fun s => j s) ≤ C * Real.sqrt (Real.sqrt N) ∧
          uniformMean S (fun s => (3 * j s : ℕ)) ≤
            3 * C * Real.sqrt (Real.sqrt N))) := by
  refine ⟨Real.sqrt 2, by positivity, ?_⟩
  intro N p hN hp hpdiv hpN S instS neS f seed x y μ period t j A
  refine (and_iff_left_of_imp ?_).mpr ?_
  swap
  · intro s
    obtain ⟨hlt, he, hbound⟩ := repeat_spec (x := y s) (fun i => Nat.mod_lt _ hp.pos)
    have hd : 0 < period s := Nat.sub_pos_of_lt hlt
    have hr : firstRepeat (y s) = μ s + period s := (Nat.add_sub_of_le hlt.le).symm
    have hs (i : ℕ) : y s (i + 1) = step (f s) N (y s i) % p := by
      change orbit (f s) N (seed s) (i + 1) % p = _
      rw [orbit, Function.iterate_succ_apply']
      exact step_mod (hp.pos.trans hpN) hpdiv _ _
    have hm := meeting_iff (g := fun a => step (f s) N a % p) hs hd hr
      (he.trans (congrArg (y s) hr))
    obtain ⟨ht, hmeet, hform, hle⟩ := meeting_spec hd hm
    have hmod : x s (t s) ≡ x s (2 * t s) [MOD p] := hmeet
    have hdvd : p ∣ Int.gcd (difference (x s) (t s)) N :=
      Int.dvd_gcd (Nat.modEq_iff_dvd.mp hmod) (Int.natCast_dvd_natCast.mpr hpdiv)
    have hg : 1 < Int.gcd (difference (x s) (t s)) N := by
      have hdiv := Int.natCast_dvd_natCast.mp (Int.gcd_dvd_right (difference (x s) (t s)) N)
      exact hp.one_lt.trans_le (Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hdiv (by omega)) hdvd)
    have hstop := stop_spec (x := x s) hN hpdiv ht rfl hg
    have hnc (hn : x s (2 * t s) % (N / p) ≠ x s (t s) % (N / p)) :
        ¬ (N : ℤ) ∣ difference (x s) (t s) := by
      intro h
      exact hn ((Nat.modEq_iff_dvd.mpr h).of_dvd (Nat.div_dvd_of_dvd hpdiv)).symm
    refine ⟨hd, hr, hr.symm.trans_le hbound, hm, ht, hform, hle, run_spec _ _ _, hdvd,
      factor_iff hN hg, fun h => hstop.2.2 (hnc h), fun hc => ⟨?_, hnc⟩, hstop⟩
    intro hn heq
    have h := (Nat.modEq_and_modEq_iff_modEq_mul hc).mp ⟨hmod, heq.symm⟩
    rw [Nat.mul_div_cancel' hpdiv] at h
    exact hn (Nat.modEq_iff_dvd.mp h)
  intro det
  have consequences (s : S) : j s ≤ t s ∧ t s ≤ firstRepeat (y s) ∧
      (¬ (N : ℤ) ∣ difference (x s) (t s) → IsFactorization N (A N s)) := by
    obtain ⟨_, hr, _, _, _, _, hle, _, _, _, _, _, _, hj, hf⟩ := det s
    exact ⟨hj, hle.trans_eq hr.symm, hf⟩
  constructor
  · intro success key hn
    have win (s : S) : IsFactorization N (A N s) := (consequences s).2.2 (success s)
    rw [factorGame, PMF.pure_bind, hn]
    simp only [win, decide_true]
    exact PMF.map_const _ _
  · intro z law
    let : Nonempty (Fin p → Fin p) := ⟨id⟩
    have hr : uniformMean S (fun s => firstRepeat (y s)) ≤ Real.sqrt 2 * Real.sqrt p := by
      rw [mean_repeat, law]
      exact (mean_repeat (walk z)).symm.trans_le (random_bound z)
    have hsum (s : S) : μ s + period s = firstRepeat (y s) := (det s).2.1.symm
    have ht := (mean_mono (a := t) (b := fun s => firstRepeat (y s))
      fun s => (consequences s).2.1).trans hr
    have hj := (mean_mono (a := j) (b := t) fun s => (consequences s).1).trans ht
    refine ⟨by simpa only [hsum] using hr, ht, hj, fun h => ?_⟩
    have hroot := hj.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (by positivity))
    refine ⟨hroot, ?_⟩
    rw [mul_assoc]
    convert mul_le_mul_of_nonneg_left hroot (by norm_num : (0 : ℝ) ≤ 3) using 1
    simp only [uniformMean, Nat.cast_mul, Nat.cast_ofNat, ← Finset.mul_sum, mul_div_assoc]

end

end Cslib.Crypto.PollardRho

end
