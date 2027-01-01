/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.Probability.MarkovChain.KilledOn

import MathlibExt.LinearAlgebra.Matrix.PerronFrobenius
import MathlibExt.Probability.FiniteMarkovChainConvergence
import MathlibExt.Probability.MarkovChain.AbsoluteSpectralGap
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Mixing from hitting half-mass sets

Source: Problems from the AIM Workshop on Algorithmic Convex Geometry (compiled by N. Goyal),
Problem 9 (Y. Peres), https://aimath.org/WWN/convexgeometry/convexgeometry.pdf. UnsolvedMath record
UM-20001296 (`AIM-CONVEX_GEOMETRY-0028`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

Chains are irreducible on a finite state space `Fin n`, with a stochastic matrix `P`, reversible
with respect to a probability vector `π` (detailed balance, so `π` is the stationary distribution),
and lazy in the paper's sense `P(x, x) ≥ 1/2`. The list measures mixing by `τ_TV(1/2)`, the least
`t` with `d_TV(P^t(x, ·), π) ≤ 1/2` for every start `x`. The target is stated in the notion of the
resolving theorem, Griffiths-Kang-Oliveira-Patel Theorem 1.9: the standard mixing time `t_mix`, the
least `t` with `|P^t(x, A) - π(A)| ≤ 1/4` for all `x` and `A`, i.e. `MathlibExt`'s `IsMixedAt P π t`
(total variation `tvDist` at most `1/4` from every start). The target asks for such a `t` with
`t ≤ c · T(1/2)`, which is `t_mix ≤ c · T(1/2)`; since a time at which every start is within `1/4`
is also within `1/2`, it is at least as strong as the list's `τ_TV(1/2) ≤ c · T(1/2)`. `T(1/2)` is
the maximum of `E_x[τ_A]` over states `x` and sets `A` with `π(A) ≥ 1/2`, where
`τ_A = min {s ≥ 0 | X_s ∈ A}`, computed as `∑_{t ≥ 0} P_x(τ_A > t)` in `[0, ∞]` with
`P_x(τ_A > t)` read off the chain killed on `A`. The list's remark quotes Aldous's bound with the
factor `μ(A)`; the question is the version restricted to sets of measure at least `1/2`.

## Proof

Write `k` for a time by which every set of mass at least one half has survival probability at
most `1/128` from every start. The tail sum gives such a `k` of order `T(1/2)`. For a centered
test function bounded by one, its average over `m = 256 (k + 1)` consecutive times has one-step
drift at most `2/m`. One of its two midrange level sets has mass at least one half. Stopping on
that set bounds the oscillation of the average, and its stationary mean is zero.

To recover a deterministic time, conjugate the reversible transition to a symmetric operator.
Laziness puts its eigenvalues in `[0,1]`. The scalar bound `(t+1) rᵗ (1-r) ≤ 1` bounds the
stationary mean absolute change of the test function from time `t` to `t+1` by `1/(t+1)`.
Over a window of length `m` starting at `64m`, at least half the stationary mass therefore sees
little total change. Until `k` steps into the window, its values on that set are close to the
window average. Stopping on this set gives the required bound from *every* starting state.
-/

@[expose] public section

namespace MathlibExt.Probability.HalfMassHittingTimeMixingAIMConvexGeometryProblem28Wanted

open MathlibExt.Probability.MarkovMixing
open scoped ENNReal

/-- The matrix `P` with every entry in a row or a column indexed by `A` replaced by `0`: the
transitions of the chain killed on entering `A`. -/
abbrev killedOn {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (A : Finset (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ := P.killedOn A

/-- `0` when `x ∈ A`, otherwise the row sum `∑ z, (killedOn P A ^ t) x z`, for an arbitrary real
matrix `P`. When `P` is a transition matrix this is `P_x(τ_A > t)` for the chain started at `x`,
where `τ_A = min {s | X_s ∈ A}`: the probability that `X_0, …, X_t` all lie outside `A`. -/
noncomputable def notYetHit {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ) (A : Finset (Fin n))
    (x : Fin n) (t : ℕ) : ℝ :=
  if x ∈ A then 0 else ∑ z, (killedOn P A ^ t) x z

/-- The sum `∑_{t ≥ 0} notYetHit P A x t` in `[0, ∞]`, where `ENNReal.ofReal` takes the positive
part of each survival term before summing, so it is defined for an arbitrary real matrix `P`. For
a transition matrix (nonnegative entries, rows summing to `1`) each term is `P_x(τ_A > t)` and the
sum is the expected hitting time `E_x[τ_A] = ∑_{t ≥ 0} P_x(τ_A > t)`, by the tail-sum formula (not
proved here). -/
noncomputable def expectedHittingTime {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (A : Finset (Fin n)) (x : Fin n) : ℝ≥0∞ :=
  ∑' t, ENNReal.ofReal (notYetHit P A x t)

/-- The supremum of `expectedHittingTime P A x` over states `x` and sets `A` with
`∑_{y ∈ A} π y ≥ 1/2` (`0` when no pair qualifies), for an arbitrary real matrix `P` and weights
`π`. For the transition matrix `P` of an irreducible chain and its stationary probability vector
`π` it is the source's `T(1/2) = max {E_x[τ_A] : x a state, A a set of states with π(A) ≥ 1/2}`
(Griffiths-Kang-Oliveira-Patel, §1), as `expectedHittingTime P A x` is then `E_x[τ_A]` by the
tail-sum formula (not proved here). Outside that setting the formula stays defined: for the
two-state identity matrix and its stationary `π = δ₀`, state `1` never hits `{0}`, so the value
is `∞`. A different probability vector can change the maximum: for `P(0, 1) = 1/4` and
`P(1, 0) = 1/2`, the stationary `π = (2/3, 1/3)` and the point mass at `0` have the same
half-mass sets `{0}` and `{0, 1}` and both give `2`, while the point mass at `1` gives `4`. -/
noncomputable def halfMassHittingTime {n : ℕ} (P : Matrix (Fin n) (Fin n) ℝ)
    (π : Fin n → ℝ) : ℝ≥0∞ :=
  ⨆ (x : Fin n) (A : Finset (Fin n)) (_ : (1 : ℝ) / 2 ≤ ∑ y ∈ A, π y),
    expectedHittingTime P A x

/-- Peres's question (AIM algorithmic convex geometry list, Problem 9), answered yes in the form of
Griffiths-Kang-Oliveira-Patel Theorem 1.9: there is a universal `c > 0` such that every irreducible
finite Markov chain with transition matrix `P` that is reversible with respect to its stationary
distribution `π` and lazy (`P(x, x) ≥ 1/2`) has `t_mix ≤ c · T(1/2)`: some time `t ≤ c · T(1/2)`
has `d_TV(P^t(x, ·), π) ≤ 1/4` for every start `x` (`IsMixedAt P π t`). -/
def mixingTimeLeHalfMassHittingTime : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (P : Matrix (Fin n) (Fin n) ℝ) (π : Fin n → ℝ),
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) → (∀ x y, ∃ t : ℕ, 0 < (P ^ t) x y) →
    (∀ x, 0 ≤ π x) → ∑ x, π x = 1 → (∀ x y, π x * P x y = π y * P y x) →
    (∀ x, 1 / 2 ≤ P x x) →
    ∃ t : ℕ, (t : ℝ≥0∞) ≤ ENNReal.ofReal c * halfMassHittingTime P π ∧ IsMixedAt P π t

open Finset Matrix
open MathlibExt.Probability.FiniteMarkovChainConvergence
open MathlibExt.LinearAlgebra.Matrix.PerronFrobeniusWanted (mulVec_mono pow_pos_succ)
open MathlibExt.Probability.AbsoluteSpectralGap
  (weightedCoordinates inner_weightedCoordinates weightedPairing_eq_sum)

variable {n : ℕ} {P : Matrix (Fin n) (Fin n) ℝ} {π : Fin n → ℝ}

private noncomputable def heat (P : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (t : ℕ) :=
  (P ^ t) *ᵥ f

private lemma heat_step (f : Fin n → ℝ) (t : ℕ) :
    heat P f (t + 1) = P *ᵥ heat P f t := by
  simp only [heat, pow_succ', Matrix.mulVec_mulVec]

private lemma avg_const {Q : Matrix (Fin n) (Fin n) ℝ} (hQ : Q ∈ rowStochastic ℝ (Fin n))
    (a : ℝ) (x : Fin n) : (Q *ᵥ fun _ => a) x = a := by
  simp [mulVec, dotProduct, ← sum_mul, sum_row_of_mem_rowStochastic hQ]

private lemma heat_bound (hP : P ∈ rowStochastic ℝ (Fin n)) {f : Fin n → ℝ}
    (hf : ∀ x, |f x| ≤ 1) (t : ℕ) (x : Fin n) : |heat P f t x| ≤ 1 := by
  have hQ := pow_mem hP t
  apply abs_le.mpr
  constructor
  · exact (avg_const hQ (-1) x).symm.le.trans
      (mulVec_mono _ hQ.1 (fun _ => -1) f (fun y => (abs_le.mp (hf y)).1) x)
  · exact (mulVec_mono _ hQ.1 f (fun _ => 1) (fun y => (abs_le.mp (hf y)).2) x).trans
      (avg_const hQ 1 x).le

private lemma survival_step (A : Finset (Fin n)) (t : ℕ) (x : Fin n) :
    notYetHit P A x (t + 1) = if x ∈ A then 0 else (P *ᵥ fun y => notYetHit P A y t) x := by
  by_cases hx : x ∈ A
  · simp [notYetHit, hx]
  simp only [notYetHit, hx, ↓reduceIte, pow_succ', Matrix.mul_apply, mulVec, dotProduct]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  rw [← mul_sum]
  by_cases hy : y ∈ A <;> simp [killedOn, hx, hy]

private lemma survival_zero (A : Finset (Fin n)) (x : Fin n) :
    notYetHit P A x 0 = if x ∈ A then 0 else 1 := by simp [notYetHit, Matrix.one_apply]

private lemma survival_anti (hP : P ∈ rowStochastic ℝ (Fin n)) (A : Finset (Fin n)) (x : Fin n) :
    Antitone (notYetHit P A x) := by
  apply antitone_nat_of_succ_le
  intro t
  induction t generalizing x with
  | zero =>
    rw [survival_step, survival_zero]
    split
    · exact le_rfl
    · refine (mulVec_mono P hP.1 _ (fun _ => 1) (fun y => ?_) x).trans (avg_const hP 1 x).le
      rw [survival_zero]; split <;> norm_num
  | succ t ih =>
    rw [survival_step A (t + 1), survival_step A t x]
    split
    · exact le_rfl
    · exact mulVec_mono P hP.1 _ _ ih x

private lemma survival_cost (hP : P ∈ rowStochastic ℝ (Fin n)) (A : Finset (Fin n))
    (hA : 1 / 2 ≤ ∑ y ∈ A, π y) (x : Fin n) (k : ℕ) :
    ENNReal.ofReal (((k : ℝ) + 1) * notYetHit P A x k) ≤ halfMassHittingTime P π := by
  calc
    _ = ∑ _i ∈ range (k + 1), ENNReal.ofReal (notYetHit P A x k) := by
      rw [sum_const, card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
      simp [ENNReal.ofReal_add (Nat.cast_nonneg k) zero_le_one]
    _ ≤ ∑ i ∈ range (k + 1), ENNReal.ofReal (notYetHit P A x i) :=
      sum_le_sum fun i hi => ENNReal.ofReal_le_ofReal (survival_anti hP A x (by simpa using hi))
    _ ≤ expectedHittingTime P A x := sum_le_tsum _
    _ ≤ halfMassHittingTime P π := le_iSup_of_le x (le_iSup_of_le A (le_iSup_of_le hA le_rfl))

-- A finite-horizon maximum principle. On the boundary the trajectory is at most b;
-- away from it each step costs at most d. Only surviving paths can retain the initial excess.
private lemma stopped_upper (hP : P ∈ rowStochastic ℝ (Fin n)) (A : Finset (Fin n))
    (v : ℕ → Fin n → ℝ) {b d : ℝ} (hd : 0 ≤ d) (k : ℕ)
    (hinit : ∀ x, v 0 x ≤ b + 2) (hbd : ∀ i ≤ k, ∀ x ∈ A, v i x ≤ b)
    (hstep : ∀ i < k, ∀ x, v (i + 1) x ≤ (P *ᵥ v i) x + d) (x : Fin n) :
    v k x ≤ b + k * d + 2 * notYetHit P A x k := by
  have aux (i : ℕ) (hi : i ≤ k) : ∀ x, v i x ≤ b + i * d + 2 * notYetHit P A x i := by
    induction i with
    | zero =>
      intro x
      by_cases hx : x ∈ A <;> simp [survival_zero, hx, hinit, hbd 0 hi]
    | succ i ih =>
      intro x
      have hik : i < k := by omega
      rw [survival_step]; by_cases hx : x ∈ A
      · simp only [hx, ↓reduceIte, mul_zero, add_zero]
        exact (hbd _ hi _ hx).trans (le_add_of_nonneg_right (mul_nonneg (by positivity) hd))
      · simp only [hx, ↓reduceIte, Nat.cast_succ]
        have H := mulVec_mono P hP.1 _ _ (ih (by omega)) x
        have eq : (P *ᵥ fun y => b + (i : ℝ) * d + 2 * notYetHit P A y i) x =
            b + i * d + 2 * (P *ᵥ fun y => notYetHit P A y i) x := by
          simp only [mulVec, dotProduct, mul_add, sum_add_distrib, ← sum_mul,
            sum_row_of_mem_rowStochastic hP, one_mul]
          rw [mul_sum]; congr 1
          exact sum_congr rfl fun y _ => by ring
        rw [eq] at H
        linarith [hstep i hik x]
  exact aux k le_rfl x

private lemma stat_vec (hr : ∀ x, ∑ y, P x y = 1) (hb : ∀ x y, π x * P x y = π y * P y x) :
    π ᵥ* P = π := by
  ext y
  simp only [vecMul, dotProduct, hb _ y, ← mul_sum, hr, mul_one]

private lemma mean_heat (hstat : π ᵥ* P = π) (f : Fin n → ℝ) (t : ℕ) :
    ∑ x, π x * heat P f t x = ∑ x, π x * f x := by
  change π ⬝ᵥ ((P ^ t) *ᵥ f) = π ⬝ᵥ f
  rw [dotProduct_mulVec, vecMul_pow_eq_self hstat]

private lemma primitive_of_lazy (hP : P ∈ rowStochastic ℝ (Fin n))
    (hir : ∀ x y, ∃ t : ℕ, 0 < (P ^ t) x y) (hl : ∀ x, 1 / 2 ≤ P x x) : P.IsPrimitive := by
  classical
  choose r hr using hir
  let m := (univ : Finset (Fin n)).sup (fun x => univ.sup (r x)) + 1
  refine ⟨hP.1, m, by dsimp [m]; omega, fun x y => ?_⟩
  have le : r x y ≤ m := by
    have h₁ := le_sup (s := univ) (f := r x) (mem_univ y)
    have h₂ := le_sup (s := univ) (f := fun x => univ.sup (r x)) (mem_univ x)
    dsimp [m]; omega
  have hd (z : Fin n) : 0 < P z z := by linarith [hl z]
  exact Nat.le_induction (hr x y) (fun j _ => pow_pos_succ P hP.1 hd j x y) _ le

private lemma eigen_interval [Nonempty (Fin n)] (hP : P ∈ rowStochastic ℝ (Fin n))
    (hl : ∀ x, 1 / 2 ≤ P x x) {v : Fin n → ℝ} (hv : v ≠ 0) {a : ℝ}
    (he : P *ᵥ v = a • v) : a ∈ Set.Icc 0 1 := by
  let Q : Matrix (Fin n) (Fin n) ℝ := (2 : ℝ) • P - 1
  have hQ : Q ∈ rowStochastic ℝ (Fin n) := by
    rw [mem_rowStochastic_iff_sum]
    simp only [Q, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply]
    constructor
    · intro x y; split_ifs with h
      · subst y; linarith [hl x]
      · linarith [nonneg_of_mem_rowStochastic hP (i := x) (j := y)]
    · intro x; norm_num [sum_sub_distrib, ← mul_sum, sum_row_of_mem_rowStochastic hP]
  obtain ⟨x, hx⟩ := Finite.exists_max (fun y => |v y|)
  have pos : 0 < |v x| := lt_of_not_ge fun h => hv (funext fun y =>
    abs_nonpos_iff.mp ((hx y).trans h))
  have eq : (Q *ᵥ v) x = (2 * a - 1) * v x := by
    simp [Q, sub_mulVec, smul_mulVec, he]; ring
  have H : |2 * a - 1| * |v x| ≤ 1 * |v x| := by
    rw [← abs_mul, ← eq, one_mul]
    calc |(Q *ᵥ v) x| ≤ ∑ y, |Q x y * v y| := by
          unfold mulVec dotProduct
          exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ y, Q x y * |v x| := sum_le_sum fun y _ => by
        rw [abs_mul, abs_of_nonneg (nonneg_of_mem_rowStochastic hQ)]
        exact mul_le_mul_of_nonneg_left (hx y) (nonneg_of_mem_rowStochastic hQ)
      _ = |v x| := avg_const hQ _ x
  have hh := abs_le.mp ((mul_le_mul_iff_left₀ pos).mp H)
  constructor <;> linarith [hh.1, hh.2]

private lemma scalar_smooth {r : ℝ} (hr : r ∈ Set.Icc 0 1) (t : ℕ) :
    ((t : ℝ) + 1) * (r ^ t * (1 - r)) ≤ 1 := by
  have hs : ∑ _i ∈ range (t + 1), r ^ t ≤ ∑ i ∈ range (t + 1), r ^ i := by
    apply sum_le_sum; intro i hi
    exact pow_le_pow_of_le_one hr.1 hr.2 (by simpa using hi)
  simp only [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] at hs
  have H := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hr.2)
  have hg := geom_sum_mul r (t + 1)
  nlinarith [pow_nonneg hr.1 (t + 1)]

-- Spectral smoothing is only used in the stationary mean, never for the density of a point mass.
open scoped RealInnerProductSpace in
private lemma heat_variation [Nonempty (Fin n)] (hp : ∀ x, 0 < π x) (hs : ∑ x, π x = 1)
    (hP : P ∈ rowStochastic ℝ (Fin n)) (hb : ∀ x y, π x * P x y = π y * P y x)
    (hl : ∀ x, 1 / 2 ≤ P x x) {f : Fin n → ℝ} (hf : ∀ x, |f x| ≤ 1) (t : ℕ) :
    ((t : ℝ) + 1) * ∑ x, π x * |heat P f (t + 1) x - heat P f t x| ≤ 1 := by
  let e := weightedCoordinates hp
  let Q := e.conj P.mulVecLin
  have hQ (g : Fin n → ℝ) : Q (e g) = e (P *ᵥ g) := by simp [Q]
  have hsym : Q.IsSymmetric := by
    intro u v; obtain ⟨g, rfl⟩ := e.surjective u; obtain ⟨h, rfl⟩ := e.surjective v
    rw [hQ, hQ, inner_weightedCoordinates, inner_weightedCoordinates]
    simp only [weightedPairing_eq_sum, mulVec, dotProduct, mul_sum, sum_mul]
    rw [sum_comm]; apply sum_congr rfl; intro x _; apply sum_congr rfl; intro y _
    linear_combination (g x * h y) * hb y x
  let N := Module.finrank ℝ (EuclideanSpace ℝ (Fin n))
  let b := hsym.eigenvectorBasis (rfl : Module.finrank ℝ _ = N)
  let r := hsym.eigenvalues (rfl : Module.finrank ℝ _ = N)
  have hr (j : Fin N) : r j ∈ Set.Icc 0 1 := by
    apply eigen_interval hP hl (v := e.symm (b j))
    · intro h; exact b.orthonormal.ne_zero j (by simpa using congrArg e h)
    · apply e.injective
      rw [← hQ, e.apply_symm_apply, map_smul, e.apply_symm_apply]
      exact hsym.apply_eigenvectorBasis rfl j
  have hcoef (s : ℕ) (j : Fin N) : b.repr (e (heat P f s)) j = r j ^ s * b.repr (e f) j := by
    induction s with
    | zero => simp [heat]
    | succ s ih =>
      rw [heat_step, ← hQ, hsym.eigenvectorBasis_apply_self_apply rfl, ih, pow_succ]
      dsimp [r]
      ring
  let v : Fin n → ℝ := ((t : ℝ) + 1) • (heat P f t - heat P f (t + 1))
  have hvc (j : Fin N) : b.repr (e v) j =
      (((t : ℝ) + 1) * (r j ^ t * (1 - r j))) * b.repr (e f) j := by
    simp only [v, map_smul, map_sub, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, hcoef,
      pow_succ]; ring
  have hn : ‖e v‖ ^ 2 ≤ ‖e f‖ ^ 2 := by
    rw [← b.repr.norm_map (e v), ← b.repr.norm_map (e f), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq]
    refine sum_le_sum fun j _ => ?_
    rw [hvc, mul_pow]; apply mul_le_of_le_one_left (sq_nonneg _)
    have h0 := (hr j).1; have h1 := (hr j).2
    exact pow_le_one₀ (by positivity) (scalar_smooth (hr j) t)
  have hn' : ∑ x, π x * v x ^ 2 ≤ ∑ x, π x * f x ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      inner_weightedCoordinates, inner_weightedCoordinates] at hn
    simpa only [weightedPairing_eq_sum, pow_two, mul_assoc] using hn
  have hf' : ∑ x, π x * f x ^ 2 ≤ 1 := by
    rw [← hs]
    refine sum_le_sum fun x _ => mul_le_of_le_one_right (hp x).le ?_
    rw [← sq_abs (f x)]
    exact pow_le_one₀ (abs_nonneg _) (hf x)
  have hv' : ∑ x, 2 * (π x * |v x|) ≤ ∑ x, (π x + π x * v x ^ 2) := by
    refine sum_le_sum fun x _ => ?_
    have h := mul_nonneg (hp x).le (sq_nonneg (|v x| - 1))
    rw [sub_sq, sq_abs] at h
    linarith
  rw [← mul_sum, sum_add_distrib, hs] at hv'
  have H : ∑ x, π x * |v x| ≤ 1 := by linarith
  convert H using 1
  rw [mul_sum]; apply sum_congr rfl; intro x _
  simp only [v, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ (t : ℝ) + 1)]
  rw [abs_sub_comm]; ring

-- The half of the state space on one side of the midrange controls the opposite extremum.
private lemma close_of_drift [Nonempty (Fin n)] (hP : P ∈ rowStochastic ℝ (Fin n))
    (hp : ∀ x, 0 ≤ π x) (hs : ∑ x, π x = 1) (k : ℕ)
    (ht : ∀ A : Finset (Fin n), 1 / 2 ≤ ∑ y ∈ A, π y → ∀ x, notYetHit P A x k ≤ 1 / 128)
    (u : Fin n → ℝ) (hu : ∀ x, |u x| ≤ 1) (hm : ∑ x, π x * u x = 0)
    (d : ℝ) (hd : 0 ≤ d) (hkd : (k : ℝ) * d ≤ 1 / 128)
    (hdu : ∀ x, |u x - (P *ᵥ u) x| ≤ d) : ∀ x, |u x| ≤ 1 / 16 := by
  classical
  obtain ⟨a, ha⟩ := Finite.exists_max u
  obtain ⟨b, hb⟩ := Finite.exists_min u
  let c := (u a + u b) / 2
  have hc : |c| ≤ 1 := by
    dsimp [c]; rw [abs_le]; constructor <;> linarith [(abs_le.mp (hu a)).1, (abs_le.mp (hu b)).1,
      (abs_le.mp (hu a)).2, (abs_le.mp (hu b)).2]
  let A := univ.filter (fun x => u x ≤ c)
  have span : u a - u b ≤ 1 / 16 := by
    by_cases hA : 1 / 2 ≤ ∑ x ∈ A, π x
    · have H := stopped_upper hP A (fun _ => u) hd k (b := c)
          (fun x => by linarith [(abs_le.mp (hu x)).2, (abs_le.mp hc).1])
          (fun _ _ x hx => (mem_filter.mp hx).2)
          (fun _ _ x => by linarith [(abs_le.mp (hdu x)).2]) a
      have := ht A hA a; dsimp [c] at H; linarith
    · have hAc : 1 / 2 ≤ ∑ x ∈ Aᶜ, π x := by
        have H := sum_add_sum_compl A π; rw [hs] at H; linarith
      have H := stopped_upper hP Aᶜ (fun _ => -u) hd k (b := -c)
          (fun x => by simp only [Pi.neg_apply]; linarith [(abs_le.mp (hu x)).1, (abs_le.mp hc).2])
          (fun _ _ x hx => by
            have hx' : ¬u x ≤ c := by simpa [A] using hx
            exact neg_le_neg (le_of_not_ge hx'))
          (fun _ _ x => by simp only [mulVec_neg, Pi.neg_apply]; linarith [(abs_le.mp (hdu x)).1]) b
      have := ht Aᶜ hAc b; dsimp [c] at H; linarith
  have low : u b ≤ 0 := by
    calc u b = ∑ x, π x * u b := by rw [← sum_mul, hs, one_mul]
      _ ≤ ∑ x, π x * u x := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hb x) (hp x)
      _ = 0 := hm
  have high : 0 ≤ u a := by
    calc 0 = ∑ x, π x * u x := hm.symm
      _ ≤ ∑ x, π x * u a := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (ha x) (hp x)
      _ = u a := by rw [← sum_mul, hs, one_mul]
  intro x; rw [abs_le]; constructor <;> linarith [ha x, hb x]

private noncomputable def window (P : Matrix (Fin n) (Fin n) ℝ) (f : Fin n → ℝ) (s m : ℕ)
    (x : Fin n) := (∑ j ∈ range m, heat P f (s + j) x) / m

private lemma window_close [Nonempty (Fin n)] (hP : P ∈ rowStochastic ℝ (Fin n))
    (hp : ∀ x, 0 ≤ π x) (hs : ∑ x, π x = 1) (hstat : π ᵥ* P = π) (k s m : ℕ)
    (hm : m = 256 * (k + 1))
    (ht : ∀ A : Finset (Fin n), 1 / 2 ≤ ∑ y ∈ A, π y → ∀ x, notYetHit P A x k ≤ 1 / 128)
    {f : Fin n → ℝ} (hf : ∀ x, |f x| ≤ 1) (hf0 : ∑ x, π x * f x = 0) :
    ∀ x, |window P f s m x| ≤ 1 / 16 := by
  have hm0 : 0 < (m : ℝ) := by subst m; positivity
  refine close_of_drift hP hp hs k ht (window P f s m) ?_ ?_ (2 / m) (by positivity) ?_ ?_
  · intro x; rw [window, abs_div, abs_of_pos hm0, div_le_iff₀ hm0, one_mul]
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => (1 : ℝ))
      (fun j _ => heat_bound hP hf (s + j) x)).trans_eq (by simp))
  · simp only [window, ← mul_div_assoc, ← sum_div, mul_sum]
    rw [sum_comm]; simp [mean_heat hstat, hf0]
  · rw [← mul_div_assoc, div_le_iff₀ hm0, hm]; push_cast; linarith
  · intro x
    have eq : (P *ᵥ window P f s m) x = (∑ j ∈ range m, heat P f (s + j + 1) x) / m := by
      simp only [window, mulVec, dotProduct, ← mul_div_assoc, ← sum_div, mul_sum]
      rw [sum_comm]; congr 1; apply sum_congr rfl; intro j _; rw [heat_step]; rfl
    rw [eq, window, ← sub_div, abs_div, abs_of_pos hm0]
    apply div_le_div_of_nonneg_right _ hm0.le
    have tel := sum_range_sub (fun j => heat P f (s + j) x) m
    simp only [Nat.add_zero, ← Nat.add_assoc, sum_sub_distrib] at tel
    rw [show (∑ j ∈ range m, heat P f (s + j) x) - (∑ j ∈ range m, heat P f (s + j + 1) x) =
        heat P f s x - heat P f (s + m) x by linarith]
    rw [abs_le]; obtain ⟨_, _⟩ := abs_le.mp (heat_bound hP hf s x)
    obtain ⟨_, _⟩ := abs_le.mp (heat_bound hP hf (s + m) x); constructor <;> linarith

private noncomputable def variation (g : ℕ → ℝ) (m : ℕ) :=
  ∑ i ∈ range m, |g (i + 1) - g i|

private lemma variation_le (g : ℕ → ℝ) {m i j : ℕ} (hi : i ≤ m) (hj : j ≤ m) :
    |g i - g j| ≤ variation g m := by
  induction m generalizing i j with
  | zero => obtain rfl := Nat.le_zero.mp hi; obtain rfl := Nat.le_zero.mp hj; simp [variation]
  | succ m ih =>
    rw [variation, sum_range_succ, ← variation]
    rcases Nat.eq_or_lt_of_le hi with rfl | hi <;> rcases Nat.eq_or_lt_of_le hj with rfl | hj
    · simp only [sub_self, abs_zero]
      exact add_nonneg (sum_nonneg fun _ _ => abs_nonneg _) (abs_nonneg _)
    · exact (abs_sub_le _ (g m) _).trans (by linarith [ih (i := m) le_rfl (Nat.le_of_lt_succ hj)])
    · exact (abs_sub_le _ (g m) _).trans (by
        rw [abs_sub_comm (g m) (g (m + 1))]
        linarith [ih (j := m) (Nat.le_of_lt_succ hi) le_rfl])
    · exact (ih (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj)).trans
        (le_add_of_nonneg_right (abs_nonneg _))

private lemma window_approx (g : ℕ → ℝ) {m : ℕ} (hm : 0 < m) {i : ℕ} (hi : i ≤ m) :
    |g i - (∑ j ∈ range m, g j) / m| ≤ variation g m := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have eq : g i - (∑ j ∈ range m, g j) / m = (∑ j ∈ range m, (g i - g j)) / m := by
    rw [sum_sub_distrib]; simp only [sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [eq, abs_div, abs_of_pos hm', div_le_iff₀ hm']
  refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (g := fun _ => variation g m)
    (fun j hj => variation_le g hi (Nat.le_of_lt (mem_range.mp hj)))).trans_eq ?_)
  simp [mul_comm]

-- Hit a set on which all times in the window, not merely their average, are good.
private lemma test_upper [Nonempty (Fin n)] (hP : P ∈ rowStochastic ℝ (Fin n))
    (hp : ∀ x, 0 < π x) (hs : ∑ x, π x = 1) (hb : ∀ x y, π x * P x y = π y * P y x)
    (hl : ∀ x, 1 / 2 ≤ P x x) (k m s : ℕ) (hm : m = 256 * (k + 1)) (hsm : s = 64 * m)
    (ht : ∀ A : Finset (Fin n), 1 / 2 ≤ ∑ y ∈ A, π y → ∀ x, notYetHit P A x k ≤ 1 / 128)
    {f : Fin n → ℝ} (hf : ∀ x, |f x| ≤ 1) (hf0 : ∑ x, π x * f x = 0) (x : Fin n) :
    heat P f (s + k) x ≤ 1 / 4 := by
  classical
  let V (y : Fin n) := variation (fun i => heat P f (s + i) y) m
  have hVpos (y) : 0 ≤ V y := sum_nonneg fun _ _ => abs_nonneg _
  have hstat := stat_vec (sum_row_of_mem_rowStochastic hP) hb
  have hav := window_close hP (fun y => (hp y).le) hs hstat k s m hm ht hf hf0
  have hV : ((s : ℝ) + 1) * (∑ y, π y * V y) ≤ m := by
    have eq : ∑ y, π y * V y =
        ∑ j ∈ range m, ∑ y, π y * |heat P f (s + j + 1) y - heat P f (s + j) y| := by
      simp only [V, variation, ← Nat.add_assoc, mul_sum]; rw [sum_comm]
    rw [eq, mul_sum]
    calc _ ≤ ∑ _j ∈ range m, (1 : ℝ) := by
            refine sum_le_sum fun j _ => ?_
            have hj : (s : ℝ) + 1 ≤ (↑(s + j) : ℝ) + 1 := by
              push_cast; linarith [Nat.cast_nonneg (α := ℝ) j]
            exact (mul_le_mul_of_nonneg_right hj
              (sum_nonneg fun y _ => mul_nonneg (hp y).le (abs_nonneg _))).trans
                (heat_variation hp hs hP hb hl hf (s + j))
      _ = _ := by simp
  let A := univ.filter (fun y => V y ≤ 1 / 8)
  have hA : 1 / 2 ≤ ∑ y ∈ A, π y := by
    have H : (∑ y ∈ Aᶜ, π y) * (1 / 8) ≤ ∑ y, π y * V y := by
      rw [sum_mul]
      calc ∑ y ∈ Aᶜ, π y * (1 / 8) ≤ ∑ y ∈ Aᶜ, π y * V y := sum_le_sum fun y hy =>
              mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge (by simpa [A] using hy))) (hp y).le
        _ ≤ _ := sum_le_univ_sum_of_nonneg fun y => mul_nonneg (hp y).le (hVpos y)
    have H' := sum_add_sum_compl A π
    rw [hs] at H'
    have hM : 0 < (m : ℝ) := by rw [hm]; positivity
    rw [hsm, Nat.cast_mul, Nat.cast_ofNat] at hV
    by_contra! hh
    have hv' : 1 / 16 < ∑ y, π y * V y := by linarith
    nlinarith only [hV, mul_lt_mul_of_pos_left hv' (show 0 < 64 * (m : ℝ) + 1 by positivity), hM]
  have hbd (i : ℕ) (hi : i ≤ k) (y : Fin n) (hy : y ∈ A) : heat P f (s + i) y ≤ 3 / 16 := by
    have hm0 : 0 < m := by omega
    have h := window_approx (fun j => heat P f (s + j) y) hm0 (i := i) (by omega)
    change |heat P f (s + i) y - window P f s m y| ≤ V y at h
    have H : V y ≤ 1 / 8 := (mem_filter.mp hy).2
    linarith [(abs_le.mp h).2, (abs_le.mp (hav y)).2]
  have H := stopped_upper hP A (fun i => heat P f (s + i)) (b := 3 / 16) (d := 0) le_rfl k
    (fun y => by linarith [(abs_le.mp (heat_bound hP hf (s + 0) y)).2]) hbd
    (fun i _ y => by simp only [← Nat.add_assoc, heat_step, add_zero, le_refl]) x
  linarith [ht A hA x]

private lemma mixed_of_tests (hP : P ∈ rowStochastic ℝ (Fin n)) (hp : ∀ x, 0 ≤ π x)
    (hs : ∑ x, π x = 1) (t : ℕ) (ht : ∀ f : Fin n → ℝ, (∀ y, |f y| ≤ 1) →
      (∑ y, π y * f y = 0) → ∀ x, heat P f t x ≤ 1 / 4) : IsMixedAt P π t := by
  classical
  intro x
  let q := (P ^ t) x
  let e (y : Fin n) : ℝ := if π y ≤ q y then 1 else 0
  let c := ∑ y, π y * e y
  have he (y) : 0 ≤ e y ∧ e y ≤ 1 := by dsimp [e]; split <;> norm_num
  have hc0 : 0 ≤ c := sum_nonneg fun y _ => mul_nonneg (hp y) (he y).1
  have hc1 : c ≤ 1 := (sum_le_sum (fun y _ => mul_le_of_le_one_right (hp y) (he y).2)).trans_eq hs
  have h := ht (fun y => e y - c)
    (fun y => abs_le.mpr ⟨by linarith [(he y).1], by linarith [(he y).2]⟩)
    (by simp only [mul_sub, sum_sub_distrib, ← sum_mul, hs, one_mul, c, sub_self]) x
  have hq : ∑ y, q y = 1 := sum_row_of_mem_rowStochastic (pow_mem hP t) x
  change ∑ y, q y * (e y - c) ≤ 1 / 4 at h
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq, one_mul] at h
  have eq (y) : |q y - π y| = 2 * (q y * e y - π y * e y) - (q y - π y) := by
    dsimp only [e]; split_ifs with hy
    · rw [abs_of_nonneg (sub_nonneg.mpr hy)]; ring
    · rw [abs_of_nonpos (sub_nonpos.mpr (le_of_not_ge hy))]; ring
  change (1 / 2) * (∑ y, |q y - π y|) ≤ 1 / 4
  simp only [eq, sum_sub_distrib, ← mul_sum, hq, hs, sub_self, sub_zero]
  dsimp only [c] at h; linarith

private lemma cost_ge_one [Nontrivial (Fin n)] (hP : P ∈ rowStochastic ℝ (Fin n))
    (hs : ∑ x, π x = 1) : 1 ≤ halfMassHittingTime P π := by
  classical
  obtain ⟨a, b, hab⟩ := exists_pair_ne (Fin n)
  have aux (A : Finset (Fin n)) (hA : 1 / 2 ≤ ∑ y ∈ A, π y) (x : Fin n) (hx : x ∉ A) :
      1 ≤ halfMassHittingTime P π := by simpa [survival_zero, hx] using survival_cost hP A hA x 0
  by_cases ha : 1 / 2 ≤ π a
  · exact aux {a} (by simpa using ha) b (by simpa using hab.symm)
  · refine aux {a}ᶜ ?_ a (by simp)
    have H := sum_add_sum_compl ({a} : Finset (Fin n)) π
    rw [hs, sum_singleton] at H; linarith

/--
Resolved true: there is a universal constant `c > 0` with `t_mix ≤ c · T(1/2)` for every
irreducible, reversible, lazy (`P(x, x) ≥ 1/2`) finite Markov chain. Griffiths-Kang-Oliveira-Patel
Theorem 1.9: 'There exists a universal constant c > 0 such that the following holds. Consider a
reversible, irreducible finite Markov chain with transition matrix P that is lazy in the sense that
P_xx ≥ 1/2 for all x in the state space. Then t_mix/c ≤ T(1/2) ≤ c t_mix', where (§1.3) `t_mix` is
the least `t` with `|P^t(x, A) - π(A)| ≤ 1/4` for all `x` and `A` and (§1) `T(α)` is the maximum of
`E_x[τ_A]` over `x` and `A` with `π(A) ≥ α`, `τ_A = min {t : X_t ∈ A}`; §1.3 presents the theorem as
answering this question of Peres, citing this problem list. Source: Problems from the AIM Workshop
on Algorithmic Convex Geometry (compiled by N. Goyal), Problem 9 (Y. Peres),
https://aimath.org/WWN/convexgeometry/convexgeometry.pdf; resolution: S. Griffiths, R. J. Kang, R.
I. Oliveira and V. Patel, Tight inequalities among set hitting times in Markov chains, Proc. Amer.
Math. Soc. 142 (2014), 3285-3298, arXiv:1209.0039, Theorem 1.9 (universal c > 0: for every
reversible, irreducible finite Markov chain with P(x, x) ≥ 1/2, t_mix/c ≤ T(1/2) ≤ c t_mix) and §1.3
(answering a question of Peres); T(α) and t_mix defined in §1 and §1.3,
https://doi.org/10.1090/S0002-9939-2014-12045-4.
-/
public theorem mixingTimeLeHalfMassHittingTime_holds : mixingTimeLeHalfMassHittingTime := by
  classical
  refine ⟨3000000, by norm_num, ?_⟩
  intro n P π hnn hr hir hp hs hb hl
  have hP : P ∈ rowStochastic ℝ (Fin n) := mem_rowStochastic_iff_sum.mpr ⟨hnn, hr⟩
  rcases subsingleton_or_nontrivial (Fin n) with hsub | hn
  · refine ⟨0, by simp, fun x => ?_⟩
    have hx : π x = 1 := by
      rwa [sum_eq_single_of_mem x (mem_univ x)
        (fun y _ hne => (hne (Subsingleton.elim _ _)).elim)] at hs
    have H (y : Fin n) : (P ^ 0) x y = π y := by
      rw [Subsingleton.elim y x, hx]; simp
    simp only [tvDist, H, sub_self, abs_zero, sum_const_zero, mul_zero]
    norm_num
  have hstat := stat_vec hr hb
  have hprim := primitive_of_lazy hP hir hl
  have hpos := stationary_pos hprim hp hs hstat
  by_cases htop : halfMassHittingTime P π = ⊤
  · obtain ⟨C, α, h0, h1, h⟩ := exists_tvDist_pow_le hP hprim hp hs hstat
    have hlim : Filter.Tendsto (fun t : ℕ => C * α ^ t) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one h0 h1).const_mul C
    obtain ⟨t, ht⟩ := (hlim.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 4)).exists
    exact ⟨t, by simp [htop], fun x => (h t x).trans ht.le⟩
  let T := (halfMassHittingTime P π).toReal
  have heq : ENNReal.ofReal T = halfMassHittingTime P π := ENNReal.ofReal_toReal htop
  have hT : 1 ≤ T := by
    have h := ENNReal.toReal_mono htop (cost_ge_one hP hs)
    simpa [T] using h
  let k := ⌈128 * T⌉₊
  let m := 256 * (k + 1)
  let s := 64 * m
  have hk : 128 * T ≤ (k : ℝ) := Nat.le_ceil _
  have hk' : (k : ℝ) < 128 * T + 1 := Nat.ceil_lt_add_one (by positivity)
  have ht (A : Finset (Fin n)) (hA : 1 / 2 ≤ ∑ y ∈ A, π y) (x : Fin n) :
      notYetHit P A x k ≤ 1 / 128 := by
    have h := survival_cost hP A hA x k
    rw [← heq] at h
    have h' := (ENNReal.ofReal_le_ofReal_iff (by linarith : 0 ≤ T)).mp h
    by_contra! H
    nlinarith only [h', hk, mul_lt_mul_of_pos_left H (show 0 < (k : ℝ) + 1 by positivity)]
  refine ⟨s + k, ?_, mixed_of_tests hP hp hs (s + k) fun f hf hf0 x =>
    test_upper hP hpos hs hb hl k m s rfl rfl ht hf hf0 x⟩
  calc ((s + k : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((s + k : ℕ) : ℝ) := by
        simp only [ENNReal.ofReal_natCast]
    _ ≤ ENNReal.ofReal (3000000 * T) := ENNReal.ofReal_le_ofReal (by
      dsimp only [s, m]; push_cast; linarith)
    _ = _ := by rw [ENNReal.ofReal_mul (by norm_num : 0 ≤ (3000000 : ℝ)), heq]

end MathlibExt.Probability.HalfMassHittingTimeMixingAIMConvexGeometryProblem28Wanted
