/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.BdDbMoran
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Cslib.Algorithms.Lean.TimeM
import MathlibExt.Analysis.Calculus.DerivSignNearPoint
import MathlibExt.Combinatorics.SimpleGraph.EdgeBoundary
import MathlibExt.Probability.MarkovChain.AbsorptionDerivative
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weak selection for cooperation from any configuration on regular graphs

Each vertex of a finite simple graph `G` holds a player that cooperates or defects, and a state
is the set `S` of cooperators. Every player plays the donation game with each neighbour: a
cooperator pays a cost `c` for each neighbour, and each neighbour of a cooperator receives a benefit
`b`, so that the payoff of `u` is `π_S(u) = ∑_y A_{uy} (b [y ∈ S] - c [u ∈ S])` (`payoff`), and the
fitness of `u` at selection intensity `w` is `1 + w π_S(u)`.

* In one step of **death-birth updating** (`dbGameMatrix`), a uniformly chosen player dies and a
  neighbour, chosen with probability proportional to fitness, puts its offspring in its place.
* In one step of **birth-death updating** (`bdGameMatrix`), a player chosen with probability
  proportional to fitness reproduces, and its offspring replaces a uniformly chosen neighbour.

Both are replacement processes of `BdDbMoran`, and `BdDbMoran.fixationProbFrom` gives the
probability `ρ_S(w)` that cooperators take over from `S`. For `w = 0` it is `|S| / N`, and
selection favours cooperation from `S` when `ρ_S(w) > |S| / N` for all sufficiently small `w > 0`.

## Main definitions

* `payoff`, `dbGameMatrix`, `bdGameMatrix`: the donation game and the two update rules.
* `coopFreq`, `defectFreq`, `coopDefectFreq`: the local frequencies of cooperators, of defectors
  and of cooperator-defector paths seen from a vertex.
* `criticalRatio G k S`: the critical benefit-to-cost ratio of the configuration `S`.
* `criticalRatioAlg k adj ξ`: a computation of the critical ratio from adjacency lists, in
  `TimeM ℕ`.

## Main results

* `weak_selection_cooperation_regular_graph`: **Chen, McAvoy and Nowak, Eqs. (2), (7), (42) and
  (59)**. On a connected `k`-regular graph with `k ≥ 1` and `b > c > 0`: birth-death updating
  never favours cooperation; the derivatives of `ρ_S` at `w = 0` under both rules, in terms of the
  averaged local frequencies; under death-birth updating, cooperation is favoured from a mixed
  `S` when `b/c > criticalRatio G k S` and not favoured when `b/c < criticalRatio G k S`, and,
  for `k ≥ 2`, `ρ_S(w) < |S| / N` for small `w > 0` in the second case; conjugate configurations
  have the same critical ratio; and single cooperators and uniformly random configurations with
  `n` cooperators have the critical ratio `(N - 2) / (N/k - 2)` (or `∞` when `N ≤ 2k`).
* `criticalRatio_uniform_limit`: **the critical ratio tends to `k`**. Over all `k`-regular graphs
  with `N > 4k` vertices and all mixed configurations, `|(b/c)* - k| ≤ 2k (2k - 1) / (N - 4k)`.
* `weak_selection_cooperation_small_graphs`: the triangular prism, on which no single cooperator
  is favoured but a triangle of cooperators is when `b/c > 12`, and the `3 × 3` rook's graph of
  the source's Fig. 2(b), on which single cooperators are favoured when `b/c > 28` but three
  cooperators in distinct rows and columns never are.
* `criticalRatioAlg_spec`: the computation returns `criticalRatio G k S` and reads `N (k + k²)`
  entries of the adjacency lists.

## Implementation notes

The derivative of `ρ_S` at `w = 0` is the solution of the first-step equations of the neutral
process whose source term is the derivative of the transition probabilities
(`Matrix.hasDerivAt_limUnder_pow_apply`, `Matrix.eq_of_harmonic`). The neutral death-birth and
birth-death processes coincide on a regular graph, with weights `A_{uv} / (N k)`, and the
derivative is the quadratic function of the indicator of `S` given by the pair sums
`Q_M(S) = ∑_{y ∈ S, z ∉ S} M_{yz}` for `M` the all-ones matrix, `A` and `A²`, which solves those
equations because they hold as polynomial identities in the indicator. The source obtains the
first-order terms instead from a first-order expansion in `w` and coalescing random walks.

## References

* Y.-T. Chen, A. McAvoy and M. A. Nowak, "Fixation probabilities for any configuration of two
  strategies on regular graphs", Scientific Reports 6 (2016), 39181.
-/

@[expose] public section

universe u

namespace Domains.Biology.Ecology.RegularGraphCooperation

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Pair functions and one neutral step -/

-- The pair function `Q_M(s) = ∑_{y,z} s_y (1 - s_z) M_{yz}`; for the indicator `s` of a set `S`
-- it is the total weight of the pairs from `S` to its complement.
private def pairSum (M : Matrix V V ℝ) (s : V → ℝ) : ℝ := ∑ y, ∑ z, s y * (1 - s z) * M y z

-- Changing the value of `s` at one vertex changes the pair function by an explicit amount.
private theorem pairSum_update (M : Matrix V V ℝ) (s : V → ℝ) (v : V) (a : ℝ) :
    pairSum M (Function.update s v a) - pairSum M s =
      (a - s v) * (∑ z, (1 - s z) * M v z - ∑ y, s y * M y v) - (a - s v) ^ 2 * M v v := by
  have hupd : ∀ y, Function.update s v a y = s y + (if y = v then a - s v else 0) := by
    intro y
    by_cases h : y = v
    · subst h
      simp
    · simp [h]
  have key : ∀ y z, Function.update s v a y * (1 - Function.update s v a z) * M y z =
      s y * (1 - s z) * M y z + (if y = v then (a - s v) * ((1 - s z) * M y z) else 0)
        - (if z = v then (a - s v) * (s y * M y z) else 0)
        - (if y = v then (if z = v then (a - s v) ^ 2 * M y z else 0) else 0) := by
    intro y z
    rw [hupd y, hupd z]
    split_ifs <;> ring
  simp only [pairSum, key, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_ite_irrel,
    Finset.sum_const_zero, ← Finset.mul_sum]
  ring

variable {A : Matrix V V ℝ} {k : ℝ}

omit [DecidableEq V] in
-- Double sums against a symmetric matrix with constant row sums.
private theorem sum_sum_mul_mul (hA : ∀ u v, A u v = A v u) (f g : V → ℝ) :
    ∑ u, ∑ v, A u v * f u * g v = ∑ v, (∑ u, A v u * f u) * g v := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun u _ => by rw [hA]

omit [DecidableEq V] in
private theorem sum_sum_mul (hA : ∀ u v, A u v = A v u) (hrow : ∀ u, ∑ v, A u v = k)
    (g : V → ℝ) : ∑ u, ∑ v, A u v * g v = k * ∑ v, g v := by
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [← Finset.sum_mul, ← hrow v]
  exact congrArg (· * g v) (Finset.sum_congr rfl fun u _ => hA u v)

-- The expected change of a pair function in one neutral step, unnormalized: the pair `(u, v)` has
-- weight `A u v`, and `v` takes the value of `u`.
private theorem sum_pairSum_update (hA : ∀ u v, A u v = A v u) (hrow : ∀ u, ∑ v, A u v = k)
    {M : Matrix V V ℝ} (hM : ∀ y z, M y z = M z y) {r d : ℝ} (hMr : ∀ v, ∑ z, M v z = r)
    (hMd : ∀ v, M v v = d) (s : V → ℝ) :
    ∑ u, ∑ v, A u v * (pairSum M (Function.update s v (s u)) - pairSum M s) =
      2 * k * ∑ v, s v * ∑ z, M v z * s z
        - 2 * ∑ v, (∑ u, A v u * s u) * ∑ z, M v z * s z
        - d * (2 * k * ∑ v, s v ^ 2 - 2 * ∑ v, s v * ∑ u, A v u * s u) := by
  set m : V → ℝ := fun v => ∑ z, M v z * s z with hm
  have hbr : ∀ v, ∑ z, (1 - s z) * M v z - ∑ y, s y * M y v = r - 2 * m v := by
    intro v
    have h1 : ∑ z, (1 - s z) * M v z = r - m v := by
      simp only [sub_mul, one_mul, Finset.sum_sub_distrib, hMr, hm]
      congr 1
      exact Finset.sum_congr rfl fun z _ => mul_comm _ _
    have h2 : ∑ y, s y * M y v = m v := by
      simp only [hm]
      exact Finset.sum_congr rfl fun y _ => by rw [hM, mul_comm]
    rw [h1, h2]
    ring
  have hterm : ∀ u v, A u v * (pairSum M (Function.update s v (s u)) - pairSum M s) =
      A u v * s u * (r - 2 * m v + 2 * d * s v) - A u v * (s u ^ 2) * d
        - A u v * (s v * (r - 2 * m v) + d * s v ^ 2) := by
    intro u v
    rw [pairSum_update, hbr, hMd]
    ring
  simp only [hterm, Finset.sum_sub_distrib]
  rw [sum_sum_mul_mul hA, sum_sum_mul_mul hA (fun u => s u ^ 2) (fun _ => d),
    sum_sum_mul hA hrow]
  have hAs : ∑ v, ∑ u, A v u * s u = k * ∑ v, s v := sum_sum_mul hA hrow s
  have hAs2 : ∑ v, (∑ u, A v u * s u ^ 2) * d = d * (k * ∑ v, s v ^ 2) := by
    rw [← Finset.sum_mul, sum_sum_mul hA hrow (fun u => s u ^ 2), mul_comm]
  have e1 : ∑ v, (∑ u, A v u * s u) * (r - 2 * m v + 2 * d * s v) =
      r * (k * ∑ v, s v) - 2 * ∑ v, (∑ u, A v u * s u) * m v
        + 2 * d * ∑ v, s v * ∑ u, A v u * s u := by
    rw [← hAs, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  have e3 : ∑ v, (s v * (r - 2 * m v) + d * s v ^ 2) =
      r * ∑ v, s v - 2 * ∑ v, s v * m v + d * ∑ v, s v ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring
  rw [e1, hAs2, e3]
  ring

omit [DecidableEq V] in
private theorem sum_sum_mul_left (hrow : ∀ u, ∑ v, A u v = k) (f : V → ℝ) :
    ∑ u, ∑ v, A u v * f u = k * ∑ u, f u := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.sum_mul, hrow, mul_comm]

omit [DecidableEq V] in
private theorem sum_mulVec_mul_comm (hA : ∀ u v, A u v = A v u) (f g : V → ℝ) :
    ∑ v, (∑ u, A v u * f u) * g v = ∑ v, f v * ∑ u, A v u * g u := by
  simp only [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by rw [hA]; ring

omit [DecidableEq V] in
private theorem sum_sum_eq (hrow : ∀ u, ∑ v, A u v = k) :
    ∑ u, ∑ v, A u v = Fintype.card V * k := by
  simp [hrow]

private theorem sum_update (s : V → ℝ) (v : V) (a : ℝ) :
    ∑ y, Function.update s v a y = ∑ y, s y + (a - s v) := by
  have h : ∀ y, Function.update s v a y = s y + (if y = v then a - s v else 0) := by
    intro y
    by_cases hy : y = v
    · subst hy
      simp
    · simp [hy]
  simp only [h, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

-- One neutral step averages a pair function to itself plus its expected change.
private theorem sum_mul_pairSum_update (hrow : ∀ u, ∑ v, A u v = k) (M : Matrix V V ℝ)
    (s : V → ℝ) :
    ∑ u, ∑ v, A u v * pairSum M (Function.update s v (s u)) =
      Fintype.card V * k * pairSum M s +
        ∑ u, ∑ v, A u v * (pairSum M (Function.update s v (s u)) - pairSum M s) := by
  rw [← sum_sum_eq hrow, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun v _ => by ring

variable (A k) in
-- The payoffs `π_u = ∑_y A u y (b s_y - c s_u)`.
private def payoffVec (b c : ℝ) (s : V → ℝ) (u : V) : ℝ := ∑ y, A u y * (b * s y - c * s u)

omit [DecidableEq V] in
private theorem payoffVec_eq (hrow : ∀ u, ∑ v, A u v = k) (b c : ℝ) (s : V → ℝ) (u : V) :
    payoffVec A b c s u = b * ∑ y, A u y * s y - c * k * s u := by
  have : ∑ y, A u y * (b * s y - c * s u) = b * ∑ y, A u y * s y - c * s u * ∑ y, A u y := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  rw [payoffVec, this, hrow]
  ring

variable (A k) in
-- The derivative at `w = 0` of the death-birth weight of the pair `(u, v)`.
private noncomputable def dbDeriv (b c : ℝ) (s : V → ℝ) (u v : V) : ℝ :=
  1 / Fintype.card V *
    (A v u * (k * payoffVec A b c s u - ∑ x, A v x * payoffVec A b c s x) / k ^ 2)

variable (A k) in
-- The derivative at `w = 0` of the birth-death weight of the pair `(u, v)`.
private noncomputable def bdDeriv (b c : ℝ) (s : V → ℝ) (u v : V) : ℝ :=
  (payoffVec A b c s u * Fintype.card V - ∑ x, payoffVec A b c s x) /
    (Fintype.card V : ℝ) ^ 2 * (A u v / k)

variable (A k) in
-- The derivative at `w = 0` of the fixation probability under death-birth updating, as a pair
-- function, on a connected `k`-regular graph with adjacency matrix `A`, `k ≥ 1`, `s` the indicator
-- of the set of cooperators.
private noncomputable def phiDB (b c : ℝ) (s : V → ℝ) : ℝ :=
  ((b - c * k) * pairSum (fun _ _ => 1) s - (b - c) * pairSum A s - b / k * pairSum (A * A) s) /
    (2 * Fintype.card V)

variable (A k) in
-- The derivative at `w = 0` of the fixation probability under birth-death updating, as a pair
-- function, on a connected `k`-regular graph with adjacency matrix `A`, `k ≥ 1`, `s` the indicator
-- of the set of cooperators.
private noncomputable def phiBD (b c : ℝ) (s : V → ℝ) : ℝ :=
  -(b * pairSum A s + c * k * pairSum (fun _ _ => 1) s) / (2 * Fintype.card V)

-- The expected changes of the three pair functions.
private theorem sum_pairSum_update_one (hA : ∀ u v, A u v = A v u) (hrow : ∀ u, ∑ v, A u v = k)
    (s : V → ℝ) :
    ∑ u, ∑ v, A u v * (pairSum (fun _ _ => 1) (Function.update s v (s u)) -
      pairSum (fun _ _ => 1) s) =
      -2 * k * ∑ v, s v ^ 2 + 2 * ∑ v, s v * ∑ u, A v u * s u := by
  rw [sum_pairSum_update hA hrow (M := fun _ _ => (1 : ℝ)) (fun _ _ => rfl)
    (r := Fintype.card V) (fun v => by simp) (d := 1) (fun v => rfl)]
  have h1 : ∑ v, (∑ u, A v u * s u) * ∑ z, 1 * s z = k * (∑ v, s v) * ∑ v, s v := by
    rw [← Finset.sum_mul, sum_sum_mul hA hrow s]
    simp
  rw [h1, ← Finset.sum_mul]
  simp only [one_mul]
  ring

private theorem sum_pairSum_update_adj (hA : ∀ u v, A u v = A v u) (hrow : ∀ u, ∑ v, A u v = k)
    (hdiag : ∀ v, A v v = 0) (s : V → ℝ) :
    ∑ u, ∑ v, A u v * (pairSum A (Function.update s v (s u)) - pairSum A s) =
      2 * k * ∑ v, s v * ∑ u, A v u * s u - 2 * ∑ v, (∑ u, A v u * s u) * ∑ u, A v u * s u := by
  rw [sum_pairSum_update hA hrow hA hrow hdiag s]
  ring

private theorem sum_pairSum_update_sq (hA : ∀ u v, A u v = A v u) (hrow : ∀ u, ∑ v, A u v = k)
    (hidem : ∀ u v, A u v * A u v = A u v) (s : V → ℝ) :
    ∑ u, ∑ v, A u v * (pairSum (A * A) (Function.update s v (s u)) - pairSum (A * A) s) =
      2 * k * ∑ v, (∑ u, A v u * s u) * ∑ u, A v u * s u
        - 2 * ∑ v, (∑ u, A v u * s u) * ∑ x, A v x * ∑ u, A x u * s u
        - k * (2 * k * ∑ v, s v ^ 2 - 2 * ∑ v, s v * ∑ u, A v u * s u) := by
  have hsymm : ∀ y z, (A * A) y z = (A * A) z y := by
    intro y z
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [hA y x, hA x z]; ring
  have hrow2 : ∀ v, ∑ z, (A * A) v z = k * k := by
    intro v
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, hrow, ← Finset.sum_mul]
  have hdiag2 : ∀ v, (A * A) v v = k := by
    intro v
    simp only [Matrix.mul_apply]
    rw [← hrow v]
    exact Finset.sum_congr rfl fun x _ => by rw [hA x v, hidem]
  have hM : ∀ v, ∑ z, (A * A) v z * s z = ∑ x, A v x * ∑ u, A x u * s u := by
    intro v
    simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun u _ => by ring
  rw [sum_pairSum_update hA hrow hsymm hrow2 hdiag2 s]
  simp only [hM]
  rw [← sum_mulVec_mul_comm hA s (fun v => ∑ u, A v u * s u)]

omit [DecidableEq V] in
-- The sums of the payoffs needed for the drifts.
private theorem sums_payoffVec (hA : ∀ u v, A u v = A v u) (hrow : ∀ u, ∑ v, A u v = k)
    (b c : ℝ) (s : V → ℝ) :
    (∑ u, payoffVec A b c s u = (b - c) * k * ∑ v, s v) ∧
    (∑ u, payoffVec A b c s u * s u =
      b * ∑ v, s v * ∑ u, A v u * s u - c * k * ∑ v, s v ^ 2) ∧
    (∑ v, (∑ u, A v u * s u) * ∑ x, A v x * payoffVec A b c s x =
      b * ∑ v, (∑ u, A v u * s u) * ∑ x, A v x * ∑ u, A x u * s u
        - c * k * ∑ v, (∑ u, A v u * s u) * ∑ u, A v u * s u) := by
  simp only [payoffVec_eq hrow]
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have := sum_sum_mul hA hrow s
    rw [this]
    ring
  · rw [show ∑ u, (b * ∑ y, A u y * s y - c * k * s u) * s u =
        ∑ u, (b * (s u * ∑ y, A u y * s y) - c * k * s u ^ 2) from
      Finset.sum_congr rfl fun u _ => by ring]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  · have : ∀ v, ∑ x, A v x * (b * ∑ y, A x y * s y - c * k * s x) =
        b * ∑ x, A v x * ∑ u, A x u * s u - c * k * ∑ u, A v u * s u := by
      intro v
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun x _ => by ring
    simp only [this]
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun v _ => by ring

-- The death-birth drift `∑_{u,v} p'(u, v) ρ₀(s')`.
private theorem sum_dbDeriv (hA : ∀ u v, A u v = A v u) (hrow : ∀ u, ∑ v, A u v = k)
    (hk : k ≠ 0) (b c : ℝ) (s : V → ℝ) :
    ∑ u, ∑ v, dbDeriv A k b c s u v *
        ((∑ y, Function.update s v (s u) y) / Fintype.card V) =
      (k ^ 2 * (b * ∑ v, s v * ∑ u, A v u * s u - c * k * ∑ v, s v ^ 2)
        - (b * ∑ v, (∑ u, A v u * s u) * ∑ x, A v x * ∑ u, A x u * s u
          - c * k * ∑ v, (∑ u, A v u * s u) * ∑ u, A v u * s u)) /
        ((Fintype.card V : ℝ) ^ 2 * k ^ 2) := by
  obtain ⟨hP, hPs, hAp⟩ := sums_payoffVec hA hrow b c s
  set P := payoffVec A b c s
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  set σ := ∑ y, s y
  set Ap : V → ℝ := fun v => ∑ x, A v x * P x
  have hterm : ∀ u v, dbDeriv A k b c s u v * ((∑ y, Function.update s v (s u) y) / N) =
      (k * σ * (A u v * P u) + k * (A u v * (P u * s u)) - k * (A u v * P u * s v)
        - σ * (A u v * Ap v) - A u v * s u * Ap v + A u v * (Ap v * s v)) / (N ^ 2 * k ^ 2) := by
    intro u v
    rw [sum_update, dbDeriv, hA v u]
    field_simp
    ring
  simp only [hterm, ← Finset.sum_div]
  congr 1
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_sum_mul_left hrow P, sum_sum_mul_left hrow (fun u => P u * s u),
    sum_sum_mul_mul hA P s, sum_sum_mul hA hrow Ap, sum_sum_mul_mul hA s Ap,
    sum_sum_mul hA hrow (fun v => Ap v * s v)]
  have hAp1 : ∑ v, Ap v = k * ∑ u, P u := sum_sum_mul hA hrow P
  have hAp2 : ∑ v, (∑ u, A v u * P u) * s v = ∑ v, Ap v * s v := rfl
  rw [hAp1, hAp2, hP, hPs, hAp]
  ring

-- The birth-death drift.
private theorem sum_bdDeriv (hA : ∀ u v, A u v = A v u) (hrow : ∀ u, ∑ v, A u v = k)
    (hk : k ≠ 0) (hN : (Fintype.card V : ℝ) ≠ 0) (b c : ℝ) (s : V → ℝ) :
    ∑ u, ∑ v, bdDeriv A k b c s u v *
        ((∑ y, Function.update s v (s u) y) / Fintype.card V) =
      (k * (b * ∑ v, s v * ∑ u, A v u * s u - c * k * ∑ v, s v ^ 2)
        - (b * ∑ v, (∑ u, A v u * s u) * ∑ u, A v u * s u
          - c * k * ∑ v, s v * ∑ u, A v u * s u)) / ((Fintype.card V : ℝ) * k) /
        Fintype.card V := by
  obtain ⟨hP, hPs, -⟩ := sums_payoffVec hA hrow b c s
  set P := payoffVec A b c s
  set N : ℝ := (Fintype.card V : ℝ) with hNdef
  set σ := ∑ y, s y
  set SP := ∑ x, P x
  have hterm : ∀ u v, bdDeriv A k b c s u v * ((∑ y, Function.update s v (s u) y) / N) =
      (N * σ * (A u v * P u) + N * (A u v * (P u * s u)) - N * (A u v * P u * s v)
        - SP * σ * A u v - SP * (A u v * s u) + SP * (A u v * s v)) / (N ^ 3 * k) := by
    intro u v
    rw [sum_update, bdDeriv, ← hNdef]
    field_simp
    ring
  simp only [hterm, ← Finset.sum_div]
  have hP2 : ∑ v, (∑ u, A v u * P u) * s v = ∑ v, P v * ∑ u, A v u * s u :=
    sum_mulVec_mul_comm hA P s
  have hPAs : ∑ v, P v * ∑ u, A v u * s u = b * ∑ v, (∑ u, A v u * s u) * ∑ u, A v u * s u
      - c * k * ∑ v, s v * ∑ u, A v u * s u := by
    simp only [P, payoffVec_eq hrow]
    rw [show ∑ v, (b * ∑ y, A v y * s y - c * k * s v) * ∑ u, A v u * s u =
        ∑ v, (b * ((∑ u, A v u * s u) * ∑ u, A v u * s u) - c * k * (s v * ∑ u, A v u * s u))
        from Finset.sum_congr rfl fun v _ => by ring]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [sum_sum_mul_left hrow P, sum_sum_mul_left hrow (fun u => P u * s u),
    sum_sum_mul_mul hA P s, sum_sum_mul_left hrow s, sum_sum_mul hA hrow s, hP2, hPAs, hPs,
    sum_sum_eq hrow]
  field_simp
  ring

-- The pair function `phiDB` solves the first-step equation of the derivative under death-birth
-- updating: its value is the drift plus its neutral one-step average.
private theorem phiDB_poisson (hA : ∀ u v, A u v = A v u) (hrow : ∀ u, ∑ v, A u v = k)
    (hidem : ∀ u v, A u v * A u v = A u v) (hdiag : ∀ v, A v v = 0) (hk : k ≠ 0)
    (hN : (Fintype.card V : ℝ) ≠ 0) (b c : ℝ) (s : V → ℝ) :
    phiDB A k b c s =
      ∑ u, ∑ v, dbDeriv A k b c s u v * ((∑ y, Function.update s v (s u) y) / Fintype.card V) +
        ∑ u, ∑ v, A u v / (Fintype.card V * k) * phiDB A k b c (Function.update s v (s u)) := by
  have hstep : ∑ u, ∑ v, A u v / (Fintype.card V * k) * phiDB A k b c (Function.update s v (s u)) =
      ((b - c * k) * ∑ u, ∑ v, A u v * pairSum (fun _ _ => 1) (Function.update s v (s u))
        - (b - c) * ∑ u, ∑ v, A u v * pairSum A (Function.update s v (s u))
        - b / k * ∑ u, ∑ v, A u v * pairSum (A * A) (Function.update s v (s u))) /
        (2 * Fintype.card V) / (Fintype.card V * k) := by
    have hterm : ∀ u v, A u v / (Fintype.card V * k) * phiDB A k b c (Function.update s v (s u)) =
        ((b - c * k) * (A u v * pairSum (fun _ _ => 1) (Function.update s v (s u)))
          - (b - c) * (A u v * pairSum A (Function.update s v (s u)))
          - b / k * (A u v * pairSum (A * A) (Function.update s v (s u)))) /
          (2 * Fintype.card V) / (Fintype.card V * k) := by
      intro u v
      rw [phiDB]
      field_simp
    simp only [hterm, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hstep, sum_mul_pairSum_update hrow (fun _ _ => (1 : ℝ)), sum_mul_pairSum_update hrow A,
    sum_mul_pairSum_update hrow (A * A), sum_pairSum_update_one hA hrow,
    sum_pairSum_update_adj hA hrow hdiag, sum_pairSum_update_sq hA hrow hidem,
    sum_dbDeriv hA hrow hk, phiDB]
  field_simp
  ring

-- The pair function `phiBD` solves the first-step equation of the derivative under birth-death
-- updating.
private theorem phiBD_poisson (hA : ∀ u v, A u v = A v u) (hrow : ∀ u, ∑ v, A u v = k)
    (hdiag : ∀ v, A v v = 0) (hk : k ≠ 0) (hN : (Fintype.card V : ℝ) ≠ 0) (b c : ℝ)
    (s : V → ℝ) :
    phiBD A k b c s =
      ∑ u, ∑ v, bdDeriv A k b c s u v * ((∑ y, Function.update s v (s u) y) / Fintype.card V) +
        ∑ u, ∑ v, A u v / (Fintype.card V * k) * phiBD A k b c (Function.update s v (s u)) := by
  have hstep : ∑ u, ∑ v, A u v / (Fintype.card V * k) * phiBD A k b c (Function.update s v (s u)) =
      -(b * ∑ u, ∑ v, A u v * pairSum A (Function.update s v (s u))
        + c * k * ∑ u, ∑ v, A u v * pairSum (fun _ _ => 1) (Function.update s v (s u))) /
        (2 * Fintype.card V) / (Fintype.card V * k) := by
    have hterm : ∀ u v, A u v / (Fintype.card V * k) * phiBD A k b c (Function.update s v (s u)) =
        -(b * (A u v * pairSum A (Function.update s v (s u)))
          + c * k * (A u v * pairSum (fun _ _ => 1) (Function.update s v (s u)))) /
          (2 * Fintype.card V) / (Fintype.card V * k) := by
      intro u v
      rw [phiBD]
      field_simp
    simp only [hterm, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum]
  rw [hstep, sum_mul_pairSum_update hrow (fun _ _ => (1 : ℝ)), sum_mul_pairSum_update hrow A,
    sum_pairSum_update_one hA hrow, sum_pairSum_update_adj hA hrow hdiag,
    sum_bdDeriv hA hrow hk hN, phiBD]
  field_simp
  ring

/-! ### The model -/

open Domains.Biology.Ecology.BdDbMoran (replacementMatrix fixationProbFrom
  sum_replacementMatrix_mul replacementMatrix_mem_rowStochastic replacementMatrix_empty_empty
  replacementMatrix_univ_univ exists_pow_pos_univ fixationProbFrom_replacementMatrix_eq)
open Domains.Biology.Ecology.DeathBirthMoran (replace)

-- The indicator of a set of cooperators.
private def ind (S : Finset V) (y : V) : ℝ := if y ∈ S then 1 else 0

omit [Fintype V] in
private theorem ind_replace (S : Finset V) (u v : V) :
    ind (replace S u v) = Function.update (ind S) v (ind S u) := by
  funext y
  by_cases hu : u ∈ S <;> by_cases hy : y = v
  · subst hy
    simp [ind, replace, hu]
  · simp [ind, replace, hu, hy, Function.update]
  · subst hy
    simp [ind, replace, hu]
  · simp [ind, replace, hu, hy, Function.update]

private theorem sum_ind (S : Finset V) : ∑ y, ind S y = S.card := by
  simp [ind]

variable (G : SimpleGraph V) [DecidableRel G.Adj]

/-- **Payoffs in the donation game with all neighbours.** On a finite graph $G$ with adjacency
matrix $A$, when the cooperators are the vertices of $S$, the payoff of the player at $u$ is
$\sum_y A_{uy} (b [y \in S] - c [u \in S])$: $b$ for each cooperating neighbour, minus, if $u$
cooperates, $c$ for each neighbour.

Source: introduced here, for the payoffs of Y.-T. Chen, A. McAvoy and M. A. Nowak, "Fixation
probabilities for any configuration of two strategies on regular graphs", Scientific Reports 6
(2016), 39181, Methods, Eqs. (13) and (19)–(20) (the donation game and the payoffs), which are
stated there for a connected $k$-regular graph. -/
noncomputable def payoff (b c : ℝ) (S : Finset V) (u : V) : ℝ :=
  ∑ y, G.adjMatrix ℝ u y * (b * (if y ∈ S then 1 else 0) - c * (if u ∈ S then 1 else 0))

-- The death-birth weight of the pair `(u, v)`: `v` dies with probability `1 / N`, and its
-- neighbour `u` fills the vacancy with probability proportional to its fitness `1 + w π(u)`.
noncomputable def dbGameWeight (b c w : ℝ) (S : Finset V) (u v : V) : ℝ :=
  1 / Fintype.card V * (G.adjMatrix ℝ v u * (1 + w * payoff G b c S u) /
    ∑ x, G.adjMatrix ℝ v x * (1 + w * payoff G b c S x))

-- The birth-death weight of the pair `(u, v)`: `u` reproduces with probability proportional to
-- its fitness, and its offspring replaces a uniformly random neighbour `v` of `u`.
noncomputable def bdGameWeight (b c w : ℝ) (S : Finset V) (u v : V) : ℝ :=
  (1 + w * payoff G b c S u) / (∑ x, (1 + w * payoff G b c S x)) *
    (G.adjMatrix ℝ u v / ∑ y, G.adjMatrix ℝ u y)

/-- **Death-birth updating of the donation game on a graph.** The matrix, on the sets $S$ of
cooperators of a finite graph $G$ on $N$ vertices with adjacency matrix $A$, of the death-birth
process with selection intensity $w$: the pair $(u, v)$ has the weight
$(1/N) \cdot A_{vu} F(u) / \sum_x A_{vx} F(x)$, where $F = 1 + w \pi$ is the fitness and $\pi$ the
payoff (`payoff`), and the offspring of $u$ takes the place of $v$, so that the next state is
$S \cup \{v\}$ if $u \in S$ and $S \setminus \{v\}$ otherwise (`BdDbMoran.replacementMatrix`). The
entry at $(S, T)$ is the sum of the weights of the pairs whose next state is $T$. The formula is
defined for every $w$, with $x / 0$ read as $0$; when every fitness is positive and every vertex
has a neighbour, the weights are the probabilities of the step in which a uniformly random player
$v$ dies and a neighbour $u$, chosen with probability proportional to its fitness, places an
offspring with its strategy at $v$.

Source: introduced here, for the death-birth process of Y.-T. Chen, A. McAvoy and M. A. Nowak,
"Fixation probabilities for any configuration of two strategies on regular graphs", Scientific
Reports 6 (2016), 39181, Methods, "DB updating", Eq. (21) (the jump probabilities of its rate-$N$
chain), which is stated there for a connected $k$-regular graph. -/
noncomputable def dbGameMatrix (b c w : ℝ) : Matrix (Finset V) (Finset V) ℝ :=
  replacementMatrix (dbGameWeight G b c w)

/-- **Birth-death updating of the donation game on a graph.** The matrix, on the sets $S$ of
cooperators of a finite graph $G$ with adjacency matrix $A$, of the birth-death process with
selection intensity $w$: the pair $(u, v)$ has the weight
$F(u) / \sum_x F(x) \cdot A_{uv} / \sum_y A_{uy}$, where $F = 1 + w \pi$ is the fitness and $\pi$
the payoff (`payoff`), and the offspring of $u$ takes the place of $v$, so that the next state is
$S \cup \{v\}$ if $u \in S$ and $S \setminus \{v\}$ otherwise (`BdDbMoran.replacementMatrix`). The
entry at $(S, T)$ is the sum of the weights of the pairs whose next state is $T$. The formula is
defined for every $w$, with $x / 0$ read as $0$; when every fitness is positive and every vertex
has a neighbour, the weights are the probabilities of the step in which a player $u$, chosen with
probability proportional to its fitness, places an offspring with its strategy at a uniformly
random neighbour $v$ of $u$.

Source: introduced here, for the birth-death process of Y.-T. Chen, A. McAvoy and M. A. Nowak,
"Fixation probabilities for any configuration of two strategies on regular graphs", Scientific
Reports 6 (2016), 39181, Methods, "BD updating", Eq. (55) (the jump probabilities of its chain),
which is stated there for a connected $k$-regular graph. -/
noncomputable def bdGameMatrix (b c w : ℝ) : Matrix (Finset V) (Finset V) ℝ :=
  replacementMatrix (bdGameWeight G b c w)

/-- **Local frequency of cooperators.** $f_1(x, S)$, the fraction of the neighbours of $x$ that
cooperate when the cooperators are the vertices of $S$: $\sum_y A_{xy} [y \in S]$ divided by the
degree of $x$, with $x / 0$ read as $0$ at a vertex without neighbours.

Source: introduced here, for the local frequency $f_1$ of Y.-T. Chen, A. McAvoy and M. A. Nowak,
"Fixation probabilities for any configuration of two strategies on regular graphs", Scientific
Reports 6 (2016), 39181, Methods, Eq. (14), which is stated there for a connected $k$-regular
graph. -/
noncomputable def coopFreq (S : Finset V) (x : V) : ℝ :=
  (∑ y, G.adjMatrix ℝ x y * (if y ∈ S then 1 else 0)) / G.degree x

/-- **Local frequency of defectors.** $f_0(x, S)$, the fraction of the neighbours of $x$ that
defect when the cooperators are the vertices of $S$: $\sum_y A_{xy} [y \notin S]$ divided by the
degree of $x$, with $x / 0$ read as $0$ at a vertex without neighbours.

Source: introduced here, for the local frequency $f_0$ of Y.-T. Chen, A. McAvoy and M. A. Nowak,
"Fixation probabilities for any configuration of two strategies on regular graphs", Scientific
Reports 6 (2016), 39181, Methods, Eq. (14), which is stated there for a connected $k$-regular
graph. -/
noncomputable def defectFreq (S : Finset V) (x : V) : ℝ :=
  (∑ y, G.adjMatrix ℝ x y * (if y ∈ S then 0 else 1)) / G.degree x

/-- **Local frequency of cooperator-defector paths.** $f_{10}(x, S)$, the number of walks
$x \sim y \sim z$ ($z = x$ allowed) with $y$ a cooperator and $z$ a defector when the cooperators
are the vertices of $S$, $\sum_{y,z} A_{xy} A_{yz} [y \in S] [z \notin S]$, divided by the square of
the degree of $x$, with $x / 0$ read as $0$ at a vertex without neighbours.

Source: introduced here, for the local frequency $f_{10}$ of Y.-T. Chen, A. McAvoy and
M. A. Nowak, "Fixation probabilities for any configuration of two strategies on regular graphs",
Scientific Reports 6 (2016), 39181, Methods, Eq. (15), which is stated there for a connected
$k$-regular graph. -/
noncomputable def coopDefectFreq (S : Finset V) (x : V) : ℝ :=
  (∑ y, ∑ z, G.adjMatrix ℝ x y * G.adjMatrix ℝ y z * (if y ∈ S then 1 else 0) *
    (if z ∈ S then 0 else 1)) / (G.degree x : ℝ) ^ 2

open scoped ENNReal in
/-- **Critical benefit-to-cost ratio of a configuration.** For a graph $G$ on $N$ vertices, a
number $k$ and a set $S$ of cooperators, put $\bar f_1$, $\bar f_0$, $\bar f_{10}$ and
$\overline{f_1 f_0}$ for the averages over the vertices of `coopFreq`, `defectFreq`,
`coopDefectFreq` and of the product of the first two, with $x / 0$ read as $0$ (so all four are $0$
when $N = 0$). With $D = N \bar f_1 \bar f_0 - k \bar f_{10} - k \overline{f_1 f_0}$, the critical
ratio is $k (N \bar f_1 \bar f_0 - \bar f_{10}) / D$ when $D > 0$, and $\infty$ otherwise.

Source: introduced here, for the critical benefit-to-cost ratio of Y.-T. Chen, A. McAvoy and
M. A. Nowak, "Fixation probabilities for any configuration of two strategies on regular graphs",
Scientific Reports 6 (2016), 39181, Results, "Critical benefit-to-cost ratios", Eqs. (3)–(7),
which is stated there for a connected $k$-regular graph. -/
noncomputable def criticalRatio (k : ℕ) (S : Finset V) : ℝ≥0∞ :=
  let N : ℝ := Fintype.card V
  let f₁ := (∑ x, coopFreq G S x) / N
  let f₀ := (∑ x, defectFreq G S x) / N
  let f₁₀ := (∑ x, coopDefectFreq G S x) / N
  let f₁f₀ := (∑ x, coopFreq G S x * defectFreq G S x) / N
  if 0 < N * f₁ * f₀ - k * f₁₀ - k * f₁f₀ then
    ENNReal.ofReal (k * (N * f₁ * f₀ - f₁₀) / (N * f₁ * f₀ - k * f₁₀ - k * f₁f₀))
  else ⊤

/-! ### Facts about the adjacency matrix -/

omit [Fintype V] [DecidableEq V] in
private theorem adj_symm (u v : V) : G.adjMatrix ℝ u v = G.adjMatrix ℝ v u := by
  simp [SimpleGraph.adjMatrix_apply, G.adj_comm]

omit [Fintype V] [DecidableEq V] in
private theorem adj_diag (v : V) : G.adjMatrix ℝ v v = 0 := by simp

omit [Fintype V] [DecidableEq V] in
private theorem adj_idem (u v : V) :
    G.adjMatrix ℝ u v * G.adjMatrix ℝ u v = G.adjMatrix ℝ u v := by
  simp only [SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

omit [Fintype V] [DecidableEq V] in
private theorem adj_nonneg (u v : V) : 0 ≤ G.adjMatrix ℝ u v := by
  simp only [SimpleGraph.adjMatrix_apply]
  split_ifs <;> norm_num

omit [DecidableEq V] in
private theorem adj_row {k : ℕ} (hreg : G.IsRegularOfDegree k) (u : V) :
    ∑ v, G.adjMatrix ℝ u v = k := by
  have := G.adjMatrix_mulVec_const_apply_of_regular (α := ℝ) (a := 1) hreg (v := u)
  simpa [Matrix.mulVec, dotProduct] using this

/-! ### Fixation probabilities of replacement processes near a neutral one -/

open Filter Topology

-- For a family of replacement processes whose weights are, near `w = 0`, probabilities that keep
-- every mixed state connected to the monomorphic ones, and that are differentiable at `0`: the
-- neutral fixation probability is `|S| / N` when `|·| / N` is harmonic, and a pair function `Φ`
-- solving the first-step equation of the derivative, vanishing at `∅` and `V`, is the derivative.
omit [DecidableEq V] in
private theorem hasDerivAt_fixationProbFrom [DecidableEq V] {p : ℝ → Finset V → V → V → ℝ}
    {p' : Finset V → V → V → ℝ}
    (hp : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ S u v, 0 ≤ p w S u v)
    (hsum : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ S, ∑ u, ∑ v, p w S u v = 1)
    (hstep : ∀ᶠ w in 𝓝 (0 : ℝ), ∀ S : Finset V, S ≠ ∅ → S ≠ univ →
      ∃ u ∈ S, ∃ v ∉ S, 0 < p w S u v)
    (hderiv : ∀ S u v, HasDerivAt (fun w => p w S u v) (p' S u v) 0)
    (hneutral : ∀ S, ∑ u, ∑ v, p 0 S u v * (((replace S u v).card : ℝ) / Fintype.card V) =
      (S.card : ℝ) / Fintype.card V)
    {Φ : Finset V → ℝ} (hΦ0 : Φ ∅ = 0) (hΦ1 : Φ univ = 0)
    (hΦ : ∀ S, Φ S = ∑ u, ∑ v, p' S u v * (((replace S u v).card : ℝ) / Fintype.card V) +
      ∑ u, ∑ v, p 0 S u v * Φ (replace S u v))
    (hN : (Fintype.card V : ℝ) ≠ 0) (S : Finset V) :
    fixationProbFrom (replacementMatrix (p 0)) S = (S.card : ℝ) / Fintype.card V ∧
      HasDerivAt (fun w => fixationProbFrom (replacementMatrix (p w)) S) (Φ S) 0 := by
  have hp0 := hp.self_of_nhds
  have hsum0 := hsum.self_of_nhds
  have hstep0 := hstep.self_of_nhds
  -- the neutral fixation probabilities
  have hρ0 : ∀ T, fixationProbFrom (replacementMatrix (p 0)) T = (T.card : ℝ) / Fintype.card V := by
    intro T
    refine fixationProbFrom_replacementMatrix_eq hp0 hsum0 hstep0
      (φ := fun T => (T.card : ℝ) / Fintype.card V) (by simp) ?_ ?_ T
    · simp [hN]
    · intro S' _ _
      rw [sum_replacementMatrix_mul, hneutral]
  refine ⟨hρ0 S, ?_⟩
  set B : Set (Finset V) := {∅, univ}
  have hreach : ∀ w, (∀ S u v, 0 ≤ p w S u v) → (∀ S, ∑ u, ∑ v, p w S u v = 1) →
      (∀ S : Finset V, S ≠ ∅ → S ≠ univ → ∃ u ∈ S, ∃ v ∉ S, 0 < p w S u v) →
      ∀ x ∉ B, ∃ n, ∃ b ∈ B, 0 < (replacementMatrix (p w) ^ n) x b := by
    intro w h1 h2 h3 x hx
    have hx0 : x ≠ ∅ := fun h => hx (by simp [B, h])
    obtain ⟨n, hn⟩ := exists_pow_pos_univ h1 h2 h3 hx0
    exact ⟨n, univ, by simp [B], hn⟩
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), replacementMatrix (p t) ∈ Matrix.rowStochastic ℝ (Finset V) ∧
      (∀ b ∈ B, replacementMatrix (p t) b b = 1) ∧
      ∀ x ∉ B, ∃ n, ∃ b ∈ B, 0 < (replacementMatrix (p t) ^ n) x b := by
    filter_upwards [hp, hsum, hstep] with t h1 h2 h3
    refine ⟨replacementMatrix_mem_rowStochastic h1 h2, fun b hb => ?_, hreach t h1 h2 h3⟩
    rcases hb with rfl | rfl
    · exact replacementMatrix_empty_empty h2
    · exact replacementMatrix_univ_univ h2
  have hP' : ∀ x y, HasDerivAt (fun t => replacementMatrix (p t) x y)
      (replacementMatrix p' x y) 0 := by
    intro x y
    simp only [replacementMatrix, Matrix.of_apply]
    exact HasDerivAt.fun_sum fun u _ => HasDerivAt.fun_sum fun v _ =>
      (hderiv x u v).mul_const _
  obtain ⟨h', hh', hB, heq⟩ := Matrix.hasDerivAt_limUnder_pow_apply
    (P := fun t => replacementMatrix (p t)) (B := B) (z := univ) (by simp [B]) hev hP'
  have hid : ∀ x, h' x = Φ x := by
    have hP0 := replacementMatrix_mem_rowStochastic hp0 hsum0
    have key := Matrix.eq_of_harmonic hP0 (hreach 0 hp0 hsum0 hstep0)
      (f := fun x => h' x - Φ x) (g := fun _ => 0) ?_ (fun x _ => by simp) ?_
    · intro x
      exact sub_eq_zero.mp (key x)
    · intro x hx
      have h1 := heq x hx
      have h2 := hΦ x
      have hlim : ∀ y, (limUnder atTop fun n => (replacementMatrix (p 0) ^ n) y univ) =
          (y.card : ℝ) / Fintype.card V := hρ0
      simp only [hlim] at h1
      rw [sum_replacementMatrix_mul, sum_replacementMatrix_mul] at h1
      simp only [mul_sub, Finset.sum_sub_distrib]
      rw [sum_replacementMatrix_mul, sum_replacementMatrix_mul]
      linarith
    · intro b hb
      rcases hb with rfl | rfl
      · simp [hB ∅ (by simp [B]), hΦ0]
      · simp [hB univ (by simp [B]), hΦ1]
  rw [← hid S]
  exact hh' S

/-! ### The donation game near neutrality -/

variable {G} {k : ℕ}

private theorem eventually_fitness_pos (b c : ℝ) :
    ∀ᶠ w in 𝓝 (0 : ℝ), ∀ S : Finset V, ∀ x, 0 < 1 + w * payoff G b c S x := by
  rw [Filter.eventually_all]
  intro S
  rw [Filter.eventually_all]
  intro x
  have hc : Continuous fun w : ℝ => 1 + w * payoff G b c S x := by fun_prop
  exact (hc.tendsto 0).eventually_const_lt (by simp)

omit [DecidableEq V] in
private theorem exists_adj_of_regular (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) (v : V) :
    ∃ x, G.Adj v x := by
  rw [← G.degree_pos_iff_exists_adj, hreg v]
  omega

private theorem sum_adj_fitness_pos (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) {b c w : ℝ}
    {S : Finset V} (hF : ∀ x, 0 < 1 + w * payoff G b c S x) (v : V) :
    0 < ∑ x, G.adjMatrix ℝ v x * (1 + w * payoff G b c S x) := by
  obtain ⟨x, hx⟩ := exists_adj_of_regular hreg hk v
  refine Finset.sum_pos' (fun y _ => mul_nonneg (adj_nonneg G v y) (hF y).le)
    ⟨x, Finset.mem_univ x, ?_⟩
  simp [SimpleGraph.adjMatrix_apply, hx, hF x]

private theorem dbGameWeight_zero (hreg : G.IsRegularOfDegree k) (b c : ℝ) (S : Finset V)
    (u v : V) :
    dbGameWeight G b c 0 S u v = G.adjMatrix ℝ u v / (Fintype.card V * k) := by
  simp only [dbGameWeight, zero_mul, add_zero, mul_one, adj_row G hreg, adj_symm G v u]
  ring

private theorem bdGameWeight_zero (hreg : G.IsRegularOfDegree k) (b c : ℝ) (S : Finset V)
    (u v : V) :
    bdGameWeight G b c 0 S u v = G.adjMatrix ℝ u v / (Fintype.card V * k) := by
  simp only [bdGameWeight, zero_mul, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, adj_row G hreg]
  ring

-- The neutral one-step average of the number of cooperators.
private theorem neutral_card (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    (hN : (Fintype.card V : ℝ) ≠ 0) (S : Finset V) :
    ∑ u, ∑ v, G.adjMatrix ℝ u v / (Fintype.card V * k) *
      (((replace S u v).card : ℝ) / Fintype.card V) = (S.card : ℝ) / Fintype.card V := by
  have hk' : (k : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hrow := adj_row (G := G) hreg
  have hA := adj_symm G
  simp only [← sum_ind, ind_replace, sum_update]
  have hterm : ∀ u v, G.adjMatrix ℝ u v / (Fintype.card V * k) *
      ((∑ y, ind S y + (ind S u - ind S v)) / Fintype.card V) =
      ((∑ y, ind S y) * G.adjMatrix ℝ u v + G.adjMatrix ℝ u v * ind S u
        - G.adjMatrix ℝ u v * ind S v) / ((Fintype.card V : ℝ) ^ 2 * k) := by
    intro u v
    field_simp
    ring
  simp only [hterm, ← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum]
  rw [sum_sum_eq hrow, sum_sum_mul_left hrow, sum_sum_mul hA hrow]
  field_simp
  ring

private theorem payoffVec_ind (b c : ℝ) (S : Finset V) :
    payoffVec (G.adjMatrix ℝ) b c (ind S) = payoff G b c S := rfl

private theorem natCast_ne_zero_of_one_le (hk : 1 ≤ k) : (k : ℝ) ≠ 0 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  linarith

-- The death-birth weights are probabilities near `w = 0` and connect every mixed state onward.
private theorem db_props (hconn : G.Connected) (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    [Nonempty V] (b c : ℝ) :
    (∀ᶠ w in 𝓝 (0 : ℝ), ∀ S u v, 0 ≤ dbGameWeight G b c w S u v) ∧
    (∀ᶠ w in 𝓝 (0 : ℝ), ∀ S, ∑ u, ∑ v, dbGameWeight G b c w S u v = 1) ∧
    (∀ᶠ w in 𝓝 (0 : ℝ), ∀ S : Finset V, S ≠ ∅ → S ≠ univ →
      ∃ u ∈ S, ∃ v ∉ S, 0 < dbGameWeight G b c w S u v) := by
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  refine ⟨?_, ?_, ?_⟩ <;> filter_upwards [eventually_fitness_pos (G := G) b c] with w hF
  · intro S u v
    exact mul_nonneg (by positivity) (div_nonneg (mul_nonneg (adj_nonneg G v u) (hF S u).le)
      (sum_adj_fitness_pos hreg hk (hF S) v).le)
  · intro S
    rw [Finset.sum_comm]
    simp only [dbGameWeight, ← Finset.mul_sum, ← Finset.sum_div]
    simp only [div_self (sum_adj_fitness_pos hreg hk (hF S) _).ne', mul_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
    field_simp
  · intro S hS0 hSU
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
    obtain ⟨z', hz'⟩ : ∃ z', z' ∉ S := by
      by_contra! h
      exact hSU (Finset.eq_univ_of_forall h)
    obtain ⟨x, hx, y, hy, hxy⟩ := SimpleGraph.Preconnected.exists_adj_of_mem_of_notMem
      hconn.preconnected (s := (S : Set V)) (Finset.mem_coe.mpr hz)
      (fun h => hz' (Finset.mem_coe.mp h))
    refine ⟨x, Finset.mem_coe.mp hx, y, fun h => hy (Finset.mem_coe.mpr h), ?_⟩
    have hA : G.adjMatrix ℝ y x = 1 := by simp [SimpleGraph.adjMatrix_apply, hxy.symm]
    simp only [dbGameWeight, hA, one_mul]
    exact mul_pos (by positivity) (div_pos (hF S x) (sum_adj_fitness_pos hreg hk (hF S) y))

-- The birth-death weights are probabilities near `w = 0` and connect every mixed state onward.
private theorem bd_props (hconn : G.Connected) (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    [Nonempty V] (b c : ℝ) :
    (∀ᶠ w in 𝓝 (0 : ℝ), ∀ S u v, 0 ≤ bdGameWeight G b c w S u v) ∧
    (∀ᶠ w in 𝓝 (0 : ℝ), ∀ S, ∑ u, ∑ v, bdGameWeight G b c w S u v = 1) ∧
    (∀ᶠ w in 𝓝 (0 : ℝ), ∀ S : Finset V, S ≠ ∅ → S ≠ univ →
      ∃ u ∈ S, ∃ v ∉ S, 0 < bdGameWeight G b c w S u v) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine ⟨?_, ?_, ?_⟩ <;> filter_upwards [eventually_fitness_pos (G := G) b c] with w hF
  · intro S u v
    have hsum : 0 < ∑ x, (1 + w * payoff G b c S x) :=
      Finset.sum_pos (fun x _ => hF S x) Finset.univ_nonempty
    simp only [bdGameWeight, adj_row G hreg]
    exact mul_nonneg (div_nonneg (hF S u).le hsum.le) (div_nonneg (adj_nonneg G u v) hk'.le)
  · intro S
    have hsum : 0 < ∑ x, (1 + w * payoff G b c S x) :=
      Finset.sum_pos (fun x _ => hF S x) Finset.univ_nonempty
    simp only [bdGameWeight, adj_row G hreg, ← Finset.mul_sum, ← Finset.sum_div]
    simp only [div_self hk'.ne', mul_one, ← Finset.sum_div, div_self hsum.ne']
  · intro S hS0 hSU
    have hsum : 0 < ∑ x, (1 + w * payoff G b c S x) :=
      Finset.sum_pos (fun x _ => hF S x) Finset.univ_nonempty
    obtain ⟨z, hz⟩ := Finset.nonempty_iff_ne_empty.mpr hS0
    obtain ⟨z', hz'⟩ : ∃ z', z' ∉ S := by
      by_contra! h
      exact hSU (Finset.eq_univ_of_forall h)
    obtain ⟨x, hx, y, hy, hxy⟩ := SimpleGraph.Preconnected.exists_adj_of_mem_of_notMem
      hconn.preconnected (s := (S : Set V)) (Finset.mem_coe.mpr hz)
      (fun h => hz' (Finset.mem_coe.mp h))
    refine ⟨x, Finset.mem_coe.mp hx, y, fun h => hy (Finset.mem_coe.mpr h), ?_⟩
    have hA : G.adjMatrix ℝ x y = 1 := by simp [SimpleGraph.adjMatrix_apply, hxy]
    simp only [bdGameWeight, hA, adj_row G hreg]
    exact mul_pos (div_pos (hF S x) hsum) (div_pos one_pos hk')

private theorem hasDerivAt_dbGameWeight (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) (b c : ℝ)
    (S : Finset V) (u v : V) :
    HasDerivAt (fun w => dbGameWeight G b c w S u v)
      (dbDeriv (G.adjMatrix ℝ) k b c (ind S) u v) 0 := by
  have hk' := natCast_ne_zero_of_one_le hk
  have hnum : HasDerivAt (fun w => G.adjMatrix ℝ v u * (1 + w * payoff G b c S u))
      (G.adjMatrix ℝ v u * (1 * payoff G b c S u)) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const (payoff G b c S u)).const_add 1).const_mul _
  have hden : HasDerivAt (fun w => ∑ x, G.adjMatrix ℝ v x * (1 + w * payoff G b c S x))
      (∑ x, G.adjMatrix ℝ v x * (1 * payoff G b c S x)) 0 :=
    HasDerivAt.fun_sum fun x _ =>
      (((hasDerivAt_id (0 : ℝ)).mul_const (payoff G b c S x)).const_add 1).const_mul _
  have hden0 : (∑ x, G.adjMatrix ℝ v x * (1 + 0 * payoff G b c S x)) ≠ 0 := by
    simp only [zero_mul, add_zero, mul_one]
    rw [adj_row G hreg]
    exact hk'
  have h := (hnum.div hden hden0).const_mul (1 / (Fintype.card V : ℝ))
  refine h.congr_deriv ?_
  simp only [dbDeriv, payoffVec_ind, zero_mul, add_zero, mul_one, one_mul, adj_row G hreg]
  ring

private theorem hasDerivAt_bdGameWeight (hreg : G.IsRegularOfDegree k) [Nonempty V] (b c : ℝ)
    (S : Finset V) (u v : V) :
    HasDerivAt (fun w => bdGameWeight G b c w S u v)
      (bdDeriv (G.adjMatrix ℝ) k b c (ind S) u v) 0 := by
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hnum : HasDerivAt (fun w => 1 + w * payoff G b c S u) (1 * payoff G b c S u) 0 :=
    ((hasDerivAt_id (0 : ℝ)).mul_const (payoff G b c S u)).const_add 1
  have hden : HasDerivAt (fun w => ∑ x, (1 + w * payoff G b c S x))
      (∑ x, 1 * payoff G b c S x) 0 :=
    HasDerivAt.fun_sum fun x _ => ((hasDerivAt_id (0 : ℝ)).mul_const (payoff G b c S x)).const_add 1
  have hden0 : (∑ x, (1 + 0 * payoff G b c S x)) ≠ 0 := by simp [hN]
  have hq : HasDerivAt (fun w => (1 + w * payoff G b c S u) / ∑ x, (1 + w * payoff G b c S x))
      ((1 * payoff G b c S u * ∑ x, (1 + 0 * payoff G b c S x) -
        (1 + 0 * payoff G b c S u) * ∑ x, 1 * payoff G b c S x) /
        (∑ x, (1 + 0 * payoff G b c S x)) ^ 2) 0 := hnum.div hden hden0
  have h := hq.mul_const (G.adjMatrix ℝ u v / ∑ y, G.adjMatrix ℝ u y)
  refine h.congr_deriv ?_
  simp only [bdDeriv, payoffVec_ind, zero_mul, add_zero, one_mul, adj_row G hreg,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]

private theorem db_fixation (hconn : G.Connected) (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    [Nonempty V] (b c : ℝ) (S : Finset V) :
    fixationProbFrom (dbGameMatrix G b c 0) S = (S.card : ℝ) / Fintype.card V ∧
      HasDerivAt (fun w => fixationProbFrom (dbGameMatrix G b c w) S)
        (phiDB (G.adjMatrix ℝ) k b c (ind S)) 0 := by
  obtain ⟨hp, hsum, hstep⟩ := db_props hconn hreg hk b c
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hk' := natCast_ne_zero_of_one_le hk
  exact hasDerivAt_fixationProbFrom (p := fun w => dbGameWeight G b c w)
    (p' := fun S u v => dbDeriv (G.adjMatrix ℝ) k b c (ind S) u v) hp hsum hstep
    (fun S u v => hasDerivAt_dbGameWeight hreg hk b c S u v)
    (fun S => by simp only [dbGameWeight_zero hreg]; exact neutral_card hreg hk hN S)
    (Φ := fun T => phiDB (G.adjMatrix ℝ) k b c (ind T)) (by simp [phiDB, pairSum, ind])
    (by simp [phiDB, pairSum, ind])
    (fun S => by
      simp only [dbGameWeight_zero hreg, ← sum_ind, ind_replace]
      exact phiDB_poisson (adj_symm G) (adj_row G hreg) (adj_idem G) (adj_diag G) hk' hN b c
        (ind S))
    hN S

private theorem bd_fixation (hconn : G.Connected) (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    [Nonempty V] (b c : ℝ) (S : Finset V) :
    fixationProbFrom (bdGameMatrix G b c 0) S = (S.card : ℝ) / Fintype.card V ∧
      HasDerivAt (fun w => fixationProbFrom (bdGameMatrix G b c w) S)
        (phiBD (G.adjMatrix ℝ) k b c (ind S)) 0 := by
  obtain ⟨hp, hsum, hstep⟩ := bd_props hconn hreg hk b c
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hk' := natCast_ne_zero_of_one_le hk
  exact hasDerivAt_fixationProbFrom (p := fun w => bdGameWeight G b c w)
    (p' := fun S u v => bdDeriv (G.adjMatrix ℝ) k b c (ind S) u v) hp hsum hstep
    (fun S u v => hasDerivAt_bdGameWeight hreg b c S u v)
    (fun S => by simp only [bdGameWeight_zero hreg]; exact neutral_card hreg hk hN S)
    (Φ := fun T => phiBD (G.adjMatrix ℝ) k b c (ind T)) (by simp [phiBD, pairSum, ind])
    (by simp [phiBD, pairSum, ind])
    (fun S => by
      simp only [bdGameWeight_zero hreg, ← sum_ind, ind_replace]
      exact phiBD_poisson (adj_symm G) (adj_row G hreg) (adj_diag G) hk' hN b c (ind S))
    hN S

-- On a `1`-regular graph each vertex has one neighbour, which takes its place whatever the
-- fitnesses, as long as they are positive.
private theorem dbGameWeight_of_degree_one (hreg : G.IsRegularOfDegree 1) {b c w : ℝ}
    {S : Finset V} (hF : ∀ x, 0 < 1 + w * payoff G b c S x) (u v : V) :
    dbGameWeight G b c w S u v = 1 / Fintype.card V * G.adjMatrix ℝ v u := by
  obtain ⟨u₀, hu₀⟩ := card_eq_one.mp (by
    rw [G.card_neighborFinset_eq_degree, hreg v] : (G.neighborFinset v).card = 1)
  have hadj : ∀ x, G.Adj v x ↔ x = u₀ := fun x => by
    rw [← G.mem_neighborFinset, hu₀, mem_singleton]
  have hsum : ∑ x, G.adjMatrix ℝ v x * (1 + w * payoff G b c S x) =
      1 + w * payoff G b c S u₀ := by
    simp [SimpleGraph.adjMatrix_apply, hadj]
  unfold dbGameWeight
  rw [hsum]
  by_cases hu : u = u₀
  · subst hu
    simp [SimpleGraph.adjMatrix_apply, hadj, (hF u).ne']
  · simp [SimpleGraph.adjMatrix_apply, hadj, hu]

-- On a connected `1`-regular graph death-birth updating is neutral near `w = 0`.
private theorem db_neutral_of_degree_one (hconn : G.Connected) (hreg : G.IsRegularOfDegree 1)
    (b c : ℝ) :
    ∀ᶠ w in 𝓝 (0 : ℝ), ∀ S : Finset V,
      fixationProbFrom (dbGameMatrix G b c w) S = (S.card : ℝ) / Fintype.card V := by
  have : Nonempty V := hconn.nonempty
  filter_upwards [eventually_fitness_pos (G := G) b c] with w hF
  intro S
  have h : dbGameMatrix G b c w = dbGameMatrix G b c 0 := by
    unfold dbGameMatrix
    congr 1
    funext T u v
    rw [dbGameWeight_of_degree_one hreg (hF T), dbGameWeight_of_degree_one hreg (fun x => by simp)]
  rw [h]
  exact (db_fixation hconn hreg le_rfl b c S).1

omit [Fintype V] [DecidableEq V] in
-- A quantity that is eventually at most its value at `0` is not eventually above it.
private theorem not_eventually_lt_of_eventually_le {f : ℝ → ℝ} {a : ℝ}
    (h : ∀ᶠ w in 𝓝[>] (0 : ℝ), f w ≤ a) : ¬ ∀ᶠ w in 𝓝[>] (0 : ℝ), a < f w := by
  intro hfav
  obtain ⟨w, h1, h2⟩ := (hfav.and h).exists
  linarith

/-! ### The local frequencies as pair functions -/

private theorem sum_coopFreq (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) (S : Finset V) :
    ∑ x, coopFreq G S x = ∑ y, ind S y := by
  have hk' := natCast_ne_zero_of_one_le hk
  simp only [coopFreq, hreg _, ← Finset.sum_div]
  have := sum_sum_mul (adj_symm G) (adj_row G hreg) (ind S)
  simp only [ind] at this ⊢
  rw [this]
  field_simp

private theorem sum_defectFreq (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) (S : Finset V) :
    ∑ x, defectFreq G S x = Fintype.card V - ∑ y, ind S y := by
  have hk' := natCast_ne_zero_of_one_le hk
  have h1 : ∀ x y, G.adjMatrix ℝ x y * (if y ∈ S then 0 else 1) =
      G.adjMatrix ℝ x y - G.adjMatrix ℝ x y * ind S y := by
    intro x y
    simp only [ind]
    split_ifs <;> ring
  simp only [defectFreq, hreg _, h1, Finset.sum_sub_distrib, adj_row G hreg, ← Finset.sum_div]
  rw [sum_sum_mul (adj_symm G) (adj_row G hreg) (ind S)]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

private theorem sum_coopDefectFreq (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) (S : Finset V) :
    ∑ x, coopDefectFreq G S x = pairSum (G.adjMatrix ℝ) (ind S) / k := by
  have hk' := natCast_ne_zero_of_one_le hk
  simp only [coopDefectFreq, hreg _, ← Finset.sum_div]
  have h1 : ∑ x, ∑ y, ∑ z, G.adjMatrix ℝ x y * G.adjMatrix ℝ y z * (if y ∈ S then 1 else 0) *
      (if z ∈ S then 0 else 1) =
      ∑ y, ∑ x, G.adjMatrix ℝ y x * (∑ z, ind S y * (1 - ind S z) * G.adjMatrix ℝ y z) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, adj_symm G y x]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [ind]
    split_ifs <;> ring
  rw [h1]
  simp only [← Finset.sum_mul, adj_row G hreg]
  rw [pairSum, ← Finset.mul_sum]
  field_simp

private theorem sum_coopFreq_mul_defectFreq (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    (S : Finset V) :
    ∑ x, coopFreq G S x * defectFreq G S x =
      pairSum (G.adjMatrix ℝ * G.adjMatrix ℝ) (ind S) / (k : ℝ) ^ 2 := by
  have hk' := natCast_ne_zero_of_one_le hk
  simp only [coopFreq, defectFreq, hreg _]
  have h1 : pairSum (G.adjMatrix ℝ * G.adjMatrix ℝ) (ind S) =
      ∑ x, (∑ y, G.adjMatrix ℝ x y * (if y ∈ S then 1 else 0)) *
        ∑ y, G.adjMatrix ℝ x y * (if y ∈ S then 0 else 1) := by
    calc pairSum (G.adjMatrix ℝ * G.adjMatrix ℝ) (ind S)
        = ∑ y, ∑ z, ∑ x, ind S y * (1 - ind S z) * (G.adjMatrix ℝ y x * G.adjMatrix ℝ x z) := by
          simp only [pairSum, Matrix.mul_apply, Finset.mul_sum]
      _ = ∑ y, ∑ x, ∑ z, ind S y * (1 - ind S z) * (G.adjMatrix ℝ y x * G.adjMatrix ℝ x z) :=
          Finset.sum_congr rfl fun y _ => Finset.sum_comm
      _ = ∑ x, ∑ y, ∑ z, ind S y * (1 - ind S z) * (G.adjMatrix ℝ y x * G.adjMatrix ℝ x z) :=
          Finset.sum_comm
      _ = _ := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [adj_symm G y x]
          simp only [ind]
          split_ifs <;> ring
  rw [h1, Finset.sum_div]
  refine Finset.sum_congr rfl fun x _ => ?_
  field_simp

omit [DecidableEq V] in
private theorem pairSum_one (s : V → ℝ) :
    pairSum (fun _ _ => 1) s = (∑ y, s y) * (Fintype.card V - ∑ y, s y) := by
  simp only [pairSum, mul_one, ← Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp [Finset.sum_sub_distrib]

omit [DecidableEq V] in
private theorem pairSum_one_sub {M : Matrix V V ℝ} (hM : ∀ y z, M y z = M z y) (s : V → ℝ) :
    pairSum M (fun y => 1 - s y) = pairSum M s := by
  simp only [pairSum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by rw [hM]; ring

-- The critical ratio in terms of the three pair functions.
open scoped ENNReal in
private noncomputable def ratioQ (N k qJ qA qM : ℝ) : ℝ≥0∞ :=
  if 0 < (k * qJ - k * qA - qM) / (N * k) then
    ENNReal.ofReal (k * ((k * qJ - qA) / (N * k)) / ((k * qJ - k * qA - qM) / (N * k)))
  else ⊤

private theorem criticalRatio_eq (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) [Nonempty V]
    (S : Finset V) :
    criticalRatio G k S = ratioQ (Fintype.card V) k (pairSum (fun _ _ => 1) (ind S))
      (pairSum (G.adjMatrix ℝ) (ind S)) (pairSum (G.adjMatrix ℝ * G.adjMatrix ℝ) (ind S)) := by
  have hk' := natCast_ne_zero_of_one_le hk
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have e1 : (Fintype.card V : ℝ) * ((∑ x, coopFreq G S x) / Fintype.card V) *
      ((∑ x, defectFreq G S x) / Fintype.card V) =
      pairSum (fun _ _ => 1) (ind S) / Fintype.card V := by
    rw [sum_coopFreq hreg hk, sum_defectFreq hreg hk, pairSum_one]
    field_simp
  have e2 : (∑ x, coopDefectFreq G S x) / Fintype.card V =
      pairSum (G.adjMatrix ℝ) (ind S) / (Fintype.card V * k) := by
    rw [sum_coopDefectFreq hreg hk]
    field_simp
  have e3 : (∑ x, coopFreq G S x * defectFreq G S x) / Fintype.card V =
      pairSum (G.adjMatrix ℝ * G.adjMatrix ℝ) (ind S) / (Fintype.card V * k ^ 2) := by
    rw [sum_coopFreq_mul_defectFreq hreg hk]
    field_simp
  have hD : (Fintype.card V : ℝ) * ((∑ x, coopFreq G S x) / Fintype.card V) *
      ((∑ x, defectFreq G S x) / Fintype.card V) - k * ((∑ x, coopDefectFreq G S x) /
        Fintype.card V) - k * ((∑ x, coopFreq G S x * defectFreq G S x) / Fintype.card V) =
      (k * pairSum (fun _ _ => 1) (ind S) - k * pairSum (G.adjMatrix ℝ) (ind S)
        - pairSum (G.adjMatrix ℝ * G.adjMatrix ℝ) (ind S)) / (Fintype.card V * k) := by
    rw [e1, e2, e3]
    field_simp
  have hE : (Fintype.card V : ℝ) * ((∑ x, coopFreq G S x) / Fintype.card V) *
      ((∑ x, defectFreq G S x) / Fintype.card V) - (∑ x, coopDefectFreq G S x) /
        Fintype.card V =
      (k * pairSum (fun _ _ => 1) (ind S) - pairSum (G.adjMatrix ℝ) (ind S)) /
        (Fintype.card V * k) := by
    rw [e1, e2]
    field_simp
  simp only [criticalRatio, ratioQ]
  rw [hD, hE]

private theorem phiDB_ind (hk : 1 ≤ k) [Nonempty V]
    (b c : ℝ) (S : Finset V) :
    phiDB (G.adjMatrix ℝ) k b c (ind S) =
      (b * ((k * pairSum (fun _ _ => 1) (ind S) - k * pairSum (G.adjMatrix ℝ) (ind S)
        - pairSum (G.adjMatrix ℝ * G.adjMatrix ℝ) (ind S)) / (Fintype.card V * k))
      - c * k * ((k * pairSum (fun _ _ => 1) (ind S) - pairSum (G.adjMatrix ℝ) (ind S)) /
        (Fintype.card V * k))) / 2 := by
  have hk' := natCast_ne_zero_of_one_le hk
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [phiDB]
  field_simp
  ring

private theorem phiBD_ind (b c : ℝ) (S : Finset V) :
    phiBD (G.adjMatrix ℝ) k b c (ind S) =
      -(b * pairSum (G.adjMatrix ℝ) (ind S) + c * k * pairSum (fun _ _ => 1) (ind S)) /
        (2 * Fintype.card V) := rfl

omit [Fintype V] in
private theorem ind_nonneg (S : Finset V) (y : V) : 0 ≤ ind S y := by
  simp only [ind]
  split_ifs <;> norm_num

omit [Fintype V] in
private theorem one_sub_ind_nonneg (S : Finset V) (y : V) : 0 ≤ 1 - ind S y := by
  simp only [ind]
  split_ifs <;> norm_num

-- Bounds on the pair functions of an indicator.
private theorem pairSum_adj_nonneg (S : Finset V) : 0 ≤ pairSum (G.adjMatrix ℝ) (ind S) :=
  Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (ind_nonneg S y) (one_sub_ind_nonneg S z)) (adj_nonneg G y z)

private theorem pairSum_sq_nonneg (S : Finset V) :
    0 ≤ pairSum (G.adjMatrix ℝ * G.adjMatrix ℝ) (ind S) :=
  Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (ind_nonneg S y) (one_sub_ind_nonneg S z))
      (Finset.sum_nonneg fun x _ => mul_nonneg (adj_nonneg G y x) (adj_nonneg G x z))

private theorem pairSum_adj_le_left (hreg : G.IsRegularOfDegree k) (S : Finset V) :
    pairSum (G.adjMatrix ℝ) (ind S) ≤ k * S.card := by
  rw [← sum_ind, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have : ∑ z, ind S y * (1 - ind S z) * G.adjMatrix ℝ y z ≤ ∑ z, ind S y * G.adjMatrix ℝ y z :=
    Finset.sum_le_sum fun z _ => by
      have h := mul_nonneg (mul_nonneg (ind_nonneg S y) (ind_nonneg S z)) (adj_nonneg G y z)
      nlinarith
  rw [← Finset.mul_sum, adj_row G hreg] at this
  linarith

private theorem pairSum_adj_le_right (hreg : G.IsRegularOfDegree k) (S : Finset V) :
    pairSum (G.adjMatrix ℝ) (ind S) ≤ k * (Fintype.card V - S.card) := by
  have h := pairSum_adj_le_left (G := G) hreg Sᶜ
  have hc : ind Sᶜ = fun y => 1 - ind S y := by
    funext y
    simp only [ind, Finset.mem_compl]
    split_ifs <;> simp
  rw [hc, pairSum_one_sub (adj_symm G), Finset.card_compl] at h
  rwa [Nat.cast_sub (Finset.card_le_univ S)] at h

-- For `k ≥ 2` and a mixed configuration, `k Q_J > Q_A`.
private theorem kQJ_sub_QA_pos (hreg : G.IsRegularOfDegree k) (hk : 2 ≤ k) {S : Finset V}
    (hS : S.Nonempty) (hSU : S ≠ univ) :
    0 < k * pairSum (fun _ _ => 1) (ind S) - pairSum (G.adjMatrix ℝ) (ind S) := by
  obtain ⟨x, hx⟩ := hS
  have hNk : k + 1 ≤ Fintype.card V := by
    have := G.degree_lt_card_verts x
    rw [hreg x] at this
    omega
  have hσ1 : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
  have hσN : S.card + 1 ≤ Fintype.card V := (Finset.card_lt_iff_ne_univ _).mpr hSU
  have hle1 := pairSum_adj_le_left (G := G) hreg S
  have hle2 := pairSum_adj_le_right (G := G) hreg S
  rw [pairSum_one, sum_ind]
  have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hNk' : (k : ℝ) + 1 ≤ Fintype.card V := by exact_mod_cast hNk
  have hσN' : (S.card : ℝ) + 1 ≤ Fintype.card V := by exact_mod_cast hσN
  rcases Nat.lt_or_ge S.card 2 with h | h
  · have h1 : S.card = 1 := by omega
    rw [h1] at hle1 ⊢
    push_cast at hle1 ⊢
    nlinarith
  · have h2 : (2 : ℝ) ≤ S.card := by exact_mod_cast h
    have h3 : 0 < (k : ℝ) * (Fintype.card V - S.card) * (S.card - 1) := by
      apply mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
    nlinarith

private theorem freq_eq (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) [Nonempty V]
    (S : Finset V) :
    (Fintype.card V : ℝ) * ((∑ x, coopFreq G S x) / Fintype.card V) *
        ((∑ x, defectFreq G S x) / Fintype.card V) =
      pairSum (fun _ _ => 1) (ind S) / Fintype.card V ∧
    (∑ x, coopDefectFreq G S x) / Fintype.card V =
      pairSum (G.adjMatrix ℝ) (ind S) / (Fintype.card V * k) ∧
    (∑ x, coopFreq G S x * defectFreq G S x) / Fintype.card V =
      pairSum (G.adjMatrix ℝ * G.adjMatrix ℝ) (ind S) / (Fintype.card V * k ^ 2) := by
  have hk' := natCast_ne_zero_of_one_le hk
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨?_, ?_, ?_⟩
  · rw [sum_coopFreq hreg hk, sum_defectFreq hreg hk, pairSum_one]
    field_simp
  · rw [sum_coopDefectFreq hreg hk]
    field_simp
  · rw [sum_coopFreq_mul_defectFreq hreg hk]
    field_simp

private theorem eventually_fixation_monomorphic (hconn : G.Connected)
    (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) [Nonempty V] (b c : ℝ) :
    ∀ᶠ w in 𝓝 (0 : ℝ), fixationProbFrom (bdGameMatrix G b c w) ∅ = 0 ∧
      fixationProbFrom (bdGameMatrix G b c w) univ = 1 := by
  obtain ⟨hp, hsum, -⟩ := bd_props hconn hreg hk b c
  filter_upwards [hp, hsum] with w h1 h2
  have hP := replacementMatrix_mem_rowStochastic h1 h2
  exact ⟨Matrix.limUnder_pow_apply_eq_zero_of_absorbing hP (replacementMatrix_empty_empty h2)
    (Finset.univ_nonempty.ne_empty.symm), Matrix.limUnder_pow_apply_self_of_absorbing hP
      (replacementMatrix_univ_univ h2)⟩

-- Birth-death updating never favours cooperation.
private theorem bd_not_favoured (hconn : G.Connected) (hreg : G.IsRegularOfDegree k)
    (hk : 1 ≤ k) {b c : ℝ} (hc : 0 < c) (hcb : c < b) (S : Finset V) :
    ¬ ∀ᶠ w in 𝓝[>] (0 : ℝ), (S.card : ℝ) / Fintype.card V <
      fixationProbFrom (bdGameMatrix G b c w) S := by
  have : Nonempty V := hconn.nonempty
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hev := (eventually_fixation_monomorphic hconn hreg hk b c).filter_mono
    (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  intro hfav
  by_cases hS0 : S = ∅
  · subst hS0
    obtain ⟨w, hw1, hw2⟩ := (hfav.and hev).exists
    simp [hw2.1] at hw1
  by_cases hSU : S = univ
  · subst hSU
    obtain ⟨w, hw1, hw2⟩ := (hfav.and hev).exists
    rw [hw2.2, Finset.card_univ, div_self hN.ne'] at hw1
    exact lt_irrefl _ hw1
  have hSne : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hS0
  obtain ⟨h0, hd⟩ := bd_fixation hconn hreg hk b c S
  have hneg : phiBD (G.adjMatrix ℝ) k b c (ind S) < 0 := by
    rw [phiBD_ind]
    have hQA := pairSum_adj_nonneg (G := G) S
    have hQJ : 0 < pairSum (fun _ _ => 1) (ind S) := by
      rw [pairSum_one, sum_ind]
      have h1 : (0 : ℝ) < S.card := by exact_mod_cast Finset.card_pos.mpr hSne
      have h2 : (S.card : ℝ) < Fintype.card V := by
        exact_mod_cast (Finset.card_lt_iff_ne_univ _).mpr hSU
      nlinarith
    have hk' : (0 : ℝ) < k := by exact_mod_cast hk
    apply div_neg_of_neg_of_pos _ (by positivity)
    have : 0 < b * pairSum (G.adjMatrix ℝ) (ind S) + c * k * pairSum (fun _ _ => 1) (ind S) := by
      have := mul_pos (mul_pos hc hk') hQJ
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ b) hQA]
    linarith
  have hlt := (MathlibExt.Analysis.Calculus.eventually_lt_of_hasDerivAt_neg hd hneg).1
  obtain ⟨w, hw1, hw2⟩ := (hfav.and hlt).exists
  rw [h0] at hw2
  exact lt_asymm hw1 hw2

open scoped ENNReal in
-- Death-birth updating: the critical ratio is positive, and the two strict comparisons decide.
private theorem db_clauses (hconn : G.Connected) (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    {b c : ℝ} (hc : 0 < c) (hcb : c < b) {S : Finset V} (hS : S.Nonempty) (hSU : S ≠ univ) :
    0 < criticalRatio G k S ∧
    (criticalRatio G k S < ENNReal.ofReal (b / c) → ∀ᶠ w in 𝓝[>] (0 : ℝ),
      (S.card : ℝ) / Fintype.card V < fixationProbFrom (dbGameMatrix G b c w) S) ∧
    (2 ≤ k → ENNReal.ofReal (b / c) < criticalRatio G k S → ∀ᶠ w in 𝓝[>] (0 : ℝ),
      fixationProbFrom (dbGameMatrix G b c w) S < (S.card : ℝ) / Fintype.card V) := by
  have : Nonempty V := hconn.nonempty
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨h0, hd⟩ := db_fixation hconn hreg hk b c S
  rw [phiDB_ind hk] at hd
  rw [criticalRatio_eq hreg hk S]
  have hQA := pairSum_adj_nonneg (G := G) S
  have hQM := pairSum_sq_nonneg (G := G) S
  set QJ := pairSum (fun _ _ => (1 : ℝ)) (ind S)
  set QA := pairSum (G.adjMatrix ℝ) (ind S)
  set QM := pairSum (G.adjMatrix ℝ * G.adjMatrix ℝ) (ind S)
  set D := (k * QJ - k * QA - QM) / (Fintype.card V * k)
  set E := (k * QJ - QA) / (Fintype.card V * k)
  have hED : D ≤ E := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith
  have hbc : 0 < b / c := div_pos (by linarith) hc
  refine ⟨?_, fun hlt => ?_, fun hk2 hlt => ?_⟩
  · simp only [ratioQ]
    split_ifs with hD
    · exact ENNReal.ofReal_pos.mpr (div_pos (mul_pos hk' (by linarith)) hD)
    · exact ENNReal.zero_lt_top
  · simp only [ratioQ] at hlt
    split_ifs at hlt with hD
    · rw [ENNReal.ofReal_lt_ofReal_iff hbc, div_lt_div_iff₀ hD hc] at hlt
      have hpos : 0 < (b * D - c * k * E) / 2 := by nlinarith
      have := (MathlibExt.Analysis.Calculus.eventually_lt_of_hasDerivAt_pos hd hpos).1
      simpa [h0] using this
    · exact absurd hlt not_top_lt
  · have hneg : (b * D - c * k * E) / 2 < 0 := by
      simp only [ratioQ] at hlt
      split_ifs at hlt with hD
      · have hE : 0 < E := lt_of_lt_of_le hD hED
        rw [ENNReal.ofReal_lt_ofReal_iff (div_pos (mul_pos hk' hE) hD),
          div_lt_div_iff₀ hc hD] at hlt
        nlinarith
      · have hE : 0 < E := div_pos (kQJ_sub_QA_pos hreg hk2 hS hSU) (by positivity)
        have hD' := not_lt.mp hD
        nlinarith [mul_pos (mul_pos hc hk') hE]
    have := (MathlibExt.Analysis.Calculus.eventually_lt_of_hasDerivAt_neg hd hneg).1
    simpa [h0] using this

open scoped ENNReal in
-- Below the critical ratio, death-birth updating does not favour cooperation, for every `k ≥ 1`.
private theorem db_not_favoured (hconn : G.Connected) (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    {b c : ℝ} (hc : 0 < c) (hcb : c < b) {S : Finset V} (hS : S.Nonempty) (hSU : S ≠ univ)
    (hlt : ENNReal.ofReal (b / c) < criticalRatio G k S) :
    ¬ ∀ᶠ w in 𝓝[>] (0 : ℝ),
      (S.card : ℝ) / Fintype.card V < fixationProbFrom (dbGameMatrix G b c w) S := by
  refine not_eventually_lt_of_eventually_le ?_
  rcases Nat.lt_or_ge k 2 with h1 | h2
  · obtain rfl : k = 1 := by omega
    filter_upwards [(db_neutral_of_degree_one hconn hreg b c).filter_mono nhdsWithin_le_nhds]
      with w hw
    exact (hw S).le
  · filter_upwards [(db_clauses hconn hreg hk hc hcb hS hSU).2.2 h2 hlt] with w hw
    exact hw.le

open scoped ENNReal in
-- Swapping cooperators and defectors leaves the critical ratio unchanged.
private theorem criticalRatio_compl (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k) [Nonempty V]
    (S : Finset V) : criticalRatio G k Sᶜ = criticalRatio G k S := by
  have hc : ind Sᶜ = fun y => 1 - ind S y := by
    funext y
    simp only [ind, Finset.mem_compl]
    split_ifs <;> simp
  have hsq : ∀ y z, (G.adjMatrix ℝ * G.adjMatrix ℝ) y z = (G.adjMatrix ℝ * G.adjMatrix ℝ) z y := by
    intro y z
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [adj_symm G y x, adj_symm G x z]; ring
  rw [criticalRatio_eq hreg hk, criticalRatio_eq hreg hk, hc,
    pairSum_one_sub (M := fun _ _ => (1 : ℝ)) (fun _ _ => rfl),
    pairSum_one_sub (M := G.adjMatrix ℝ) (adj_symm G), pairSum_one_sub hsq]

open scoped ENNReal in
-- The critical ratio of a single cooperator.
private theorem criticalRatio_singleton (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    [Nonempty V] (x : V) :
    criticalRatio G k {x} = if 2 * k < Fintype.card V then
      ENNReal.ofReal ((Fintype.card V - 2) / (Fintype.card V / k - 2)) else ⊤ := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hindx : ∀ y, ind {x} y = if y = x then 1 else 0 := fun y => by simp [ind]
  have hQJ : pairSum (fun _ _ => 1) (ind {x}) = 1 * (Fintype.card V - 1) := by
    rw [pairSum_one, sum_ind]
    simp
  have hsingle : ∀ M : Matrix V V ℝ, pairSum M (ind {x}) = ∑ z, M x z - M x x := by
    intro M
    rw [pairSum, Finset.sum_eq_single x (fun y _ hy => by simp [hindx, hy]) (by simp)]
    have : ∀ z, ind {x} x * (1 - ind {x} z) * M x z = M x z - (if z = x then M x z else 0) := by
      intro z
      rw [hindx, hindx]
      split_ifs <;> simp_all
    simp only [this, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hQA : pairSum (G.adjMatrix ℝ) (ind {x}) = k := by
    rw [hsingle, adj_row G hreg, adj_diag, sub_zero]
  have hQM : pairSum (G.adjMatrix ℝ * G.adjMatrix ℝ) (ind {x}) = k * k - k := by
    have hrow2 : ∑ z, (G.adjMatrix ℝ * G.adjMatrix ℝ) x z = k * k := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, adj_row G hreg, ← Finset.sum_mul]
    have hdiag2 : (G.adjMatrix ℝ * G.adjMatrix ℝ) x x = k := by
      simp only [Matrix.mul_apply]
      rw [← adj_row G hreg x]
      exact Finset.sum_congr rfl fun y _ => by rw [adj_symm G y x, adj_idem]
    rw [hsingle, hrow2, hdiag2]
  rw [criticalRatio_eq hreg hk, hQJ, hQA, hQM]
  simp only [ratioQ]
  have hD : ((k : ℝ) * (1 * (Fintype.card V - 1)) - k * k - (k * k - k)) / (Fintype.card V * k) =
      (Fintype.card V - 2 * k) / Fintype.card V := by
    field_simp
    ring
  have hcond : (0 : ℝ) < (Fintype.card V - 2 * k) / Fintype.card V ↔ 2 * k < Fintype.card V := by
    rw [div_pos_iff_of_pos_right hN, sub_pos]
    exact_mod_cast Iff.rfl
  rw [hD]
  split_ifs with h1 h2 h2
  · congr 1
    have h2' : (2 : ℝ) * k < Fintype.card V := by exact_mod_cast h2
    field_simp
    ring
  · exact absurd (hcond.mp h1) h2
  · exact absurd (hcond.mpr h2) h1
  · rfl

-- The number of `n`-sets containing `y` and not `z`, for `y ≠ z`.
private theorem card_filter_mem_notMem {n : ℕ} (hn : 1 ≤ n) {y z : V} (hyz : y ≠ z) :
    ((powersetCard n univ).filter fun S => y ∈ S ∧ z ∉ S).card =
      (Fintype.card V - 2).choose (n - 1) := by
  have ht : ((univ.erase y).erase z).card = Fintype.card V - 2 := by
    rw [Finset.card_erase_of_mem (by simp [Ne.symm hyz]), Finset.card_erase_of_mem (by simp),
      Finset.card_univ]
    omega
  rw [← ht, ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun S => S.erase y) (fun T => insert y T) ?_ ?_ ?_ ?_
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard] at hS ⊢
    refine ⟨fun x hx => ?_, ?_⟩
    · simp only [Finset.mem_erase] at hx ⊢
      exact ⟨fun h => hS.2.2 (h ▸ hx.2), hx.1, Finset.mem_univ _⟩
    · rw [Finset.card_erase_of_mem hS.2.1, hS.1.2]
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
    have hyT : y ∉ T := fun h => by simpa using hT.1 h
    refine ⟨⟨Finset.subset_univ _, ?_⟩, Finset.mem_insert_self _ _, ?_⟩
    · rw [Finset.card_insert_of_notMem hyT, hT.2]
      omega
    · simp only [Finset.mem_insert, not_or]
      exact ⟨Ne.symm hyz, fun h => by simpa using hT.1 h⟩
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_filter] at hS
    exact Finset.insert_erase hS.2.1
  · intro T hT
    simp only [Finset.mem_coe, Finset.mem_powersetCard] at hT
    exact Finset.erase_insert (fun h => by simpa using hT.1 h)

-- Summing a pair function over all `n`-sets.
private theorem sum_powersetCard_pairSum {n : ℕ} (hn : 1 ≤ n) (M : Matrix V V ℝ) :
    ∑ S ∈ powersetCard n univ, pairSum M (ind S) =
      ((Fintype.card V - 2).choose (n - 1) : ℝ) * ∑ y, ∑ z, (if y = z then 0 else M y z) := by
  simp only [pairSum]
  rw [Finset.sum_comm]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Finset.sum_mul]
  by_cases hyz : y = z
  · subst hyz
    rw [Finset.sum_eq_zero fun S _ => by simp only [ind]; split_ifs <;> simp]
    simp
  · have : ∑ S ∈ powersetCard n univ, ind S y * (1 - ind S z) =
        ((powersetCard n univ).filter fun S => y ∈ S ∧ z ∉ S).card := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun S _ => ?_
      simp only [ind]
      split_ifs <;> simp_all
    rw [this, card_filter_mem_notMem hn hyz, ite_eq_right_iff.mpr (fun h => absurd h hyz)]

private theorem sum_offdiag_one :
    ∑ y : V, ∑ z : V, (if y = z then (0 : ℝ) else 1) =
      (Fintype.card V : ℝ) * (Fintype.card V - 1) := by
  have : ∀ y : V, ∑ z : V, (if y = z then (0 : ℝ) else 1) = Fintype.card V - 1 := by
    intro y
    have h := Finset.sum_ite_eq (s := (univ : Finset V)) y (fun _ => (1 : ℝ))
    simp only [Finset.mem_univ, ite_true] at h
    have h2 : ∑ z : V, (if y = z then (0 : ℝ) else 1) =
        ∑ z : V, (1 : ℝ) - ∑ z : V, (if y = z then (1 : ℝ) else 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
    rw [h2, h]
    simp
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

private theorem sum_offdiag_adj (hreg : G.IsRegularOfDegree k) :
    ∑ y, ∑ z, (if y = z then (0 : ℝ) else G.adjMatrix ℝ y z) = Fintype.card V * k := by
  have : ∀ y z, (if y = z then (0 : ℝ) else G.adjMatrix ℝ y z) = G.adjMatrix ℝ y z := by
    intro y z
    split_ifs with h
    · subst h
      simp
    · rfl
  simp only [this]
  exact sum_sum_eq (adj_row G hreg)

private theorem sum_offdiag_sq (hreg : G.IsRegularOfDegree k) :
    ∑ y, ∑ z, (if y = z then (0 : ℝ) else (G.adjMatrix ℝ * G.adjMatrix ℝ) y z) =
      Fintype.card V * (k * k - k) := by
  have : ∀ y, ∑ z, (if y = z then (0 : ℝ) else (G.adjMatrix ℝ * G.adjMatrix ℝ) y z) =
      k * k - k := by
    intro y
    have h2 : ∑ z, (if y = z then (0 : ℝ) else (G.adjMatrix ℝ * G.adjMatrix ℝ) y z) =
        ∑ z, (G.adjMatrix ℝ * G.adjMatrix ℝ) y z -
          ∑ z, (if y = z then (G.adjMatrix ℝ * G.adjMatrix ℝ) y z else 0) := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun z _ => by split_ifs <;> simp
    rw [h2, Finset.sum_ite_eq]
    simp only [Finset.mem_univ, ite_true]
    have hrow2 : ∑ z, (G.adjMatrix ℝ * G.adjMatrix ℝ) y z = k * k := by
      simp only [Matrix.mul_apply]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, adj_row G hreg, ← Finset.sum_mul]
    have hdiag2 : (G.adjMatrix ℝ * G.adjMatrix ℝ) y y = k := by
      simp only [Matrix.mul_apply]
      rw [← adj_row G hreg y]
      exact Finset.sum_congr rfl fun x _ => by rw [adj_symm G x y, adj_idem]
    rw [hrow2, hdiag2]
  simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

open scoped ENNReal in
-- Death-birth updating from a uniformly random configuration with `n` cooperators.
private theorem db_uniform (hconn : G.Connected) (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    {b c : ℝ} (hc : 0 < c) (hcb : c < b) {n : ℕ} (hn0 : 0 < n) (hnN : n < Fintype.card V) :
    ((if 2 * k < Fintype.card V then
        ENNReal.ofReal ((Fintype.card V - 2) / (Fintype.card V / k - 2)) else ⊤) <
        ENNReal.ofReal (b / c) →
      ∀ᶠ w in 𝓝[>] (0 : ℝ), (n : ℝ) / Fintype.card V <
        (∑ S ∈ powersetCard n univ, fixationProbFrom (dbGameMatrix G b c w) S) /
          (Fintype.card V).choose n) ∧
    (2 ≤ k → ENNReal.ofReal (b / c) < (if 2 * k < Fintype.card V then
        ENNReal.ofReal ((Fintype.card V - 2) / (Fintype.card V / k - 2)) else ⊤) →
      ∀ᶠ w in 𝓝[>] (0 : ℝ),
        (∑ S ∈ powersetCard n univ, fixationProbFrom (dbGameMatrix G b c w) S) /
          (Fintype.card V).choose n < (n : ℝ) / Fintype.card V) := by
  have : Nonempty V := hconn.nonempty
  have hN : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hchoose : (0 : ℝ) < (Fintype.card V).choose n := by
    exact_mod_cast Nat.choose_pos hnN.le
  have hcn : (0 : ℝ) < ((Fintype.card V - 2).choose (n - 1) : ℕ) := by
    exact_mod_cast Nat.choose_pos (by omega)
  -- the averaged fixation probability and its derivative
  have hd : HasDerivAt (fun w => (∑ S ∈ powersetCard n univ,
      fixationProbFrom (dbGameMatrix G b c w) S) / (Fintype.card V).choose n)
      ((∑ S ∈ powersetCard n univ, phiDB (G.adjMatrix ℝ) k b c (ind S)) /
        (Fintype.card V).choose n) 0 :=
    (HasDerivAt.fun_sum fun S _ => (db_fixation hconn hreg hk b c S).2).div_const _
  have h0 : (∑ S ∈ powersetCard n univ, fixationProbFrom (dbGameMatrix G b c 0) S) /
      (Fintype.card V).choose n = (n : ℝ) / Fintype.card V := by
    rw [Finset.sum_congr rfl fun S hS => by
      rw [(db_fixation hconn hreg hk b c S).1, (Finset.mem_powersetCard.mp hS).2]]
    rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
    field_simp
  have hsum : ∑ S ∈ powersetCard n univ, phiDB (G.adjMatrix ℝ) k b c (ind S) =
      ((Fintype.card V - 2).choose (n - 1) : ℕ) / 2 *
        (b * (Fintype.card V - 2 * k) - c * k * (Fintype.card V - 2)) := by
    simp only [phiDB, ← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum]
    rw [sum_powersetCard_pairSum hn0 (fun _ _ => (1 : ℝ)), sum_powersetCard_pairSum hn0,
      sum_powersetCard_pairSum hn0, sum_offdiag_one, sum_offdiag_adj hreg,
      sum_offdiag_sq hreg]
    field_simp
    ring
  have hNk : (k : ℝ) + 1 ≤ Fintype.card V := by
    obtain ⟨x⟩ := ‹Nonempty V›
    have := G.degree_lt_card_verts x
    rw [hreg x] at this
    exact_mod_cast this
  have hbc : 0 < b / c := div_pos (by linarith) hc
  refine ⟨fun hlt => ?_, fun hk2 hlt => ?_⟩
  · split_ifs at hlt with h2k
    · have h2k' : (2 : ℝ) * k < Fintype.card V := by exact_mod_cast h2k
      rw [ENNReal.ofReal_lt_ofReal_iff hbc] at hlt
      have hden : (0 : ℝ) < Fintype.card V / k - 2 := by
        rw [sub_pos, lt_div_iff₀ hk']
        linarith
      rw [div_lt_div_iff₀ hden hc] at hlt
      have hpos : 0 < (∑ S ∈ powersetCard n univ, phiDB (G.adjMatrix ℝ) k b c (ind S)) /
          (Fintype.card V).choose n := by
        rw [hsum]
        apply div_pos _ hchoose
        apply mul_pos (by positivity)
        have : (Fintype.card V - 2 : ℝ) * c * k < b * (Fintype.card V - 2 * k) := by
          have e : (Fintype.card V : ℝ) / k - 2 = (Fintype.card V - 2 * k) / k := by
            field_simp
          rw [e] at hlt
          field_simp at hlt
          linarith
        linarith
      have := (MathlibExt.Analysis.Calculus.eventually_lt_of_hasDerivAt_pos hd hpos).1
      simpa [h0] using this
    · exact absurd hlt not_top_lt
  · have hneg : (∑ S ∈ powersetCard n univ, phiDB (G.adjMatrix ℝ) k b c (ind S)) /
        (Fintype.card V).choose n < 0 := by
      rw [hsum]
      apply div_neg_of_neg_of_pos _ hchoose
      apply mul_neg_of_pos_of_neg (by positivity)
      have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
      split_ifs at hlt with h2k
      · have h2k' : (2 : ℝ) * k < Fintype.card V := by exact_mod_cast h2k
        have hden : (0 : ℝ) < Fintype.card V / k - 2 := by
          rw [sub_pos, lt_div_iff₀ hk']
          linarith
        rw [ENNReal.ofReal_lt_ofReal_iff (div_pos (by linarith) hden),
          div_lt_div_iff₀ hc hden] at hlt
        have e : (Fintype.card V : ℝ) / k - 2 = (Fintype.card V - 2 * k) / k := by
          field_simp
        rw [e] at hlt
        field_simp at hlt
        linarith
      · have h2k' : (Fintype.card V : ℝ) ≤ 2 * k := by exact_mod_cast not_lt.mp h2k
        nlinarith [mul_pos (mul_pos hc hk') (by linarith : (0 : ℝ) < Fintype.card V - 2)]
    have := (MathlibExt.Analysis.Calculus.eventually_lt_of_hasDerivAt_neg hd hneg).1
    simpa [h0] using this

open scoped ENNReal in
-- Below the critical ratio of a random configuration, death-birth updating does not favour
-- cooperation, for every `k ≥ 1`.
private theorem db_uniform_not_favoured (hconn : G.Connected) (hreg : G.IsRegularOfDegree k)
    (hk : 1 ≤ k) {b c : ℝ} (hc : 0 < c) (hcb : c < b) {n : ℕ} (hn0 : 0 < n)
    (hnN : n < Fintype.card V)
    (hlt : ENNReal.ofReal (b / c) < (if 2 * k < Fintype.card V then
        ENNReal.ofReal ((Fintype.card V - 2) / (Fintype.card V / k - 2)) else ⊤)) :
    ¬ ∀ᶠ w in 𝓝[>] (0 : ℝ), (n : ℝ) / Fintype.card V <
      (∑ S ∈ powersetCard n univ, fixationProbFrom (dbGameMatrix G b c w) S) /
        (Fintype.card V).choose n := by
  refine not_eventually_lt_of_eventually_le ?_
  rcases Nat.lt_or_ge k 2 with h1 | h2
  · obtain rfl : k = 1 := by omega
    have hchoose : (0 : ℝ) < (Fintype.card V).choose n := by
      exact_mod_cast Nat.choose_pos hnN.le
    filter_upwards [(db_neutral_of_degree_one hconn hreg b c).filter_mono nhdsWithin_le_nhds]
      with w hw
    rw [sum_congr rfl fun S hS => by rw [hw S, (mem_powersetCard.mp hS).2], sum_const,
      card_powersetCard, card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hchoose.ne']
  · filter_upwards [(db_uniform hconn hreg hk hc hcb hn0 hnN).2 h2 hlt] with w hw
    exact hw.le

omit [DecidableEq V] in
-- Bounds on a pair function of an indicator with a nonnegative symmetric matrix of row sums `r`.
private theorem pairSum_le_min [DecidableEq V] {M : Matrix V V ℝ} (hM0 : ∀ y z, 0 ≤ M y z)
    (hM : ∀ y z, M y z = M z y) {r : ℝ} (hr : ∀ y, ∑ z, M y z = r) (S : Finset V) :
    pairSum M (ind S) ≤ r * S.card ∧ pairSum M (ind S) ≤ r * (Fintype.card V - S.card) := by
  have hleft : ∀ T : Finset V, pairSum M (ind T) ≤ r * T.card := by
    intro T
    rw [← sum_ind, Finset.mul_sum]
    refine Finset.sum_le_sum fun y _ => ?_
    have : ∑ z, ind T y * (1 - ind T z) * M y z ≤ ∑ z, ind T y * M y z :=
      Finset.sum_le_sum fun z _ => by
        have h := mul_nonneg (mul_nonneg (ind_nonneg T y) (ind_nonneg T z)) (hM0 y z)
        nlinarith
    rw [← Finset.mul_sum, hr] at this
    linarith
  refine ⟨hleft S, ?_⟩
  have h := hleft Sᶜ
  have hc : ind Sᶜ = fun y => 1 - ind S y := by
    funext y
    simp only [ind, Finset.mem_compl]
    split_ifs <;> simp
  rw [hc, pairSum_one_sub hM, Finset.card_compl] at h
  rwa [Nat.cast_sub (Finset.card_le_univ S)] at h

omit [Fintype V] [DecidableEq V] in
-- The arithmetic of the bound on `|(b/c)* - k|`.
private theorem ratio_bound {N k m QJ QA QM : ℝ} (hk : 1 ≤ k) (hm : 1 ≤ m) (hNk : 4 * k < N)
    (hQA0 : 0 ≤ QA) (hQM0 : 0 ≤ QM) (hQA : QA ≤ k * m) (hQM : QM ≤ k ^ 2 * m)
    (hQJ : m * N / 2 ≤ QJ) :
    0 < (k * QJ - k * QA - QM) / (N * k) ∧
    |k * ((k * QJ - QA) / (N * k)) / ((k * QJ - k * QA - QM) / (N * k)) - k| ≤
      2 * k * (2 * k - 1) / (N - 4 * k) := by
  have hk0 : 0 < k := by linarith
  have hN0 : 0 < N := by linarith
  have hD : k * m * (N - 4 * k) / 2 ≤ k * QJ - k * QA - QM := by nlinarith
  have hDpos : 0 < k * QJ - k * QA - QM := lt_of_lt_of_le (by
    have : 0 < k * m * (N - 4 * k) := by
      apply mul_pos (mul_pos hk0 (by linarith)) (by linarith)
    linarith) hD
  refine ⟨div_pos hDpos (by positivity), ?_⟩
  have hx : k * ((k * QJ - QA) / (N * k)) / ((k * QJ - k * QA - QM) / (N * k)) - k =
      k * ((k - 1) * QA + QM) / (k * QJ - k * QA - QM) := by
    have hNk0 : N * k ≠ 0 := by positivity
    rw [mul_div_assoc', div_div_div_cancel_right₀ hNk0, eq_div_iff hDpos.ne', sub_mul,
      div_mul_cancel₀ _ hDpos.ne']
    ring
  rw [hx, abs_of_nonneg (div_nonneg (mul_nonneg hk0.le
    (by nlinarith [mul_nonneg (sub_nonneg.mpr hk) hQA0])) hDpos.le)]
  rw [div_le_div_iff₀ hDpos (by linarith)]
  have h1 : k * ((k - 1) * QA + QM) ≤ k ^ 2 * m * (2 * k - 1) := by
    have e1 := mul_le_mul_of_nonneg_left hQA (mul_nonneg hk0.le (sub_nonneg.mpr hk))
    have e2 := mul_le_mul_of_nonneg_left hQM hk0.le
    nlinarith
  have h2 : 0 < N - 4 * k := by linarith
  nlinarith [mul_le_mul_of_nonneg_right h1 h2.le, mul_le_mul_of_nonneg_left hD
    (by nlinarith : (0 : ℝ) ≤ 2 * k * (2 * k - 1))]

-- The bound for one graph and one mixed configuration.
private theorem criticalRatio_bound (hreg : G.IsRegularOfDegree k) (hk : 1 ≤ k)
    (hNk : 4 * k < Fintype.card V) {S : Finset V} (hS : S.Nonempty) (hSU : S ≠ univ) :
    criticalRatio G k S ≠ ⊤ ∧
      |(criticalRatio G k S).toReal - k| ≤ 2 * k * (2 * k - 1) / (Fintype.card V - 4 * k) := by
  have : Nonempty V := ⟨hS.choose⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hNk' : 4 * (k : ℝ) < Fintype.card V := by exact_mod_cast hNk
  have hσ1 : (1 : ℝ) ≤ S.card := by exact_mod_cast Finset.card_pos.mpr hS
  have hσN : (S.card : ℝ) + 1 ≤ Fintype.card V := by
    exact_mod_cast (Finset.card_lt_iff_ne_univ _).mpr hSU
  have hsq : ∀ y z, (G.adjMatrix ℝ * G.adjMatrix ℝ) y z = (G.adjMatrix ℝ * G.adjMatrix ℝ) z y := by
    intro y z
    simp only [Matrix.mul_apply]
    exact Finset.sum_congr rfl fun x _ => by rw [adj_symm G y x, adj_symm G x z]; ring
  have hrow2 : ∀ y, ∑ z, (G.adjMatrix ℝ * G.adjMatrix ℝ) y z = k ^ 2 := by
    intro y
    simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, adj_row G hreg, ← Finset.sum_mul]
    ring
  obtain ⟨hA1, hA2⟩ := pairSum_le_min (adj_nonneg G) (adj_symm G) (adj_row G hreg) S
  obtain ⟨hM1, hM2⟩ := pairSum_le_min (fun y z => Finset.sum_nonneg fun x _ =>
    mul_nonneg (adj_nonneg G y x) (adj_nonneg G x z)) hsq hrow2 S
  have hQJ : pairSum (fun _ _ => (1 : ℝ)) (ind S) = S.card * (Fintype.card V - S.card) := by
    rw [pairSum_one, sum_ind]
  have key : 0 < (k * pairSum (fun _ _ => (1 : ℝ)) (ind S) - k * pairSum (G.adjMatrix ℝ) (ind S)
      - pairSum (G.adjMatrix ℝ * G.adjMatrix ℝ) (ind S)) / (Fintype.card V * k) ∧
      |k * ((k * pairSum (fun _ _ => (1 : ℝ)) (ind S) - pairSum (G.adjMatrix ℝ) (ind S)) /
          (Fintype.card V * k)) /
        ((k * pairSum (fun _ _ => (1 : ℝ)) (ind S) - k * pairSum (G.adjMatrix ℝ) (ind S)
          - pairSum (G.adjMatrix ℝ * G.adjMatrix ℝ) (ind S)) / (Fintype.card V * k)) - k| ≤
        2 * k * (2 * k - 1) / (Fintype.card V - 4 * k) := by
    rcases le_or_gt (2 * (S.card : ℝ)) (Fintype.card V) with h | h
    · exact ratio_bound hk1 hσ1 hNk' (pairSum_adj_nonneg S) (pairSum_sq_nonneg S) hA1 hM1
        (by rw [hQJ]; nlinarith)
    · exact ratio_bound hk1 (by linarith) hNk' (pairSum_adj_nonneg S) (pairSum_sq_nonneg S) hA2
        hM2 (by rw [hQJ]; nlinarith)
  rw [criticalRatio_eq hreg hk S]
  simp only [ratioQ, key.1, ↓reduceIte]
  refine ⟨ENNReal.ofReal_ne_top, ?_⟩
  rw [ENNReal.toReal_ofReal]
  · exact key.2
  · have hE : 0 ≤ (k * pairSum (fun _ _ => (1 : ℝ)) (ind S) - pairSum (G.adjMatrix ℝ) (ind S)) /
        (Fintype.card V * k) := by
      apply div_nonneg _ (by positivity)
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ k - 1) (pairSum_adj_nonneg (G := G) S)
      have := key.1
      rw [div_pos_iff_of_pos_right (by positivity)] at this
      nlinarith [pairSum_sq_nonneg (G := G) S]
    exact div_nonneg (mul_nonneg (by linarith) hE) key.1.le

/-! ### Main results -/

open scoped ENNReal in
/-- **Weak selection for cooperation from any configuration on a regular graph.** Let $G$ be a
connected $k$-regular graph on $N$ vertices, $k \ge 1$, whose players play the donation game with
all neighbours (`payoff`), with benefit $b$ and cost $c$, $b > c > 0$, and fitness $1 + w \pi$ at
selection intensity $w$. For a set $S$ of cooperators write $\bar f_1$, $\bar f_0$, $\bar f_{10}$
and $\overline{f_1 f_0}$ for the averages over the vertices of `coopFreq`, `defectFreq`,
`coopDefectFreq` and of the product of the first two, and $\rho_S(w)$ for the probability that
cooperators take over from $S$ (`BdDbMoran.fixationProbFrom`). Then:
1. under birth-death updating (`bdGameMatrix`), for no $S$ is $\rho_S(w) > |S| / N$ for all
   sufficiently small $w > 0$, and $w \mapsto \rho_S(w)$ has the derivative
   $-(k/2) (b \bar f_{10} + c N \bar f_1 \bar f_0)$ at $w = 0$;
2. under death-birth updating (`dbGameMatrix`), $w \mapsto \rho_S(w)$ has the derivative
   $(b (N \bar f_1 \bar f_0 - k \bar f_{10} - k \overline{f_1 f_0}) - c k (N \bar f_1 \bar f_0 -
   \bar f_{10})) / 2$ at $w = 0$; and for every $S$ with $0 < |S| < N$ the critical ratio
   $(b/c)^{\ast}(S)$ (`criticalRatio G k S`) is positive; if $b/c > (b/c)^{\ast}(S)$ then
   $\rho_S(w) > |S| / N$ for all sufficiently small $w > 0$; if $b/c < (b/c)^{\ast}(S)$ then it is
   not the case that $\rho_S(w) > |S| / N$ for all sufficiently small $w > 0$; and, when moreover
   $k \ge 2$, if $b/c < (b/c)^{\ast}(S)$ then $\rho_S(w) < |S| / N$ for all sufficiently small
   $w > 0$;
3. $S$ and its complement have the same critical ratio;
4. a single cooperator has the critical ratio $(N - 2) / (N/k - 2)$ if $N > 2k$, and $\infty$
   otherwise; and for $0 < n < N$, with $R_N$ this value, the average $\bar\rho_n(w)$ of
   $\rho_S(w)$ over the sets $S$ of $n$ cooperators satisfies $\bar\rho_n(w) > n / N$ for all
   sufficiently small $w > 0$ if $b/c > R_N$; if $b/c < R_N$ it is not the case that
   $\bar\rho_n(w) > n / N$ for all sufficiently small $w > 0$; and, when moreover $k \ge 2$,
   $\bar\rho_n(w) < n / N$ for all sufficiently small $w > 0$ if $b/c < R_N$.

Source's version: Chen, McAvoy and Nowak assume $k \ge 2$ throughout. Under death-birth updating
they state that, for small $w > 0$, $\rho_{\xi,C}(w) > \rho_{\xi,C}(0)$ if and only if $b/c$
exceeds the critical ratio of their Eq. (7) when its denominator is positive, the ratio being
$\infty$ otherwise (Eq. (44)); the case $b/c = (b/c)^{\ast}(S)$ is excluded here, and the
positivity of $(b/c)^{\ast}(S)$ and the case $k = 1$ are derived here. Under birth-death updating
they state that $\rho_{\xi,C}(w) < \rho_{\xi,C}(0)$ for all sufficiently small $w > 0$ from every
mixed configuration. Their first-order terms are Theorems 3 and 6 (Eqs. (42) and (59)). Conjugate
configurations are in their Results; the single-cooperator ratio is their Eq. (2), in their
Introduction, and the ratio for uniformly random configurations is their Proposition 10.

Source: Y.-T. Chen, A. McAvoy and M. A. Nowak, "Fixation probabilities for any configuration of two
strategies on regular graphs", Scientific Reports 6 (2016), 39181, Introduction, Eq. (2), Results,
"Critical benefit-to-cost ratios", Eq. (7), and Methods, Theorems 3 and 6, Eqs. (42), (44) and (59),
and Proposition 10. -/
theorem weak_selection_cooperation_regular_graph (hconn : G.Connected) (k : ℕ) (hk : 1 ≤ k)
    (hreg : G.IsRegularOfDegree k) (b c : ℝ) (hc : 0 < c) (hcb : c < b) :
    let N : ℝ := Fintype.card V
    let f₁ : Finset V → ℝ := fun S => (∑ x, coopFreq G S x) / N
    let f₀ : Finset V → ℝ := fun S => (∑ x, defectFreq G S x) / N
    let f₁₀ : Finset V → ℝ := fun S => (∑ x, coopDefectFreq G S x) / N
    let f₁f₀ : Finset V → ℝ := fun S => (∑ x, coopFreq G S x * defectFreq G S x) / N
    let R : ℝ≥0∞ := if 2 * k < Fintype.card V then ENNReal.ofReal ((N - 2) / (N / k - 2)) else ⊤
    ((∀ S : Finset V, ¬ ∀ᶠ w in 𝓝[>] (0 : ℝ),
        (S.card : ℝ) / N < fixationProbFrom (bdGameMatrix G b c w) S) ∧
      ∀ S : Finset V, HasDerivAt (fun w => fixationProbFrom (bdGameMatrix G b c w) S)
        (-(k * (b * f₁₀ S + c * (N * f₁ S * f₀ S))) / 2) 0) ∧
    (∀ S : Finset V, HasDerivAt (fun w => fixationProbFrom (dbGameMatrix G b c w) S)
        ((b * (N * f₁ S * f₀ S - k * f₁₀ S - k * f₁f₀ S)
          - c * (k * (N * f₁ S * f₀ S - f₁₀ S))) / 2) 0) ∧
    (∀ S : Finset V, S.Nonempty → S ≠ univ →
      0 < criticalRatio G k S ∧
      (criticalRatio G k S < ENNReal.ofReal (b / c) → ∀ᶠ w in 𝓝[>] (0 : ℝ),
        (S.card : ℝ) / N < fixationProbFrom (dbGameMatrix G b c w) S) ∧
      (ENNReal.ofReal (b / c) < criticalRatio G k S → ¬ ∀ᶠ w in 𝓝[>] (0 : ℝ),
        (S.card : ℝ) / N < fixationProbFrom (dbGameMatrix G b c w) S) ∧
      (2 ≤ k → ENNReal.ofReal (b / c) < criticalRatio G k S → ∀ᶠ w in 𝓝[>] (0 : ℝ),
        fixationProbFrom (dbGameMatrix G b c w) S < (S.card : ℝ) / N)) ∧
    (∀ S : Finset V, criticalRatio G k Sᶜ = criticalRatio G k S) ∧
    (∀ x : V, criticalRatio G k {x} = R) ∧
    (∀ n : ℕ, 0 < n → n < Fintype.card V →
      (R < ENNReal.ofReal (b / c) → ∀ᶠ w in 𝓝[>] (0 : ℝ), (n : ℝ) / N <
        (∑ S ∈ powersetCard n univ, fixationProbFrom (dbGameMatrix G b c w) S) /
          (Fintype.card V).choose n) ∧
      (ENNReal.ofReal (b / c) < R → ¬ ∀ᶠ w in 𝓝[>] (0 : ℝ), (n : ℝ) / N <
        (∑ S ∈ powersetCard n univ, fixationProbFrom (dbGameMatrix G b c w) S) /
          (Fintype.card V).choose n) ∧
      (2 ≤ k → ENNReal.ofReal (b / c) < R → ∀ᶠ w in 𝓝[>] (0 : ℝ),
        (∑ S ∈ powersetCard n univ, fixationProbFrom (dbGameMatrix G b c w) S) /
          (Fintype.card V).choose n < (n : ℝ) / N)) := by
  intro N f₁ f₀ f₁₀ f₁f₀ R
  have : Nonempty V := hconn.nonempty
  have hk' := natCast_ne_zero_of_one_le hk
  have hN : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine ⟨⟨fun S => bd_not_favoured hconn hreg hk hc hcb S, fun S => ?_⟩, fun S => ?_,
    fun S hS hSU => ⟨(db_clauses hconn hreg hk hc hcb hS hSU).1,
      (db_clauses hconn hreg hk hc hcb hS hSU).2.1, db_not_favoured hconn hreg hk hc hcb hS hSU,
      (db_clauses hconn hreg hk hc hcb hS hSU).2.2⟩,
    fun S => criticalRatio_compl hreg hk S, fun x => criticalRatio_singleton hreg hk x,
    fun n hn0 hnN => ⟨(db_uniform hconn hreg hk hc hcb hn0 hnN).1,
      db_uniform_not_favoured hconn hreg hk hc hcb hn0 hnN,
      (db_uniform hconn hreg hk hc hcb hn0 hnN).2⟩⟩
  · obtain ⟨e1, e2, -⟩ := freq_eq (G := G) hreg hk S
    refine (bd_fixation hconn hreg hk b c S).2.congr_deriv ?_
    simp only [f₁, f₀, f₁₀, N]
    rw [e1, e2, phiBD_ind]
    field_simp
  · obtain ⟨e1, e2, e3⟩ := freq_eq (G := G) hreg hk S
    refine (db_fixation hconn hreg hk b c S).2.congr_deriv ?_
    simp only [f₁, f₀, f₁₀, f₁f₀, N]
    rw [e1, e2, e3, phiDB_ind hk]
    field_simp

open scoped ENNReal in
/-- **The critical ratio tends to $k$ uniformly.** Fix $k \ge 1$. For every $k$-regular graph $G$
on $N > 4k$ vertices and every set $S$ of cooperators with $0 < |S| < N$, the critical ratio
$(b/c)^{\ast}(S)$ (`criticalRatio G k S`) is finite and
$|(b/c)^{\ast}(S) - k| \le 2k (2k - 1) / (N - 4k)$. So, for every $\varepsilon > 0$, there is
$N_0$ such that $|(b/c)^{\ast}(S) - k| < \varepsilon$ for every $k$-regular graph with at least
$N_0$ vertices and every such $S$.

Source's version: Chen, McAvoy and Nowak state, for fixed $k \ge 2$, that the critical ratio
converges uniformly to $k$ over all $k$-regular graphs of size $N$ and all configurations as
$N \to \infty$ (Proposition 8), and derive it from a bound valid for $N > 4k^2 + 1$ (Lemma 9); the
bound $2k (2k - 1) / (N - 4k)$ for $N > 4k$ is derived here.

Source: Y.-T. Chen, A. McAvoy and M. A. Nowak, "Fixation probabilities for any configuration of
two strategies on regular graphs", Scientific Reports 6 (2016), 39181, Methods, "Strategic
placement of cooperators for DB updating", Proposition 8 and Lemma 9. -/
theorem criticalRatio_uniform_limit (k : ℕ) (hk : 1 ≤ k) :
    (∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj],
      H.IsRegularOfDegree k → 4 * k < Fintype.card W → ∀ S : Finset W, S.Nonempty →
        S ≠ univ → criticalRatio H k S ≠ ⊤ ∧
          |(criticalRatio H k S).toReal - k| ≤ 2 * k * (2 * k - 1) / (Fintype.card W - 4 * k)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (W : Type u) [Fintype W] [DecidableEq W] (H : SimpleGraph W)
      [DecidableRel H.Adj], H.IsRegularOfDegree k → N₀ ≤ Fintype.card W → ∀ S : Finset W,
        S.Nonempty → S ≠ univ → |(criticalRatio H k S).toReal - k| < ε := by
  refine ⟨fun W _ _ H _ hreg hNk S hS hSU => criticalRatio_bound hreg hk hNk hS hSU,
    fun ε hε => ?_⟩
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨M, hM⟩ := exists_nat_gt (2 * k * (2 * k - 1) / ε)
  refine ⟨4 * k + M + 1, fun W _ _ H _ hreg hN S hS hSU => ?_⟩
  have hNk : 4 * k < Fintype.card W := by omega
  obtain ⟨-, hb⟩ := criticalRatio_bound hreg hk hNk hS hSU
  refine lt_of_le_of_lt hb ?_
  have hN' : (4 * k + M + 1 : ℝ) ≤ Fintype.card W := by exact_mod_cast hN
  have hpos : (0 : ℝ) < Fintype.card W - 4 * k := by linarith [(by positivity : (0 : ℝ) ≤ M)]
  rw [div_lt_iff₀ hpos]
  rw [div_lt_iff₀ hε] at hM
  nlinarith

/-! ### Two small graphs -/

-- Distinct vertices of `Fin n` in the same row or column of a grid with three columns, the
-- vertices listed row by row: the triangular prism for `n = 6` and the `3 × 3` rook's graph for
-- `n = 9`.
def gridGraph (n : ℕ) : SimpleGraph (Fin n) where
  Adj i j := i ≠ j ∧ (i.val / 3 = j.val / 3 ∨ i.val % 3 = j.val % 3)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.imp Eq.symm Eq.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance instDecidableRelGridGraph (n : ℕ) : DecidableRel (gridGraph n).Adj :=
  fun i j => by unfold gridGraph; infer_instance

private theorem gridGraph_six_connected : (gridGraph 6).Connected := by
  have h : ∀ u v : Fin 6, (gridGraph 6).Adj u v → (gridGraph 6).Reachable u v :=
    fun _ _ h => h.reachable
  suffices hr : ∀ v, (gridGraph 6).Reachable 0 v from ⟨fun u v => (hr u).symm.trans (hr v)⟩
  intro v
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact h 0 1 (by decide)
  · exact h 0 2 (by decide)
  · exact h 0 3 (by decide)
  · exact (h 0 1 (by decide)).trans (h 1 4 (by decide))
  · exact (h 0 2 (by decide)).trans (h 2 5 (by decide))

private theorem gridGraph_nine_connected : (gridGraph 9).Connected := by
  have h : ∀ u v : Fin 9, (gridGraph 9).Adj u v → (gridGraph 9).Reachable u v :=
    fun _ _ h => h.reachable
  suffices hr : ∀ v, (gridGraph 9).Reachable 0 v from ⟨fun u v => (hr u).symm.trans (hr v)⟩
  intro v
  fin_cases v
  · exact SimpleGraph.Reachable.refl _
  · exact h 0 1 (by decide)
  · exact h 0 2 (by decide)
  · exact h 0 3 (by decide)
  · exact (h 0 1 (by decide)).trans (h 1 4 (by decide))
  · exact (h 0 2 (by decide)).trans (h 2 5 (by decide))
  · exact h 0 6 (by decide)
  · exact (h 0 1 (by decide)).trans (h 1 7 (by decide))
  · exact (h 0 2 (by decide)).trans (h 2 8 (by decide))

private theorem gridGraph_six_regular : (gridGraph 6).IsRegularOfDegree 3 := by
  intro v
  fin_cases v <;> decide

private theorem gridGraph_nine_regular : (gridGraph 9).IsRegularOfDegree 4 := by
  intro v
  fin_cases v <;> decide

-- The triangle `{0, 1, 2}` of the prism has critical ratio `12`.
private theorem criticalRatio_prism_triangle :
    criticalRatio (gridGraph 6) 3 {0, 1, 2} = ENNReal.ofReal 12 := by
  have hJ : pairSum (fun _ _ => (1 : ℝ)) (ind ({0, 1, 2} : Finset (Fin 6))) = 9 := by
    rw [pairSum_one, sum_ind, show ({0, 1, 2} : Finset (Fin 6)).card = 3 from rfl]
    norm_num
  have hA : pairSum ((gridGraph 6).adjMatrix ℝ) (ind ({0, 1, 2} : Finset (Fin 6))) = 3 := by
    simp only [pairSum, ind, SimpleGraph.adjMatrix_apply]
    simp [Fin.sum_univ_succ, gridGraph]
    norm_num
  have hM : pairSum ((gridGraph 6).adjMatrix ℝ * (gridGraph 6).adjMatrix ℝ)
      (ind ({0, 1, 2} : Finset (Fin 6))) = 12 := by
    simp only [pairSum, ind, Matrix.mul_apply, SimpleGraph.adjMatrix_apply]
    simp [Fin.sum_univ_succ, gridGraph]
    norm_num
  rw [criticalRatio_eq gridGraph_six_regular (by norm_num), hJ, hA, hM]
  simp only [ratioQ, Fintype.card_fin]
  norm_num

-- The transversal `{2, 4, 6}` of the rook's graph has infinite critical ratio.
private theorem criticalRatio_rook_transversal :
    criticalRatio (gridGraph 9) 4 {2, 4, 6} = ⊤ := by
  have hJ : pairSum (fun _ _ => (1 : ℝ)) (ind ({2, 4, 6} : Finset (Fin 9))) = 18 := by
    rw [pairSum_one, sum_ind, show ({2, 4, 6} : Finset (Fin 9)).card = 3 from rfl]
    norm_num
  have hA : pairSum ((gridGraph 9).adjMatrix ℝ) (ind ({2, 4, 6} : Finset (Fin 9))) = 12 := by
    simp only [pairSum, ind, SimpleGraph.adjMatrix_apply]
    simp [Fin.sum_univ_succ, gridGraph]
    norm_num
  have hM : pairSum ((gridGraph 9).adjMatrix ℝ * (gridGraph 9).adjMatrix ℝ)
      (ind ({2, 4, 6} : Finset (Fin 9))) = 24 := by
    simp only [pairSum, ind, Matrix.mul_apply, SimpleGraph.adjMatrix_apply]
    simp [Fin.sum_univ_succ, gridGraph]
    norm_num
  rw [criticalRatio_eq gridGraph_nine_regular (by norm_num), hJ, hA, hM]
  simp only [ratioQ, Fintype.card_fin]
  norm_num

/-- **Single cooperators and larger configurations can disagree.** Let `gridGraph n` be the graph
on the vertices $0, \dots, n - 1$, listed row by row in rows of three, in which two distinct
vertices are adjacent when they lie in the same row or the same column. Under death-birth
updating, with $b > c > 0$, and with $\rho_S(w)$ the probability that cooperators take over from
$S$ (`BdDbMoran.fixationProbFrom` of `dbGameMatrix`):
1. the triangular prism `gridGraph 6` is connected and $3$-regular; on it no single cooperator is
   favoured: for no vertex $x$ is $\rho_{\{x\}}(w) > 1/6$ for all sufficiently small $w > 0$; but
   the three cooperators of the triangle $\{0, 1, 2\}$ are favoured whenever $b/c > 12$:
   $\rho_{\{0, 1, 2\}}(w) > 3/6$ for all sufficiently small $w > 0$;
2. the $3 \times 3$ rook's graph `gridGraph 9` is connected and $4$-regular; on it every single
   cooperator is favoured whenever $b/c > 28$; but for no ratio $b/c$ is
   $\rho_{\{2, 4, 6\}}(w) > 3/9$ for all sufficiently small $w > 0$, where $2$, $4$ and $6$ lie in
   distinct rows and columns.

The prism and its triangle are derived here.

Source's version: Chen, McAvoy and Nowak note that there are graphs on which the critical ratio
is infinite for every single cooperator but finite for some configuration with several
cooperators, with an example in their Fig. 2(a), and graphs on which it is finite for single
cooperators but infinite for some configuration with several cooperators; their example of the
second kind, in Fig. 2(b), is the $3 \times 3$ rook's graph with three cooperators in distinct
rows and columns, of critical ratio $\infty$, on which every single cooperator has critical ratio
$28$.

Source: Y.-T. Chen, A. McAvoy and M. A. Nowak, "Fixation probabilities for any configuration of
two strategies on regular graphs", Scientific Reports 6 (2016), 39181, Results, "Strategic
placement of cooperators in (small) social networks", and Fig. 2. -/
theorem weak_selection_cooperation_small_graphs :
    ((gridGraph 6).Connected ∧ (gridGraph 6).IsRegularOfDegree 3 ∧
      (∀ b c : ℝ, 0 < c → c < b → ∀ x : Fin 6, ¬ ∀ᶠ w in 𝓝[>] (0 : ℝ),
        (1 : ℝ) / 6 < fixationProbFrom (dbGameMatrix (gridGraph 6) b c w) {x}) ∧
      ∀ b c : ℝ, 0 < c → c < b → 12 < b / c → ∀ᶠ w in 𝓝[>] (0 : ℝ),
        (3 : ℝ) / 6 < fixationProbFrom (dbGameMatrix (gridGraph 6) b c w) {0, 1, 2}) ∧
    ((gridGraph 9).Connected ∧ (gridGraph 9).IsRegularOfDegree 4 ∧
      (∀ b c : ℝ, 0 < c → c < b → 28 < b / c → ∀ x : Fin 9, ∀ᶠ w in 𝓝[>] (0 : ℝ),
        (1 : ℝ) / 9 < fixationProbFrom (dbGameMatrix (gridGraph 9) b c w) {x}) ∧
      ∀ b c : ℝ, 0 < c → c < b → ¬ ∀ᶠ w in 𝓝[>] (0 : ℝ),
        (3 : ℝ) / 9 < fixationProbFrom (dbGameMatrix (gridGraph 9) b c w) {2, 4, 6}) := by
  have hne6 : ∀ x : Fin 6, ({x} : Finset (Fin 6)) ≠ univ := fun x h => by
    have := congrArg Finset.card h
    simp at this
  have hne9 : ∀ x : Fin 9, ({x} : Finset (Fin 9)) ≠ univ := fun x h => by
    have := congrArg Finset.card h
    simp at this
  refine ⟨⟨gridGraph_six_connected, gridGraph_six_regular, fun b c hc hcb x => ?_,
    fun b c hc hcb h12 => ?_⟩, ⟨gridGraph_nine_connected, gridGraph_nine_regular,
    fun b c hc hcb h28 x => ?_, fun b c hc hcb => ?_⟩⟩
  · obtain ⟨-, -, hdb, -, hsingle, -⟩ := weak_selection_cooperation_regular_graph
      gridGraph_six_connected 3 (by norm_num) gridGraph_six_regular b c hc hcb
    have hx : criticalRatio (gridGraph 6) 3 {x} = ⊤ := by
      rw [hsingle x]
      simp
    simpa using (hdb {x} (Finset.singleton_nonempty x) (hne6 x)).2.2.1
      (by rw [hx]; exact ENNReal.ofReal_lt_top)
  · obtain ⟨-, -, hdb, -⟩ := weak_selection_cooperation_regular_graph
      gridGraph_six_connected 3 (by norm_num) gridGraph_six_regular b c hc hcb
    have h := (hdb {0, 1, 2} ⟨0, by simp⟩ (fun h => by
      have := congrArg Finset.card h
      simp at this)).2.1 (by
        rw [criticalRatio_prism_triangle, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
        exact h12)
    simpa [show ({0, 1, 2} : Finset (Fin 6)).card = 3 from rfl] using h
  · obtain ⟨-, -, hdb, -, hsingle, -⟩ := weak_selection_cooperation_regular_graph
      gridGraph_nine_connected 4 (by norm_num) gridGraph_nine_regular b c hc hcb
    have hx : criticalRatio (gridGraph 9) 4 {x} = ENNReal.ofReal 28 := by
      rw [hsingle x]
      simp only [Fintype.card_fin]
      norm_num
    have h := (hdb {x} (Finset.singleton_nonempty x) (hne9 x)).2.1 (by
      rw [hx, ENNReal.ofReal_lt_ofReal_iff (by linarith)]
      exact h28)
    simpa using h
  · obtain ⟨-, -, hdb, -⟩ := weak_selection_cooperation_regular_graph
      gridGraph_nine_connected 4 (by norm_num) gridGraph_nine_regular b c hc hcb
    have h := (hdb {2, 4, 6} ⟨2, by simp⟩ (fun h => by
      have := congrArg Finset.card h
      simp at this)).2.2.1 (by rw [criticalRatio_rook_transversal]; exact ENNReal.ofReal_lt_top)
    simpa [show ({2, 4, 6} : Finset (Fin 9)).card = 3 from rfl] using h

/-! ### Computing the critical ratio -/

section Algorithm

open Cslib.Algorithms.Lean

variable {N : ℕ}

-- Runs a computation on each entry of a list and adds up the results, at the sum of the costs.
def sumListM (g : Fin N → TimeM ℕ ℕ) : List (Fin N) → TimeM ℕ ℕ
  | [] => pure 0
  | y :: ys => do
    let a ← g y
    let s ← sumListM g ys
    pure (a + s)

-- Reads an entry `y` of an adjacency list, at a cost of one unit, and returns `[ξ y]`.
def readCoop (ξ : Fin N → Bool) (y : Fin N) : TimeM ℕ ℕ := do
  ✓[1] pure (if ξ y then 1 else 0)

-- Reads an entry `z` of an adjacency list, at a cost of one unit, and returns `[¬ ξ z]`.
def readDefect (ξ : Fin N → Bool) (z : Fin N) : TimeM ℕ ℕ := do
  ✓[1] pure (if ξ z then 0 else 1)

-- For a vertex `x`, reads the list of `x` and the lists of its neighbours, and returns the number
-- of cooperating neighbours of `x` and the number of walks `x ~ y ~ z` (`z = x` allowed) with `y`
-- cooperating and `z` defecting.
def vertexCounts (adj : Fin N → List (Fin N)) (ξ : Fin N → Bool) (x : Fin N) :
    TimeM ℕ (ℕ × ℕ) := do
  let c ← sumListM (readCoop ξ) (adj x)
  let d ← sumListM (fun y => do
    let e ← sumListM (readDefect ξ) (adj y)
    pure (if ξ y then e else 0)) (adj x)
  pure (c, d)

-- Adds up, over a list of vertices, the two counts of `vertexCounts` and the products
-- `c (k - c)` of the numbers of cooperating and defecting neighbours.
def totalCounts (k : ℕ) (adj : Fin N → List (Fin N)) (ξ : Fin N → Bool) :
    List (Fin N) → TimeM ℕ (ℕ × ℕ × ℕ)
  | [] => pure (0, 0, 0)
  | x :: xs => do
    let cd ← vertexCounts adj ξ x
    let t ← totalCounts k adj ξ xs
    pure (cd.1 + t.1, cd.2 + t.2.1, cd.1 * (k - cd.1) + t.2.2)

open scoped ENNReal in
-- The critical ratio from the three totals.
noncomputable def ratioOfCounts (N k sc sd scc : ℕ) : ℝ≥0∞ :=
  let f₁ : ℝ := sc / k / N
  let f₀ : ℝ := (N * k - sc) / k / N
  let f₁₀ : ℝ := sd / (k : ℝ) ^ 2 / N
  let f₁f₀ : ℝ := scc / (k : ℝ) ^ 2 / N
  if 0 < N * f₁ * f₀ - k * f₁₀ - k * f₁f₀ then
    ENNReal.ofReal (k * (N * f₁ * f₀ - f₁₀) / (N * f₁ * f₀ - k * f₁₀ - k * f₁f₀))
  else ⊤

open scoped ENNReal in
/-- **An algorithm for the critical ratio.** For a graph on the vertices `Fin N` given by
adjacency lists `adj`, a number $k$ and a configuration $\xi$ (with `ξ x` true for a cooperator),
the computation in `TimeM ℕ` that reads the list of every vertex $x$, counting its cooperating
neighbours $c_x$, and the list of every neighbour $y$ of $x$, counting the walks $x \sim y \sim z$
($z = x$ allowed) with $y$ cooperating and $z$ defecting; adds up $c_x$, these walk counts and the
natural numbers $c_x (k - c_x)$ over the vertices, where $k - c_x$ is $0$ when $c_x > k$; and
returns $k (N \bar f_1 \bar f_0 - \bar f_{10}) / D$ if $D > 0$ and $\infty$ otherwise, with
$\bar f_1 = \sum_x c_x / (kN)$, $\bar f_0 = (Nk - \sum_x c_x) / (kN)$, $\bar f_{10}$ the total
walk count over $k^2 N$, $\overline{f_1 f_0} = \sum_x c_x (k - c_x) / (k^2 N)$ and
$D = N \bar f_1 \bar f_0 - k \bar f_{10} - k \overline{f_1 f_0}$, the divisions by $kN$ and
$k^2 N$ reading $x / 0$ as $0$. Cost model: reading one entry of an adjacency list costs one unit,
and nothing else costs anything (the arithmetic, the recursion and building the results are free).

Source: introduced here. -/
noncomputable def criticalRatioAlg (k : ℕ) (adj : Fin N → List (Fin N)) (ξ : Fin N → Bool) :
    TimeM ℕ ℝ≥0∞ := do
  let t ← totalCounts k adj ξ (List.finRange N)
  pure (ratioOfCounts N k t.1 t.2.1 t.2.2)

theorem ret_sumListM (g : Fin N → TimeM ℕ ℕ) (l : List (Fin N)) :
    (sumListM g l).ret = (l.map fun y => (g y).ret).sum := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp [sumListM, ih]

theorem time_sumListM (g : Fin N → TimeM ℕ ℕ) (l : List (Fin N)) :
    (sumListM g l).time = (l.map fun y => (g y).time).sum := by
  induction l with
  | nil => rfl
  | cons y ys ih => simp [sumListM, ih]

private theorem time_vertexCounts {k : ℕ} {adj : Fin N → List (Fin N)}
    (hlen : ∀ x, (adj x).length = k) (ξ : Fin N → Bool) (x : Fin N) :
    (vertexCounts adj ξ x).time = k + k ^ 2 := by
  simp only [vertexCounts, TimeM.time_bind, TimeM.time_pure, time_sumListM, readCoop,
    readDefect, TimeM.time_tick, add_zero]
  simp [hlen, sq]

private theorem time_totalCounts {k : ℕ} {adj : Fin N → List (Fin N)}
    (hlen : ∀ x, (adj x).length = k) (ξ : Fin N → Bool) (l : List (Fin N)) :
    (totalCounts k adj ξ l).time = l.length * (k + k ^ 2) := by
  induction l with
  | nil => simp [totalCounts]
  | cons x xs ih =>
    simp only [totalCounts, TimeM.time_bind, TimeM.time_pure, ih, time_vertexCounts hlen,
      List.length_cons, add_zero]
    ring

private theorem ret_totalCounts (k : ℕ) (adj : Fin N → List (Fin N)) (ξ : Fin N → Bool)
    (l : List (Fin N)) :
    (totalCounts k adj ξ l).ret =
      ((l.map fun x => (vertexCounts adj ξ x).ret.1).sum,
        (l.map fun x => (vertexCounts adj ξ x).ret.2).sum,
        (l.map fun x => (vertexCounts adj ξ x).ret.1 *
          (k - (vertexCounts adj ξ x).ret.1)).sum) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [totalCounts, ih]

-- Summing over an adjacency list without repetitions is summing against a row of the adjacency
-- matrix.
private theorem cast_sum_map_adj (G : SimpleGraph (Fin N)) [DecidableRel G.Adj]
    {adj : Fin N → List (Fin N)} (hadj : ∀ x y, y ∈ adj x ↔ G.Adj x y)
    (hnodup : ∀ x, (adj x).Nodup) (x : Fin N) (f : Fin N → ℕ) :
    ((((adj x).map f).sum : ℕ) : ℝ) = ∑ y, G.adjMatrix ℝ x y * f y := by
  rw [← List.sum_toFinset f (hnodup x)]
  have h : (adj x).toFinset = univ.filter (G.Adj x) := by
    ext y
    simp [hadj]
  rw [h, Finset.sum_filter]
  push_cast
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [SimpleGraph.adjMatrix_apply]
  split_ifs <;> simp

private theorem length_adj (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) {adj : Fin N → List (Fin N)}
    (hadj : ∀ x y, y ∈ adj x ↔ G.Adj x y) (hnodup : ∀ x, (adj x).Nodup) (x : Fin N) :
    (adj x).length = k := by
  rw [← List.toFinset_card_of_nodup (hnodup x), ← hreg x, ← G.card_neighborFinset_eq_degree]
  congr 1
  ext y
  simp [hadj]

open scoped ENNReal in
/-- **The algorithm computes the critical ratio with $N (k + k^2)$ list reads.** Let $G$ be a
$k$-regular graph on the vertices `Fin N`, given by adjacency lists `adj` without repetitions
(`y ∈ adj x` exactly when $x$ and $y$ are adjacent), and let $\xi$ be a configuration, with
cooperators $S = \{x \mid \xi(x)\}$. Then `criticalRatioAlg k adj ξ` returns the critical ratio
`criticalRatio G k S`, and costs exactly $N (k + k^2)$ in the cost model in which reading one
entry of an adjacency list costs one unit and nothing else costs anything.

The algorithm and its exact cost are derived here.

Source's version: Chen, McAvoy and Nowak state that the averaged local frequencies other than
$\bar f_{10}$ can be computed with $O(kN)$ operations and $\bar f_{10}$ with $O(k^2 N)$, so that
the critical ratio can be computed with $O(k^2 N)$ operations.

Source: Y.-T. Chen, A. McAvoy and M. A. Nowak, "Fixation probabilities for any configuration of
two strategies on regular graphs", Scientific Reports 6 (2016), 39181, Results, "Critical
benefit-to-cost ratios". -/
theorem criticalRatioAlg_spec (G : SimpleGraph (Fin N)) [DecidableRel G.Adj] {k : ℕ}
    (hreg : G.IsRegularOfDegree k) (adj : Fin N → List (Fin N))
    (hadj : ∀ x y, y ∈ adj x ↔ G.Adj x y) (hnodup : ∀ x, (adj x).Nodup) (ξ : Fin N → Bool) :
    (criticalRatioAlg k adj ξ).ret = criticalRatio G k (univ.filter fun x => ξ x = true) ∧
      (criticalRatioAlg k adj ξ).time = N * (k + k ^ 2) := by
  have hlen := length_adj G hreg hadj hnodup
  refine ⟨?_, ?_⟩
  swap
  · simp [criticalRatioAlg, time_totalCounts hlen, List.length_finRange]
  set S := univ.filter fun x => ξ x = true
  have hmem : ∀ y, (y ∈ S) = (ξ y = true) := fun y => by simp [S]
  -- the counts of one vertex
  set c : Fin N → ℕ := fun x => (vertexCounts adj ξ x).ret.1 with hc
  set d : Fin N → ℕ := fun x => (vertexCounts adj ξ x).ret.2 with hd
  have hcx : ∀ x, (c x : ℝ) = ∑ y, G.adjMatrix ℝ x y * (if y ∈ S then 1 else 0) := by
    intro x
    simp only [hc, vertexCounts, TimeM.ret_bind, TimeM.ret_pure, ret_sumListM, readCoop]
    rw [cast_sum_map_adj G hadj hnodup]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hmem]
    split_ifs <;> simp
  have hdx : ∀ x, (d x : ℝ) = ∑ y, ∑ z, G.adjMatrix ℝ x y * G.adjMatrix ℝ y z *
      (if y ∈ S then 1 else 0) * (if z ∈ S then 0 else 1) := by
    intro x
    simp only [hd, vertexCounts, TimeM.ret_bind, TimeM.ret_pure, ret_sumListM, readDefect,
      readCoop]
    rw [cast_sum_map_adj G hadj hnodup]
    refine Finset.sum_congr rfl fun y _ => ?_
    simp only [hmem]
    split_ifs with hy
    · rw [cast_sum_map_adj G hadj hnodup, Finset.mul_sum]
      refine Finset.sum_congr rfl fun z _ => ?_
      split_ifs <;> simp
    · simp
  have hck : ∀ x, c x ≤ k := by
    intro x
    have h1 : (c x : ℝ) ≤ k := by
      rw [hcx, ← adj_row G hreg x]
      exact Finset.sum_le_sum fun y _ =>
        mul_le_of_le_one_right (adj_nonneg G x y) (by split_ifs <;> norm_num)
    exact_mod_cast h1
  have hdeg : ∀ x, (G.degree x : ℝ) = k := fun x => by rw [hreg x]
  have h1 : ∀ x, coopFreq G S x = c x / k := fun x => by rw [coopFreq, hcx, hdeg]
  have h0 : ∀ x, defectFreq G S x = (k - c x) / k := fun x => by
    rw [defectFreq, hdeg, hcx, ← adj_row G hreg x, ← Finset.sum_sub_distrib]
    congr 1
    exact Finset.sum_congr rfl fun y _ => by split_ifs <;> ring
  have h10 : ∀ x, coopDefectFreq G S x = d x / (k : ℝ) ^ 2 := fun x => by
    rw [coopDefectFreq, hdx, hdeg]
  simp only [criticalRatioAlg, TimeM.ret_bind, TimeM.ret_pure, ret_totalCounts, ratioOfCounts,
    criticalRatio, ← Fin.sum_univ_def]
  have e1 : ∑ x, coopFreq G S x = ((∑ x, c x : ℕ) : ℝ) / k := by
    simp only [h1, ← Finset.sum_div, Nat.cast_sum]
  have e0 : ∑ x, defectFreq G S x = ((N : ℝ) * k - ((∑ x, c x : ℕ) : ℝ)) / k := by
    simp only [h0, ← Finset.sum_div, Nat.cast_sum, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have e10 : ∑ x, coopDefectFreq G S x = ((∑ x, d x : ℕ) : ℝ) / (k : ℝ) ^ 2 := by
    simp only [h10, ← Finset.sum_div, Nat.cast_sum]
  have e11 : ∑ x, coopFreq G S x * defectFreq G S x =
      ((∑ x, c x * (k - c x) : ℕ) : ℝ) / (k : ℝ) ^ 2 := by
    simp only [h1, h0, Nat.cast_sum, Nat.cast_mul, Nat.cast_sub (hck _), Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring
  rw [e1, e0, e10, e11]
  simp only [Fintype.card_fin, hc, hd]

end Algorithm

end Domains.Biology.Ecology.RegularGraphCooperation
