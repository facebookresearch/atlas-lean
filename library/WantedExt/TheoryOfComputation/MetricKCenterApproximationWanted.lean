/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Complexity.NPComplete.KCenterDefs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Basic.Real.Basic

/-!
# Approximation hardness of metric k-center

A polynomial-time approximation of metric k-center within a factor below `2` would give
`P = NP`.
-/

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.MetricKCenter

open MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.KCenter (KCenterFeasible)

/-- **Metric k-center cannot be approximated within a factor below 2 unless P = NP.** Fix a real
number `ρ < 2`. If one polynomial-time algorithm, given a nonempty finite metric space with
natural-number distances and a natural number `k ≥ 1`, always returns at most `k` points of the
space whose covering radius is at most `ρ` times the optimal covering radius of at most `k`
points, then `P = NP`.

The space has the points `0, …, n - 1` with `n ≥ 1` and is given by its distance matrix `d`, a
list of `n` rows, each of length `n`; the distance `d(u, v)` is entry `v` of row `u`. It is a
metric: for all points `u, v, w`, `d(u, v) = 0` exactly when `u = v`, `d(u, v) = d(v, u)` and
`d(u, w) ≤ d(u, v) + d(v, w)`. The algorithm returns a list `C` of points, which may repeat a
point, with at most `k` distinct entries. The covering radius of a set `S` of points is the
largest distance from a point to its nearest point of `S`, so it is at most `r` exactly when
every point lies within distance `r` of some point of `S`. The bound on `C` says: for every
natural number `r` such that the k-center instance `(d, k, r)` is feasible (`KCenterFeasible`:
some at most `k` distinct points have every point within distance `r` of one of them), every
point lies within distance `ρ r` of some point of `C`. The distances are natural numbers, so the
optimal covering radius is such an `r`, and for `ρ ≥ 0` the bound says exactly that the covering
radius of `C` is at most `ρ` times the optimal one. For `ρ < 0` neither this bound nor that one
holds on every instance (take two points at distance `1` and `k = 1`), so the statement then
holds vacuously.

Polynomial time and `P = NP` use the canonical multi-stack machine model of
`MetaMathlibExt.ComplexityTheory`, with the canonical binary natural-number, list and product
encodings.

Sources: D. P. Williamson and D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge
University Press, 2011, Section 2.2, Theorem 2.4, with Definition 1.1 of an approximation
algorithm. The source states the theorem for nonnegative real distances and sets of exactly `k`
centers; its proof reduces the dominating set problem to instances with distances `1` and `2`.
The result goes back to W.-L. Hsu and G. L. Nemhauser, "Easy and hard bottleneck location
problems", *Discrete Applied Mathematics* 1 (1979), 209–215. -/
public theorem_wanted p_eq_np_of_approximation_lt_two
    (ρ : ℝ) (hρ : ρ < 2)
    (centers : List (List ℕ) × ℕ → List ℕ) (hpoly : IsPolyTime centers)
    (happrox : ∀ (d : List (List ℕ)) (k : ℕ),
      let n := d.length
      let dist : ℕ → ℕ → ℕ := fun u v => (d.getD u []).getD v 0
      0 < n → 0 < k → (∀ row ∈ d, row.length = n) →
      (∀ u < n, ∀ v < n, dist u v = 0 ↔ u = v) →
      (∀ u < n, ∀ v < n, dist u v = dist v u) →
      (∀ u < n, ∀ v < n, ∀ w < n, dist u w ≤ dist u v + dist v w) →
      let C := centers (d, k)
      C.toFinset.card ≤ k ∧ (∀ c ∈ C, c < n) ∧
        ∀ r : ℕ, KCenterFeasible (d, k, r) →
          ∀ v < n, ∃ c ∈ C, (dist v c : ℝ) ≤ ρ * r) :
    P = NP

end MetaMathlibExt.Complexity.MetricKCenter
