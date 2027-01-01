/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Topology.Instances.EReal.Lemmas
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.Semicontinuity.Defs

/-!
# Γ-convergence and the fundamental theorem of Γ-convergence

Planned statement: if a sequence of extended-real functionals on a nonempty metric space
Γ-converges and is equicoercive, then the limit is lower semicontinuous and attains its minimum,
the infima converge to it, and, if the minimum is below `+∞`, almost-minimizers are precompact
with every cluster point a minimizer.
-/

open Filter Topology

namespace WantedExt.Analysis.GammaConvergenceWanted

/-- **Fundamental theorem of Γ-convergence.** Let `(X, d)` be a nonempty metric space and let
`F n, G : X → [-∞, +∞]` (`n ∈ ℕ`). Suppose `F n` Γ-converges to `G`: for every `u ∈ X`,
* (Γ-liminf inequality) for every sequence `v n → u`, `G u ≤ liminf F n (v n)`;
* (Γ-limsup, recovery sequence) there is a sequence `v n → u` with `limsup F n (v n) ≤ G u`;

and suppose the family is equicoercive: for every real `t` there is a compact set `K t ⊆ X`
containing the sublevel set `{u | F n u ≤ t}` for every `n`. Then `G` is lower semicontinuous
and attains its minimum on `X`, the infima of the `F n` converge to the minimum of `G`, and, if
that minimum is less than `+∞`, every sequence of almost-minimizers `u n`, with
`F n (u n) ≤ inf F n + δ n` for some positive `δ n → 0`, has compact closure, and each of its
cluster points is a global minimizer of `G`.

Source: [G. Dal Maso, *An Introduction to $\Gamma$-Convergence*, Progress in Nonlinear
Differential Equations and Their Applications 8, Birkhäuser,
1993](https://doi.org/10.1007/978-1-4612-0327-8), Chapter 4, Proposition 4.1 and Chapter 7,
Theorem 7.8; [A. Braides, *$\Gamma$-Convergence for Beginners*, Oxford Lecture Series in
Mathematics and Its Applications 22, Oxford University Press,
2002](https://doi.org/10.1093/acprof:oso/9780198507840.001.0001), Chapter 1, Theorem 1.21 (as
cited on the page). -/
theorem_wanted gamma_convergence_fundamental_theorem
    {X : Type*} [MetricSpace X] [Nonempty X] (F : ℕ → X → EReal) (G : X → EReal)
    (hliminf : ∀ (u : X) (v : ℕ → X), Tendsto v atTop (𝓝 u) →
      G u ≤ liminf (fun n => F n (v n)) atTop)
    (hlimsup : ∀ u : X, ∃ v : ℕ → X, Tendsto v atTop (𝓝 u) ∧
      limsup (fun n => F n (v n)) atTop ≤ G u)
    (hcoercive : ∀ t : ℝ, ∃ K : Set X, IsCompact K ∧
      ∀ n, {u | F n u ≤ (t : EReal)} ⊆ K) :
    LowerSemicontinuous G ∧
    (∃ u₀ : X, ∀ u, G u₀ ≤ G u) ∧
    Tendsto (fun n => ⨅ u, F n u) atTop (𝓝 (⨅ u, G u)) ∧
    ((⨅ u, G u) < ⊤ →
      ∀ (u : ℕ → X) (δ : ℕ → ℝ), (∀ n, 0 < δ n) → Tendsto δ atTop (𝓝 0) →
        (∀ n, F n (u n) ≤ (⨅ x, F n x) + (δ n : EReal)) →
        IsCompact (closure (Set.range u)) ∧
          ∀ x : X, MapClusterPt x atTop u → ∀ y, G x ≤ G y)

end WantedExt.Analysis.GammaConvergenceWanted
