/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# A common polydisc at a holomorphic hull

## References

- [J. Lebl, *Tasty Bits of Several Complex Variables*
  (v4.5, §2.6, Definition 2.6.1 and Theorem 2.6.3, pp. 98 and 100)][lebl2026tastybits45].
-/

public section

namespace MathlibExt.SeveralComplexVariables

open Set Filter
open scoped Pointwise Topology

/-- Suppose `K` is nonempty and has compact closure inside a proper domain `U` in `ℂⁿ`.
If the relative holomorphic hull of `K` is strictly closer to the boundary of `U` than `K` is,
one fixed-coordinate open polydisc centered at zero works at all the centers in `K`: the sum
of `K` and that polydisc has compact closure inside `U`. The translate of the same polydisc
at some hull point `p` is connected and open, meets the boundary, and overlaps `U` in a
neighborhood of `p`. The gap is stated using Euclidean extended distances to take the infima.
The source does not prove this fixed-coordinate form: it allows a unitary rotation before
choosing the polydisc.

Source: [J. Lebl, *Tasty Bits of Several Complex Variables*
(v4.5, §2.6, Definition 2.6.1, p. 98; first paragraph of the proof of (i) ⇒ (ii) of
Theorem 2.6.3 and Figure 2.17, p. 100)][lebl2026tastybits45]. -/
public theorem_wanted exists_commonPolydisc_of_holomorphicHull_boundaryGap {n : ℕ}
    (U K : Set (EuclideanSpace ℂ (Fin n))) (hU_open : IsOpen U) (hU_conn : IsConnected U)
    (hU_proper : U ≠ univ) (hK_nonempty : K.Nonempty) (hK_compact : IsCompact (closure K))
    (hK_inside : closure K ⊆ U) :
    let H : Set (EuclideanSpace ℂ (Fin n)) :=
      {p ∈ U | ∀ f : EuclideanSpace ℂ (Fin n) → ℂ, DifferentiableOn ℂ f U →
        ‖f p‖ ≤ sSup ((fun q => ‖f q‖) '' K)}
    (⨅ p ∈ H, Metric.infEDist p (frontier U)) < (⨅ q ∈ K, Metric.infEDist q (frontier U)) →
      ∃ p ∈ H, ∃ r : Fin n → ℝ, (∀ i, 0 < r i) ∧
        let D : Set (EuclideanSpace ℂ (Fin n)) := {v | ∀ i, ‖v i‖ < r i}
        let V := (fun v => p + v) '' D
        (V ∩ frontier U).Nonempty ∧ IsCompact (closure (K + D)) ∧ closure (K + D) ⊆ U ∧
          IsOpen V ∧ IsConnected V ∧ ¬ V ⊆ U ∧ V ∩ U ∈ 𝓝 p

end MathlibExt.SeveralComplexVariables
