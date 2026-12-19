/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

namespace WantedExt.MeasureTheory.RegularShrinkingToPointWanted

open Filter _root_.MeasureTheory
open scoped Topology

/-- **Regular shrinking to a point.** For $n \ge 1$, define the predicate that a sequence
$(A_i)_{i \in \mathbb{N}}$ of subsets of $\mathbb{R}^n$ shrinks regularly to
$x \in \mathbb{R}^n$ precisely when every $A_i$ is Lebesgue measurable and there exist
radii $r_i > 0$ with $r_i \to 0$ and a single finite real constant $C > 0$ such that,
for every $i$, $A_i \subseteq B(x,r_i)$ and $|B(x,r_i)| \le C|A_i|$.
Here $B(x,r_i)$ is the open Euclidean ball and $|\cdot|$ is Lebesgue measure, with
measurability understood in its completion.

Source: Juha Kinnunen, [*Real Analysis*](https://math.aalto.fi/~jkkinnun/files/real_analysis.pdf#page=53),
Department of Mathematics, Aalto University, 2026, §2.3, Definition 2.29, printed p. 50. -/
def_wanted shrinksRegularly (n : ℕ) (_hn : 1 ≤ n) :
    {P : (ℕ → Set (EuclideanSpace ℝ (Fin n))) → EuclideanSpace ℝ (Fin n) → Prop //
      ∀ (A : ℕ → Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)),
        P A x ↔
          (∀ i, NullMeasurableSet (A i) volume) ∧
          ∃ r : ℕ → ℝ, (∀ i, 0 < r i) ∧ Tendsto r atTop (𝓝 0) ∧
            ∃ C : ℝ, 0 < C ∧
              ∀ i,
                A i ⊆ Metric.ball x (r i) ∧
                volume (Metric.ball x (r i)) ≤
                  ENNReal.ofReal C * volume (A i)}

end WantedExt.MeasureTheory.RegularShrinkingToPointWanted
