/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ContinuousTuranGrid
public import MathlibExt.Combinatorics.ContinuousTuranMonotonicity
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.Convex.Segment
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Computability.Ackermann
public import MathlibExt.Combinatorics.ContinuousTuranRectangleAlteration
public import MathlibExt.Combinatorics.ContinuousTuranDiscreteLowerBound
public import MathlibExt.Combinatorics.ContinuousTuranPlanarIncrement
public import MathlibExt.Combinatorics.ContinuousTuranProjection
public import MathlibExt.Combinatorics.ContinuousTuranStaircase
public import MathlibExt.Combinatorics.ContinuousTuranSuperadditivity
public import MathlibExt.Combinatorics.ContinuousTuran
public import MathlibExt.Combinatorics.ContinuousTuranOpxUnionSegmentLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxDDilateLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxGridTwoColumnsIsTheta
public import MathlibExt.Combinatorics.ContinuousTuranOpxDRationalPointsEmbedIsTheta
public import MathlibExt.Combinatorics.ContinuousTuranOpxDilateLe
public import MathlibExt.Combinatorics.ContinuousTuranOpxGridIsBigO
public import MathlibExt.Combinatorics.ContinuousTuranExistsOpxIsBigORpow
public import MathlibExt.Combinatorics.ContinuousTuranOpxRationalPointsIsTheta

/-!
# Adding a point to the right of a pattern

`MetaMathlibExt.opx_insert_point_le` bounds the increase in the continuous Turán number
when a point is inserted a positive distance to the right of a rightmost pattern point.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Adding a point to the right of a pattern.** Let $P \subseteq \mathbb{R}^2$ and let
$(x_0, y_0) \in P$ be such that every point of $P$ has $x$-coordinate at most $x_0$. Then
$\operatorname{opx}(n, P \cup \{(x_0 + c, y_0)\}) \le \operatorname{opx}(n, P) + cn$ for all real
numbers $c > 0$ and $n > 0$.

Source: Jesse Geneson, *Continuous Turán Numbers*, INTEGERS 24 (2024), Article A1, Corollary 2.10
(`integers-2024-A1-cor-2-10`). -/
public theorem opx_insert_point_le {P : Set (ℝ × ℝ)} {x₀ y₀ c n : ℝ} (hmem : (x₀, y₀) ∈ P)
    (hright : ∀ p ∈ P, p.1 ≤ x₀) (hc : 0 < c) (hn : 0 < n) :
    opx n (insert (x₀ + c, y₀) P) ≤ opx n P + c * n := by
  have hsub : insert (x₀ + c, y₀) P ⊆ P ∪ Set.Icc x₀ (x₀ + c) ×ˢ {y₀} := by
    refine Set.insert_subset ?_ Set.subset_union_left
    exact Or.inr ⟨⟨le_add_of_nonneg_right hc.le, le_rfl⟩, rfl⟩
  have hcontains : PointSetContainsPattern (P ∪ Set.Icc x₀ (x₀ + c) ×ˢ {y₀})
      (insert (x₀ + c, y₀) P) :=
    ⟨id, id, fun _ _ _ _ _ => le_rfl, fun _ _ _ _ _ => le_rfl, fun _ hp => hsub hp⟩
  exact (opx_mono_of_containsPattern n hcontains).trans
    (opx_union_segment_le hmem hright hc.le hn)

end

end MetaMathlibExt
