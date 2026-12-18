/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Bounded Jordan measurable sets

Use the null-boundary criterion, which makes clear why passing to the closure or interior, or
combining two such sets by a finite set operation, preserves Jordan measurability.
-/

@[expose] public section

open Set Bornology MeasureTheory

namespace MeasureTheory

/-- **Jordan measurability by the boundary criterion.** In $\mathbb R^n$, call a set $S$ Jordan
measurable when it is bounded and the Lebesgue outer measure of its topological boundary is zero.
Borel measurability of $S$ is not part of this condition.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition
10.5.1, p. 123. The source defines Jordan measurability of a bounded set by Riemann integrability
of its indicator and proves the null-boundary characterization used here. -/
def IsJordanMeasurable {n : ℕ} (s : Set (Fin n → ℝ)) : Prop := IsBounded s ∧ volume (frontier s) = 0

namespace IsJordanMeasurable

variable {n : ℕ} {s t : Set (Fin n → ℝ)}

/-- **Closure of a Jordan measurable set.** If a subset $S$ of $\mathbb R^n$ is bounded with
Lebesgue-null boundary, then its closure is bounded with Lebesgue-null boundary.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition
10.5.2(i), p. 123, using the boundary criterion of Proposition 10.5.1 on the same page. -/
theorem closure (hs : IsJordanMeasurable s) : IsJordanMeasurable (_root_.closure s) :=
  ⟨hs.1.closure, measure_mono_null frontier_closure_subset hs.2⟩

/-- **Interior of a Jordan measurable set.** If a subset $S$ of $\mathbb R^n$ is bounded with
Lebesgue-null boundary, then its interior is bounded with Lebesgue-null boundary.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition
10.5.2(ii), p. 123, using Proposition 10.5.1 on the same page. -/
theorem interior (hs : IsJordanMeasurable s) : IsJordanMeasurable (_root_.interior s) :=
  ⟨hs.1.subset interior_subset, measure_mono_null frontier_interior_subset hs.2⟩

/-- **Union of Jordan measurable sets.** If $S,T\subseteq\mathbb R^n$ are bounded with
Lebesgue-null boundaries, then $S\cup T$ is bounded with Lebesgue-null boundary.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition
10.5.2(iii), p. 123, using Proposition 10.5.1 on the same page. -/
theorem union (hs : IsJordanMeasurable s) (ht : IsJordanMeasurable t) :
    IsJordanMeasurable (s ∪ t) := by
  refine ⟨hs.1.union ht.1, measure_mono_null ((frontier_union_subset _ _).trans ?_)
    (measure_union_null hs.2 ht.2)⟩
  exact union_subset_union inter_subset_left inter_subset_right

/-- **Intersection of Jordan measurable sets.** If $S,T\subseteq\mathbb R^n$ are bounded with
Lebesgue-null boundaries, then $S\cap T$ is bounded with Lebesgue-null boundary.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition
10.5.2(iv), p. 123, using Proposition 10.5.1 on the same page. -/
theorem inter (hs : IsJordanMeasurable s) (ht : IsJordanMeasurable t) :
    IsJordanMeasurable (s ∩ t) := by
  refine ⟨hs.1.subset inter_subset_left, measure_mono_null ((frontier_inter_subset _ _).trans ?_)
    (measure_union_null hs.2 ht.2)⟩
  exact union_subset_union inter_subset_left inter_subset_right

/-- **Difference of Jordan measurable sets.** If $S,T\subseteq\mathbb R^n$ are bounded with
Lebesgue-null boundaries, then $S\setminus T$ is bounded with Lebesgue-null boundary.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition
10.5.2(v), p. 123, using Proposition 10.5.1 on the same page. -/
theorem sdiff (hs : IsJordanMeasurable s) (ht : IsJordanMeasurable t) :
    IsJordanMeasurable (s \ t) := by
  rw [Set.sdiff_eq]
  refine ⟨hs.1.subset inter_subset_left, measure_mono_null ((frontier_inter_subset _ _).trans ?_)
    (measure_union_null hs.2 ht.2)⟩
  simpa only [frontier_compl] using
    (union_subset_union (inter_subset_left (s := frontier s) (t := _root_.closure tᶜ))
      (inter_subset_right (s := _root_.closure s) (t := frontier tᶜ)))

end IsJordanMeasurable

/-- **Jordan measurability of a bounded null set.** Suppose $S\subseteq\mathbb R^n$ is bounded
and has Lebesgue outer measure zero. It has Lebesgue-null boundary if and only if its closure has
Lebesgue outer measure zero; equivalently under these hypotheses $S$ is Jordan measurable exactly
when its closure is null.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Proposition
10.5.1, p. 123, and Exercise 10.5.5(a), p. 127. The exercise treats bounded closed null sets;
the criterion for arbitrary bounded null sets is derived here. -/
theorem isJordanMeasurable_iff_volume_closure_eq_zero {n : ℕ} {s : Set (Fin n → ℝ)}
    (hb : IsBounded s) (hnull : volume s = 0) : IsJordanMeasurable s ↔ volume (closure s) = 0 :=
  ⟨fun hs => (measure_closure_of_null_frontier hs.2).trans hnull,
    fun h => ⟨hb, measure_mono_null frontier_subset_closure h⟩⟩

end MeasureTheory
