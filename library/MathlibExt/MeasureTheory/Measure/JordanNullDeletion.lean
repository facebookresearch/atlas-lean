/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.MeasureTheory.Measure.JordanMeasurable
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Bases

/-!
# Deleting a null set from a Jordan measurable set

Removing a null set preserves volume but need not preserve Jordan measurability. Inside the
original interior, the boundary after removal consists precisely of points of the closure of
the deleted set. In $\mathbb{R}^n$ with $n>0$, a countable deletion can realize any
prescribed closed subset of the original set as the new boundary up to a null set.
-/

public section

open Set Filter MeasureTheory TopologicalSpace Bornology

namespace JordanNullDeletion

variable {X : Type*} [TopologicalSpace X] {s k : Set X}

private theorem interior_subset_remaining_closure (hk : interior k = ∅) :
    interior s ⊆ closure (s \ k) := by
  have hkc : closure kᶜ = univ := by rw [closure_compl, hk, compl_empty]
  intro x hx
  have hz : x ∈ closure (interior s ∩ kᶜ) :=
    isOpen_interior.inter_closure ⟨hx, hkc.symm ▸ mem_univ x⟩
  exact closure_mono (show interior s ∩ kᶜ ⊆ s \ k from fun _ h => ⟨interior_subset h.1, h.2⟩) hz

/-- **Boundary created by a deletion inside an open set.**
If $K$ has empty interior in a topological space, then, inside the interior of any set $S$,
the boundary of $S\setminus K$ equals the closure of $K$ there.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Exercise
10.5.5(b,c), p. 127, asks about deleting closed and nonclosed null sets. This local topological
identity is derived here. -/
theorem frontier_inside (hk : interior k = ∅) :
    interior s ∩ frontier (s \ k) = interior s ∩ closure k := by
  have hi : interior (s \ k) = interior s ∩ (closure k)ᶜ := by
    rw [sdiff_eq, interior_inter, interior_compl]
  ext x; constructor
  · rintro ⟨hs, -, hn⟩
    refine ⟨hs, ?_⟩; by_contra hx
    exact hn (hi.symm ▸ ⟨hs, hx⟩)
  · rintro ⟨hs, hx⟩
    refine ⟨hs, interior_subset_remaining_closure hk hs, ?_⟩
    rw [hi]; exact fun h => h.2 hx

variable [MeasurableSpace X] {μ : Measure X}

/-- **Boundary after a null deletion, up to null sets.**
Suppose every nonempty open set has positive $\mu$-measure, $\mu(\partial S)=0$, and
$\mu(K)=0$. Then $\partial(S\setminus K)$ agrees almost everywhere with $S\cap\overline K$.
In particular these two sets have the same outer measure, even without assuming $S$ or $K$
is measurable.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Exercise
10.5.5(b,c), p. 127, contrasts closed and arbitrary null deletions. The almost-everywhere
boundary formula for measures positive on open sets is derived here. -/
theorem frontier_ae [μ.IsOpenPosMeasure] (hs : μ (frontier s) = 0) (hk : μ k = 0) :
    frontier (s \ k) =ᵐ[μ] s ∩ closure k := by
  have h := frontier_inside (s := s) (μ.interior_eq_empty_of_null hk)
  filter_upwards [compl_mem_ae_iff.mpr hs] with x hx
  constructor
  · intro hfr
    have hc : x ∈ closure s := closure_mono sdiff_subset hfr.1
    have hi : x ∈ interior s := by by_contra hn; exact hx ⟨hc, hn⟩
    exact ⟨interior_subset hi, (show x ∈ interior s ∩ closure k from h ▸ ⟨hi, hfr⟩).2⟩
  · rintro ⟨hxs, hxc⟩
    have hi : x ∈ interior s := by by_contra hn; exact hx ⟨subset_closure hxs, hn⟩
    exact (show x ∈ interior s ∩ frontier (s \ k) from h.symm ▸ ⟨hi, hxc⟩).2

/-- **Which null deletions preserve Jordan measurability.**
Let $S\subseteq\mathbb R^n$ be bounded and Jordan measurable and let $K$ have Lebesgue outer
measure zero. Then $S\setminus K$ is Jordan measurable if and only if $S\cap\overline K$ has
Lebesgue outer measure zero. Boundedness of $K$ is not required.

Source: the closed-$K$ implication is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Exercise 10.5.5(b), p. 127.
The equivalence for an arbitrary null deletion is derived here. -/
theorem jordan_sdiff_iff {n : ℕ} {S K : Set (Fin n → ℝ)} (hS : IsJordanMeasurable S)
    (hK : volume K = 0) : IsJordanMeasurable (S \ K) ↔ volume (S ∩ closure K) = 0 := by
  have eq := measure_congr (frontier_ae hS.2 hK)
  exact ⟨fun h => eq ▸ h.2, fun h => ⟨hS.1.subset sdiff_subset, eq.trans h⟩⟩

/-- **Realizing a prescribed closed boundary by deleting countably many points.**
In $\mathbb R^n$ with $n>0$, let $C$ be any closed subset of a bounded Jordan measurable set
$S$. There is a countable null set $T\subseteq C$ with $\partial T=C$ and
$\partial(S\setminus T)=C$ almost everywhere for Lebesgue measure. In particular the two
boundaries have measure equal to the measure of $C$.

Source: Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Exercise
10.5.5(c), p. 127, asks for one null deletion for which both sets fail Jordan measurability.
The realization for every such closed $C$ is derived here. -/
theorem realize_closed {n : ℕ} [NeZero n] {S C : Set (Fin n → ℝ)} (hS : IsJordanMeasurable S)
    (hC : IsClosed C) (hCS : C ⊆ S) : ∃ T ⊆ C, T.Countable ∧ volume T = 0 ∧
      frontier T = C ∧ frontier (S \ T) =ᵐ[volume] C := by
  obtain ⟨T, hcount, hTC, hdense⟩ := exists_countable_dense_subset C
  have he : closure T = C := Subset.antisymm (closure_minimal hTC hC) hdense
  have hn := hcount.measure_zero (volume : Measure (Fin n → ℝ))
  refine ⟨T, hTC, hcount, hn, ?_, ?_⟩
  · rw [frontier, volume.interior_eq_empty_of_null hn, sdiff_empty, he]
  · simpa only [he, inter_eq_right.mpr hCS] using frontier_ae hS.2 hn

end JordanNullDeletion
