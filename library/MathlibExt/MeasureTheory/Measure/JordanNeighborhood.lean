/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Measure.Portmanteau
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import MathlibExt.MeasureTheory.Measure.JordanMeasurable
import Mathlib.Topology.Compactness.SigmaCompact

/-!
# Compact Jordan neighbourhoods and exhaustions

Choose the thickness of a neighbourhood to avoid the levels that charge its boundary. Taking
the closure preserves this null-boundary property, yet puts the original compact set in the
interior. The same construction, iterated, gives a nested exhaustion of an open set.
-/

public section

open Set Metric MeasureTheory

namespace JordanNeighborhood

/-- **Compact null-boundary neighbourhood inside an open set.**
Let $K\subseteq U$ in a locally compact metric space, with $K$ compact and $U$ open. Suppose
the open sets are measurable and $\mu$ is an s-finite measure (a countable sum of finite measures).
There is a compact $S\subseteq U$ with $K\subseteq\operatorname{int} S$ and $\mu(\partial S)=0$;
moreover, $S$ is the closure of its interior.

Source: The Euclidean compact Jordan neighbourhood problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Exercise 10.5.6, p. 127, with
Proposition 10.5.1, p. 123. The locally compact metric space and s-finite measure generalization,
including the closure-of-interior property, is derived here. -/
theorem exists_compact_null_frontier {X : Type*} [MetricSpace X] [LocallyCompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [SFinite μ]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ S : Set X, IsCompact S ∧ K ⊆ interior S ∧ S ⊆ U ∧ μ (frontier S) = 0 ∧
      closure (interior S) = S := by
  obtain ⟨C, hC, hKC, hCU⟩ := exists_compact_between hK hU hKU
  obtain ⟨δ, hδ, hsub⟩ := hK.exists_cthickening_subset_open isOpen_interior hKC
  obtain ⟨r, ⟨hr, hrδ⟩, hn⟩ := exists_null_frontier_thickening μ K hδ
  let V := thickening r K
  have ho : IsOpen V := isOpen_thickening
  have hVC : closure V ⊆ C := (closure_thickening_subset_cthickening r K).trans
    ((cthickening_mono hrδ.le K).trans (hsub.trans interior_subset))
  exact ⟨closure V, hC.of_isClosed_subset isClosed_closure hVC,
    (self_subset_thickening hr K).trans ho.subset_interior_closure, hVC.trans hCU,
    measure_mono_null frontier_closure_subset hn, isClosed_closure.closure_interior_subset.antisymm
      (closure_mono ho.subset_interior_closure)⟩

variable {n : ℕ}
local notation "E" => (Fin n → ℝ)

/-- **A compact Jordan measurable neighbourhood of a given compact set.**
If $K$ is compact and contained in an open set $U\subseteq\mathbb R^n$, there exists a compact
set $S$ with $K\subseteq\operatorname{int}S$ and $S\subseteq U$ that is Jordan measurable in the
sense of `MeasureTheory.IsJordanMeasurable`: bounded, with boundary of Lebesgue measure zero.

Source: Posed as an exercise in Jiří Lebl, [*Basic Analysis II*, v6.3](https://www.jirka.org/ra/),
§10.5, Exercise 10.5.6, p. 127. Proposition 10.5.1, p. 123, characterizes Jordan measurability
of bounded sets by a null boundary. -/
theorem exists_compact_jordan_neighborhood {K U : Set E} (hK : IsCompact K) (hU : IsOpen U)
    (hKU : K ⊆ U) : ∃ S : Set E, IsCompact S ∧ K ⊆ interior S ∧ S ⊆ U ∧ IsJordanMeasurable S := by
  obtain ⟨S, hS, hi, hs, hn, -⟩ := exists_compact_null_frontier volume hK hU hKU
  exact ⟨S, hS, hi, hs, hS.isBounded, hn⟩

/-- **Nested exhaustion of an open Euclidean set by compact Jordan neighbourhoods.**
Every open $U\subseteq\mathbb R^n$ is the union of a sequence of compact sets $S_k\subseteq U$
that are Jordan measurable in the sense of `MeasureTheory.IsJordanMeasurable` (bounded, with
null boundary). Each $S_k$ is contained in the interior of $S_{k+1}$, and even the union of
the interiors equals $U$.

Source: The single compact neighbourhood problem is posed as an exercise in Jiří Lebl,
[*Basic Analysis II*, v6.3](https://www.jirka.org/ra/), §10.5, Exercise 10.5.6, p. 127,
with the boundary criterion of Proposition 10.5.1, p. 123. The nested exhaustion is derived
here. -/
theorem exists_nested_jordan_exhaustion {U : Set E} (hU : IsOpen U) :
    ∃ S : ℕ → Set E, (∀ k, IsCompact (S k) ∧ IsJordanMeasurable (S k) ∧ S k ⊆ U) ∧
      (∀ k, S k ⊆ interior (S (k + 1))) ∧ (⋃ k, interior (S k)) = U ∧ (⋃ k, S k) = U := by
  have hs : IsSigmaCompact U := by
    rw [isSigmaCompact_iff_sigmaCompactSpace]
    let := hU.locallyCompactSpace
    infer_instance
  obtain ⟨C, hc, hcov⟩ := hs
  have hsub (k) : C k ⊆ U := hcov ▸ subset_iUnion C k
  let T := {s : Set E // IsCompact s ∧ volume (frontier s) = 0 ∧ s ⊆ U}
  have step (s : T) (k : ℕ) : ∃ t : T, (s.val ∪ C k) ⊆ interior t.val := by
    obtain ⟨t, ht, hi, hu, hz, -⟩ := exists_compact_null_frontier volume (s.2.1.union (hc k)) hU
      (union_subset s.2.2.2 (hsub k))
    exact ⟨⟨t, ht, hz, hu⟩, hi⟩
  let empty : T := ⟨∅, isCompact_empty, by simp, empty_subset _⟩
  let S : ℕ → T := Nat.rec empty fun k s => (step s k).choose
  have hstep (k) : (S k).val ∪ C k ⊆ interior (S (k+1)).val := (step (S k) k).choose_spec
  have hIn : (⋃ k, interior (S k).val) = U := by
    apply Subset.antisymm (iUnion_subset fun k => interior_subset.trans (S k).2.2.2)
    apply hcov.ge.trans
    exact iUnion_subset fun k => (subset_union_right.trans (hstep k)).trans
      (subset_iUnion (fun j => interior (S j).val) (k + 1))
  refine ⟨fun k => (S k).val, fun k => ⟨(S k).2.1, ⟨(S k).2.1.isBounded, (S k).2.2.1⟩, (S k).2.2.2⟩,
    fun k => subset_union_left.trans (hstep k), hIn,
    Subset.antisymm (iUnion_subset fun k => (S k).2.2.2) ?_⟩
  exact hIn.ge.trans (iUnion_mono fun _ => interior_subset)

end JordanNeighborhood
