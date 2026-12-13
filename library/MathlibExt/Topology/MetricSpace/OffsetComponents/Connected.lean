/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.MetricSpace.OffsetComponents.Compact
public import MathlibExt.Topology.MetricSpace.OffsetComponents.Open
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic

/-!
# Connected centers and arbitrarily small offsets
-/

public noncomputable section
open Set Metric Relation MathlibExt.Topology.TDA
namespace Topology.OffsetComponents

lemma zero_of_component {M : Type*} [PseudoMetricSpace M] {a b : M} (h : b ∈ connectedComponent a) :
    slDist dist a b = 0 := by
  apply le_antisymm _ (slDist_nonneg ..); apply le_of_forall_gt; intro s hs
  have h' : SLEquiv dist (s / 2) a b :=
    (weak_clopen (half_pos hs) a).connectedComponent_subset (EqvGen.refl _) h
  exact (csInf_le (slDist_set_bddBelow dist a b) ⟨(half_pos hs).le, h'⟩).trans_lt (half_lt_self hs)

/-- **In a compact metric space the zero single-linkage classes are its connected components.**
Two points in a compact metric space have single-linkage distance zero exactly when they lie in
the same connected component, whether or not they can be joined by a path inside the space.

Source: Derived here in connection with O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§14, Problem 14.17, printed p. 79. -/
theorem zero_component {M : Type*} [MetricSpace M] [CompactSpace M] (a b : M) :
    slDist dist a b = 0 ↔ b ∈ connectedComponent a := by
  refine ⟨fun h => ?_, zero_of_component⟩
  rw [connectedComponent_eq_iInter_isClopen]; apply mem_iInter.mpr; intro ⟨P, hP, ha⟩
  by_contra hb
  have K : IsCompact (P ×ˢ Pᶜ) := hP.isClosed.isCompact.prod hP.compl.isClosed.isCompact
  obtain ⟨⟨p, q⟩, hpq, best⟩ := K.exists_isMinOn ⟨(a, b), ha, hb⟩
    (continuous_fst.dist continuous_snd).continuousOn
  have pos : 0 < dist p q := dist_pos.mpr (fun e => hpq.2 (e ▸ hpq.1))
  have link : SLEquiv dist (dist p q / 2) a b :=
    (weak_attainment (half_pos pos) a b).mpr (h.trans_le (half_pos pos).le)
  exact hb ((cut_invariant (P := P) (fun u hu v hv =>
    (half_lt_self pos).trans_le (best (show (u, v) ∈ P ×ˢ Pᶜ from ⟨hu, hv⟩))) link).mp ha)

/-- **Positive open neighborhoods of connected Euclidean sets are path-connected.**
Let $S$ be a nonempty connected subset of a real seminormed vector space, and let $r>0$. The
open $r$-neighborhood of $S$ is path-connected. The center set itself need not be path-connected.

Source: The Euclidean statement is posed as an exercise in O. Viro, O. Ivanov, N. Netsvetaev
and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§14, Problem 14.17, printed p. 79. The real seminormed-space generality is derived here. -/
theorem connected_neighborhood {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {S : Set E} (hS : IsConnected S) {r : ℝ} (hr : 0 < r) : IsPathConnected (thickening r S) := by
  let : ConnectedSpace S := isConnected_iff_connectedSpace.mp hS
  obtain ⟨a, ha⟩ := hS.nonempty
  refine ⟨a, self_subset_thickening hr S ha, fun x hx => ?_⟩
  obtain ⟨b, hb, d⟩ := mem_thickening_iff.mp hx
  have co : (⟨b, hb⟩ : S) ∈ connectedComponent (⟨a, ha⟩ : S) := by simp
  have link := (open_join hr ⟨a, ha⟩ ⟨b, hb⟩).mpr ((zero_of_component co).trans_lt (by positivity))
  have atb := (open_at hr (⟨b, hb⟩ : S) d).2
  have xb : x ∈ pathComponentIn (thickening r S) b := atb ▸ mem_pathComponentIn_self hx
  exact link.trans xb

/-- **Connectedness of a nonempty compact center set is detected by all its open offsets.**
A nonempty compact subset of a real normed space is connected if and only if every positive
open neighborhood of constant radius about that set is path-connected.

Source: The forward implication in Euclidean space is posed as an exercise in O. Viro, O. Ivanov,
N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§14, Problem 14.17, printed p. 79. The compact converse and normed-space statement are
derived here. -/
theorem all_offsets {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {S : Set E}
    (compact : IsCompact S) (ne : S.Nonempty) :
    IsConnected S ↔ ∀ r > 0, IsPathConnected (thickening r S) := by
  refine ⟨fun h _ hr => connected_neighborhood h hr, ?_⟩; intro all
  let : CompactSpace S := isCompact_iff_compactSpace.mp compact
  obtain ⟨a, ha⟩ := ne; let x : S := ⟨a, ha⟩
  suffices S ⊆ connectedComponentIn S a from
    ⟨⟨a, ha⟩,
      (this.antisymm (connectedComponentIn_subset _ _)).symm ▸ isPreconnected_connectedComponentIn⟩
  intro b hb; rw [connectedComponentIn_eq_image ha]
  refine ⟨⟨b, hb⟩, (zero_component x ⟨b, hb⟩).mp ?_, rfl⟩
  apply le_antisymm _ (slDist_nonneg ..); apply le_of_forall_gt; intro ε pos
  have h := (open_join (half_pos pos) x ⟨b, hb⟩).mp ((all _ (half_pos pos)).joinedIn _
    (self_subset_thickening (half_pos pos) S ha) _ (self_subset_thickening (half_pos pos) S hb))
  simpa only [mul_div_cancel₀ _ (two_ne_zero' ℝ)] using h

end Topology.OffsetComponents
