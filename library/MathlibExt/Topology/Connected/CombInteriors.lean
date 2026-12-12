/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Order.IntermediateValue

/-!
# Vertical intervals attached to a horizontal base

Joining separated rectangles along a segment can make their union contractible without making
its interior connected. Over an arbitrary topological base, the strips retract onto the
horizontal base when their feet lie in it; adding the horizontal part never enlarges the interior.
-/

public section

open Set Topology ContinuousMap

namespace Topology

/-- **Interior of vertical strips joined along a horizontal base.**
For arbitrary subsets $A,B$ of a topological space $X$, form a subset of $X\times\mathbb R$
by taking $A\times[-1,1]$ together with $B\times\{0\}$. Its interior in the product space
is exactly $\operatorname{int}(A)\times(-1,1)$, regardless of the choice of $B$.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.2, Exercise 7.2.11(b), p. 272,
https://www.jirka.org/ra/, asks whether passing to the interior preserves connectedness and
suggests considering planar sets. The strip construction and general formula are given here. -/
theorem interior_strips_union_axis {X : Type*} [TopologicalSpace X] (A B : Set X) :
    interior (A ×ˢ Icc (-1 : ℝ) 1 ∪ B ×ˢ {0}) = interior A ×ˢ Ioo (-1 : ℝ) 1 := by
  let W := A ×ˢ Icc (-1 : ℝ) 1 ∪ B ×ˢ {0}
  have hA : W ⊆ (Aᶜ ×ˢ ({0} : Set ℝ)ᶜ)ᶜ := by
    rintro p (⟨ha, _⟩ | ⟨_, hz⟩) h
    · exact h.1 ha
    · exact h.2 hz
  have hY : W ⊆ (univ : Set X) ×ˢ Icc (-1 : ℝ) 1 := by
    rintro p (⟨_, h⟩ | ⟨_, h⟩)
    · exact ⟨mem_univ _, h⟩
    · exact ⟨mem_univ _, by rw [show p.2 = 0 from h]; norm_num⟩
  apply Subset.antisymm
  · intro p hp
    have ha := interior_mono hA hp
    have hy := interior_mono hY hp
    rw [interior_compl, closure_prod_eq, closure_compl_singleton, closure_compl] at ha
    rw [interior_prod_eq, interior_Icc] at hy
    exact ⟨by by_contra hh; exact ha ⟨hh, mem_univ _⟩, hy.2⟩
  · rw [← interior_Icc, ← interior_prod_eq]
    exact interior_mono subset_union_left

/-- **Collapsing the vertical intervals gives a homotopy equivalence with the base.**
If $A\subseteq B\subseteq X$, projection from $(A\times[-1,1])\cup(B\times\{0\})$ onto $B$
is a homotopy equivalence, with inverse up to homotopy $x\mapsto(x,0)$. The homotopy scales
the vertical coordinate and leaves the whole horizontal base fixed.

Source: derived here. Jiří Lebl, *Basic Analysis I*, v6.3, §7.2, Exercise 7.2.11(b), p. 272,
https://www.jirka.org/ra/, suggests looking in the plane for a connected set whose interior
fails to be connected. The homotopy equivalence is an extension, not part of the exercise. -/
@[expose] noncomputable def stripsAxisHomotopyEquiv {X : Type*} [TopologicalSpace X] {A B : Set X}
    (hAB : A ⊆ B) : ↥(A ×ˢ Icc (-1 : ℝ) 1 ∪ B ×ˢ {0}) ≃ₕ B := by
  let W := A ×ˢ Icc (-1 : ℝ) 1 ∪ B ×ˢ {0}
  let r : C(W, B) := ⟨fun p ↦ ⟨p.val.1, p.2.elim (fun h ↦ hAB h.1) (fun h ↦ h.1)⟩,
    (continuous_fst.comp continuous_subtype_val).subtype_mk _⟩
  let i : C(B, W) := ⟨fun x ↦ ⟨(x.val, 0), Or.inr ⟨x.2, rfl⟩⟩,
    (continuous_subtype_val.prodMk continuous_const).subtype_mk _⟩
  have hkeep (t : unitInterval) (p : W) : (p.val.1, (t : ℝ) * p.val.2) ∈ W := by
    rcases p.2 with h | h
    · refine Or.inl ⟨h.1, ?_⟩
      have hY := abs_le.mpr h.2
      apply abs_le.mp
      rw [abs_mul, abs_of_nonneg t.2.1]
      exact (mul_le_mul_of_nonneg_left hY t.2.1).trans (by simpa using t.2.2)
    · exact Or.inr ⟨h.1, by rw [show p.val.2 = 0 from h.2]; simp⟩
  refine ⟨r, i, ⟨{
    toFun := fun q ↦ ⟨(q.2.val.1, (q.1 : ℝ) * q.2.val.2), hkeep q.1 q.2⟩
    continuous_toFun := ?_
    map_zero_left := ?_
    map_one_left := ?_ }⟩, ?_⟩
  · fun_prop
  · intro p
    apply Subtype.ext
    change (p.val.1, (0 : ℝ) * p.val.2) = (p.val.1, 0)
    simp
  · intro p; apply Subtype.ext; change (_, (1 : ℝ) * p.val.2) = p.val; simp
  · exact Homotopic.refl (ContinuousMap.id B)

/-- **A compact contractible planar set with disconnected interior.**
There exists a compact contractible subset of the real plane whose interior is not even
preconnected. Two closed rectangles above disjoint base intervals are joined along a
horizontal segment. Interior points project onto both sides of zero but none projects to zero.

Source: a counterexample to preservation of connectedness by interior is requested in Jiří
Lebl, *Basic Analysis I*, v6.3, §7.2, Exercise 7.2.11(b), p. 272, https://www.jirka.org/ra/.
The exercise suggests the plane. The rectangles and segment and the compactness and
contractibility conclusions are supplied here. -/
theorem exists_compact_contractible_plane_set_disconnected_interior :
    ∃ W : Set (ℝ × ℝ), IsCompact W ∧ ContractibleSpace W ∧ ¬ IsPreconnected (interior W) := by
  let A := Icc (-3 : ℝ) (-1) ∪ Icc (1 : ℝ) 3
  let B := Icc (-3 : ℝ) 3
  let W := A ×ˢ Icc (-1 : ℝ) 1 ∪ B ×ˢ {0}
  have hB : ContractibleSpace B := (convex_Icc (-3 : ℝ) 3).contractibleSpace
    (nonempty_Icc.mpr (by norm_num))
  have hAB : A ⊆ B := by
    rintro x (h | h)
    · exact ⟨h.1, h.2.trans (by norm_num)⟩
    · exact ⟨(by norm_num : (-3 : ℝ) ≤ 1).trans h.1, h.2⟩
  refine ⟨W, ((isCompact_Icc.union isCompact_Icc).prod isCompact_Icc).union
    (isCompact_Icc.prod isCompact_singleton), (stripsAxisHomotopyEquiv hAB).contractibleSpace, ?_⟩
  intro h
  have him := (h.image Prod.fst continuous_fst.continuousOn).ordConnected
  have inside {x : ℝ} (hx : x ∈ interior A) : x ∈ Prod.fst '' interior W := by
    refine ⟨(x, 0), ?_, rfl⟩
    rw [show interior W = _ from interior_strips_union_axis A B]
    exact ⟨hx, by norm_num⟩
  have hl := inside (x := -2) (interior_mono (subset_union_left (t := Icc (1 : ℝ) 3))
    (by rw [interior_Icc]; norm_num : (-2 : ℝ) ∈ interior (Icc (-3 : ℝ) (-1))))
  have hr := inside (x := 2) (interior_mono (subset_union_right (s := Icc (-3 : ℝ) (-1)))
    (by rw [interior_Icc]; norm_num : (2 : ℝ) ∈ interior (Icc (1 : ℝ) 3)))
  obtain ⟨p, hp, he⟩ := him.out hl hr (show (0 : ℝ) ∈ Icc (-2 : ℝ) 2 by norm_num)
  rw [show interior W = _ from interior_strips_union_axis A B] at hp
  have h0 : (0 : ℝ) ∈ A := he ▸ interior_subset hp.1
  norm_num [A] at h0

end Topology
