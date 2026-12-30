/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of the closed-map rigidity argument and the two-closed-piece construction are
adapted from `Mathlib/Topology/ExtremallyDisconnected.lean` (Mathlib):
Copyright (c) 2021 Johan Commelin. All rights reserved.
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Authors: Johan Commelin
-/

module

public import MathlibExt.Topology.Maps.RegularOpenCorrespondence
public import Mathlib.Data.Set.Card
import Mathlib.Tactic

/-! # Detecting extremal disconnectedness by splitting a single frontier -/

public noncomputable section

open Set Function Topology TopologicalSpace

namespace RegularOpenMap

universe u
variable {Y : Type u} [TopologicalSpace Y]
local notation "RO(" X ")" => Heyting.Regular (Opens X)
local notation "carrier(" U ")" => SetLike.coe (Heyting.Regular.val U)
local notation "split(" U ")" => Sum (closure (carrier(U))) (Set.compl (carrier(U)))
local notation "p(" U ")" => (Sum.elim Subtype.val Subtype.val : split(U) → _)

private lemma fixed (V : RO(Y)) : interior (closure carrier(V)) = carrier(V) := by
  have h := congrArg (fun W : Opens Y ↦ (W : Set Y)) V.prop.eq
  simpa only [Opens.coe_compl_eq_interior_compl,← closure_eq_compl_interior_compl] using h

private lemma fiber_bound (V : RO(Y)) (y : Y) : (p(V) ⁻¹' {y}).encard ≤ 2 := by
  let q (x : split(V)) := x.isLeft
  have inj : InjOn q (p(V) ⁻¹' {y}) := by
    rintro (a | a) ha (b | b) hb eq
    · exact congrArg Sum.inl (Subtype.ext (ha.trans hb.symm))
    · cases eq
    · cases eq
    · exact congrArg Sum.inr (Subtype.ext (ha.trans hb.symm))
  rw [← inj.encard_image]; exact (encard_le_card ..).trans_eq (by simp)

private lemma double_iff (V : RO(Y)) (y : Y) :
    (∃ x z : split(V), x ≠ z ∧ p(V) x = y ∧ p(V) z = y) ↔ y ∈ frontier carrier(V) := by
  rw [frontier, V.val.isOpen.interior_eq]; constructor
  · rintro ⟨a,b,ne,ha,hb⟩; cases a with
    | inl a => cases b with
      | inl b => exact (ne (congrArg Sum.inl (Subtype.ext (ha.trans hb.symm)))).elim
      | inr b => exact ⟨ha ▸ a.prop,hb ▸ b.prop⟩
    | inr a => cases b with
      | inr b => exact (ne (congrArg Sum.inr (Subtype.ext (ha.trans hb.symm)))).elim
      | inl b => exact ⟨hb ▸ b.prop,ha ▸ a.prop⟩
  · intro h; exact ⟨.inl ⟨y,h.1⟩,.inr ⟨y,h.2⟩,Sum.inl_ne_inr,rfl,rfl⟩

private lemma split_onto (V : RO(Y)) : Surjective p(V) := fun y ↦ by
  by_cases h : y ∈ carrier(V)
  · exact ⟨.inl ⟨y,subset_closure h⟩,rfl⟩
  · exact ⟨.inr ⟨y,h⟩,rfl⟩

private lemma split_irred (V : RO(Y)) {F : Set (split(V))} (hc : IsClosed F)
    (eq : p(V) '' F = univ) : F = univ := by
  let A := Subtype.val '' (Sum.inl ⁻¹' F); let B := Subtype.val '' (Sum.inr ⁻¹' F)
  have hA : IsClosed A := isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap _
    (hc.preimage continuous_inl)
  have hB : IsClosed B := V.val.isOpen.isClosed_compl.isClosedEmbedding_subtypeVal.isClosedMap _
    (hc.preimage continuous_inr)
  have left : carrier(V) ⊆ A := by
    intro y hy; obtain ⟨a,ha,rfl⟩ := eq_univ_iff_forall.mp eq y
    cases a with
    | inl a => exact ⟨a,ha,rfl⟩
    | inr b => exact (b.prop hy).elim
  have right : (closure carrier(V))ᶜ ⊆ B := by
    intro y hy; obtain ⟨a,ha,rfl⟩ := eq_univ_iff_forall.mp eq y
    cases a with
    | inl a => exact (hy a.prop).elim
    | inr b => exact ⟨b,ha,rfl⟩
  have allB := closure_minimal right hB; rw [closure_compl,fixed] at allB
  apply eq_univ_of_forall; rintro (a | b)
  · obtain ⟨z,hz,he⟩ := closure_minimal left hA a.prop
    exact (Subtype.ext he : z = a) ▸ hz
  · obtain ⟨z,hz,he⟩ := allB b.prop; exact (Subtype.ext he : z = b) ▸ hz

/-- **Splitting the frontier of a regular open set.**

Map the disjoint union of the closure of a regular open set $V$ and its closed complement
onto the original space by the two inclusions. This continuous closed surjection is
irreducible. Its fibers have at most two points, and exactly two precisely on the frontier
of $V$. The regularized inverse image of $V$ is the entire clopen first sheet, including
its copy of the frontier. These statements require no separation axiom.

Source: Marked fiber and regularization statements derived here. The two closed pieces are
the regular-open specialization of the two-layer construction in Mathlib's proof of
`CompactT2.Projective.extremallyDisconnected`, in the classical Gleason setting described
by J. H. van der Walt, [*Category measures, the dual of $C(K)^\delta$ and hyper-Stonean spaces*](https://arxiv.org/pdf/2102.12917v1),
§3.1, Theorem 3.1, p. 5. -/
theorem boundary_split (V : RO(Y)) : Continuous p(V) ∧ IsClosedMap p(V) ∧ Surjective p(V) ∧
    (∀ F : Set (split(V)), F ≠ univ → IsClosed F → p(V) '' F ≠ univ) ∧
    (∀ y, (p(V) ⁻¹' {y}).encard ≤ 2 ∧
      ((∃ x z : split(V), x ≠ z ∧ p(V) x = y ∧ p(V) z = y) ↔ y ∈ frontier carrier(V))) ∧
    interior (closure (p(V) ⁻¹' carrier(V))) = range (Sum.inl : closure carrier(V) → split(V)) := by
  let L := range (Sum.inl : closure carrier(V) → split(V))
  have op : IsOpen L := isOpen_range_inl
  have cl : IsClosed L := isClosed_range_inl
  have c : Continuous p(V) := continuous_subtype_val.sumElim continuous_subtype_val
  have cc : IsClosedMap p(V) := isClosed_closure.isClosedEmbedding_subtypeVal.isClosedMap.sumElim
    V.val.isOpen.isClosed_compl.isClosedEmbedding_subtypeVal.isClosedMap
  have irr := fun (F : Set (split(V))) (hn : F ≠ univ) (hc : IsClosed F) eq ↦
    hn (split_irred V hc eq)
  refine ⟨c,cc,split_onto V,irr,fun y ↦ ⟨fiber_bound V y,double_iff V y⟩,?_⟩
  have sub : p(V) ⁻¹' carrier(V) ⊆ L := by
    rintro (a | b) h; exacts [mem_range_self a,(b.prop h).elim]
  apply subset_antisymm (interior_subset.trans (closure_minimal sub cl))
  apply interior_maximal _ op
  rintro _ ⟨a,rfl⟩; apply mem_closure_iff.mpr; intro W hw hmem
  obtain ⟨O,hO,e⟩ := isOpen_induced_iff.mp (hw.preimage continuous_inl)
  have atA : a ∈ Subtype.val ⁻¹' O := by rw [e]; exact hmem
  obtain ⟨v,hv,vin⟩ := mem_closure_iff.mp a.prop O hO atA
  let z : closure carrier(V) := ⟨v,subset_closure vin⟩
  have atZ : z ∈ Sum.inl ⁻¹' W := by rw [← e]; exact hv
  exact ⟨Sum.inl z,atZ,vin⟩

/-- **Closed irreducible surjections onto extremally disconnected spaces are homeomorphisms.**

If the source is Hausdorff and the target is extremally disconnected, a continuous closed
irreducible surjection is a homeomorphism. Compactness is not required. Irreducible means
that no proper closed subset of the source still maps onto the target.

Source: Closed-map form derived from Gleason's argument. Mathlib's
`ExtremallyDisconnected.homeoCompactToT2` gives the classical compact Hausdorff case and
credits Gleason, *Projective topological spaces*, Lemma 2.3. J. H. van der Walt,
[*Category measures, the dual of $C(K)^\delta$ and hyper-Stonean spaces*](https://arxiv.org/pdf/2102.12917v1),
§3.1, p. 5, gives the compact Gleason-cover context. -/
theorem closed_rigidity {X : Type u} [TopologicalSpace X] [T2Space X] [ExtremallyDisconnected Y]
    {f : X → Y} (cf : Continuous f) (hf : IsClosedMap f) (onto : Surjective f)
    (irr : ∀ F : Set X, F ≠ univ → IsClosed F → f '' F ≠ univ) : IsHomeomorph f := by
  apply isHomeomorph_iff_isQuotientMap_injective.mpr; refine ⟨hf.isQuotientMap cf onto,?_⟩
  intro a b eq; by_contra ne
  obtain ⟨U,V,hu,hv,ha,hb,dis⟩ := t2_separation ne
  have dj : Disjoint (kernImage f U) (kernImage f V) := by
    apply disjoint_left.mpr; intro y hU hV; obtain ⟨x,rfl⟩ := onto y
    exact disjoint_left.mp dis (hU rfl) (hV rfl)
  have inc {G : Set X} (hG : IsOpen G) : f '' G ⊆ closure (kernImage f G) := by
    rw [kernImage_eq_compl]; exact image_subset_closure_compl_image_compl_of_isOpen cf onto irr hG
  exact (ExtremallyDisconnected.disjoint_closure_of_disjoint_isOpen dj
    (isClosedMap_iff_kernImage.mp hf hu) (isClosedMap_iff_kernImage.mp hf hv)).ne_of_mem
      (inc hu (mem_image_of_mem _ ha)) (inc hv (mem_image_of_mem _ hb)) eq

/-- **Extremal disconnectedness is detected on single regular-open frontiers.**

A space is extremally disconnected exactly when, for each regular open $V$, the projection
from the disjoint union of its closure and closed complement is injective. There is no
separation hypothesis on the space.

Source: Single-frontier test derived here from the regular-open two-sheet construction.
J. H. van der Walt, [*Category measures, the dual of $C(K)^\delta$ and hyper-Stonean spaces*](https://arxiv.org/pdf/2102.12917v1),
§3.1, p. 5, gives the compact Hausdorff Gleason-cover context only. -/
theorem frontier_test : ExtremallyDisconnected Y ↔ ∀ V : RO(Y), Injective p(V) := by
  constructor
  · intro ex V a b eq; by_contra ne
    have fr := (double_iff V (p(V) a)).mp ⟨a,b,ne,rfl,eq.symm⟩
    rw [frontier,V.val.isOpen.interior_eq] at fr
    have op := ex.open_closure _ V.val.isOpen
    have incl : closure carrier(V) ⊆ carrier(V) :=
      (op.interior_eq.symm.trans (fixed V)).subset
    exact fr.2 (incl fr.1)
  · intro tests; constructor; intro U hu
    let V := Heyting.Regular.toRegular (⟨U,hu⟩ : Opens Y)
    have vset : carrier(V) = interior (closure U) := by
      change (((⟨U,hu⟩ : Opens Y)ᶜᶜ : Opens Y) : Set Y) = _
      rw [Opens.coe_compl_eq_interior_compl,Opens.coe_compl_eq_interior_compl,
        ← closure_eq_compl_interior_compl]; rfl
    have inj := tests V
    have no : frontier carrier(V) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy ↦ by
      obtain ⟨x,z,ne,hx,hz⟩ := (double_iff V y).mpr hy; exact ne (inj (hx.trans hz.symm))
    have cl : IsClosed carrier(V) := isClosed_of_closure_subset (fun y hy ↦ by
      by_contra hn; exact (notMem_empty y) (no ▸ (show y ∈ frontier carrier(V) from
        ⟨hy,fun hm ↦ hn (interior_subset hm)⟩)))
    have eq : closure U = carrier(V) :=
      (closure_minimal (vset ▸ hu.subset_interior_closure) cl).antisymm (vset ▸ interior_subset)
    exact eq ▸ V.val.isOpen

-- For this test it suffices to examine only the two-sheet projections obtained by splitting the
-- frontiers of regular open sets; this follows from `frontier_test`, `boundary_split` and
-- `isHomeomorph_iff_isQuotientMap_injective`, but no declaration here states it.
/-- **Two-point fibers suffice to test extremal disconnectedness.**

A Hausdorff space is extremally disconnected exactly when every continuous closed irreducible
surjection onto it from a Hausdorff space with fibers of at most two points is a homeomorphism.
Here a map is irreducible when no proper closed subset of its source maps onto its target.

Source: Binary-fiber test derived here. For classical compact Hausdorff projective covers see
J. H. van der Walt, [*Category measures, the dual of $C(K)^\delta$ and hyper-Stonean spaces*](https://arxiv.org/pdf/2102.12917v1),
§3.1, Theorem 3.1, p. 5. Mathlib's `CompactT2.Projective.extremallyDisconnected` uses a
two-layer splitting argument to test projectivity in the compact Hausdorff setting. -/
theorem two_point_test [T2Space Y] : ExtremallyDisconnected Y ↔
    ∀ (X : Type u) [TopologicalSpace X] [T2Space X] (f : C(X, Y)), IsClosedMap f → Surjective f →
    (∀ F : Set X, F ≠ univ → IsClosed F → f '' F ≠ univ) →
    (∀ y, (f ⁻¹' {y}).encard ≤ 2) → IsHomeomorph f := by
  constructor
  · intro _ X _ _ f hc h irr _; exact closed_rigidity f.continuous hc h irr
  · intro test; apply frontier_test.mpr; intro V
    obtain ⟨cf,hc,h,irr,cards,_⟩ := boundary_split V
    exact (test (split(V)) ⟨p(V),cf⟩ hc h irr (fun y ↦ (cards y).1)).injective

end RegularOpenMap
