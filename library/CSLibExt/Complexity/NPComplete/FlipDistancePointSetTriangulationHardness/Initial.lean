/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Det

/-!
# The canonical graph on the closed core

Descend once with the generic refinement of the initial heights. Its edge set has a
description by integer tests alone and hence does not depend on which refinement or
core enumeration was chosen.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Core

open Internal.Geometry Internal.Diameter

variable {n : ℕ} {t : Coeff n} {I : Instance} {M : Model t I} (C : Core M none)

private theorem low_iff (gp : GeneralPosition (pts C.small)) {v : Fin C.small.1 → ℝ}
    (hv : Refines (pts C.small) (C.liftZ (floorZ t)) C.label v) (a b : Fin C.small.1) :
    (a ≠ b ∧ Low (pts C.small) v a b) ↔ BaseEdge t (C.vertex a) (C.vertex b) := by
  have inj : Function.Injective C.vertex := M.idx.symm.injective.comp C.embed.injective
  have eq (c d : Fin C.small.1) (hc : Crosses (pts C.small) a b c d) :
      level (pts C.small) v a b c d < level (pts C.small) v c d a b ↔
        Above t (C.vertex a) (C.vertex b) (C.vertex c) (C.vertex d) := by
    obtain ⟨hab,_,hac,_,hbc,_⟩ := hc.distinct
    rw [level_lt gp hc,C.above_iff _ _ _ _ hv (orient_ne_zero gp hab hbc hac)]
  constructor
  · rintro ⟨hne,hl⟩
    refine ⟨inj.ne hne,C.retained _,C.retained _,?_⟩
    intro p q hp hq h
    obtain ⟨c,rfl⟩ := C.index hp
    obtain ⟨d,rfl⟩ := C.index hq
    have hc := (C.int_cross a b c d).mp h
    exact (eq c d hc).mp (hl _ _ hc)
  · rintro ⟨hne,_,_,h⟩
    refine ⟨fun he => hne (congrArg C.vertex he),?_⟩
    intro c d hc
    exact (eq c d hc).mpr (h _ _ (C.retained c) (C.retained d) ((C.int_cross a b c d).mpr hc))

/-- There is a triangulation of the closed core containing its rim for clean parameters.
After embedding, adjacency is exactly the integer predicate `BaseEdge`, by
`exists_walk_to_reflexFree` and `regular_iff`. -/
theorem canonical (ht : Clean t) : ∃ G, IsTriangulation C.small G ∧ C.rim ≤ G ∧
    ∀ a b, (G.map C.embed).Adj (M.idx a) (M.idx b) ↔ BaseEdge t a b := by
  have gp := C.gp (M.gp ht C.three_full)
  obtain ⟨v,hv⟩ := refine_exists gp C.label_inj (C.liftZ (floorZ t))
  obtain ⟨T,hT,_⟩ := extend_graph gp ⊥ (by intro a b x y h; exact h.elim)
  obtain ⟨G,hg,hf,_⟩ := exists_walk_to_reflexFree gp C.three hv.generic
    (hv.strict (C.strict (C.floor_support ht))) hT
  have adj := regular_iff gp C.three hg hf
  refine ⟨G,hg,?_,?_⟩
  · intro a b h
    exact (adj _ _).mpr ⟨h.ne, Low.refine gp (C.rim_low ht (C.floor_support ht) _ _ h) hv⟩
  · intro p q
    constructor
    · intro h
      obtain ⟨a,b,hab,ha,hb⟩ := (SimpleGraph.map_adj _ _ _ _).mp h
      have ha' := M.idx.injective ((C.vertex_idx a).trans ha)
      have hb' := M.idx.injective ((C.vertex_idx b).trans hb)
      rw [← ha',← hb',← C.low_iff gp hv,← adj]
      exact hab
    · intro h
      obtain ⟨a,rfl⟩ := C.index h.2.1
      obtain ⟨b,rfl⟩ := C.index h.2.2.1
      rw [C.vertex_idx,C.vertex_idx,SimpleGraph.map_adj_apply,adj,C.low_iff gp hv]
      exact h

/-- With all fans in the initial state, every shield is present in the closed drawing. -/
theorem closed (G : Graph C.small) (b : Slot n → Bool) : M.Closed (C.stage G b) := by
  rintro ⟨u,i⟩
  have hl : (0 : Pos n) < leftPos i := by change 0 < i.val + 2; omega
  have h : Spoke (start none u).val (initial n).val 0 (leftPos i) :=
    ⟨le_rfl,hl,.inr (.inl ⟨rfl,by change 2 ≤ i.val + 2; omega⟩)⟩
  have he : M.piece none (fun _ => initial n) b (.inl u) (M.atCap u 0) (M.atCap u (leftPos i)) :=
    ⟨_,_,h,rfl,rfl⟩
  have hn : M.atCap u 0 ≠ M.atCap u (leftPos i) :=
    fun he => hl.ne (tip_eq.mp (M.idx.injective he)).2
  exact (C.stage G b).mem_edgeSet.mpr (.inl (to_bundle hn he))

/-- In a clean configuration the drawing contains the specified extreme bridge for
all pairs, whether or not the bit has changed. -/
theorem extreme_bridge (ht : Clean t) (G : Graph C.small) (b : Slot n → Bool) (e : Slot n) :
    M.Extreme (C.stage G b) e (b e) := by
  apply M.contains e none (fun _ => initial n) (G.map C.embed) ht (M.gp ht C.three_full)
    (b := b)
  exact .inr ⟨_,_,.inr rfl,rfl,rfl⟩

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Core
