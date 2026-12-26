/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.FlipDistancePointSetTriangulationHardness.Near

/-!
# Access edges in a reflex-free core

The zero plane touches exactly three points. No crossing diagonal can also have both
ends among those three points, so the two near spokes are low. They survive expansion
because the hub and the corners belong to different regions.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Core

open Internal.Geometry Internal.Diameter

variable {n : ℕ} {t : Coeff n} {I : Instance} {M : Model t I} {e : Slot n} {s : Bool}
  (C : Core M (some (pole e s)))

private theorem support (ht : Clean t) : Supported (pts C.small) (C.liftZ (raised t e s))
    {i | Facet e s (C.vertex i)} := by
  refine ⟨0,0,0,?_,?_⟩
  · intro i hi
    simp only [liftZ,zero_on_facet e s t _ hi,Int.cast_zero,zero_mul,add_zero]
  · intro i hi
    simp only [liftZ,zero_mul,add_zero,Int.cast_pos]
    exact positive_off_facet e s ht _ (C.retained i) hi

private theorem spoke_low (ht : Clean t) (r : Bool) {a b : Fin C.small.1}
    (ha : C.vertex a = .inl (hub (pole e s))) (hb : C.vertex b = corner e r s) :
    Low (pts C.small) (C.liftZ (raised t e s)) a b := by
  apply (C.support ht).low (Or.inl ha) (Or.inr ⟨r,hb⟩)
  intro c d hc hd h
  obtain ⟨_,hcd,hac,had,hbc,hbd⟩ := h.distinct
  have inj : Function.Injective C.vertex := M.idx.symm.injective.comp C.embed.injective
  have other (x) (hx : Facet e s (C.vertex x)) (ha' : a ≠ x) (hb' : b ≠ x) :
      C.vertex x = corner e (!r) s := by
    rcases hx with h | ⟨k,h⟩
    · exact (ha' (inj (ha.trans h.symm))).elim
    · have hn : k ≠ r := by rintro rfl; exact hb' (inj (hb.trans h.symm))
      have he : k = !r := by revert hn; cases k <;> cases r <;> decide
      rw [h,he]
  exact hcd (inj ((other c hc hac hbc).trans (other d hd had hbd).symm))

private theorem different (M : Model t I) (e : Slot n) (s r : Bool) :
    ¬ ∃ k, M.apex e s ∈ M.region (some (pole e s)) k ∧
      M.endPt e s r ∈ M.region (some (pole e s)) k := by
  rintro ⟨u | f,ha,hb⟩
  · obtain ⟨i,_,he⟩ := hb
    simp [Model.endPt,Model.atCap,corner,rowPt,tip] at he
  · obtain ⟨k,i,he⟩ := M.chain_cases f ha
    simp [Model.apex,Model.atStep,rowPt] at he

/-- For any refinement of the raised heights with the selected hub exposed and clean
coordinates, a reflex-free core triangulation supplies both near spokes in every drawing. -/
theorem joined (ht : Clean t) {G : Graph C.small} (hg : IsTriangulation C.small G)
    {u v : Fin C.small.1 → ℝ} (hv : Refines (pts C.small) (C.liftZ (raised t e s)) u v)
    (hr : ReflexFree (pts C.small) v G) (q : Fin n → Pos n) (b : Slot n → Bool) :
    M.Joined e s (M.draw (some (pole e s)) q b (G.map C.embed)) := by
  intro r
  have gp := C.gp (M.gp ht C.three_full)
  have h₀ : Keep (some (pole e s)) (.inl (hub (pole e s))) := by
    have he : Keep (some (pole e s)) (tip (pole e s) 1) :=
      (keep_tip _ _ _).mpr (.inr (.inr ⟨rfl,rfl⟩))
    rwa [tip,cap_one] at he
  obtain ⟨a,ha⟩ := C.index h₀
  obtain ⟨d,hd⟩ := C.index (show Keep (some (pole e s)) (corner e r s) from
    .inr ⟨e,r,s,rfl⟩)
  have he : G.Adj a d := (regular_iff gp C.three hg hr a d).mpr
    ⟨fun h => (by simp [h,hd,corner,rowPt] at ha),
      Low.refine gp (C.spoke_low ht r ha hd) hv⟩
  refine .inr ⟨?_,different M e s r⟩
  rw [Model.apex,Model.endPt,← ha,← hd,C.vertex_idx,C.vertex_idx]
  exact SimpleGraph.map_adj_apply.mpr he

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness.Core
