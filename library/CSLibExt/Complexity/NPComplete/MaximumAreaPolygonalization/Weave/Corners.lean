/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Weave.Tracks

/-!
# Angles at wire endpoints

In a finite weave, switch vertices meet the heads of their tracks.
Disk vertices meet the tips of the incoming leads.
Interior vertices have at most two neighbors.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes

open Switch Wires

variable {E : Type} [Fintype E] {g : Diagram E} {c : E → Cable}

private theorem contact_angles (h : Weave g c) (v : Z) (i : Contact E) :
    let p := (Cable.bundles v c).paths g
    let σ := Medial.advance g
    (∀ y, (p.mid i).head? = some y →
      outward (p.first i) (p.second i) (p.second (σ.symm i)) y) ∧
    (∀ y, (p.mid (g.disk.symm i)).getLast? = some y →
      outward (p.second i) (p.first (σ i)) (p.first i) y) := by
  have hh (f : E) (j : Fin 6) :=
    (Cable.track_spec (h.fit f) (fun _ => mem_chart c f) v j).1
  have ht (f : E) (j : Fin 6) :=
    (Cable.track_spec (h.fit f) (fun _ => mem_chart c f) v j).2.1
  obtain ⟨k, e⟩ := i
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h₀, h₁, h₂, h₃⟩ := (c e).src.test
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, ha, hb, _, _⟩ := (c (g.s e)).dst.test
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hc, hd⟩ := (c (g.t.symm e)).dst.test
  have hr := h.rear (g.t.symm e)
  rw [Equiv.apply_symm_apply] at hr
  cases k <;> constructor <;> intro y hy <;>
    simp only [Bundles.paths, Bundles.cables, Cable.bundles, Diagram.disk, Diagram.rotateDisk,
      Equiv.symm_mk, Equiv.coe_fn_mk, Equiv.apply_symm_apply, h.privateDisk, ↓reduceIte,
      List.head?_append, List.getLast?_append, List.head?_reverse, List.getLast?_reverse,
      hh, ht, Option.some_or, Option.some.injEq] at hy <;> subst y
  · have hp := h.front (g.s.symm e)
    rw [Equiv.apply_symm_apply] at hp
    have hs : (c (g.s.symm e)).src = (c e).src.prev := by
      rw [hp.2, (c (g.s.symm e)).src.test.1]
    change outward _ _ ((c (g.s.symm e)).start.put v ((c (g.s.symm e)).src.sw 3)) _
    rw [← hp.1, hs]
    exact (c e).start.outward v h₀
  · exact (c e).start.outward v h₁
  · exact (c e).start.outward v h₂
  · change outward _ ((c (g.s e)).start.put v ((c (g.s e)).src.sw 0)) _ _
    rw [(h.front e).1, (h.front e).2]
    exact (c e).start.outward v h₃
  · change outward _ _ ((Cable.bundles v c).join (g.t.symm (g.t (g.s e))) 3) _
    rw [Equiv.symm_apply_apply]
    exact (c (g.s e)).stop.outward v ha
  · change outward _ ((Cable.bundles v c).join (g.t.symm (g.t (g.s e))) 2) _ _
    rw [Equiv.symm_apply_apply]
    exact (c (g.s e)).stop.outward v hb
  · change outward _ _ ((Cable.bundles v c).join (g.s (g.s.symm (g.t.symm e))) 1) _
    rw [Equiv.apply_symm_apply, hr.1, hr.2]
    exact (c (g.t.symm e)).stop.outward v hc
  · change outward _ ((Cable.bundles v c).join (g.s (g.s.symm (g.t.symm e))) 0) _ _
    rw [Equiv.apply_symm_apply, hr.1, hr.2]
    exact (c (g.t.symm e)).stop.outward v hd

/-- In a finite weave at any translation, choose any vertex as the cut
argument of `Paths.incident`. In each three-neighbor list the first lies
strictly outside the positive angle from the second to the third
at the vertex whose neighbors are listed.
The first neighbor has a list of length at most two. -/
public theorem Weave.incident_three (h : Weave g c) (v : Z) :
    let p := (Cable.bundles v c).paths g
    ∀ u x y z w : p.Vertex, p.incident (Medial.advance g) u x = [y, z, w] →
      outward (p.atVertex x) (p.atVertex z) (p.atVertex w) (p.atVertex y) ∧
        (p.incident (Medial.advance g) u y).length ≤ 2 := by
  intro p u x y z w hx
  have hl (i : Contact E) : 0 < (p.mid i).length :=
    List.length_pos_iff.mpr ((Cable.bundles v c).subdivided g
      (fun e j => (c e).nonempty v j) i)
  have degree (a : p.Vertex) (ha : 0 < a.2.val) (hb : a.2.val ≤ (p.mid a.1).length) :
      (p.incident (Medial.advance g) u a).length ≤ 2 := by
    rw [Paths.incident, ite_eq_right ha.ne', ite_eq_right (by omega)]
    split_ifs <;> simp
  have last (i : Contact E) : p.atVertex (p.last i) = p.second i := by
    rw [Paths.last, Paths.stop_coord, Equiv.apply_symm_apply]
  unfold Paths.incident at hx
  split at hx
  · rename_i hzero
    have hs : x = p.start x.1 := congrArg (Sigma.mk x.1) (Fin.ext hzero)
    rw [hs] at hx ⊢
    cases hx
    refine ⟨?_, degree _ (by simp [Paths.advance, Paths.start]) ?_⟩
    · rw [Paths.start_coord, last, last]
      apply (contact_angles h v x.1).1
      have hpos := hl x.1
      change (p.mid x.1).head? = some (p.atVertex (p.advance (p.start x.1)))
      simp [Paths.atVertex, Paths.advance, Paths.start, Paths.word,
        List.head?_eq_getElem?, List.getElem?_eq_getElem hpos, List.getElem_append_left hpos]
    · simpa [Paths.advance, Paths.start] using Nat.succ_le_of_lt (hl x.1)
  split at hx
  · rename_i hstop
    have hs : x = p.stop x.1 := congrArg (Sigma.mk x.1) (Fin.ext hstop)
    rw [hs] at hx ⊢
    cases hx
    refine ⟨?_, degree _ (by simp [Paths.retreat, Paths.stop, hl])
      (by simp [Paths.retreat, Paths.stop])⟩
    rw [Paths.stop_coord, Paths.start_coord, Paths.start_coord]
    apply (contact_angles h v (g.disk x.1)).2
    rw [Equiv.symm_apply_apply]
    change (p.mid x.1).getLast? = some (p.atVertex (p.retreat (p.stop x.1)))
    have hpos := hl x.1
    have hi := Nat.sub_lt hpos Nat.one_pos
    rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem hi]
    simp only [Paths.atVertex, Paths.retreat, Paths.stop, Fin.val_last, Nat.add_sub_cancel,
      Paths.word, List.getElem_cons, dite_eq_right hpos.ne', List.getElem_append_left hi]
  split_ifs at hx <;> simp at hx

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Lanes
