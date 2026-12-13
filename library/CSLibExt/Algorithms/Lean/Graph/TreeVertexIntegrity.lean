/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeVertexIntegrity.Cap
import Mathlib.Data.List.MinMax

/-!
# Exact vertex integrity on trees and forests

Minimize over possible largest-component sizes, using the certified postorder deletion
set at each cap. On a valid forest the minimizing cap is the *actual* largest component size
after the returned deletion, not a slack bound. The value on the empty forest is zero.
-/

public section

namespace Cslib.Algorithms.Lean.TreeVertexIntegrity

open Finset SimpleGraph SimpleGraph.VertexIntegrity

variable {α : Type*} [DecidableEq α]

/-- **Integrity optimizer.** The first coordinate is the chosen component-order cap;
the second contains the original deleted vertices and the matching packing for that cap.
Try exactly the integer caps from zero to the total number of vertices, inclusive.

Source: integrity objective in Drange, Dregi and van 't Hof,
[§1, p. 2](https://arxiv.org/pdf/1403.6331v2#page=2); the sweep-and-minimize construction is proved here. -/
def solve (F : Forest α) : ℕ × Result α :=
  let choices := (List.range (F.verts.card+1)).map fun k => (k,sweep k F)
  choices.minOn (fun z => z.2.cut.card + z.1) (by simp [choices])

/-- **A globally minimum integrity deletion, with its exact largest residual size.**
For a valid decomposition (each original label occurs once), the returned pair realizes
the minimum over all subsets of the original vertex labels.
The packed obstructions certify minimum deletions at the chosen cap. All sizes here are
unweighted vertex cardinalities, not edge capacities or weights.

Source: Drange et al., [§1, p. 2](https://arxiv.org/pdf/1403.6331v2#page=2), for the minimum
over vertex sets. The attainment and certificate are proved here. -/
theorem solve_spec (F : Forest α) (v : F.Valid) :
    let z := solve F
    z.2 = sweep z.1 F ∧ z.2.cut ⊆ F.verts ∧ largest F.graph (F.verts \ z.2.cut) = z.1 ∧
      IsLeast {c | ∃ D ⊆ F.verts, cost F.graph F.verts D = c} (z.2.cut.card + z.1) := by
  let opts := (List.range (F.verts.card+1)).map fun k => (k,sweep k F)
  let z := solve F
  have member : z ∈ opts := List.minOn_mem (f := fun a : ℕ × Result α => a.2.cut.card+a.1)
  obtain ⟨k,_,hk⟩ := List.mem_map.mp member
  have run : z.2 = sweep z.1 F := by rw [← hk]
  obtain ⟨sub,fit,_⟩ := cap_spec F v z.1; rw [← run] at sub fit
  have best (D : Finset α) : z.2.cut.card + z.1 ≤ cost F.graph F.verts D := by
    let j := largest F.graph (F.verts \ D)
    have total : j ≤ F.verts.card := largest_le_of_closed _ _ _ (fun x hx =>
      ⟨F.verts,(mem_sdiff.mp hx).1,le_rfl,fun _ _ _ m _ => (mem_sdiff.mp m).1⟩)
    have cand : (j,sweep j F) ∈ opts := List.mem_map_of_mem (f := fun k => (k,sweep k F))
      (List.mem_range.mpr (Nat.lt_succ_of_le total))
    have cmp := List.apply_minOn_le_of_mem (f := fun a : ℕ × Result α => a.2.cut.card+a.1) cand
    exact cmp.trans (Nat.add_le_add_right ((cap_spec F v j).2.2 D le_rfl) j)
  have sharp := best z.2.cut; unfold cost at sharp
  have eq : largest F.graph (F.verts \ z.2.cut) = z.1 := by omega
  refine ⟨run,sub,eq,⟨z.2.cut,sub,?_⟩,?_⟩
  · change cost F.graph F.verts z.2.cut = z.2.cut.card + z.1
    simp [cost,eq]
  · rintro _ ⟨D,_,rfl⟩; exact best D

end Cslib.Algorithms.Lean.TreeVertexIntegrity
