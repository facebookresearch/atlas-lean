/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarGraphQueueNumberAMR54Problem0052
import MathlibExt.GraphTheory.PlanarQueueNumber.ChildBoundary
import MathlibExt.GraphTheory.PlanarQueueNumber.LayeredLayout
import MathlibExt.GraphTheory.PlanarQueueNumber.MaximalDrawing
import MathlibExt.GraphTheory.PlanarQueueNumber.EmptySide
import MathlibExt.GraphTheory.PlanarQueueNumber.RayDirection
import MathlibExt.GraphTheory.PlanarQueueNumber.DualCuts
import MathlibExt.GraphTheory.PlanarQueueNumber.ForestBoundary
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-! # Examples for planar drawings, empty faces, and ray degeneracies -/

namespace PlanarQueueNumber.Geometry.Tests

open SimpleGraph

private def triangle : Fin 3 → ℝ × ℝ := ![(0, 0), (3, 0), (0, 3)]

private theorem triangle_candidate : LeftCandidate (⊤ : SimpleGraph (Fin 3)) triangle 0 1 2 := by
  refine ⟨by decide, by decide, by decide, ?_, ?_⟩
  · norm_num [triangle, orient]
  · intro z
    fin_cases z <;> norm_num [triangle, orient]

example : ∃ (f : Empty ⊕ Fin 3 → ℝ × ℝ) (H : SimpleGraph (Empty ⊕ Fin 3)),
    (⊥ : SimpleGraph Empty) ⊕g (⊤ : SimpleGraph (Fin 3)) ≤ H ∧
    Maximal (fun K => CrossingFree K f) H ∧ 0 < orient (f (.inr 0)) (f (.inr 1)) (f (.inr 2)) := by
  obtain ⟨f, H, hsub, hmax, _, _, ho, _⟩ :=
    exists_enclosed_maximal (G := (⊥ : SimpleGraph Empty)) (Or.inl not_nonempty_empty)
  exact ⟨f, H, hsub, hmax, ho⟩

private def hits (i : Fin 3) : Prop :=
  ∃ t : ℝ, 0 ≤ t ∧ (1 - t, 1 - t) ∈ Segment (triangle i) (triangle (i + 1))

private theorem hits_iff {i : Fin 3} : hits i ↔ i = 0 ∨ i = 2 := by
  fin_cases i
  · refine ⟨fun _ => Or.inl rfl, fun _ => ⟨1, by norm_num, 0, by norm_num, by norm_num, ?_⟩⟩
    norm_num [triangle]
  · constructor
    · rintro ⟨t, ht, s, _, _, hx, hy⟩
      norm_num [triangle] at hx hy
      exfalso
      linarith
    · rintro (he | he) <;> contradiction
  · refine ⟨fun _ => Or.inr rfl, fun _ => ⟨1, by norm_num, 1, by norm_num, by norm_num, ?_⟩⟩
    norm_num [triangle]

-- The ray from the barycenter (1, 1) toward the origin hits both incident edges there.
-- Avoiding directions parallel to the sides therefore does not suffice for a parity count.
private theorem ray_hits_two :
    (∀ i j : Fin 3, i ≠ j → (triangle j).2 - (triangle i).2 ≠ (triangle j).1 - (triangle i).1) ∧
    {i : Fin 3 | hits i} = ({0, 2} : Set (Fin 3)) := by
  constructor
  · intro i j hij
    fin_cases i <;> fin_cases j <;> norm_num [triangle] at *
  · ext i
    exact hits_iff

private theorem triangle_gp : Faces.GeneralPosition triangle := by
  constructor
  · intro a b he
    fin_cases a <;> fin_cases b <;> norm_num [triangle] at *
  · intro a b c hab hac hbc
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num [triangle,orient] at *

private theorem maximal_triangle :
    Maximal (fun K => CrossingFree K triangle) (⊤ : SimpleGraph (Fin 3)) := by
  have eqv : Faces.EdgeCompatible triangle = (fun K => CrossingFree K triangle) :=
    funext fun _ => propext Faces.edgeCompatible_iff
  rw [← eqv, Faces.isTriangulation_iff triangle_gp]
  constructor
  · intro a b c d _ _ hcross
    have few : ∀ a b c d : Fin 3, ¬ (a ≠ b ∧ c ≠ d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d) := by decide
    exact few a b c d hcross.distinct
  · intro a b hab hnot
    exact (hnot hab).elim

example : ∃! c, LeftCandidate (⊤ : SimpleGraph (Fin 3)) triangle 0 1 c := by
  exact Faces.existsUnique_left triangle_gp maximal_triangle (by decide)
    ⟨2, by norm_num [orient,triangle]⟩

example : ((1,1) : ℝ × ℝ) ∈ Faces.faceUnion (⊤ : SimpleGraph (Fin 3)) triangle := by
  have hcov := Faces.face_cover_triangle triangle_gp maximal_triangle (a := 0) (b := 1) (c := 2)
    (by decide) (by decide) (by decide) (by norm_num [triangle,orient])
  apply hcov
  apply (Faces.triangle_mem_iff_edge_signs _ _ _ _ (by norm_num [triangle,Faces.cross])).1.mpr
  norm_num [triangle,Faces.cross]

private abbrev completeThree := (⊤ : SimpleGraph (Fin 3))

private theorem side (i : Fin 3) : completeThree.Adj i (i+1) := by fin_cases i <;> decide

private def arc (i : Fin 3) : completeThree.Walk i (i+1) := Walk.cons (side i) Walk.nil

private theorem perimeter_cycle : (Faces.parentWalk (s := id) arc).IsCycle := by
  change (Walk.cons (side 0) (Walk.cons (side 1) (Walk.cons (side 2) Walk.nil))).IsCycle
  rw [Walk.cons_isCycle_iff,Walk.cons_isPath_iff,Walk.cons_isPath_iff]
  simp only [Walk.IsPath.nil, true_and, Walk.support_cons, Walk.support_nil,
    Walk.edges_cons, Walk.edges_nil]
  decide

example : ∃! A : Set (Option (Faces.Cell completeThree triangle)), none ∉ A ∧
    Faces.edgeCut A = (Faces.parentWalk (s := id) arc).toSubgraph.spanningCoe :=
  Faces.existsUnique_cycle_filling triangle_gp maximal_triangle perimeter_cycle

example : let τ := Faces.cellOf (Faces.emptyTri_iff_leftCandidate.mpr triangle_candidate)
    ∃ B : Fin 3 → Set (Option (Faces.Cell completeThree triangle)),
      ({some τ} : Set _) = {some τ} ∪ (B 0 ∪ (B 1 ∪ B 2)) ∧ ∀ i, B i = ∅ := by
  classical
  dsimp only
  let face := Faces.emptyTri_iff_leftCandidate.mpr triangle_candidate
  let A : Set (Option (Faces.Cell completeThree triangle)) := {some (Faces.cellOf face)}
  have hs := separated_of_free triangle_gp.1 maximal_triangle.prop
  have hb : Faces.edgeCut A = (Faces.parentWalk (s := id) arc).toSubgraph.spanningCoe := by
    rw [← Faces.walkChain_of_trail perimeter_cycle.isTrail]
    simp [A,Faces.triangular_cut hs triangle_gp,Faces.parentWalk,arc,Faces.walkChain]
  obtain ⟨B,_,he,_,_,hproper⟩ := Faces.split_by_forest_tripod (M := ⊥) triangle_gp maximal_triangle
    (s := id) (t := id) arc (fun i => (Walk.nil : completeThree.Walk i i)) perimeter_cycle face
    (by simp [A]) hb (by simp [A]) id (fun _ => rfl) isAcyclic_bot
    (fun _ _ h => h.elim) (fun _ => bot_le) (fun _ _ _ h => h.elim) (fun _ _ _ _ h => h.elim)
    (fun i u v _ h => by simpa [arc,Faces.walkChain] using h)
  refine ⟨B,he,fun i => ?_⟩
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro x hx
  have heq : x = some (Faces.cellOf face) := (hproper i).le hx
  exact (hproper i).ne (Set.Subset.antisymm (hproper i).le (by
    intro y hy
    have hxy : y = x := (show y = some (Faces.cellOf face) from hy).trans heq.symm
    exact hxy ▸ hx))

example : Nonempty (StrictQueues (⊤ : SimpleGraph (Fin 9)) 255) := by
  apply strictQueues_of_treewidth (k := 8)
  apply hasTreewidthAtMost_of_encard_le
  norm_num

example : ∃ (ord : Fin 2 × Fin 2 → ℕ) (q : (⊤ : SimpleGraph (Fin 2 × Fin 2)).edgeSet → Fin 766),
    Function.Injective ord ∧ ∀ v w x y (hvw : (⊤ : SimpleGraph (Fin 2 × Fin 2)).Adj v w)
      (hxy : (⊤ : SimpleGraph (Fin 2 × Fin 2)).Adj x y),
      ord v < ord x → ord x < ord y → ord y < ord w →
        q ⟨s(v,w),hvw⟩ ≠ q ⟨s(x,y),hxy⟩ := by
  apply layout_766_of_partition (H := (⊤ : SimpleGraph (Fin 2))) (fun v => v.1.val) Prod.snd
  · intro u v hl hp
    exact Prod.ext (Fin.ext hl) hp
  · intro u v _; have h := v.1.isLt; omega
  · exact fun _ h => h
  · apply hasTreewidthAtMost_of_encard_le
    norm_num

example (T : BFSParents completeThree 0) :
    let face := Faces.emptyTri_iff_leftCandidate.mpr triangle_candidate
    let A : Set (Option (Faces.Cell completeThree triangle)) := {some (Faces.cellOf face)}
    T.contact (Faces.edgeCut A).support 1 = 1 := by
  apply T.contact_mem
  apply SimpleGraph.Adj.mem_support_left (v := 2)
  have hs := separated_of_free triangle_gp.1 maximal_triangle.prop
  apply (Faces.edgeCut_singleton_adj hs triangle_gp).mpr
  simp [Faces.cellOf]

open MathlibExt.GraphTheory.PlanarGraphQueueNumberAMR54Problem0052Wanted

-- One witness bounds both a graph without vertices and a triangle. Color the edge 01 to
-- rule out zero queues, using the assignment returned by the promoted theorem itself.
public theorem uniform_bound_triangle_and_empty :
    ∃ k : ℕ, 0 < k ∧ HasQueueLayout (⊤ : SimpleGraph (Fin 3)) k ∧
      HasQueueLayout (⊥ : SimpleGraph Empty) k := by
  obtain ⟨k,uniform⟩ := planarGraphsHaveBoundedQueueNumber_holds
  have planar : completeThree.IsPlanar := Or.inr ⟨triangle,triangle_gp.1,
    fun _ _ h => triangle_gp.1.ne h.ne,maximal_triangle.prop⟩
  have ht := uniform (Fin 3) completeThree planar
  obtain ⟨_,q,_,_⟩ := ht
  have pos := (q ⟨s(0,1),completeThree.mem_edgeSet.mpr (side 0)⟩).isLt
  exact ⟨k,by omega,uniform _ _ planar,uniform Empty ⊥ (Or.inl not_nonempty_empty)⟩

end PlanarQueueNumber.Geometry.Tests
