/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.CycleSides

/-! # Disjoint fillings cut out by a triangular separator in a disk -/

namespace PlanarQueueNumber.Geometry.Faces

open Set SimpleGraph Relation

/-- **Containment of a filling.** In a finite, separated drawing in general position, let $A$ and
$B$ be face sets that both exclude the exterior. If the boundary of $A$ is a simple cycle and
every boundary edge of $B$ is incident to a face in $A$, then $B$ is contained in $A$. -/
public theorem filling_subset_of_edges_inside {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hs : Separated G f) (hgp : GeneralPosition f) {A B : Set (Option (Cell G f))}
    (hA : none ∉ A) (hB : none ∉ B) {r : V} {p : G.Walk r r} (hp : p.IsCycle)
    (hcut : edgeCut A = p.toSubgraph.spanningCoe)
    (inside : ∀ u v, (edgeCut B).Adj u v → leftOf G f u v ∈ A ∨ leftOf G f v u ∈ A) : B ⊆ A := by
  let finiteV : Fintype V := Fintype.ofFinite V
  intro x hx
  by_contra hout
  have outside : none ∈ A ↔ x ∈ A := ⟨fun h => (hA h).elim,fun h => (hout h).elim⟩
  have walk := connected_sides_of_cycle hs hgp hA hp hcut outside
  suffices no : ∀ y, ReflTransGen (sameSideStep A) none y → y ∉ A ∧ y ∉ B from (no x walk).2 hx
  intro y path
  induction path with
  | refl => exact ⟨hA,hB⟩
  | tail _ step ih =>
    have hlast := fun h => ih.1 (step.2.mpr h)
    refine ⟨hlast,fun hy => ?_⟩
    obtain ⟨d,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩ := step.1
    · exact (inside _ _ ⟨d.adj,fun hh => ih.2 (hh.mpr hy)⟩).elim ih.1 hlast
    · exact (inside _ _ ⟨d.adj,fun hh => ih.2 (hh.mp hy)⟩).elim hlast ih.1

private theorem inter_bits {al ar bl br cl cr : Prop} (bl' : bl → al) (br' : br → ar)
    (cl' : cl → al) (cr' : cr → ar)
    (apart : (¬ (al ↔ ar)) → (¬ (bl ↔ br)) → ¬ ¬ (cl ↔ cr))
    (he : ¬ ((bl ∧ cl) ↔ (br ∧ cr))) : ((¬ (bl ↔ br)) ∨ ¬ (cl ↔ cr)) ∧ (al ↔ ar) := by
  classical
  constructor
  · by_contra! h
    exact he (and_congr h.1 h.2)
  · by_contra ha
    have hl : bl ∧ cl ∨ br ∧ cr := by tauto
    rcases hl with h | h
    · have har : ¬ar := fun hr => ha ⟨fun _ => hr,fun _ => bl' h.1⟩
      exact apart ha (fun hh => har (br' (hh.mp h.1))) (fun hh => har (cr' (hh.mp h.2)))
    · have hal : ¬al := fun hl => ha ⟨fun _ => br' h.1,fun _ => hl⟩
      exact apart ha (fun hh => hal (bl' (hh.mpr h.1))) (fun hh => hal (cl' (hh.mpr h.2)))

/-- **Disjointness of two fillings.** In a finite, separated drawing in general position, suppose
$A$ excludes the exterior. Its subsets $B$ and $C$ therefore exclude the exterior as well.
If their cuts share no edge on the boundary of $A$ and the union of the cuts is acyclic after
removing the boundary edges of $A$, then $B$ and $C$ are disjoint. -/
public theorem disjoint_fillings_of_forest {V : Type*} [Finite V] [DecidableEq V]
    {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hs : Separated G f) (hgp : GeneralPosition f) {A B C : Set (Option (Cell G f))}
    (hA : none ∉ A) (hB : B ⊆ A) (hC : C ⊆ A)
    (apart : ∀ u v, (edgeCut A).Adj u v → (edgeCut B).Adj u v → ¬ (edgeCut C).Adj u v)
    (forest : ((edgeCut B ⊔ edgeCut C) \ edgeCut A).IsAcyclic) : Disjoint B C := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  have sub : edgeCut (B ∩ C) ≤ (edgeCut B ⊔ edgeCut C) \ edgeCut A := by
    intro u v he
    rw [sdiff_adj,sup_adj]
    obtain ⟨hdiff,hsame⟩ := inter_bits (@hB (leftOf G f u v)) (@hB (leftOf G f v u))
      (@hC (leftOf G f u v)) (@hC (leftOf G f v u))
      (fun ha hb hc => apart u v ⟨he.1,ha⟩ ⟨he.1,hb⟩ ⟨he.1,hc⟩) he.2
    exact ⟨hdiff.imp (fun h => ⟨he.1,h⟩) (fun h => ⟨he.1,h⟩),fun h => h.2 hsame⟩
  have hnone : none ∉ B ∩ C := fun h => hA (hB h.1)
  have empty := empty_of_acyclic_even (forest.anti sub) (edgeCut_even hs hgp _ hnone)
  apply Set.disjoint_iff_inter_eq_empty.mpr
  exact edgeCut_injective hs hgp hnone (notMem_empty _) (empty.trans
    (eq_bot_iff_forall_not_adj.mpr (by simp [edgeCut]) : edgeCut (∅ : Set (Option
      (Cell G f))) = ⊥).symm)

/-- **Pairwise forest criterion for a triangle split.** In a finite, separated drawing in general
position, suppose the parent cycle region and each of the three child face sets exclude the
exterior. Each child cut edge is incident to a parent face, and no two child cuts share a
parent-boundary edge. After removing parent-boundary edges, each pair of child cuts has acyclic
union. If the three cuts and the boundary of a selected parent triangle sum modulo two to the
parent boundary, that triangle and the three child fillings partition the parent. A degenerate
child has empty filling. -/
public theorem split_triangle_region {V : Type*} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (hs : Separated G f) (hgp : GeneralPosition f) {A : Set (Option (Cell G f))}
    (hA : none ∉ A) {r : V} {p : G.Walk r r} (hp : p.IsCycle)
      (hP : edgeCut A = p.toSubgraph.spanningCoe)
    (B : Fin 3 → Set (Option (Cell G f))) (hB : ∀ i, none ∉ B i) (t : Cell G f) (ht : some t ∈ A)
    (inside : ∀ i u v, (edgeCut (B i)).Adj u v → leftOf G f u v ∈ A ∨ leftOf G f v u ∈ A)
    (apart : ∀ i j, i ≠ j → ∀ u v, (edgeCut A).Adj u v → (edgeCut (B i)).Adj u v → ¬ (edgeCut
      (B j)).Adj u v)
    (forest : ∀ i j, i ≠ j → ((edgeCut (B i) ⊔ edgeCut (B j)) \ edgeCut A).IsAcyclic)
    (boundary : edgeCut A = symmDiff (edgeCut {some t})
      (symmDiff (edgeCut (B 0)) (symmDiff (edgeCut (B 1)) (edgeCut (B 2))))) :
    A = {some t} ∪ (B 0 ∪ (B 1 ∪ B 2)) ∧ (∀ i, some t ∉ B i) ∧ Pairwise (fun i j => Disjoint (B i)
      (B j)) := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  have sub (i : Fin 3) := filling_subset_of_edges_inside hs hgp hA (hB i) hp hP (inside i)
  have pair : Pairwise (fun i j => Disjoint (B i) (B j)) := fun i j hij =>
    disjoint_fillings_of_forest hs hgp hA (sub i) (sub j) (apart i j hij) (forest i j hij)
  let X := symmDiff ({some t} : Set (Option (Cell G f))) (symmDiff (B 0) (symmDiff (B 1) (B 2)))
  have hx : none ∉ X := by simp [X,Set.mem_symmDiff,hB]
  have hEq : A = X := edgeCut_injective hs hgp hA hx (by simpa only [X,edgeCut_symmDiff] using
    boundary)
  have atMost (x : Option (Cell G f)) :
      (x ∈ B 0 → x ∉ B 1) ∧ (x ∈ B 0 → x ∉ B 2) ∧ (x ∈ B 1 → x ∉ B 2) :=
    ⟨fun h => Set.disjoint_left.mp (pair (by decide : (0 : Fin 3) ≠ 1)) h,
      fun h => Set.disjoint_left.mp (pair (by decide : (0 : Fin 3) ≠ 2)) h,
      fun h => Set.disjoint_left.mp (pair (by decide : (1 : Fin 3) ≠ 2)) h⟩
  have notB : ∀ i, some t ∉ B i := by
    have hm : some t ∈ X := hEq ▸ ht
    simp only [X,Set.mem_symmDiff,Set.mem_singleton_iff] at hm
    have hu := atMost (some t)
    intro i
    fin_cases i <;> tauto
  refine ⟨?_,notB,pair⟩
  rw [hEq]
  ext x
  have hu := atMost x
  simp only [X,Set.mem_symmDiff,Set.mem_union,Set.mem_singleton_iff]
  by_cases he : x = some t
  · subst x; simp [notB]
  · tauto

end PlanarQueueNumber.Geometry.Faces
