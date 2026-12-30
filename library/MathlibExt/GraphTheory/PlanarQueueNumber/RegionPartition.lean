/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.ChildInterfaces
import Mathlib.Data.Fintype.Powerset

/-!
# The vertical-path partition of a filled cycle

## References

* [V. Dujmović et al., *Planar Graphs Have Bounded Queue-Number*][dujmovic2020planarqueues].
-/

namespace PlanarQueueNumber.Geometry.Faces

open SimpleGraph Set List

/-- **Inherited boundary labeling.** Boundary condition for the recursive partition: at most six
successive inherited label pieces, injective within each layer, and no old label is a fresh
interior vertex identifier. -/
public structure BoundaryCondition {V : Type} [DecidableEq V] {G : SimpleGraph V} {r : V}
    (_T : BFSParents G r) {f : V → ℝ × ℝ} (A : Set (Option (Cell G f))) (old : V → V) : Prop where
  /-- **Boundary cycle.** A simple cycle with the prescribed cut and six-piece packing. -/
  cycle : ∃ u, ∃ p : G.Walk u u, p.IsCycle ∧ edgeCut A = p.toSubgraph.spanningCoe ∧ Packed
    (ConstantOnWord old) 6 p.support.dropLast
  /-- **Reserved labels.** Boundary labels are reserved against reuse at interior vertices. -/
  reserve : ∀ x ∈ (edgeCut A).support, old x ∉ (regionGraph A).support \ (edgeCut A).support
  /-- **Layerwise injectivity.** Distinct boundary vertices in the same layer have distinct
  labels. -/
  thin : ∀ x ∈ (edgeCut A).support, ∀ y ∈ (edgeCut A).support, G.dist x r = G.dist y r →
    old x = old y → x = y

private theorem empty_parts {V : Type} {G : SimpleGraph V} {r} (T : BFSParents G r) (old : V → V) :
    Nonempty (RegionParts T ⊥ ∅ old 8) := by
  let base := RootBags.leaf (V := V) (k := 8) ∅ (by simp)
  let bags : RootBags V 8 := {tree := base.tree,bag := fun _ => ∅,size := fun _ => by simp,
                              ascend := fun _ => ⟨base.tree.root,fun _ h => h.elim⟩}
  refine ⟨⟨id,by simp,by simp,by simp,by simp,bags,by simp,?_,?_⟩⟩
  · exact fun _ _ h => (show False from h).elim
  · exact fun h => h.elim

/-- **Width-eight partition of a region.** In a finite, maximal crossing-free drawing in general
position, suppose the breadth-first root is not interior to any region that excludes the exterior.
Let such a region have a simple boundary cycle covered by at most six consecutive monochromatic
pieces. Its inherited labels must distinguish boundary vertices in each layer and must not be
identifiers of interior vertices. The partition preserves these labels, meets each layer at most
once per part, and has quotient bags of size at most nine.

Source: [V. Dujmović, G. Joret, P. Micek, P. Morin, T. Ueckerdt and D. R. Wood,
*Planar Graphs Have Bounded Queue-Number*
(arXiv:1904.04791v5, Lemma 13, boundary recursion)][dujmovic2020planarqueues].
-/
public theorem region_partition {V : Type} [Finite V] [DecidableEq V] {G : SimpleGraph V}
    {f : V → ℝ × ℝ} (gp : GeneralPosition f) (hm : Maximal (fun H => CrossingFree H f) G)
    {r : V} (T : BFSParents G r) (root : ∀ A : Set (Option (Cell G f)), none ∉ A →
      r ∈ (regionGraph A).support → r ∈ (edgeCut A).support) (A : Set (Option (Cell G f)))
    (old : V → V) (ha : none ∉ A) (ok : BoundaryCondition T A old) :
    Nonempty (RegionParts T (regionGraph A) (edgeCut A).support old 8) := by
  classical
  let finiteV : Fintype V := Fintype.ofFinite V
  have finiteCells : Finite (Cell G f) := Finite.of_injective Subtype.val Subtype.val_injective
  suffices aux : ∀ n (S : Set (Option (Cell G f))) (lab : V → V), S.ncard = n → none ∉ S →
      BoundaryCondition T S lab → Nonempty (RegionParts T (regionGraph S) (edgeCut S).support lab 8)
        from
    aux _ A old rfl ha ok
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro S lab hn hS valid
    obtain ⟨u,p,hp,hcut,pack⟩ := valid.cycle
    obtain ⟨F⟩ := exists_contact_frame gp hm T hS (root S hS) hp hcut pack
    have small : (lab '' (edgeCut S).support).encard ≤ 6 := by
      have eq : (edgeCut S).support = {x | x ∈ p.support.dropLast} := by
        ext x
        rw [hcut]
        exact support_cycle_word (x := x) hp
      rw [eq]; exact packed_label_count pack
    obtain ⟨Q,B,hQ,hB,split,_,pair,proper⟩ := split_at_contacts gp hm T S hS
      (root S hS) F.face F.selected F.label F.rainbow F.P F.cycle F.cut F.colors
    let paint z := F.label (T.contact (edgeCut S).support z)
    have colored (i z) (hz : z ∈ (Q i).support) : paint z = i := (congrArg F.label
      ((hQ i).2.2 z hz)).trans (F.rainbow i)
    obtain ⟨J,hj,leg⟩ := junction_of_legs T lab (support_mono (cut_le_region S)) small valid.reserve
      valid.thin Q
      (fun i => (hQ i).1) (fun i => (hQ i).2.1) paint colored
    have hs := separated_of_free gp.1 hm.prop
    obtain ⟨cy,cb,js,corners⟩ := child_interfaces gp hs F Q (fun i => (hQ i).1)
      (fun i => (hQ i).2.1)
      (fun i => (hQ i).2.2) B hB hj
    have intr := interfaces_of_split gp hm split (fun i => (proper i).le) pair corners cb js
    have regsub (i) := regionGraph_mono (proper i).le
    have head (x) (hx : x ∈ J.J \ (edgeCut S).support) : J.label x ∈ J.J := by
      have hx' := hx.1; rw [hj] at hx'
      obtain ⟨i,hi⟩ := hx'.resolve_left hx.2
      rw [leg i x hi]; exact corners (by fin_cases i <;> simp [cellOf])
    have ids (i) := junction_reserved J valid.reserve head (regsub i) (fun x h => intr.border i
      (x := x) h)
    have kids (i : Fin 3) : Nonempty (RegionParts T (regionGraph (B i)) (edgeCut
      (B i)).support J.label 8) := by
      rcases cy i with hcy | emp
      · apply ih _ (hn ▸ Set.ncard_lt_ncard (proper i)) (B i) J.label rfl (hB i).1
        refine ⟨⟨_,_,hcy,(hB i).2.trans (walkChain_of_trail hcy.isTrail),?_⟩,?_,?_⟩
        · exact child_label_budget F.P Q (tripodSideAdj F.face) F.R lab J.label F.packed
            (fun j z hz => J.oldLabels z (F.boundary j z hz)) leg i (F.slice i)
        · intro x hx hx'
          exact ids i _ hx' ⟨x,cb i hx,rfl⟩
        · intro x hx y hy
          exact J.thin x (cb i hx) y (cb i hy)
      · have regEmpty : regionGraph (B i) = ⊥ := eq_bot_iff_forall_not_adj.mpr (by simp [emp,
          regionGraph])
        have cutEmpty : edgeCut (B i) = ⊥ := eq_bot_iff_forall_not_adj.mpr (by simp [emp,edgeCut])
        rw [regEmpty,cutEmpty,support_bot]; exact empty_parts T J.label
    apply J.assemble (fun i => regionGraph (B i)) (fun i => (edgeCut (B i)).support)
      (fun i => (kids i).some)
      (fun i => support_mono (regsub i)) ?_ (fun i x hx => intr.border i (x :=
        x) hx) intr.separate ids intr.edges
    · rintro x ⟨y,h⟩
      rcases intr.edges x y h with e | ⟨i,e⟩
      · exact Or.inl e.1
      · exact Or.inr ⟨i,e.mem_support_left⟩

end PlanarQueueNumber.Geometry.Faces
