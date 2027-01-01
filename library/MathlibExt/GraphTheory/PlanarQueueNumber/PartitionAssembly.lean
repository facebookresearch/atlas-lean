/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GraphTheory.PlanarQueueNumber.BagAssembly
public import MathlibExt.GraphTheory.PlanarQueueNumber.FirstContact

/-! # Joining partitions of smaller regions without identifying their interior labels -/

namespace PlanarQueueNumber

open Set SimpleGraph

/-- **Region partition.** A partition certificate for one region. Boundary vertices keep their
prescribed labels; new interior classes are full vertical paths, identified by vertices in the
same interior. The root bag contains the boundary labels and each bag contains at most $k+1$
labels. -/
public structure RegionParts {V : Type} {G : SimpleGraph V} {r : V} (T : BFSParents G r)
    (K : SimpleGraph V) (D : Set V) (old : V → V) (k : ℕ) where
  /-- **Part label.** Part identifier at a vertex of the region. -/
  part : V → V
  /-- **Inherited labels.** Boundary labels are inherited. -/
  agree : ∀ x ∈ D, part x = old x
  /-- **Interior identifiers.** Interior classes use identifiers from the interior. -/
  fresh : ∀ x ∈ K.support \ D, part x ∈ K.support \ D
  /-- **Vertical paths.** Every interior class is the vertex set of an upward path. -/
  vertical : ∀ x ∈ K.support \ D, ∃ a b, ∃ p : G.Walk a b, T.Up p ∧
    ∀ y, y ∈ p.support ↔ y ∈ K.support ∧ part y = part x
  /-- **Layer width.** A layer intersects a given part at most once. -/
  thin : ∀ x ∈ K.support, ∀ y ∈ K.support, G.dist x r = G.dist y r → part x = part y → x = y
  /-- **Quotient decomposition.** Rooted width certificate for the quotient labels. -/
  bags : RootBags V k
  /-- **Root bag.** The root covers inherited boundary labels. -/
  rootMem : ∀ x ∈ D, part x ∈ bags.bag bags.tree.root
  /-- **Used labels.** Every label occurring in a bag names a part present in this region. -/
  used : ∀ t z, z ∈ bags.bag t → ∃ v ∈ K.support, part v = z
  /-- **Edge coverage.** The two labels of each region edge occur in some common bag, including
  internal edges. -/
  edge : ∀ {x y}, K.Adj x y → ∃ t, part x ∈ bags.bag t ∧ part y ∈ bags.bag t

/-- **Labeled junction.** Data about the interfaces of a separator. Inherited boundary subpaths
are labeled by the parent label before child certificates are constructed, so sharing a label at
two child roots does not identify unrelated interior paths. -/
public structure Junction {V : Type} {G : SimpleGraph V} {r : V} (T : BFSParents G r)
    (K : SimpleGraph V) (D : Set V) (old : V → V) (k : ℕ) where
  /-- **Separator vertices.** Separator vertices (including the old boundary). -/
  J : Set V
  /-- **Separator labels.** Labels assigned on the separator. -/
  label : V → V
  /-- **Label budget.** At most $k+1$ separator labels are present. -/
  small : (label '' J).encard ≤ k + 1
  /-- **Region membership.** The separator is part of the region. -/
  inside : J ⊆ K.support
  /-- **Boundary containment.** All old boundary vertices are retained. -/
  oldSubset : D ⊆ J
  /-- **Agreement on the boundary.** The old labels are unchanged. -/
  oldLabels : ∀ v ∈ D, label v = old v
  /-- **Fresh identifiers.** Any separator class introduced at this step has an interior
  identifier. -/
  newLabel : ∀ x ∈ J \ D, label x ∈ K.support \ D
  /-- **New vertical classes.** Each newly introduced separator class is exactly a vertical path.
  -/
  newPath : ∀ x ∈ J \ D, ∃ a b, ∃ p : G.Walk a b, T.Up p ∧ ∀ y, y ∈ p.support ↔ y ∈ J ∧
    label y = label x
  /-- **Layer width.** A fixed layer and label identify at most one separator vertex. -/
  thin : ∀ x ∈ J, ∀ y ∈ J, G.dist x r = G.dist y r → label x = label y → x = y

namespace Junction

/-- **Gluing region partitions.** Glue child partitions along the supplied separator. Children
intersect only on the separator, where inherited labels occur in the child root, and no label of
the separator is an interior identifier of any child. Edges must lie in a child or have both ends
in the separator. -/
public theorem assemble {V I : Type} [Finite I] {G K : SimpleGraph V} {r : V} {T : BFSParents G r}
    {D : Set V} {old : V → V} {k : ℕ} (J : Junction T K D old k) (L : I → SimpleGraph V) (B : I →
      Set V)
    (C : ∀ i, RegionParts T (L i) (B i) J.label k)
    (sub : ∀ i, (L i).support ⊆ K.support) (cover : ∀ x ∈ K.support, x ∈ J.J ∨ ∃ i, x ∈
      (L i).support)
    (border : ∀ i x, x ∈ (L i).support → (x ∈ B i ↔ x ∈ J.J))
    (separate : ∀ i j x, x ∈ (L i).support → x ∈ (L j).support → x ∉ J.J → i = j)
    (ids : ∀ i x, x ∈ (L i).support \ B i → x ∉ J.label '' J.J)
    (edges : ∀ x y, K.Adj x y → (x ∈ J.J ∧ y ∈ J.J) ∨ ∃ i, (L i).Adj x y) :
    Nonempty (RegionParts T K D old k) := by
  classical
  let part x := if x ∈ J.J then J.label x else if h : ∃ i, x ∈ (L i).support then
    (C h.choose).part x else x
  have atJ {x} (h : x ∈ J.J) : part x = J.label x := by simp [part,h]
  have atC (i : I) {x} (h : x ∈ (L i).support) : part x = (C i).part x := by
    by_cases hj : x ∈ J.J
    · rw [atJ hj,(C i).agree _ ((border i x h).mpr hj)]
    · have hex : ∃ j, x ∈ (L j).support := ⟨i,h⟩
      simp only [part,hj,ite_false,dite_eq_left hex]
      rw [separate _ i x hex.choose_spec h hj]
  have idin (i : I) {x} (hx : x ∈ (L i).support) (hj : x ∉ J.J) : part x ∈ (L i).support \ B i := by
    rw [atC i hx]; exact (C i).fresh _ ⟨hx,fun h => hj ((border i x hx).mp h)⟩
  have offJ (i : I) {x} (hx : x ∈ (L i).support \ B i) : x ∉ J.J := fun h => hx.2
    ((border i x hx.1).mpr h)
  have oneChild (i : I) {x} (hx : x ∈ (L i).support) (hj : x ∉ J.J) {y} (hy : y ∈ K.support)
      (eq : part y = part x) : y ∈ (L i).support := by
    have id₁ := idin i hx hj
    rcases cover y hy with hyJ | ⟨j,hy⟩
    · exact (ids i _ id₁ ⟨y,hyJ,(atJ hyJ).symm.trans eq⟩).elim
    · by_cases hyJ : y ∈ J.J
      · exact (ids i _ id₁ ⟨y,hyJ,(atJ hyJ).symm.trans eq⟩).elim
      · have id₂ : part x ∈ (L j).support \ B j := eq ▸ idin j hy hyJ
        exact (separate _ _ _ id₁.1 id₂.1 (offJ _ id₁)) ▸ hy
  have atLabel {x y} (hx : x ∈ J.J) (hy : y ∈ K.support) (eq : part y = part x) : y ∈ J.J := by
    by_contra hn
    obtain ⟨i,hi⟩ := (cover y hy).resolve_left hn
    exact ids i _ (idin i hi hn) ⟨x,hx,((atJ hx).symm.trans eq.symm)⟩
  obtain ⟨bags,root,kbag,allbag⟩ := RootBags.glue _ J.small (fun i => (C i).bags) (by
    intro i z t hz ht
    obtain ⟨x,hx,eq⟩ := (C i).used _ _ ht
    by_cases hj : x ∈ J.J
    · exact eq ▸ (C i).rootMem _ ((border i x hx).mpr hj)
    · exact (ids i _ (idin i hx hj) (by rwa [atC i hx,eq])).elim) (by
    intro i j z s t hz h₁ h₂
    have interior (a : I) (t : (C a).bags.tree.Node) (h : z ∈ (C a).bags.bag t) : z ∈
      (L a).support \ B a := by
      obtain ⟨x,hx,eq⟩ := (C a).used _ _ h
      by_cases hj : x ∈ J.J
      · exact (hz ⟨x,hj,((C a).agree _ ((border a x hx).mpr hj)).symm.trans eq⟩).elim
      · have hh := idin a hx hj
        rwa [atC a hx,eq] at hh
    exact separate i j z (interior i s h₁).1 (interior j t h₂).1 (offJ i (interior i s h₁)))
  refine ⟨⟨part,fun x hx => (atJ (J.oldSubset hx)).trans (J.oldLabels x hx),?_,?_,?_,bags,?_,?_,?_⟩⟩
  · intro x hx
    by_cases hj : x ∈ J.J
    · exact atJ hj ▸ J.newLabel x ⟨hj,hx.2⟩
    · obtain ⟨i,hi⟩ := (cover x hx.1).resolve_left hj
      have id' := idin i hi hj
      exact ⟨sub i id'.1,fun h => offJ i id' (J.oldSubset h)⟩
  · intro x hx
    by_cases hj : x ∈ J.J
    · obtain ⟨a,b,p,up,fiber⟩ := J.newPath x ⟨hj,hx.2⟩
      refine ⟨a,b,p,up,fun y => ?_⟩
      rw [fiber]; constructor
      · rintro ⟨hy,eq⟩; exact ⟨J.inside hy,by rw [atJ hy,atJ hj,eq]⟩
      · rintro ⟨hy,eq⟩; have h := atLabel hj hy eq; exact ⟨h,by rwa [atJ h,atJ hj] at eq⟩
    · obtain ⟨i,hi⟩ := (cover x hx.1).resolve_left hj
      obtain ⟨a,b,p,up,fiber⟩ := (C i).vertical x ⟨hi,fun h => hj ((border i x hi).mp h)⟩
      refine ⟨a,b,p,up,fun y => ?_⟩; rw [fiber]; constructor
      · rintro ⟨hy,eq⟩; exact ⟨sub i hy,by rw [atC i hy,atC i hi,eq]⟩
      · rintro ⟨hy,eq⟩; have h := oneChild i hi hj hy eq; exact ⟨h,by rwa [atC i h,atC i hi] at eq⟩
  · intro x hx y hy hL eq
    by_cases hj : x ∈ J.J
    · have hj' := atLabel hj hy eq.symm
      exact J.thin x hj y hj' hL (by rwa [atJ hj,atJ hj'] at eq)
    · obtain ⟨i,hi⟩ := (cover _ hx).resolve_left hj
      have hi' := oneChild i hi hj hy eq.symm
      exact (C i).thin x hi y hi' hL (by rwa [atC i hi,atC i hi'] at eq)
  · intro x hx; rw [root,atJ (J.oldSubset hx)]; exact ⟨x,J.oldSubset hx,rfl⟩
  · intro t z hz
    rcases allbag t with eq | ⟨i,s,eq⟩
    · obtain ⟨x,hx,he⟩ := eq ▸ hz; exact ⟨x,J.inside hx,(atJ hx).trans he⟩
    · obtain ⟨x,hx,he⟩ := (C i).used s z (eq ▸ hz); exact ⟨x,sub i hx,(atC i hx).trans he⟩
  · intro x y hxy
    rcases edges x y hxy with ⟨hx,hy⟩ | ⟨i,hi⟩
    · refine ⟨bags.tree.root,?_⟩; rw [root,atJ hx,atJ hy]; exact ⟨⟨_,hx,rfl⟩,⟨_,hy,rfl⟩⟩
    · obtain ⟨s,hx,hy⟩ := (C i).edge hi
      obtain ⟨t,he⟩ := kbag i s
      exact ⟨t,by rwa [he,atC i hi.mem_support_left],by rwa [he,atC i hi.mem_support_right]⟩

end Junction
end PlanarQueueNumber
