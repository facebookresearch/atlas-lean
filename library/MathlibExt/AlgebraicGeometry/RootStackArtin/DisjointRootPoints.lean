/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.DiagonalGeometry

/-!
# Descent of points on a coproduct

On the overlap of distinct summands the test scheme is empty and the comparison arrow is
unique. On each individual summand the descent arrow is the identity; fppf descent then gives
a single point over the coproduct.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace DisjointRootPoints
open CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry Opposite GeneralStackGeometry
open MathlibExt.AlgebraicGeometry.RootStacks MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open Pseudofunctor.LocallyDiscreteOpToCat RootNaturality
universe u
variable {X : Scheme.{u}} {L : X.Modules} {s : Section L} {n : ℕ} (R : RootStack L s n)

/-- There is a unique comparison arrow between roots over an empty scheme. -/
@[instance_reducible] def emptyHom {T : Over X} (he : IsEmpty T.left)
  (x y : R.toRelativeStack.Fibre T) : Unique (x ⟶ y) := by
  let h := (isInitial_iff_isEmpty.mpr he).some
  let F := R.pseudofunctor.presheafHom x y
  have hr : F.IsRepresentable := DiagonalGeometry.isoRepresentable R T x y
  let Q := F.reprX
  let f : T ⟶ Q.left := Over.homMk (h.to Q.left.left) (h.hom_ext ..)
  let g : Over.mk (𝟙 T) ⟶ Q := Over.homMk f (Over.OverMorphism.ext (h.hom_ext ..))
  let uq : Unique (Over.mk (𝟙 T) ⟶ Q) := ⟨⟨g⟩, fun k ↦ Over.OverMorphism.ext
    (Over.OverMorphism.ext (h.hom_ext ..))⟩
  exact (R.pseudofunctor.presheafHomObjHomEquiv.trans F.representableBy.homEquiv.symm).unique

variable {I : Type u} (A : I → Over X)

/-- The scheme coproduct of the components with their joint structure map. -/
abbrev total : Over X := Over.mk (Sigma.desc fun i ↦ (A i).hom)
/-- The inclusion of a component over the base. -/
abbrev incl (i : I) : A i ⟶ total A := Over.homMk (Sigma.ι (fun j ↦ (A j).left) i)
    (Sigma.ι_comp_desc _ i)

/-- Two component maps agreeing in the coproduct on a nonempty scheme have the same index. -/
lemma sameIndex {W : Over X} {i j : I} (a : W ⟶ A i) (b : W ⟶ A j)
    (h : a ≫ incl A i = b ≫ incl A j) (hn : ¬ IsEmpty W.left) : i = j := by
  by_contra ne
  exact hn (isEmpty_of_commSq_sigmaι_of_ne (g := fun t ↦ (A t).left) (a := a.left) (b := b.left)
    ⟨congrArg Over.Hom.left h⟩ ne)

/-- A component inclusion is monic. -/
lemma sameArrow {W : Over X} {i : I} (a b : W ⟶ A i) (h : a ≫ incl A i = b ≫ incl A i) : a
    = b :=
  Over.OverMorphism.ext ((cancel_mono (Sigma.ι (fun j ↦ (A j).left) i)).mp
    (congrArg Over.Hom.left h))

variable (z : ∀ i : I, R.toRelativeStack.Fibre (A i))
/-- The identity on a single summand, or the unique arrow on an empty overlap. -/
def arrow {W : Over X} {i j : I} (a : W ⟶ A i) (b : W ⟶ A j)
    (h : a ≫ incl A i = b ≫ incl A j) : (pull R a).obj (z i) ⟶ (pull R b).obj (z j) := by
  classical
  by_cases he : IsEmpty W.left
  · exact (emptyHom R he _ _).default
  · obtain rfl := sameIndex A a b h he
    obtain rfl := sameArrow A a b h
    exact 𝟙 _

/-- The comparison of a component with itself is the identity. -/
lemma arrow_self {W : Over X} {i : I} (a : W ⟶ A i) : arrow R A z a a rfl = 𝟙 _ := by
  classical
  by_cases he : IsEmpty W.left
  · exact @Subsingleton.elim _ (@Unique.instSubsingleton _ (emptyHom R he _ _)) _ _
  · simp [arrow, he]

/-- Points on disjoint scheme components form actual descent data. -/
def datum : R.pseudofunctor.DescentData (incl A) where
  obj := z
  hom _ _ _ _ a b ha hb := arrow R A z a b (ha.trans hb.symm)
  pullHom_hom {W' W} g q q' hg i j a b ha hb a' b' ha' hb' := by
    classical
    by_cases he : IsEmpty W'.left
    · exact @Subsingleton.elim _ (@Unique.instSubsingleton _ (emptyHom R he _ _)) _ _
    · have heW : ¬ IsEmpty W.left := fun h ↦ he ⟨fun x ↦ h.false (g.left x)⟩
      obtain rfl := sameIndex A a b (ha.trans hb.symm) heW
      obtain rfl := sameArrow A a b (ha.trans hb.symm)
      obtain rfl := ha'.symm.trans hb'
      rw [arrow_self, arrow_self]
      unfold pullHom
      erw [(R.pseudofunctor.map g.op.toLoc).toFunctor.map_id ((pull R a).obj (z i))]
      let e := (Cat.Hom.toNatIso (R.pseudofunctor.mapComp' a.op.toLoc g.op.toLoc a'.op.toLoc
        (congrArg (fun h : W' ⟶ A i ↦ h.op.toLoc) ha'))).app (z i)
      exact (congrArg (e.hom ≫ ·) (Category.id_comp e.inv)).trans e.hom_inv_id
  hom_self _ _ _ a _ := arrow_self R A z a
  hom_comp {W} q i j k a b c ha hb hc := by
    classical
    by_cases he : IsEmpty W.left
    · exact @Subsingleton.elim _ (@Unique.instSubsingleton _ (emptyHom R he _ _)) _ _
    · obtain rfl := sameIndex A a b (ha.trans hb.symm) he
      obtain rfl := sameIndex A a c (ha.trans hc.symm) he
      obtain rfl := sameArrow A a b (ha.trans hb.symm)
      obtain rfl := sameArrow A a c (ha.trans hc.symm)
      rw [arrow_self, Category.id_comp]

private lemma covering : Sieve.ofArrows A (incl A) ∈ (Scheme.fppfTopology.over X) (total A) := by
  rw [GrothendieckTopology.mem_over_iff, Sieve.overEquiv_ofArrows]
  have hz : Sieve.ofArrows (fun i ↦ (A i).left) (Sigma.ι _) ∈ Scheme.zariskiTopology (∐ fun i ↦
    (A i).left) :=
    (sigmaOpenCover (fun i ↦ (A i).left)).mem_grothendieckTopology
  exact Precoverage.toGrothendieck_mono Scheme.zariskiPrecoverage_le_fppfPrecoverage _ hz

/-- Descent combines the points on the disjoint charts into a single point. -/
theorem assemble : ∃ w : R.toRelativeStack.Fibre (total A), ∀ i,
    Nonempty ((pull R (incl A i)).obj w ≅ z i) := by
  have stk : R.pseudofunctor.IsStack (Scheme.fppfTopology.over X) := R.descent
  let F := R.pseudofunctor.toDescentData (incl A)
  have equivalence : F.IsEquivalence := R.pseudofunctor.isEquivalence_toDescentData (incl A)
    (covering A)
  let D := datum R A z
  let w := F.objPreimage D
  let e := F.objObjPreimageIso D
  exact ⟨w, fun i ↦ ⟨{ hom := e.hom.hom i
                       inv := e.inv.hom i
                       hom_inv_id := congrArg (fun a ↦ a.hom i) e.hom_inv_id
                       inv_hom_id := congrArg (fun a ↦ a.hom i) e.inv_hom_id }⟩⟩

end DisjointRootPoints
end AlgebraicGeometry.RootStackArtin
