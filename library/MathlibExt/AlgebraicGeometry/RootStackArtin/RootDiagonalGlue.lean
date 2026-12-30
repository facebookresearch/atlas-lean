/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.RootDiagonal
public import MathlibExt.AlgebraicGeometry.RootStackArtin.SliceRepresentability

/-!
# Gluing the isomorphism schemes

The native isomorphism presheaf is a Zariski sheaf by fppf descent. Its affine presentations
on simultaneous trivializations of the two root lines glue to a scheme over the parameter.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace RootDiagonal
open CategoryTheory _root_.AlgebraicGeometry Opposite TopologicalSpace
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.RootStacks GeneralStackGeometry
universe u
variable {X : Scheme.{u}} {L : X.Modules} {s : Section L} {n : ℕ} (R : RootStack L s n)
variable {T : Over X} (x y : R.pseudofunctor.obj (.mk (op T)))

private theorem presheafSheaf : Presheaf.IsSheaf (Scheme.zariskiTopology.over T.left) (diag R x y)
    := by
  let J := Scheme.fppfTopology
  let A := R.toRelativeStack.toPseudofunctor.sheafHom (J.over X) x y
  let B := (T.iteratedSliceBackward.sheafPushforwardContinuous (Type u) (J.over T.left)
    ((J.over X).over T)).obj A
  have hle : Scheme.zariskiTopology ≤ J := Precoverage.toGrothendieck_mono
    Scheme.zariskiPrecoverage_le_fppfPrecoverage
  exact B.property.of_le (fun V D h ↦ hle _ h)

/-- Compose a local parameter map with the original structure map. -/
abbrev chartBase {V : Scheme.{u}} (i : V ⟶ T.left) : Over X := Over.mk (i ≫ T.hom)
/-- The local parameter as an object of the iterated slice. -/
abbrev inclusion {V : Scheme.{u}} (i : V ⟶ T.left) : chartBase i ⟶ T := Over.homMk i rfl

/-- Restriction and conversion from the iterated slice commute up to natural isomorphism. -/
def restrictSlice {V : Scheme.{u}} (i : V ⟶ T.left) :
    Over.map i ⋙ T.iteratedSliceBackward ≅ (chartBase i).iteratedSliceBackward ⋙ Over.map
      (inclusion i) :=
  NatIso.ofComponents (fun W ↦ Over.isoMk (Over.isoMk (Iso.refl W.left) (by
    change 𝟙 _ ≫ W.hom ≫ i ≫ T.hom = (W.hom ≫ i) ≫ T.hom
    simp)) (by
      apply Over.OverMorphism.ext
      exact Category.id_comp (W.hom ≫ i))) (by
        intro W Z k
        apply Over.OverMorphism.ext
        apply Over.OverMorphism.ext
        exact (Category.comp_id k.left).trans (Category.id_comp k.left).symm)

/-- Restriction of the native Hom presheaf to a smaller parameter scheme. -/
def restrictIso {V : Scheme.{u}} (i : V ⟶ T.left) :
    (Over.map i).op ⋙ diag R x y ≅ diag R ((RootNaturality.pull R (inclusion i)).obj x)
      ((RootNaturality.pull R (inclusion i)).obj y) :=
  Functor.isoWhiskerRight (NatIso.op (restrictSlice i).symm) (R.pseudofunctor.presheafHom x y) ≪≫
    Functor.isoWhiskerLeft (chartBase i).iteratedSliceBackward.op
      (R.pseudofunctor.overMapCompPresheafHomIso x y (inclusion i))

/-- Restrict a chosen basis to a smaller open. -/
def shrinkFrame {V U : T.left.Opens} (h : V ≤ U) {M : T.left.Modules}
    (b : (Scheme.Modules.pullback U.ι).obj M ≅ structureModule U) :
    structureModule V ≅ (Scheme.Modules.pullback V.ι).obj M :=
  RootScalars.basis (T.left.homOfLE h) ≪≫ (Scheme.Modules.pullback
    (T.left.homOfLE h)).mapIso b.symm ≪≫
    (Scheme.Modules.pullbackComp (T.left.homOfLE h) U.ι).app M ≪≫
    (Scheme.Modules.pullbackCongr (T.left.homOfLE_ι h)).app M

/-- The isomorphism sheaf, on the ordinary slice over the parameter scheme, is represented by a
scheme. -/
theorem diag_rep : (diag R x y).IsRepresentable := by
  let M := (R.fibre T).functor.obj x
  let N := (R.fibre T).functor.obj y
  choose U hx ex using M.line
  choose V hy ey using N.line
  let B (p : T.left) := U p ⊓ V p
  have cov : IsOpenCover B := by
    apply top_unique
    intro p _
    exact Opens.mem_iSup.mpr ⟨p, hx p, hy p⟩
  apply SliceRepresentability.representable_of_openCover _ (presheafSheaf R x y)
    (T.left.openCoverOfIsOpenCover B cov)
  intro p
  let i := (B p).ι
  let k := inclusion (T := T) i
  let e := shrinkFrame (T := T) (V := B p) (U := U p) inf_le_left (ex p).some
  let f := shrinkFrame (T := T) (V := B p) (U := V p) inf_le_right (ey p).some
  let a := e ≪≫ (RootNaturality.normalized R k x).symm
  let b := f ≪≫ (RootNaturality.normalized R k y).symm
  exact ⟨_, ⟨(framedRepresentation R _ _ a b).ofIso (restrictIso R x y i).symm⟩⟩

end RootDiagonal
end AlgebraicGeometry.RootStackArtin
