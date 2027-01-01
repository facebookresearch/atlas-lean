/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.LocalFrameFibre
public import MathlibExt.AlgebraicGeometry.RootStackArtin.AtlasLocality

/-!
# The disjoint union of root charts is a smooth atlas

The coproduct of framed charts for a trivializing open cover of the prescribed line is a smooth
surjective atlas for the supplied root stack. Its comparison with every test root is represented
by a scheme smooth and surjective over the test scheme.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace Assembly
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry GeneralStackGeometry
open MathlibExt.AlgebraicGeometry.RootStacks MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries RootScalars RootChartUnion
open DisjointRootPoints
universe u
variable {X : Scheme.{u}} {L : X.Modules} {s : Section L} {n : ℕ} (R : RootStack L s n)
variable (U : X → X.Opens) (hU : ∀ x, x ∈ U x)
/-- The trivializing open as a scheme over the base. -/
abbrev base (i : X) : Over X := Over.mk (U i).ι
variable (b : ∀ i, structureModule (U i) ≅ (Scheme.Modules.pullback (U i).ι).obj L)
/-- A framed chart with structure map to the original base. -/
abbrev A (i : X) := chartX s n (base U i) (b i)
/-- The coproduct of all the framed charts. -/
abbrev Z := total (A (s := s) (n := n) U b)
variable (w : R.toRelativeStack.Fibre (Z (s := s) (n := n) U b))
variable (hw : ∀ i, Nonempty ((RootNaturality.pull R (incl (A U b) i)).obj w ≅ point s n
    (base U i) (b i) R))
variable {T : Over X} (y : R.toRelativeStack.Fibre T) (V : T.left → T.left.Opens) (hV : ∀ t,
    t ∈ V t)
variable (e : ∀ t, (Scheme.Modules.pullback (V t).ι).obj
    (ComparisonCoordinates.rootObj R y).module ≅ structureModule (V t))

/-- The intersection of a test trivialization with the inverse image of a base chart. -/
abbrev win (k : X × T.left) := T.hom ⁻¹ᵁ (U k.1) ⊓ V k.2
/-- The intersection as a scheme over the original base. -/
abbrev patch (k : X × T.left) : Over X := Over.mk ((win U V k).ι ≫ T.hom)
/-- Inclusion of the intersection into the test parameter. -/
abbrev inc (k : X × T.left) : patch U V k ⟶ T := Over.homMk (win U V k).ι rfl
/-- The projection from the intersection to its trivializing base open. -/
abbrev leg (k : X × T.left) : patch U V k ⟶ base U k.1 :=
  Over.homMk (T.hom.resLE (U k.1) (win U V k) inf_le_left) (T.hom.resLE_comp_ι inf_le_left)
/-- Inclusion of a framed chart into the coproduct. -/
abbrev chartIncl (k : X × T.left) := incl (A (s := s) (n := n) U b) k.1

include hU hV in
private lemma targetCover (t : T.left) : ∃ k v, (inc U V k).left v = t :=
  ⟨(T.hom t, t), ⟨t, hU (T.hom t), hV t⟩, rfl⟩

include hV in
private lemma pairCover (z : ((Z (s := s) (n := n) U b) ⨯ T).left) : ∃ k a t,
    (chartIncl (T := T) U b k).left a = (prod.fst (X := Z (s := s) (n := n) U b) (Y := T)).left z ∧
    (inc U V k).left t = (prod.snd (X := Z (s := s) (n := n) U b) (Y := T)).left z := by
  let A' := A (s := s) (n := n) U b
  let F := (prod.fst (X := total A') (Y := T)).left
  let G := (prod.snd (X := total A') (Y := T)).left
  obtain ⟨i, a, ha⟩ := (sigmaOpenCover fun i ↦ (A' i).left).exists_eq (F z)
  have hF : F ≫ (total A').hom = G ≫ T.hom := (Over.w (prod.fst (X := total A') (Y := T))).trans
    (Over.w prod.snd).symm
  have hi : (incl A' i).left ≫ (total A').hom = (A' i).hom := Over.w _
  have heq : T.hom (G z) = (A' i).hom a := (congrArg (fun f : (total A' ⨯ T).left ⟶ X ↦ f z)
    hF.symm).trans
    ((congrArg (total A').hom ha.symm).trans (congrArg (fun f : (A' i).left ⟶ X ↦ f a) hi))
  have hx : T.hom (G z) ∈ U i := by rw [heq]; exact ((chartB s n (base U i) (b i)).hom a).property
  exact ⟨(i, G z), a, ⟨G z, hx, hV _⟩, ha, rfl⟩

/-- The induced frame for the reindexed root on the test chart. -/
def frameAt (k : X × T.left) : structureModule (patch U V k).left ≅
    (ComparisonCoordinates.rootObj R ((RootNaturality.pull R (inc U V k)).obj y)).module := by
  let a := T.left.homOfLE (show win U V k ≤ V k.2 from inf_le_right)
  let M := (ComparisonCoordinates.rootObj R y).module
  exact basis a ≪≫ (Scheme.Modules.pullback a).mapIso (e k.2).symm ≪≫
    (Scheme.Modules.pullbackComp a (V k.2).ι).app M ≪≫ (Scheme.Modules.pullbackCongr
      (T.left.homOfLE_ι inf_le_right)).app M ≪≫
    (RootNaturality.normalized R (inc U V k) y).symm

include hw e in
private lemma localProperty (Q : Over ((Z (s := s) (n := n) U b) ⨯ T))
    (d : (PointComparison.diagonal R.pseudofunctor w y).RepresentableBy Q) (k : X × T.left) :
    Smooth (AtlasLocality.testedPatch Q (chartIncl U b) (inc U V) k).hom.left ∧
    Surjective (AtlasLocality.testedPatch Q (chartIncl U b) (inc U V) k).hom.left := by
  let W := patch U V k
  let g := leg U V k
  let y' := (RootNaturality.pull R (inc U V k)).obj y
  have mono : Mono (base U k.1).hom := IsOpenImmersion.mono (U k.1).ι
  let r := LocalFrameFibre.represents R (b k.1) g y' (frameAt R U y V e k)
  let q := ComparisonPatch.patchRep R.pseudofunctor (chartIncl U b k) (inc U V k) w y
    (hw k.1).some d
  exact AtlasLocality.transfer (q.uniqueUpToIso r) (RelativeFrames.smooth W.left)
    (RelativeFrames.surjective W.left)

include hU hw in
/-- The comparison scheme of the coproduct point is smooth and surjective for every test object. -/
theorem fibres : ∃ P : Over T, Nonempty ((pointComparisonPresheaf R.pseudofunctor w
    y).RepresentableBy P) ∧
    Smooth P.hom.left ∧ Surjective P.hom.left := by
  let z := (RootNaturality.pull R (prod.fst (X := Z (s := s) (n := n) U b) (Y := T))).obj w
  let t := (RootNaturality.pull R (prod.snd (X := Z (s := s) (n := n) U b) (Y := T))).obj y
  obtain ⟨Q, ⟨d⟩⟩ := DiagonalGeometry.isoRepresentable R (Z (s := s) (n := n) U b ⨯ T) z t
  let N := (ComparisonCoordinates.rootObj R y)
  choose V hV e using N.line
  refine ⟨AtlasLocality.tested Q, ⟨PointComparison.comparisonRepresentableBy R.pseudofunctor w y Q
    d⟩, ?_⟩
  apply AtlasLocality.glue Q (chartIncl U b) (inc U V)
  · intro k
    let A' := A (s := s) (n := n) U b
    exact inferInstanceAs (IsOpenImmersion (Sigma.ι (fun i ↦ (A' i).left) k.1))
  · intro k; exact inferInstanceAs (IsOpenImmersion (win U V k).ι)
  · exact pairCover U b V hV
  · exact targetCover U hU V hV
  · exact localProperty R U b w hw y V (fun t ↦ (e t).some) Q d

end Assembly
end AlgebraicGeometry.RootStackArtin
