/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.RelativeAffinePoints
public import MathlibExt.AlgebraicGeometry.RootStackArtin.FramePullback
public import MathlibExt.AlgebraicGeometry.RootStackArtin.FramedRoot
public import MathlibExt.AlgebraicGeometry.RootStackArtin.FramedObjects
public import MathlibExt.AlgebraicGeometry.RootStackArtin.FramedCoordinates

/-!
# The universal root on a framed chart

The two universal coordinates determine a section of the trivial line and the isomorphism from
its tensor power to the prescribed line.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace FramedChart
open CategoryTheory _root_.AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.RootStacks RootScalars RelativeAffinePoints
universe u
variable {X : Scheme.{u}} {L : X.Modules} (s : Section L) (n : ℕ) (b : structureModule X ≅ L)

/-- The prescribed section in the chosen base frame. -/
abbrev baseValue := scalar X (End.of (s ≫ b.inv))
/-- The coordinate ring of the framed chart. -/
abbrev coordRing := AdjoinRoot (FramedRoot.equation (baseValue s b) n)

/-- Over a framed base line, the affine chart is defined by the universal equation `tⁿ = u f`. -/
abbrev chart := schemeOver X (coordRing s n b)

/-- Scheme-valued points of the chart are pairs `(u, t)` with `u` invertible and `tⁿ = u f`. -/
def chartPoints (W : Over X) : (W ⟶ chart s n b) ≃
    {p : Γ(W.left, ⊤)ˣ × Γ(W.left, ⊤) // p.2 ^ n = ↑p.1 * W.hom.appTop (baseValue s b)} := by
  letI alg := algebraOn X W
  exact (points X (coordRing s n b) W).trans (FramedRoot.pointsEquiv (baseValue s b) n)

/-- The two coordinates of the identity point of the chart. -/
abbrev dataOn := chartPoints s n b (chart s n b) (𝟙 _)

/-- Precomposing a chart point pulls back each of its two coordinates. -/
lemma chartPoints_eval {V W : Over X} (g : V ⟶ W) (h : W ⟶ chart s n b) :
    (chartPoints s n b V (g ≫ h)).val =
      (Units.map g.left.appTop.hom.toMonoidHom (chartPoints s n b W h).val.1,
        g.left.appTop (chartPoints s n b W h).val.2) := by
  apply Prod.ext
  · apply Units.ext
    exact points_map X (coordRing s n b) g h (AdjoinRoot.of _ (LaurentPolynomial.T 1))
  · exact points_map X (coordRing s n b) g h (AdjoinRoot.root _)

/-- Evaluation of a pulled-back section in its pulled-back frame is ordinary restriction. -/
lemma pulled_value {Y : Scheme.{u}} (p : Y ⟶ X) :
    scalar Y (.of (pullbackSection p s ≫ (BaseFrames.pull p b).inv)) =
      p.appTop (baseValue s b) := by
  let P := Scheme.Modules.pullback p
  let i := basis p
  have h : (i.hom ≫ P.map s) ≫ P.map b.inv ≫ i.inv = i.hom ≫ P.map (s ≫ b.inv) ≫ i.inv := by
    rw [P.map_comp, Category.assoc, Category.assoc]
  exact (congrArg (fun k ↦ scalar Y (End.of k)) h).trans (scalar_pull p _)

/-- The actual root over the local smooth chart, with no root of the original pair assumed. -/
def universalRoot : RootsOver L s n (chart s n b) := by
  let U := chart s n b
  let d := dataOn s n b
  let q := (scalar U.left).symm d.val.2
  let v : Aut (structureModule U.left) := Aut.unitsEndEquivAut _ (Units.mapEquiv
    (scalar U.left).symm d.val.1⁻¹)
  let a := v.asIso ≪≫ BaseFrames.pull U.hom b
  apply FramedObjects.framedObject U.left _ n q a
  apply (cancel_mono (BaseFrames.pull U.hom b).inv).mp
  change ((q ^ n).asHom ≫ v.asIso.hom ≫ _) ≫ _ = _
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply_fun End.of using fun _ _ h ↦ congrArg End.asHom h
  apply (scalar U.left).injective
  change scalar U.left (End.of v.asIso.hom * q ^ n) = _
  rw [map_mul, map_pow, pulled_value]
  change _ * ((scalar U.left) ((scalar U.left).symm d.val.2)) ^ n = _
  rw [MulEquiv.apply_symm_apply, d.property]
  change (scalar U.left) ((scalar U.left).symm (d.val.1⁻¹).val) * _ = _
  rw [MulEquiv.apply_symm_apply, ← mul_assoc, Units.inv_mul, one_mul]

end FramedChart
end AlgebraicGeometry.RootStackArtin
