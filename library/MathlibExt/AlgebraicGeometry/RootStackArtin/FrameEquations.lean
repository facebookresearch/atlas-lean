/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.BaseFrames
public import MathlibExt.AlgebraicGeometry.RootStackArtin.FramedCoordinates
public import MathlibExt.AlgebraicGeometry.RootStackArtin.RootCoordinatePullback

/-!
# Power coefficients relative to a base frame

Comparing the induced power frame with a chosen frame on the base gives a unit. The unit times
the power of the root coordinate equals the prescribed section coordinate.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace FrameEquations
open CategoryTheory Opposite _root_.AlgebraicGeometry
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries
open MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.RootStacks RootScalars FramedCoordinates BaseFrames
universe u
variable {X : Scheme.{u}} {L : X.Modules} {s : Section L} {n : ℕ}
variable {T W U B : Over X}

/-- Ratios of successive frames multiply. -/
lemma ratio_chain {M : X.Modules} (a b c : structureModule X ≅ M) : ratio a b * ratio b c
    = ratio a c := by
  rw [mul_comm]
  apply Units.ext
  rw [Units.val_mul, ratio_val, ratio_val, ratio_val, ← map_mul]
  apply (scalar X).congr_arg
  apply End.ext
  exact (Category.assoc ..).trans (congrArg (a.hom ≫ ·) (b.inv_hom_id_assoc c.inv))

/-- The ratio of pulled-back frames is the pulled-back unit. -/
lemma ratio_over (k : W ⟶ T) (a b : structureModule T.left ≅ (pb T.hom).obj L) :
    ratio (over k a) (over k b) = Units.map k.left.appTop.hom.toMonoidHom (ratio a b) := by
  apply Units.ext
  rw [ratio_val]
  let P := pb k.left
  let i := basis k.left
  let j := pbOver k L
  have h : ((i ≪≫ P.mapIso a) ≪≫ j).hom ≫ ((i ≪≫ P.mapIso b) ≪≫ j).inv =
      i.hom ≫ P.map (a.hom ≫ b.inv) ≫ i.inv := by simp [Functor.map_comp, Category.assoc]
  exact (congrArg (fun q ↦ scalar W.left (End.of q)) h).trans (scalar_pull k.left _)

/-- The coefficient of an object's power identification in the prescribed base frame. -/
def coeff (a : T ⟶ B) (b : structureModule B.left ≅ (pb B.hom).obj L) (M : RootsOver L s n T)
    (e : structureModule T.left ≅ M.module) : Γ(T.left, ⊤)ˣ := ratio (powerBasis M e) (over a b)

/-- This coefficient pulls back on the full slice, not only over trivial base schemes. -/
lemma coeff_pull (p : W ⟶ T) (a : T ⟶ B) (b : structureModule B.left ≅ (pb B.hom).obj L)
    (Q : RootReindexing L s n p) (M : RootsOver L s n T) (e : structureModule T.left ≅ M.module) :
    coeff (p ≫ a) b (Q.functor.obj M) (RootCoordinatePullback.frame Q M e) =
      Units.map p.left.appTop.hom.toMonoidHom (coeff a b M e) := by
  unfold coeff
  rw [over_comp, RootCoordinatePullback.pull_powerBasis]
  exact ratio_over p (powerBasis M e) (over a b)

/-- Product of the power coefficient and the ordinary power of the section coordinate. -/
lemma coeff_mul_pow {Y : Scheme.{u}} {N : Y.Modules} {t : Section N} (M : RootObject N t n)
    (e : structureModule Y ≅ M.module) (b : structureModule Y ≅ N) :
    (ratio (powerBasis M e) b).val * sectionCoord M e ^ n = scalar Y (End.of (t ≫ b.inv)) := by
  let q := End.of (M.rootSection ≫ e.inv)
  have he : q.asHom ≫ e.hom = M.rootSection := e.eq_comp_inv.mp rfl
  have hs : (q ^ n).asHom ≫ (powerBasis M e).hom = t := by
    rw [powerBasis_hom, ← Category.assoc]
    have hn := sectionPower_natural q.asHom e.hom n
    rw [he, FramedObjects.sectionPower_scalar Y q] at hn
    have hy := sectionPower_natural (𝟙 _) e.hom n
    rw [Category.id_comp] at hy
    rw [Category.assoc, ← hy] at hn
    rw [← hn, M.section_eq]
  rw [ratio_val]
  change scalar Y (End.of _) * scalar Y q ^ n = _
  rw [← map_pow, ← map_mul]
  apply (scalar Y).congr_arg
  apply End.ext
  exact (Category.assoc ..).symm.trans (hs =≫ b.inv)

/-- Restriction of the prescribed section respects the chosen base frame. -/
lemma section_baseValue (k : W ⟶ B) (b : structureModule B.left ≅ (pb B.hom).obj L) :
    scalar W.left (End.of (pullbackSection W.hom s ≫ (over k b).inv)) =
      k.left.appTop (scalar B.left (End.of (pullbackSection B.hom s ≫ b.inv))) := by
  let a := pullbackSection B.hom s
  let P := pb k.left
  let i := basis k.left
  let c := pbOver k L
  have hs := BaseFrames.section_over k s
  rw [← hs]
  change scalar W.left (End.of (((i.hom ≫ P.map a) ≫ c.hom) ≫ c.inv ≫ P.map b.inv ≫ i.inv)) = _
  rw [Category.assoc, c.hom_inv_id_assoc, Category.assoc, ← P.map_comp_assoc]
  exact scalar_pull k.left _

end FrameEquations
end AlgebraicGeometry.RootStackArtin
