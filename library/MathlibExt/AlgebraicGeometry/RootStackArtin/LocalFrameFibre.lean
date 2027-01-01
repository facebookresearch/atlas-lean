/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.RootStackArtin.ComparisonNaturality
public import MathlibExt.AlgebraicGeometry.RootStackArtin.RootChartCoordinates
public import MathlibExt.AlgebraicGeometry.RootStackArtin.FrameFibre
public import MathlibExt.AlgebraicGeometry.RootStackArtin.RelativeFrames

/-!
# The chart fibre over a framed test root

Over an open trivializing the prescribed line, frame the test root. The two comparison
equations then identify the whole point-comparison presheaf with the multiplicative group over
the test scheme.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry.RootStackArtin
namespace LocalFrameFibre
open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry GeneralStackGeometry
open MathlibExt.AlgebraicGeometry.RootStacks MathlibExt.AlgebraicGeometry.LineBundleTaskContracts
open MathlibExt.AlgebraicGeometry.CoherentCurveLinearSeries RootScalars BaseFrames FramedCoordinates
open RootCoordinatePullback FrameEquations RootChartUnion RootChartCoordinates ComparisonCoordinates
universe u
variable {X : Scheme.{u}} {L : X.Modules} {s : Section L} {n : ℕ} (R : RootStack L s n)
variable {B : Over X} [Mono B.hom] (b : structureModule B.left ≅ (pb B.hom).obj L)
variable {T W : Over X} (g : T ⟶ B) (p : W ⟶ T) (y : R.toRelativeStack.Fibre T)
variable (e : structureModule T.left ≅ (rootObj R y).module)

/-- There is at most one lift over a monomorphism. -/
lemma uniq {W B : Over X} [Mono B.hom] (a b : W ⟶ B) : a = b :=
  Over.OverMorphism.ext ((cancel_mono B.hom).mp (a.w.trans b.w.symm))

/-- In the trivializing open, chart arrows over the open and the original base agree. -/
def chartArrows (s : Section L) (n : ℕ) (k : W ⟶ B) : (W ⟶ chartX s n B b) ≃
    (Over.mk k.left ⟶ chartB s n B b) where
  toFun a := Over.homMk a.left (congrArg Over.Hom.left (uniq (a ≫ toBase s n B b) k))
  invFun a := Over.homMk a.left (by
    change a.left ≫ (chartB s n B b).hom ≫ B.hom = W.hom
    rw [← Category.assoc, Over.w a]
    exact k.w)
  left_inv _ := Over.OverMorphism.ext rfl
  right_inv _ := Over.OverMorphism.ext rfl

/-- The coordinate of the prescribed section on the base chart. -/
abbrev fB := scalar B.left (End.of (pullbackSection B.hom s ≫ b.inv))
/-- The pulled-back coordinate of the test root section. -/
abbrev τ := p.left.appTop (sectionCoord (rootObj R y) e)
/-- The pulled-back coefficient of the test root power frame. -/
abbrev c := Units.map p.left.appTop.hom.toMonoidHom (coeff g b (rootObj R y) e)
/-- Chart arrows over a test scheme are exactly solutions of its pulled-back equation. -/
def chartEquiv (k : W ⟶ B) : (W ⟶ chartX s n B b) ≃ FrameFibre.ChartData (k.left.appTop
    (fB (s := s) b)) n :=
  (chartArrows b s n k).trans (FramedChart.chartPoints _ _ b _)

/-- The coordinates of a chart arrow are obtained by pulling back the universal coordinates. -/
lemma chartEq (k : W ⟶ B) (a : W ⟶ chartX s n B b) : (chartEquiv b k a).val =
    (Units.map a.left.appTop.hom.toMonoidHom (universal s n B b).val.1, a.left.appTop
      (universal s n B b).val.2) := by
  have h := FramedChart.chartPoints_eval (pullbackSection B.hom s) n b (chartArrows b s n k a) (𝟙 _)
  rw [Category.comp_id] at h
  exact h

omit [Mono B.hom] in
/-- The pulled-back coefficient times the power of the section coordinate is the prescribed base
function. -/
lemma fibre_eq : (c R b g p y e).val * (τ R p y e) ^ n = (p ≫ g).left.appTop (fB (s := s)
    b) := by
  let m := rootObj R y
  have h := (coeff_mul_pow m e (BaseFrames.over g b)).trans (section_baseValue (s := s) g b)
  have h' := congrArg p.left.appTop h
  change p.left.appTop (coeff g b m e).val * (p.left.appTop (sectionCoord m e)) ^ n = _
  rw [← map_pow, ← map_mul]
  exact h'

/-- Fibre arrows preserving section and power are equivalent to units satisfying both equations. -/
def arrowEquiv (a : W ⟶ chartX s n B b) :
    ((RootNaturality.pull R a).obj (point s n B b R) ⟶ (RootNaturality.pull R p).obj y) ≃
      {z : Γ(W.left, ⊤)ˣ // z.val * (chartEquiv b (p ≫ g) a).val.2 = τ R p y e ∧
        z ^ n * c R b g p y e = (chartEquiv b (p ≫ g) a).val.1⁻¹} := by
  let z := point s n B b R
  let E := RootChartCoordinates.frame s n B b R
  let H := coords R a p z y E e (toBase s n B b) g b (uniq _ _)
  refine H.trans (Equiv.subtypeEquivRight fun v ↦ ?_)
  erw [section_frame s n B b R, coeff_frame s n B b R, chartEq b (p ≫ g) a, map_inv]

/-- On the base chart and after framing the test root, the chart fibre has exactly one point
for each invertible regular function on the test scheme. -/
def fibreEquiv (V : Over T) : (pointComparisonPresheaf R.pseudofunctor (point s n B b R) y).obj
    (op V) ≃ Γ(V.left.left, ⊤)ˣ :=
  (Equiv.sigmaCongr (chartEquiv b (V.hom ≫ g)) (arrowEquiv R b g V.hom y e)).trans
    (FrameFibre.equiv _ _ n _ (fibre_eq R b g V.hom y e))

/-- Restricting a point of the chart fibre pulls back its frame coordinate. -/
lemma fibreEquiv_map {V Z : Over T} (k : Z ⟶ V) (v : (pointComparisonPresheaf R.pseudofunctor
    (point s n B b R) y).obj (op V)) :
    fibreEquiv R b g y e Z ((pointComparisonPresheaf R.pseudofunctor (point s n B b R)
      y).map k.op v) =
      Units.map k.left.left.appTop.hom.toMonoidHom (fibreEquiv R b g y e V v) := by
  obtain ⟨a, h⟩ := v
  exact raw_pull R a V.hom (point s n B b R) y (RootChartCoordinates.frame s n B b R)
    e k.left _ _ rfl (Over.w k) h

/-- The actual comparison presheaf over a framed test root is represented by the multiplicative
group over its underlying scheme, with its smooth surjective projection. -/
def represents : (pointComparisonPresheaf R.pseudofunctor (point s n B b R) y).RepresentableBy
    (T.iteratedSliceBackward.obj (RelativeFrames.Gm T.left)) where
  homEquiv {V} := ((T.iteratedSliceEquiv.toAdjunction.homEquiv V _).symm.trans
    (RelativeFrames.points (T.iteratedSliceForward.obj V))).trans (fibreEquiv R b g y e V).symm
  homEquiv_comp {V Z} k f := by
    apply (fibreEquiv R b g y e V).injective
    rw [fibreEquiv_map]
    let E := fibreEquiv R b g y e
    let adj := T.iteratedSliceEquiv.toAdjunction
    let Y := RelativeFrames.Gm T.left
    let u := RelativeFrames.points (T.iteratedSliceForward.obj V) ((adj.homEquiv V Y).symm (k ≫ f))
    let v := RelativeFrames.points (T.iteratedSliceForward.obj Z) ((adj.homEquiv Z Y).symm f)
    change E V ((E V).symm u) = Units.map k.left.left.appTop.hom.toMonoidHom (E Z ((E Z).symm v))
    erw [(E V).apply_symm_apply u, (E Z).apply_symm_apply v]
    dsimp only [u, v]
    erw [adj.homEquiv_naturality_left_symm k f]
    exact RelativeFrames.points_comp (T.iteratedSliceForward.map k) _

end LocalFrameFibre
end AlgebraicGeometry.RootStackArtin
