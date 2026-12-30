/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AdelicFinitePointNormModels
import MathlibExt.AlgebraicGeometry.LineBundlePullback
import MathlibExt.AlgebraicGeometry.AdelicFinitePointNormModelsFrameIndependent.PointSections
import MathlibExt.AlgebraicGeometry.AdelicFinitePointNormModelsFrameIndependent.LocalProducts
import MathlibExt.AlgebraicGeometry.AdelicFinitePointNormModelsFrameIndependent.ScalarTransport
import MathlibExt.AlgebraicGeometry.Modules.FrameGerm
import MathlibExt.AlgebraicGeometry.Modules.InvertibleTensorSections
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Frame independence of the finite-point norm line

Compare the two norm constructions on a single local generator at the closed point. Their
source products have the same limit, and their corresponding algebraic target vectors differ
by one scalar over the ground field. Multiplication by that scalar identifies the metrics at
all places, before taking the rational Picard class.

## References

* [X. Yuan and S.-W. Zhang, *Adelic line bundles on quasi-projective varieties*
  (§§3.4 and 5.3.1)][yuanZhangAdelicV9].
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.AdelicFinitePointNormModels

open CategoryTheory CategoryTheory.Limits Opposite _root_.AlgebraicGeometry Module Filter
open MathlibExt.AlgebraicGeometry
open PlacewiseMetrizedLineModels AdelicSemipositiveClosures FinitePointNormLines AdelicPicardVectors
open MathlibExt.AlgebraicGeometry.AdelicFinitePointNormModels
open BoundaryMetricCompletionModels (EffectiveBoundary BoundaryMetricCompletion)
open GenericSectionMaps CoherentCurveLinearSeries
open AdelicCompletionEvaluations AdelicCompletionOperations
open MeasuredLinePointHeights (BasePoint AlgebraicFibre PointFrame completedScalars)
open scoped Topology TensorProduct

private local instance residueAlgebra {k : Type} [NormedField k] {Y : Over (Spec (.of k))}
    (p : ValuedLineFibres.Point k Y) :
    Algebra (Y.left.presheaf.stalk p.schemePoint) (ValuedLineFibres.CompletedResidue k Y p) :=
  ValuedLineFibres.completedLocalAlgebra k Y p

private local instance completedFibreModule {k : Type} [NormedField k] {Y : Over (Spec (.of k))}
    {L : Y.left.Modules} (p : ValuedLineFibres.Point k Y) :
    Module (ValuedLineFibres.CompletedResidue k Y p) (ValuedLineFibres.Fibre k Y L p) :=
  TensorProduct.leftModule (R := Y.left.presheaf.stalk p.schemePoint)
    (M := ValuedLineFibres.CompletedResidue k Y p) (N := ValuedLineFibres.moduleStalk k Y L p)

private theorem fibre_finrank {k : Type} [NormedField k] {Y : Over (Spec (.of k))}
    {L : Y.left.Modules} (hL : IsLineBundle L) (p : ValuedLineFibres.Point k Y) :
    finrank (ValuedLineFibres.CompletedResidue k Y p) (ValuedLineFibres.Fibre k Y L p) = 1 := by
  obtain ⟨U, hp, ⟨e⟩⟩ := hL p.schemePoint
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_isFrameOn_of_pullback_iso_unit U e
  let R := Y.left.presheaf.stalk p.schemePoint
  let V := ValuedLineFibres.moduleStalk k Y L p
  let H := ValuedLineFibres.CompletedResidue k Y p
  let f : R →ₗ[R] V := LinearMap.toSpanSingleton R V (L.presheaf.germ U p.schemePoint hp s)
  have hf : Function.Bijective f := (Function.bijective_iff_existsUnique f).2 fun z ↦
    Scheme.Modules.existsUnique_smul_germ_eq_of_existsUnique_smul_map_eq L s
      (fun W h ↦ hs.existsUnique (W := W) h h) hp z
  let j := (LinearEquiv.ofBijective f hf).baseChange R H R V
  exact ((TensorProduct.AlgebraTensorModule.rid R H H).symm.trans j).finrank_eq.symm.trans
    (Module.finrank_self H)

private theorem norm_homogeneous {K : Type} [Field K] {A : AdelicField K}
    {Y : Over (Spec (.of K))} {L : Y.left.Modules}
    (B : EffectiveBoundary A Y)
    (m : BoundaryMetricCompletion (L := L) B) (v : A.places)
    (p : Point (X := Y) v) (r : ValuedLineFibres.CompletedResidue _ _ p)
    (z : Vector (L := L) v p) :
    fibreNorm B m v p (r • z) = ‖r‖ * fibreNorm B m v p z := by
  refine Quotient.inductionOn m fun f ↦ ?_
  apply tendsto_nhds_unique (fibreNorm_tendsto B f v p (r • z))
  have hn (n : ℕ) : norm (f.val n) v p (r • z) = ‖r‖ * norm (f.val n) v p z :=
    ((f.val n).metric v).fibreNorm p |>.homogeneous r z
  simpa only [hn] using (tendsto_const_nhds (x := ‖r‖)).mul (fibreNorm_tendsto B f v p z)

-- State the linear algebra over an arbitrary completed residue field, separately from
-- the maps selecting the place and its section. This also makes the scalar action explicit.
private theorem map_scalar {k R V : Type} [NormedField k] [Field R] [AddCommGroup V] [Module R V]
    {Z : Over (Spec (.of k))} {L : Z.left.Modules} (p : ValuedLineFibres.Point k Z)
    (σ : R →+* ValuedLineFibres.CompletedResidue k Z p)
    (f : V →ₛₗ[σ] ValuedLineFibres.Fibre k Z L p) (a : R) (u : V) :
    f (a • u) = σ a • f u := f.map_smulₛₗ a u

private theorem extend_on_line {k : Type} [NormedField k] {Z : Over (Spec (.of k))}
    {L : Z.left.Modules} (hL : IsLineBundle L) (p : ValuedLineFibres.Point k Z)
    (H : ValuedLineFibres.Fibre k Z L p ≃ₗ[ValuedLineFibres.CompletedResidue k Z p]
      ValuedLineFibres.Fibre k Z L p) (m n : ValuedLineFibres.Fibre k Z L p → ℝ)
    (hm : ∀ (a : ValuedLineFibres.CompletedResidue k Z p) z, m (a • z) = ‖a‖ * m z)
    (hn : ∀ (a : ValuedLineFibres.CompletedResidue k Z p) z, n (a • z) = ‖a‖ * n z)
    {u : ValuedLineFibres.Fibre k Z L p} (hu : u ≠ 0) (h : n (H u) = m u)
    (z : ValuedLineFibres.Fibre k Z L p) : n (H z) = m z := by
  let group : AddCommGroup (ValuedLineFibres.Fibre k Z L p) :=
    Module.addCommMonoidToAddCommGroup (ValuedLineFibres.CompletedResidue k Z p)
  obtain ⟨r, rfl⟩ := exists_smul_eq_of_finrank_eq_one (fibre_finrank hL p) hu z
  rw [H.map_smul, hn, hm, h]

section Compare

variable {K : Type} [Field K] {A : AdelicField K} {Y : Over (Spec (.of K))} {L : Y.left.Modules}
  {y : BasePoint (K := K) ⟶ Y}

private def atPoint (F : PointFrame A Y L y) (v : A.places) (p : Point (X := Y) v)
    (h : F.point v = p) (z : AlgebraicFibre Y L y) : Vector (L := L) v p :=
  h ▸ F.vector v z

private theorem atPoint_section (F : PointFrame A Y L y) (v : A.places) (p : Point (X := Y) v)
    (h : F.point v = p) (U : Y.left.Opens) (s : Γ(L, U))
    (hx : y.left (IsLocalRing.closedPoint K) ∈ U)
    (hp : placeProjection A Y v p.schemePoint ∈ U) :
    atPoint F v p h (MeasuredLinePointHeights.pointSection Y L y U s hx) =
      ValuedLineFibres.evaluateSection (A.completion v) (placeScheme A Y v) (placeLine A Y L v)
        (RationalAdelicModelMetrics.placeSection U s v) p hp := by
  subst p
  exact F.section_normalized U s hx v

private theorem atPoint_smul (F : PointFrame A Y L y) (v : A.places) (p : Point (X := Y) v)
    (h : F.point v = p) (a : K) (z : AlgebraicFibre Y L y) :
    atPoint F v p h (a • z) = completedScalars A Y v p a • atPoint F v p h z := by
  subst p
  exact map_scalar (L := placeLine A Y L v) (F.point v) _ (F.vector v) a z

private theorem atPoint_eq (F P : PointFrame A Y L y) (hL : IsLineBundle L) (v : A.places)
    (p : Point (X := Y) v) (hF : F.point v = p) (hP : P.point v = p) (z : AlgebraicFibre Y L y) :
    atPoint F v p hF z = atPoint P v p hP z := by
  let baseSub : Subsingleton (BasePoint (K := K)).left :=
    inferInstanceAs (Subsingleton (Spec (.of K)))
  obtain ⟨U, hx, s, hs⟩ := exists_nonzero_pointSection y.left (IsLocalRing.closedPoint K) hL
  let t := MeasuredLinePointHeights.pointSection Y L y U s hx
  have ht : t ≠ 0 := hs
  obtain ⟨a, rfl⟩ := exists_smul_eq_of_finrank_eq_one ((finrank_eq_one_iff Unit).2 ⟨F.basis⟩) ht z
  have hp : placeProjection A Y v p.schemePoint ∈ U := by
    subst p
    exact (congrArg (· ∈ U) (F.scheme_normalized v)).mpr hx
  rw [atPoint_smul, atPoint_smul]
  exact congrArg (_ • ·) ((atPoint_section F v p hF U s hx hp).trans
    (atPoint_section P v p hP U s hx hp).symm)

private theorem atPoint_norm {B : EffectiveBoundary A Y} (m : BoundaryMetricCompletion (L := L) B)
    (F : PointFrame A Y L y) (v : A.places) (p : Point (X := Y) v) (h : F.point v = p)
    (z : AlgebraicFibre Y L y) :
    fibreNorm B m v p (atPoint F v p h z) = fibreNorm B m v (F.point v) (F.vector v z) := by
  subst p
  rfl

private theorem isometry_of_norm_eq (hL : IsLineBundle L) (F P : PointFrame A Y L y)
    (unique : ∀ v (p q : Point (A := A) (X := Y) v), p = q)
    (transport : ∀ a : Kˣ, ∃ (e : L ≅ L) (H : AllPlaceIso (A := A) (X := Y) e), ∀ v z,
      H.map v (F.point v) (F.vector v z) = F.vector v ((a : K) • z))
    {B C : EffectiveBoundary A Y} (m : BoundaryMetricCompletion (L := L) B)
    (n : BoundaryMetricCompletion (L := L) C) (u w : AlgebraicFibre Y L y)
    (hu : u ≠ 0) (hw : w ≠ 0)
    (h : ∀ v, fibreNorm B m v (F.point v) (F.vector v u) =
      fibreNorm C n v (P.point v) (P.vector v w)) :
    ∃ (e : L ≅ L) (H : AllPlaceIso (A := A) (X := Y) e), ∀ v p z,
      fibreNorm C n v p (H.map v p z) = fibreNorm B m v p z := by
  obtain ⟨a, ha⟩ := exists_smul_eq_of_finrank_eq_one ((finrank_eq_one_iff Unit).2 ⟨F.basis⟩) hu w
  have hane : a ≠ 0 := by rintro rfl; exact hw (ha.symm.trans (zero_smul K u))
  obtain ⟨e, H, hH⟩ := transport (Units.mk0 a hane)
  refine ⟨e, H, fun v p z ↦ ?_⟩
  obtain rfl := unique v p (F.point v)
  have hg : fibreNorm C n v (F.point v) (H.map v (F.point v) (F.vector v u)) =
      fibreNorm B m v (F.point v) (F.vector v u) := by
    rw [hH]
    change fibreNorm C n v (F.point v) (atPoint F v (F.point v) rfl (a • u)) = _
    rw [ha, atPoint_eq F P hL v _ rfl (unique v _ _), atPoint_norm, h]
  have hv : F.vector v u ≠ 0 := fun hz ↦ hu (F.injective v (hz.trans (map_zero _).symm))
  exact extend_on_line (hL.pullback (placeProjection A Y v)) (F.point v) (H.map v (F.point v))
    _ _ (norm_homogeneous B m v (F.point v)) (norm_homogeneous C n v (F.point v)) hv hg z

end Compare

variable {K : Type} [Field K] {A : AdelicField K}

attribute [local instance] normPlaceAlgebra Algebra.TensorProduct.rightAlgebra

private theorem normVector_ne_zero {E : Type} [Field E] [Algebra K E] [FiniteDimensional K E]
    {X : Over (Spec (.of K))} {G : GroundBase (K := K)} {M : LineObject (A := A) (X := X) G}
    {x : ClosedPoint (K := K) (E := E) X} {D : PlaceFactors (E := E) A}
    {b : Basis Unit E (pointFibre M.line x.map)} (N : NormResult D x G M b)
    {u : pointFibre M.line x.map} (hu : u ≠ 0) :
    N.affine (normElement (K := K) _ b u) ≠ 0 := by
  cases isEmpty_or_nonempty A.places with
  | inl hEmpty => exact (A.nonzero_measure (Subsingleton.elim _ _)).elim
  | inr hPlace =>
    obtain ⟨v⟩ := hPlace
    intro hz
    have hprod := N.modelNorm 0 v u hu
    rw [hz, map_zero, (norm_zero_iff _ _ _ _).2 rfl] at hprod
    apply Finset.prod_ne_zero_iff.mpr _ hprod.symm
    intro i hi
    apply pow_ne_zero
    intro hzero
    apply hu
    apply (N.realization v i).injective
    exact ((norm_zero_iff _ _ _ _).1 hzero).trans (map_zero _).symm

/-- Changing the algebraic fibre frame preserves the actual norm-line isometry class. -/
public theorem frameIndependent (K E : Type) [Field K] [Field E]
    [Algebra K E] [FiniteDimensional K E] (A : AdelicField K)
    (X : Over (Spec (.of K))) (G : GroundBase (K := K))
    (M : LineObject (A := A) (X := X) G) (x : ClosedPoint (K := K) (E := E) X)
    (D : PlaceFactors (E := E) A) (b c : Basis Unit E (pointFibre M.line x.map))
    (N : NormResult D x G M b) (P : NormResult D x G M c) :
    vectorHeight D x G M b N = vectorHeight D x G M c P := by
  let srcSub : Subsingleton (fieldPoint (K := K) (E := E)).left :=
    inferInstanceAs (Subsingleton (Spec (.of E)))
  obtain ⟨U, hx, s, hs⟩ :=
    exists_nonzero_pointSection x.map.left (IsLocalRing.closedPoint E) M.isLine
  let u := pointSection x M.line U s hx
  have hu : u ≠ 0 := hs
  apply congrArg ((finrank K E : ℚ)⁻¹ • ·)
  apply lineClass_isometric
  exact isometry_of_norm_eq N.isLine N.frame P.frame basePoint_unique
    (exists_scalar_transport N.frame) N.metric.val P.metric.val _ _
    (normVector_ne_zero N hu) (normVector_ne_zero P hu) (norm_on_pointSection N P U s hx hu)

end WantedExt.AlgebraicGeometry.AdelicFinitePointNormModels
