/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.AdelicFinitePointNormModels

/-!
# Limits of the local norm products

At a local section the two realizations evaluate the same germ at the same valued point.
The finite product of its source norms therefore has a common limit.
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.AdelicFinitePointNormModels

open CategoryTheory _root_.AlgebraicGeometry Module Filter
open MathlibExt.AlgebraicGeometry
open AdelicCompletionEvaluations PlacewiseMetrizedLineModels AdelicSemipositiveClosures
open FinitePointNormLines AdelicPicardVectors RationalAdelicModelMetrics
open MathlibExt.AlgebraicGeometry.AdelicFinitePointNormModels
open scoped Topology

private theorem valuedPoint_eq {k F : Type} [NormedField k] [NormedField F]
    {Y : Over (Spec (.of k))} (p q : ValuedLineFibres.Point k Y)
    (r : Y.left.residueField p.schemePoint →+* F) (t : Y.left.residueField q.schemePoint →+* F)
    (hr : ∀ a, p.absoluteValue a = ‖r a‖) (ht : ∀ a, q.absoluteValue a = ‖t a‖)
    (h : Spec.map (CommRingCat.ofHom r) ≫ Y.left.fromSpecResidueField p.schemePoint =
      Spec.map (CommRingCat.ofHom t) ≫ Y.left.fromSpecResidueField q.schemePoint) : p = q := by
  obtain ⟨x, v, hv⟩ := p
  obtain ⟨y, w, hw⟩ := q
  have hpairs : (⟨x, CommRingCat.ofHom r⟩ : Σ z : Y.left, Y.left.residueField z ⟶ .of F) =
      ⟨y, CommRingCat.ofHom t⟩ := (Scheme.SpecToEquivOfField F Y.left).symm.injective h
  obtain ⟨hxy, hrt⟩ := Scheme.SpecToEquivOfField_eq_iff.mp hpairs
  dsimp only at hxy
  subst y
  have he : r = t := by
    ext z
    exact congrArg (fun g : Y.left.residueField x ⟶ .of F ↦ g z) hrt
  subst t
  congr 1
  exact DFunLike.ext _ _ fun a ↦ (hr a).trans (ht a).symm

variable {K E : Type} [Field K] [Field E] [Algebra K E] [FiniteDimensional K E]
  {A : AdelicField K} {X : Over (Spec (.of K))} {G : GroundBase (K := K)}
  {M : LineObject (A := A) (X := X) G} {x : ClosedPoint (K := K) (E := E) X}
  {D : PlaceFactors (E := E) A} {b c : Basis Unit E (pointFibre M.line x.map)}

attribute [local instance] normPlaceAlgebra Algebra.TensorProduct.rightAlgebra

private theorem limit_modelNorm (N : NormResult D x G M b) (v : A.places)
    (u : pointFibre M.line x.map) (hu : u ≠ 0) :
    fibreNorm N.boundary N.metric.val v (N.frame.point v)
        (N.frame.vector v (N.affine (normElement (K := K) _ b u))) =
      ∏ i : (D.factorization v).index,
        fibreNorm M.boundary M.metric.val v (N.realization v i).point
          ((N.realization v i).vector u) ^
            FiniteAdelicTensorFactors.completionWeight (D.factorization v) (D.completions v) i := by
  rw [← N.targetClass, ← N.sourceClass]
  apply tendsto_nhds_unique (fibreNorm_tendsto N.boundary N.targetSequence.toCauchy v _ _)
  change Tendsto (fun n ↦ norm (N.targetSequence.model n).metric v _ _) atTop _
  simp_rw [N.modelNorm _ v u hu]
  exact tendsto_finsetProd _ fun i _ ↦
    (fibreNorm_tendsto M.boundary N.sourceSequence.toCauchy v _ _).pow _

private theorem section_value_eq {k : Type} [NormedField k] {Y : Over (Spec (.of k))}
    {L : Y.left.Modules} {U : Y.left.Opens} (s : Γ(L, U)) {p q : ValuedLineFibres.Point k Y}
    (h : p = q) (hp : p.schemePoint ∈ U) (hq : q.schemePoint ∈ U)
    (n : ∀ z : ValuedLineFibres.Point k Y, ValuedLineFibres.Fibre k Y L z → ℝ) :
    n p (ValuedLineFibres.evaluateSection k Y L s p hp) =
      n q (ValuedLineFibres.evaluateSection k Y L s q hq) := by subst q; rfl

/-- **Comparison on a section at the closed point.** For a local section with nonzero value
$u$ at the point, the two norm models give the same completed norm to their determinant
vectors associated with $u$, at each place of the ground field.

Source: local derivation from the paired model norm identity and uniqueness of limits;
for the norm construction see [Yuan–Zhang, *Adelic line bundles on quasi-projective varieties*
(§§3.4 and 5.3.1)][yuanZhangAdelicV9]. -/
public theorem norm_on_pointSection (N : NormResult D x G M b) (P : NormResult D x G M c)
    (U : X.left.Opens) (s : Γ(M.line, U)) (hx : x.map.left (IsLocalRing.closedPoint E) ∈ U)
    (hu : pointSection x M.line U s hx ≠ 0) (v : A.places) :
    let u := pointSection x M.line U s hx
    fibreNorm N.boundary N.metric.val v (N.frame.point v)
        (N.frame.vector v (N.affine (normElement (K := K) _ b u))) =
      fibreNorm P.boundary P.metric.val v (P.frame.point v)
        (P.frame.vector v (P.affine (normElement (K := K) _ c u))) := by
  dsimp only
  rw [limit_modelNorm N v _ hu, limit_modelNorm P v _ hu]
  apply Finset.prod_congr rfl
  intro i hi
  let R := N.realization v i
  let S := P.realization v i
  have h := valuedPoint_eq R.point S.point R.residue.toRingHom S.residue.toRingHom
    R.normSource S.normSource (R.sourceMap.trans S.sourceMap.symm)
  apply congrArg (· ^ _)
  rw [R.sections, S.sections]
  exact section_value_eq (placeSection U s v) h _ _ (fibreNorm M.boundary M.metric.val v)

end WantedExt.AlgebraicGeometry.AdelicFinitePointNormModels
