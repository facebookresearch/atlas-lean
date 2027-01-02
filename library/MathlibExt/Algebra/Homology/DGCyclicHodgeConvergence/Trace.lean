/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.FaceNaturality
public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.SmoothBound
public import MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence.Total

/-!
# Hochschild chains as an enriched functor of the coefficient

Totalize the coefficient faces with their internal differentials. The length
sign on homogeneous transformations gives a DG functor. At the specified
diagonal its total is isomorphic to the given Hochschild total model.
-/

@[expose] public noncomputable section

namespace MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence

open _root_.CategoryTheory MonoidalCategory HomologicalComplex CochainComplex.HomComplex
open MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.CategoryTheory.DGBarDiagonalModels
open MathlibExt.CategoryTheory.DGAlgebraCategoryModels
open MathlibExt.CategoryTheory.DGBimoduleEnvelopingModels
open MathlibExt.CategoryTheory.DGQuasiFunctorModels
open MathlibExt.Algebra.Homology.DGCyclicBarModels
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false

universe u

variable {k : Type u} [CommRing k] (A : DGAlgebra k)

open Columns Opposite DGCyclicMixedModels

variable {V W U : Coeff A} {p q t : ℤ}

/-- Columns of the bar complex with coefficients in an enveloping module. -/
def bar (V : Coeff A) : Columns k where
  term := block A V
  lower := boundary A V
  square := boundary_sq A V

/-- The linear extension of the component at the single object across all lengths. -/
def traceMap (t : ℤ) :
    DGHom k t V W →ₗ[k] DGHom k t (bar A V).total (bar A W).total :=
  (transformMap (bar A V) (bar A W) t).comp
    (LinearMap.pi fun l ↦ (firstMap (coeffValue A V) (coeffValue A W) (tensorPower A.X l) t).comp
      (DGFunctor.dgApp k t (op (op (point A), point A))))

/-- The map on total Hom complexes commutes with the differential. -/
lemma trace_delta (η : DGHom k t V W) :
    traceMap A (t + 1) (dgDifferential k t η) = dgDifferential k t (traceMap A t η) := by
  rw [dgDifferential_linearHomComplex]
  change transform (X := bar A V) (Y := bar A W) (applyCoeff A (dgDifferential k t η)) =
    δ t (t + 1) (transform (X := bar A V) (Y := bar A W) (applyCoeff A η))
  rw [← transform_delta _ (fun l _ _ h ↦ natural_boundary A η l h)]
  apply congrArg (transform (X := bar A V) (Y := bar A W))
  funext l
  unfold applyCoeff component
  rw [DGFunctor.dgApp_dgDifferential, dgDifferential_linearHomComplex, first_delta]

/-- The degree-zero map sends the DG identity to the identity cochain. -/
lemma trace_id (V : Coeff A) :
    traceMap A 0 (dgId k V) = dgId k (bar A V).total := by
  rw [dgId_linearHomComplex]
  change transform (X := bar A V) (Y := bar A V) (applyCoeff A (dgId k V)) = _
  rw [← transform_id]
  apply congrArg (transform (X := bar A V) (Y := bar A V))
  funext l
  unfold applyCoeff component
  rw [DGFunctor.dgApp_dgId, dgId_linearHomComplex, first_ofHom, id_tensorHom_id]
  rfl

/-- Extension to the total preserves DG composition in all degrees. -/
lemma trace_comp (η : DGHom k p V W) (θ : DGHom k q W U) (h : p + q = t) :
    traceMap A t (dgComp k η θ h) = dgComp k (traceMap A p η) (traceMap A q θ) h := by
  rw [dgComp_linearHomComplex]
  change transformMap (bar A V) (bar A U) t (applyCoeff A (dgComp k η θ h)) =
    (p * q).negOnePow • (transform (X := bar A V) (Y := bar A W) (applyCoeff A η)).comp
      (transform (X := bar A W) (Y := bar A U) (applyCoeff A θ)) h
  rw [← transform_comp]
  refine (congrArg (transformMap (bar A V) (bar A U) t) ?_).trans
    (map_zsmul_unit (transformMap (bar A V) (bar A U) t) (p * q).negOnePow _)
  funext l
  unfold applyCoeff component
  rw [DGFunctor.dgApp_dgComp, dgComp_linearHomComplex, Pi.smul_apply]
  unfold first
  rw [Cochain.tensorRightId_comp]
  exact map_zsmul_unit (firstMap _ _ _ _) _ _

/-- The DG functor sending an enveloping module to its bar total. -/
def traceFunctor : EnrichedFunctor (Cochains k) (Coeff A) (Cochains k) :=
  EnrichedFunctor.ofDGMap (fun V ↦ (bar A V).total) (fun t ↦ traceMap A t)
    (fun _ ↦ trace_delta A) (trace_id A) (trace_comp A)

/-- A map on coefficients at the single object extended over the length `l` word. -/
def blockMap (f : V ⟶ W) (l : ℕ) : block A V l ⟶ block A W l :=
  moduleComponent f (op (op (point A), point A)) ⊗ₘ 𝟙 (tensorPower A.X l)

/-- On closed maps the enriched functor applies the given coefficient map at
each length, with no residual length sign. -/
lemma trace_inc (f : V ⟶ W) (l : ℕ) (e : p = q + l) (x : (block A V l).X p) :
    ((onClosed (traceFunctor A) f).f q).hom ((bar A V).inc q l e x) =
      (bar A W).inc q l e (((blockMap A f l).f p).hom x) := by
  let η := (DGFunctor.homEquivDGCycles k V W f).val
  have he : (onClosed (traceFunctor A) f).f q =
      (transform (X := bar A V) (Y := bar A W) (applyCoeff A η)).v q q (add_zero q) := by
    change ((traceFunctor A).dgMap 0 η : Cochain _ _ 0).v q q (add_zero q) = _
    unfold traceFunctor
    rw [EnrichedFunctor.dgMap_ofDGMap]
    rfl
  rw [he]
  erw [transform_inc (X := bar A V) (Y := bar A W) (applyCoeff A η) l e (add_zero q)
    (add_zero p), zero_mul, Int.negOnePow_zero, one_smul]
  have hc : component A η = Cochain.ofHom (moduleComponent f (op (op (point A), point A))) := by
    refine Cochain.ext _ _ fun i j h ↦ ?_
    obtain rfl : j = i := by omega
    unfold component η
    rw [DGFunctor.dgApp_homEquivDGCycles_apply, Cochain.ofHom_v, ← f.dgApp_eq_dgClosedHom]
    rfl
  unfold applyCoeff
  rw [hc, first_ofHom, Cochain.ofHom_v]
  rfl

variable (D : EnvelopingModuleModel (diagonal (algebraCategory A)))

/-- In each total degree, take the direct sum of the diagonal transports. -/
def diagonalSum (r : ℤ) :
    (bar A D.module).total.X r ≅ ModuleCat.of k (HochschildValues A r) :=
  LinearEquiv.toModuleIso (DirectSum.congrLinearEquiv
    (N := (bar A D.module).Piece r) (P := HochschildSummand A r)
    (fun l ↦ (HomologicalComplex.Hom.isoApp (diagonalBlock A D l) (r + l)).toLinearEquiv))

private lemma diagonalSum_inc (l : ℕ) (e : p = q + l) (x : (block A D.module l).X p) :
    ((diagonalSum A D q).hom).hom ((bar A D.module).inc q l e x) =
      includeHochschild A q l (degreeCast (tensorPower A.X (l + 1)) e
        (((diagonalBlock A D l).hom.f p).hom x)) := by
  subst p
  exact DirectSum.lmap_lof (M := (bar A D.module).Piece q) (N := HochschildSummand A q)
    (fun l ↦ ((diagonalBlock A D l).hom.f (q + l)).hom) l x

private lemma diagonal_d (l : ℕ) (x : (block A D.module l).X p) :
    ((tensorPower A.X (l + 1)).d p (p + 1)).hom (((diagonalBlock A D l).hom.f p).hom x) =
    ((diagonalBlock A D l).hom.f (p + 1)).hom (((block A D.module l).d p (p + 1)).hom x) := by
  rw [← LinearMap.comp_apply, ← ModuleCat.hom_comp, Hom.comm]
  rfl

private lemma diagonal_b (l : ℕ) (x : (block A D.module (l + 1)).X p) :
    (∑ i : Fin (l + 2), (-1 : ℤ) ^ i.val • ((barFace A l i).f p).hom)
        (((diagonalBlock A D (l + 1)).hom.f p).hom x) =
    ((diagonalBlock A D l).hom.f p).hom (((boundary A D.module l).f p).hom x) := by
  have h := congrArg (fun f ↦ (f.f p).hom x) (diagonal_boundary A D l).symm
  simp only [comp_f, sum_f, zsmul_f_apply, ModuleCat.hom_comp, ModuleCat.hom_sum,
    ModuleCat.hom_smul, LinearMap.comp_apply] at h
  exact h

private lemma diagonal_diff (r : ℤ) :
    (diagonalSum A D r).hom ≫ ModuleCat.ofHom (hochschildDifferential A r) =
      (bar A D.module).total.d r (r + 1) ≫ (diagonalSum A D (r + 1)).hom := by
  refine (bar A D.module).total_ext fun l x ↦ ?_
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_ofHom]
  have h : degreeCast (tensorPower A.X (l + 1)) (rfl : r + ↑l = r + ↑l) =
      LinearMap.id (R := k) := rfl
  erw [diagonalSum_inc A D l rfl x]
  rw [h, LinearMap.id_apply]
  simp only [hochschildDifferential, includeHochschild, DirectSum.toModule_lof,
    LinearMap.add_apply, LinearMap.smul_apply, internalBlock, LinearMap.comp_apply,
    diagonal_d]
  cases l with
  | zero =>
    erw [Columns.d_zero _ _ rfl rfl, diagonalSum_inc]
    simp only [faceBlock, LinearMap.zero_apply, add_zero,
      pow_zero, one_smul]
    rfl
  | succ l =>
    rw [Columns.d_succ _ _ _ rfl rfl, map_add (diagonalSum A D (r + 1)).hom.hom,
      map_zsmul_unit (diagonalSum A D (r + 1)).hom.hom]
    erw [diagonalSum_inc, diagonalSum_inc]
    rw [Units.smul_def, Int.coe_negOnePow_natCast, faceBlock, LinearMap.comp_apply,
      LinearMap.comp_apply, diagonal_b]
    rfl

/-- For the specified diagonal, the direct-sum isomorphism identifies the two
differentials in every cochain degree. -/
lemma diagonal_compare (M : HochschildTotalModel A) (r : ℤ) :
    ((diagonalSum A D r) ≪≫ (M.termIso r).symm).hom ≫ M.complex.d r (r + 1) =
      (bar A D.module).total.d r (r + 1) ≫
        ((diagonalSum A D (r + 1)) ≪≫ (M.termIso (r + 1)).symm).hom := by
  apply (cancel_mono (M.termIso (r + 1)).hom).mp
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, M.differential_eq,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id, diagonal_diff]

/-- The Hochschild total of the specified diagonal is isomorphic to the given
total model with its prescribed differential. -/
def diagonalTotalIso (M : HochschildTotalModel A) :
    (bar A D.module).total ≅ M.complex :=
  HomologicalComplex.Hom.isoOfComponents
    (fun r ↦ diagonalSum A D r ≪≫ (M.termIso r).symm)
    (fun r s h ↦ by obtain rfl : r + 1 = s := h; exact diagonal_compare A D M r)

end MathlibExt.Algebra.Homology.DGCyclicHodgeConvergence
