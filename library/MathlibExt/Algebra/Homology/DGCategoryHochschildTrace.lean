/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DGCategoryTraceModels
import MathlibExt.Algebra.Homology.DGCategoryCyclicBarConstruction
import MathlibExt.Algebra.Homology.CyclicModuleHomology
import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex

/-!
# The Hochschild trace of a DG category

In degree `r` the complex is the direct sum over `n : ℕ` of the internal degree `r + n` terms
of `barTerm C n`. Its differential is `traceDifferential`, with sign `(-1)^n` on the internal
differential and the alternating sum of faces in positive bar degrees.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open MathlibExt.CategoryTheory.DGModelContracts
open MathlibExt.Algebra.Homology.DGCategoryCyclicBarModels
open MathlibExt.Algebra.Homology.DGCategoryTraceModels
open MathlibExt.Algebra.Homology.DGCyclicMixedModels
open AlgebraicTopology.AlternatingFaceMapComplex

universe u

namespace MathlibExt.Algebra.Homology.DGCategoryTraceModels

variable {k : Type u} [CommRing k] (C : DGCat k)

private def boundary (n : ℕ) : barTerm C (n + 1) ⟶ barTerm C n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • face C n i

private lemma boundary_f (n : ℕ) (p : ℤ) :
    ((boundary C n).f p).hom =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • ((face C n i).f p).hom := by
  unfold boundary
  rw [← HomologicalComplex.Hom.fAddMonoidHom_apply, map_sum, ModuleCat.hom_sum]
  simp only [HomologicalComplex.Hom.fAddMonoidHom_apply, HomologicalComplex.zsmul_f_apply,
    ModuleCat.hom_zsmul]

private lemma boundary_sq (B : CyclicBarModel C) (n : ℕ) (p : ℤ) (x : (barTerm C (n + 2)).X p) :
    (boundary C n).f p ((boundary C (n + 1)).f p x) = 0 := by
  have h (m : ℕ) : (B.termIso (m + 1)).hom ≫ boundary C m =
      objD B.simplicial m ≫ (B.termIso m).hom := by
    simp only [boundary, objD, comp_sum, sum_comp, comp_zsmul, zsmul_comp, B.face_eq]
  have hsq : boundary C (n + 1) ≫ boundary C n = 0 := by
    apply (cancel_epi (B.termIso (n + 2)).hom).mp
    rw [← Category.assoc, h, Category.assoc, h, ← Category.assoc, d_squared, zero_comp, comp_zero]
  exact ConcreteCategory.congr_hom (congrArg (fun f => f.f p) hsq) x

-- Allow the internal degree to be given up to equality, keeping the casts inside the inclusion.
private def place (r : ℤ) (n : ℕ) {p : ℤ} (h : p = r + n) :
    (barTerm C n).X p →ₗ[k] TraceValues C r :=
  (includeTrace C r n).comp (degreeCast (barTerm C n) h)

private lemma d_place_zero (r : ℤ) {p : ℤ} (h : p = r + (0 : ℕ)) (x : (barTerm C 0).X p) :
    traceDifferential C r (place C r 0 h x) =
      place C (r + 1) 0 (by omega) ((barTerm C 0).d p (p + 1) x) := by
  subst p
  change traceDifferential C r (includeTrace C r 0 x) = _
  simp only [traceDifferential, includeTrace, DirectSum.toModule_lof, pow_zero, one_smul,
    traceFaceBlock, add_zero]
  rfl

private lemma d_place_succ (r : ℤ) (n : ℕ) {p : ℤ} (h : p = r + ↑(n + 1))
    (x : (barTerm C (n + 1)).X p) :
    traceDifferential C r (place C r (n + 1) h x) =
      (-1 : ℤ) ^ (n + 1) • place C (r + 1) (n + 1) (by omega)
        ((barTerm C (n + 1)).d p (p + 1) x) +
      place C (r + 1) n (by omega) ((boundary C n).f p x) := by
  subst p
  change traceDifferential C r (includeTrace C r (n + 1) x) = _
  simp only [traceDifferential, includeTrace, DirectSum.toModule_lof, LinearMap.add_apply,
    LinearMap.smul_apply, traceFaceBlock, boundary_f]
  rfl

private lemma differential_sq (B : CyclicBarModel C) (r : ℤ) :
    ModuleCat.ofHom (traceDifferential C r) ≫
      ModuleCat.ofHom (traceDifferential C (r + 1)) = 0 := by
  apply ModuleCat.hom_ext
  apply DirectSum.linearMap_ext
  intro n
  apply LinearMap.ext
  intro x
  change traceDifferential C (r + 1) (traceDifferential C r (place C r n rfl x)) = 0
  rcases n with _ | _ | n <;>
    simp only [d_place_zero, d_place_succ, map_add, map_zsmul, HomologicalComplex.d_comp_d_apply,
      HomologicalComplex.Hom.comm_apply, boundary_sq C B, map_zero, smul_zero, zero_add, add_zero]
  all_goals simp only [pow_succ, mul_neg_one, neg_smul, pow_zero, one_smul, neg_add_cancel]

end MathlibExt.Algebra.Homology.DGCategoryTraceModels

namespace WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted

/-- Assemble the actual direct-sum Hochschild trace with its fixed differential. -/
@[expose]
public def dg_category_hochschild_trace (k : Type u) [Field k] (C : DGCat k) : TraceTotalModel C :=
  { complex := CochainComplex.of (fun r => ModuleCat.of k (TraceValues C r))
      (fun r => ModuleCat.ofHom (traceDifferential C r))
      (by exact differential_sq C (dg_category_cyclic_bar k C))
    termIso _ := Iso.refl _
    differential_eq r := by
      simp only [Iso.refl_hom, Category.comp_id, Category.id_comp, CochainComplex.of,
        CochainComplex.of_d] }

end WantedExt.AlgebraicGeometry.RelativeCalabiYauFoundationsWanted
