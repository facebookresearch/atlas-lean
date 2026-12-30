/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.DGPerfectExtension.ModuleMaps
public import MathlibExt.CategoryTheory.DGPerfectExtension.AttachmentLifts
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Homogeneous lifting from a representable

The kernel of a surjective quasi-isomorphism of complexes is acyclic. DG Yoneda transfers
its primitives and its degreewise surjectivity to homogeneous maps out of the representable.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex Opposite MathlibExt.DGSource
open MathlibExt.CategoryTheory.DGModelContracts MathlibExt.CategoryTheory.DGQuasiFunctorModels
open CochainComplex.HomComplex
namespace MathlibExt.DGPerfectExtension
universe u
variable {k : Type u} [CommRing k] {C : DGCat k}

/-- A cycle in the kernel of a degreewise surjective quasi-isomorphism bounds in that kernel. -/
theorem kernel_primitive {A B : Cochains k} (p : A ⟶ B) (hp : QuasiIso p)
    (hs : ∀ n, Function.Surjective (p.f n)) (i j : ℤ) (hij : i + 1 = j) (b : A.X j)
    (hpb : p.f j b = 0) (hb : A.d j (j + 1) b = 0) :
    ∃ a : A.X i, p.f i a = 0 ∧ A.d i j a = b := by
  let K := kernel p
  let m : K ⟶ A := kernel.ι p
  let S := ShortComplex.mk m p (kernel.condition p)
  have hepi : Epi p := epi_of_epi_f p fun n => (ModuleCat.epi_iff_surjective _).mpr (hs n)
  have hS : S.ShortExact := { exact := S.exact_of_f_is_kernel (kernelIsKernel p) }
  have eval (n : ℤ) := hS.map_of_exact (HomologicalComplex.eval (ModuleCat k) (ComplexShape.up ℤ) n)
  have hk := hS.acyclic_X₁ hp j
  have hsc := (K.exactAt_iff' i j (j + 1) (by subst j; simp) (by simp)).mp hk
  obtain ⟨z, hz⟩ := (ShortComplex.moduleCat_exact_iff _).mp (eval j).exact b hpb
  change m.f j z = b at hz
  have hcomm (r s : ℤ) (v : K.X r) : m.f s (K.d r s v) = A.d r s (m.f r v) :=
    congrArg (fun g : K.X r ⟶ A.X s => g v) (m.comm r s).symm
  have hz' : K.d j (j + 1) z = 0 := (eval (j + 1)).moduleCat_injective_f ((hcomm _ _ _).trans <|
    (congrArg (A.d j (j + 1)) hz).trans (hb.trans (map_zero (m.f (j + 1)).hom).symm))
  obtain ⟨v, hv⟩ := (ShortComplex.moduleCat_exact_iff _).mp hsc z hz'
  refine ⟨m.f i v, ?_, (hcomm _ _ _).symm.trans ((congrArg (m.f j) hv).trans hz)⟩
  exact congrArg (fun g : K ⟶ B => g.f i v) (kernel.condition p)

/-- Under enriched Yoneda, postcomposition applies the component of the module map. -/
theorem generator_post (c : C) {A B : RightModule k C} {n : ℤ}
    (a : DGHom k n (generator c).obj A) (f : A ⟶ B) :
    dgRepresentableHomEquiv k c B.toEnrichedFunctor n (post a (asCycle f).val) =
      (moduleComponent f (op c)).f n (dgRepresentableHomEquiv k c A.toEnrichedFunctor n a) := by
  refine (dgRepresentableHomEquiv_apply k c B.toEnrichedFunctor _).trans <| Eq.trans ?_
    (congrArg ((moduleComponent f (op c)).f n) (dgRepresentableHomEquiv_apply k c
        A.toEnrichedFunctor a).symm)
  change ((DGFunctor.dgApp k n (op c) (dgComp k a (asCycle f).val (add_zero n)) : Cochain _ _ n).v
    0 n (zero_add n)).hom (dgId k c) = _
  rw [DGFunctor.dgApp_dgComp, dgComp_v k _ _ _ 0 n n (zero_add n) (add_zero n),
    mul_zero, Int.negOnePow_zero, one_smul, asCycle_app]
  rfl

/-- The graded lifting criterion for a representable is the corresponding criterion at its
representing object. -/
theorem lifts_generator (c : C) {A B : RightModule k C} (p : A ⟶ B) (hp :
    IsModuleTrivialFibration p) :
    LiftsAt (generator c).obj (asCycle p).val := by
  let e (N : RightModule k C) (n : ℤ) := dgRepresentableHomEquiv k c N.toEnrichedFunctor n
  let s := moduleComponent p (op c)
  obtain ⟨hq, hs⟩ := hp (op c)
  constructor
  · intro n b
    obtain ⟨v, hv⟩ := hs n (e B n b)
    refine ⟨(e A n).symm v, (e B n).injective ((generator_post c _ p).trans ?_)⟩
    exact (congrArg (s.f n) ((e A n).apply_symm_apply v)).trans hv
  · rintro n _ rfl b hb hd
    have hb' : s.f (n + 1) (e A (n + 1) b) = 0 := (generator_post c b p).symm.trans <|
      (congrArg (e B (n + 1)) hb).trans (map_zero _)
    have hd' := (dgRepresentableHomEquiv_dgDifferential k c A.toEnrichedFunctor b).symm.trans
      ((congrArg (e A (n + 1 + 1)) hd).trans (map_zero _))
    obtain ⟨v, hv, dv⟩ := kernel_primitive s hq hs n (n + 1) rfl (e A (n + 1) b) hb' hd'
    refine ⟨(e A n).symm v, (e B n).injective ?_, (e A (n + 1)).injective ?_⟩
    · exact (generator_post c _ p).trans <| (congrArg (s.f n) ((e A n).apply_symm_apply v)).trans
        (hv.trans (map_zero _).symm)
    · exact (dgRepresentableHomEquiv_dgDifferential k c A.toEnrichedFunctor _).trans <|
        (congrArg _ ((e A n).apply_symm_apply v)).trans dv

end MathlibExt.DGPerfectExtension
