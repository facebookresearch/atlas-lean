/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.BoundedScalarDeterminants
import MathlibExt.AlgebraicGeometry.DeterminantScalarTensorSources

/-!
# Base change of the determinant of a bounded complex

The source is a bounded complex of finite projective modules, and the target presents its native
degreewise scalar extension. We tensor the supplied comparisons of signed determinant factors in
degree order. When a target cochain term is zero, its determinant factor is isomorphic to the
tensor unit and is removed using that isomorphism. The resulting determinant isomorphism sends
each vector under the native adjunction unit to its prescribed determinant image.

## References

* [Stacks Project Authors, *The Stacks Project* (Tag 0FJW)][stacks-project] (not read; unverified).
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory
open MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants
open MathlibExt.AlgebraicGeometry.BoundedScalarDeterminants
open MathlibExt.AlgebraicGeometry.ProjectiveDeterminantModules
open MathlibExt.AlgebraicGeometry.DeterminantScalarTensorModels
open MathlibExt.AlgebraicGeometry.DeterminantZeroUnits
open scoped TensorProduct

namespace MathlibExt.AlgebraicGeometry.BoundedScalarDeterminants

open WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants

variable {R S : CommRingCat.{0}} (g : R ⟶ S)

private def unitEquiv (M : ModuleCat R) (N : ModuleCat S) :
    ((ModuleCat.extendScalars g.hom).obj M ⟶ N) ≃ (M →ₛₗ[g.hom] N) :=
  ((ModuleCat.extendRestrictScalarsAdj g.hom).homEquiv M N).trans
    (ModuleCat.semilinearMapAddEquiv g.hom M N).toEquiv.symm

private theorem exists_factorIso {M : ModuleCat R} {N : ModuleCat S}
    (f : M →ₛₗ[g.hom] N) (hf : IsScalarExtension g.hom f) :
    ∃ e : (ModuleCat.extendScalars g.hom).obj M ≅ N, ∀ x, e.hom (vector g M x) = f x := by
  let u := (unitEquiv g M N).symm f
  have hu : ∀ x, u (vector g M x) = f x :=
    LinearMap.congr_fun ((unitEquiv g M N).apply_symm_apply f)
  have huIso : IsIso u := by
    apply isIso_of_coyoneda_map_bijective
    intro P
    apply (Equiv.comp_bijective _ (unitEquiv g M P)).mp
    have h : (unitEquiv g M P) ∘ (fun k : N ⟶ P ↦ u ≫ k) = fun k ↦ k.hom.comp f := by
      funext k
      exact LinearMap.ext fun x ↦ congrArg k (hu x)
    rw [h]
    exact (hf P).comp ModuleCat.homEquiv.bijective
  exact ⟨asIso u, hu⟩

variable (C : MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex R)
  (D : ScalarPresentation g C) (T : TermSources g C D)

private theorem extension_cast {M M' : ModuleCat R} {N N' : ModuleCat S}
    (a : M = M') (b : N = N') {f : M' →ₛₗ[g.hom] N'} (hf : IsScalarExtension g.hom f) :
    IsScalarExtension g.hom ((congrArg (fun A : ModuleCat R ↦ A →ₛₗ[g.hom] N) a).mpr
      ((congrArg (fun B : ModuleCat S ↦ M' →ₛₗ[g.hom] B) b).mpr f)) := by
  cases a
  cases b
  exact hf

private theorem termMap_extension (i : ℤ) : IsScalarExtension g.hom (termMap g C D T i) := by
  classical
  by_cases h : Even i
  · simp only [termMap, h, ↓reduceDIte]
    apply extension_cast g (M' := ModuleCat.of R (determinantModule R (C.cochain.X i)))
      (N' := ModuleCat.of S (determinantModule S (D.target.cochain.X i)))
      (by simp [term, h]) (by simp [term, h]) (T.determinant i).scalarExtension
  · simp only [termMap, h, ↓reduceDIte]
    apply extension_cast g
      (M' := ModuleCat.of R (Module.Dual R (determinantModule R (C.cochain.X i))))
      (N' := ModuleCat.of S (Module.Dual S (determinantModule S (D.target.cochain.X i))))
      (by simp [term, h]) (by simp [term, h]) (T.dual_scalar i)

/-- Given scalar extensions of the signed determinant factors, scalar extension of their ordered
product over any list of degrees is isomorphic to the corresponding target product. On the
adjunction unit the isomorphism acts by the tensor product of the specified factor maps. -/
theorem exists_tensorComparison (is : List ℤ) :
    ∃ e : (ModuleCat.extendScalars g.hom).obj (tensorTerms R C is) ≅ tensorTerms S D.target is,
      ∀ x, e.hom ((ModuleCat.extendRestrictScalarsAdj g.hom).unit.app (tensorTerms R C is) x) =
        tensorMap g C D T is x := by
  let B := scalarTensorSources g
  induction is with
  | nil =>
    refine ⟨B.unit, fun x ↦ ?_⟩
    change B.unit.hom (vector g (𝟙_ (ModuleCat R)) x) = g.hom x
    simpa only [one_smul, one_mul] using B.unit_normalized 1 x
  | cons i is ih =>
    obtain ⟨e, he⟩ := exists_factorIso g (M := term R C i) (N := term S D.target i)
      (termMap g C D T i) (termMap_extension g C D T i)
    obtain ⟨d, hd⟩ := ih
    let b := B.tensor (term R C i) (tensorTerms R C is)
    let t := b ≪≫ tensorIso e d
    refine ⟨t, ?_⟩
    change ∀ x, unitEquiv g _ _ t.hom x = TensorProduct.map (termMap g C D T i)
      (tensorMap g C D T is) x
    apply LinearMap.congr_fun
    apply TensorProduct.ext'
    intro m n
    have hb := B.tensor_normalized (term R C i) (tensorTerms R C is) 1 m n
    simp only [one_smul] at hb
    change (e.hom ⊗ₘ d.hom) (b.hom (vector g _ (m ⊗ₜ[R] n))) = _
    rw [show b.hom (vector g _ (m ⊗ₜ[R] n)) = _ from hb]
    exact congrArg₂ (TensorProduct.tmul S) (he m) (hd n)

end MathlibExt.AlgebraicGeometry.BoundedScalarDeterminants

namespace WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants

/-- The full scalar determinant comparison has the exact native adjunction-unit equation. -/
public def scalarComparison {R S : CommRingCat.{0}} (g : R ⟶ S)
    (C : MathlibExt.AlgebraicGeometry.BoundedProjectiveDeterminants.Complex R)
    (D : ScalarPresentation g C) (T : TermSources g C D) : ScalarComparison g C D T := by
  have h := exists_tensorComparison g C D T (degrees R C)
  let trim := removeZeroTerms S D.target (degrees R C) ≪≫
    eqToIso (congrArg (tensorTerms S D.target) D.support)
  exact ⟨h.choose ≪≫ trim, fun x ↦ congrArg trim.hom (h.choose_spec x)⟩

end WantedExt.AlgebraicGeometry.GlobalBoundedDeterminants
