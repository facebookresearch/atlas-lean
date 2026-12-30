/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels

/-!
# Exterior multiplication of simplicial one-forms

For a simplicial commutative algebra over a commutative ring, the degreewise wedge of a
simplicial de Rham model commutes with simplex maps. Naturality can be checked on generating
one-forms, since their span is the entire module.
-/

public noncomputable section

open CategoryTheory MonoidalCategory Opposite AlgebraicTopology
open MathlibExt.AlgebraicGeometry.SimplicialAlgebraGeometry
open MathlibExt.RingTheory.OrdinaryDeRhamAlgebraModels (wedge)
open scoped TensorProduct Pointwise

namespace MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels

universe u
variable {k : Type u} [CommRing k] {A : SAlg k}

/-- The bilinear exterior product of two one-forms in one simplicial degree. -/
def termWedge (n : SimplexCategoryᵒᵖ) :
    formTerm A 1 n →ₗ[k] formTerm A 1 n →ₗ[k] formTerm A 2 n :=
  LinearMap.mk₂ k (wedge k (A.obj n) 1 1)
    (fun _ _ _ ↦ Subtype.ext (add_mul _ _ _))
    (fun _ _ _ ↦ Subtype.ext (smul_mul_assoc _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_add _ _ _))
    (fun _ _ _ ↦ Subtype.ext (mul_smul_comm _ _ _))

private theorem gen_span (n : SimplexCategoryᵒᵖ) :
    Submodule.span k (Set.range (formGenerator A 1 n)) = ⊤ := by
  let B := A.obj n
  let e := exteriorPower.oneEquiv B (Ω[B⁄k])
  change Submodule.span k (Set.range fun b : Fin 2 → B ↦
    b 0 • exteriorPower.ιMulti B 1 (fun i ↦ KaehlerDifferential.D k B (b i.succ))) = ⊤
  apply (Submodule.map_injective_of_injective (f := e.toLinearMap.restrictScalars k) e.injective)
  rw [Submodule.map_span, Submodule.map_top,
    (LinearMap.range_eq_top (f := e.toLinearMap.restrictScalars k)).mpr e.surjective]
  have hr : (e.toLinearMap.restrictScalars k) '' Set.range (formGenerator A 1 n) =
      (Set.univ : Set B) • Set.range (KaehlerDifferential.D k B) := by
    ext x
    constructor
    · rintro ⟨_, ⟨b, rfl⟩, rfl⟩
      exact ⟨b 0, Set.mem_univ _, _, ⟨b 1, rfl⟩, by simp [formGenerator, e, B]⟩
    · rintro ⟨c, -, _, ⟨b, rfl⟩, rfl⟩
      exact ⟨_, ⟨![c, b], rfl⟩, by simp [formGenerator, e, B]⟩
  unfold formGenerator at hr
  rw [hr, Submodule.span_smul_of_span_eq_top Submodule.span_univ,
    KaehlerDifferential.span_range_derivation, Submodule.restrictScalars_top]

/-- The wedge of two generating one-forms multiplies their coefficients and wedges their
differentials in the given order. -/
lemma wedge_generators (n : SimplexCategoryᵒᵖ) (b c : Fin 2 → A.obj n) :
    termWedge n (formGenerator A 1 n b) (formGenerator A 1 n c) =
      formGenerator A 2 n ![b 0 * c 0, b 1, c 1] := by
  apply Subtype.ext
  change (_ • _) * (_ • _) = _ • _
  simp [exteriorPower.ιMulti_apply_coe, ExteriorAlgebra.ιMulti_succ_apply,
    ExteriorAlgebra.ιMulti_apply, smul_smul, Matrix.vecTail, mul_comm (c 0) (b 0)]

private def termMap (M : SimplicialDRModel A) (r : ℕ) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n) :
    formTerm A r m ⟶ formTerm A r n :=
  (M.termIso r m).inv ≫ (M.forms r).map f ≫ (M.termIso r n).hom

private theorem wedge_natural (M : SimplicialDRModel A) {m n : SimplexCategoryᵒᵖ} (f : m ⟶ n)
    (x y : formTerm A 1 m) :
    termMap M 2 f (termWedge m x y) = termWedge n (termMap M 1 f x) (termMap M 1 f y) := by
  let g := (termMap M 1 f).hom
  let h := (termMap M 2 f).hom
  let lhs := (termWedge (A := A) m).compr₂ h
  let rhs := ((termWedge (A := A) n).comp g).compl₂ g
  suffices he : lhs = rhs from congrArg (fun F ↦ (F x) y) he
  apply LinearMap.ext_on_range (gen_span m)
  intro b
  apply LinearMap.ext_on_range (gen_span m)
  intro c
  change termMap M 2 f (termWedge m (formGenerator A 1 m b) (formGenerator A 1 m c)) = _
  rw [wedge_generators, show ∀ r d, termMap M r f (formGenerator A r m d) =
    formGenerator A r n (fun i ↦ A.map f (d i)) from fun r d ↦ M.map_generator r m n f d]
  change _ = termWedge n (termMap M 1 f (formGenerator A 1 m b))
    (termMap M 1 f (formGenerator A 1 m c))
  rw [show ∀ d, termMap M 1 f (formGenerator A 1 m d) =
    formGenerator A 1 n (fun i ↦ A.map f (d i)) from fun d ↦ M.map_generator 1 m n f d,
    show termMap M 1 f (formGenerator A 1 m c) = _ from M.map_generator 1 m n f c,
    wedge_generators]
  congr 1
  funext i
  fin_cases i <;> simp

/-- Levelwise exterior multiplication as a morphism of simplicial modules. -/
def simplicialWedge (M : SimplicialDRModel A) : M.forms 1 ⊗ M.forms 1 ⟶ M.forms 2 where
  app n := ((M.termIso 1 n).hom ⊗ₘ (M.termIso 1 n).hom) ≫
    ModuleCat.ofHom (TensorProduct.lift (termWedge n)) ≫ (M.termIso 2 n).inv
  naturality m n f := by
    apply (cancel_mono (M.termIso 2 n).hom).mp
    apply ModuleCat.MonoidalCategory.tensor_ext
    intro x y
    have h := (wedge_natural M f ((M.termIso 1 m).hom x) ((M.termIso 1 m).hom y)).symm
    simp only [termMap, ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply,
      Iso.hom_inv_id_apply, Monoidal.tensorObj_obj, Monoidal.tensorObj_map, ModuleCat.of_coe,
      tensorHom_comp_tensorHom_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      ConcreteCategory.hom_ofHom, ModuleCat.MonoidalCategory.tensorHom_tmul] at h ⊢
    exact h

/-- In the native form modules the simplicial pairing is the exterior product. -/
lemma simplicialWedge_tmul (M : SimplicialDRModel A) (n : SimplexCategoryᵒᵖ)
    (x y : (M.forms 1).obj n) :
    (M.termIso 2 n).hom ((simplicialWedge M).app n (x ⊗ₜ[k] y)) =
      wedge k (A.obj n) 1 1 ((M.termIso 1 n).hom x) ((M.termIso 1 n).hom y) :=
  (M.termIso 2 n).inv_hom_id_apply _

end MathlibExt.AlgebraicGeometry.SimplicialDeRhamModels
