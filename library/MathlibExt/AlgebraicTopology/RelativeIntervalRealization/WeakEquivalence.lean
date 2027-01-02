/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicTopology.RelativeIntervalRealization.SingularPrism
public import MathlibExt.Topology.Homotopy.BasepointChange
public import MathlibExt.Topology.Homotopy.WeakHomotopyEquivalence

/-!
# Realizing a simplicial retraction

Transpose the singular prism to a continuous path of maps. A strict
retraction and a simplicial cylinder on the other composite suffice
for the realized component and based homotopy group tests.
-/

open CategoryTheory Opposite MonoidalCategory
open MathlibExt.AlgebraicGeometry.SimplicialDerivedModels
open scoped Simplicial unitInterval

universe u

noncomputable section

namespace SSet.IntervalRealization

variable {X Y : SSet.{u}} {T : TopCat.{u}}

/-- A singular prism yields a continuous homotopy between the adjoints
of its two endpoints, starting at the endpoint with label one. -/
public def homotopy (H : X ⊗ Δ[1] ⟶ TopCat.toSSet.obj T) :
    ((sSetTopAdj.homEquiv X T).symm (ι₁ ≫ H)).hom.Homotopy
      ((sSetTopAdj.homEquiv X T).symm (ι₀ ≫ H)).hom := by
  let h := (sSetTopAdj.homEquiv X _).symm (singularPrism H)
  let e : I → (TopCat.of C(I, T) ⟶ T) :=
    fun t ↦ TopCat.ofHom ⟨fun g ↦ g t, continuous_eval_const t⟩
  have he (t : I) (i : X ⟶ X ⊗ Δ[1])
      (a : ∀ (n : ℕ) (x : X _⦋n⦌) (p : Point n),
        TopCat.toSSetObjEquiv _ _ ((singularPrism H).app _ x) p t =
          T.toSSetObjEquiv _ ((i ≫ H).app _ x) p) :
      h ≫ e t = (sSetTopAdj.homEquiv X T).symm (i ≫ H) := by
    dsimp only [h]
    rw [← sSetTopAdj.homEquiv_naturality_right_symm]
    apply congrArg (sSetTopAdj.homEquiv X T).symm
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    apply (T.toSSetObjEquiv _).injective
    ext p
    exact a n.unop.len x p
  exact {
    toFun := fun z ↦ (h z.2) z.1
    continuous_toFun :=
      continuous_eval.comp ((h.hom.continuous.comp continuous_snd).prodMk continuous_fst)
    map_zero_left := fun x ↦ congrArg (fun f ↦ f x) (he 0 ι₁ (fun _ ↦ singularPrism_zero H))
    map_one_left := fun x ↦ congrArg (fun f ↦ f x) (he 1 ι₀ (fun _ ↦ singularPrism_one H)) }

/-- A simplicial map with a strict left inverse and a cylinder from the
other composite to the identity is weak for the realized tests. The
positive-degree tests use `mapOfEqMonoidHom_bijective_of_homotopyEquiv`. -/
public theorem weak_of_retraction (f : X ⟶ Y) (g : Y ⟶ X) (hf : f ≫ g = 𝟙 X)
    (H : Y ⊗ Δ[1] ⟶ Y) (h₀ : ι₀ ≫ H = g ≫ f) (h₁ : ι₁ ≫ H = 𝟙 Y) :
    WeakEquivalence f := by
  have h : (toTop.map (g ≫ f)).hom.Homotopic (toTop.map (𝟙 Y)).hom := by
    have h := show ContinuousMap.Homotopic _ _ from
      ⟨homotopy (H ≫ sSetTopAdj.unit.app Y)⟩
    rw [← Category.assoc, ← Category.assoc, h₀, h₁,
      sSetTopAdj.homEquiv_naturality_left_symm, sSetTopAdj.homEquiv_naturality_left_symm,
      ← sSetTopAdj.homEquiv_id, Equiv.symm_apply_apply, Category.comp_id, Category.comp_id] at h
    exact h.symm
  rw [toTop.map_comp, toTop.map_id] at h
  have h' : toTop.map f ≫ toTop.map g = 𝟙 _ := by
    rw [← toTop.map_comp, hf, toTop.map_id]
  let E : ContinuousMap.HomotopyEquiv (toTop.obj X) (toTop.obj Y) := {
    toFun := (toTop.map f).hom
    invFun := (toTop.map g).hom
    left_inv := by
      change (toTop.map f ≫ toTop.map g).hom.Homotopic (ContinuousMap.id _)
      rw [h']
      exact .refl _
    right_inv := h }
  apply (isWeakHomotopyEquivalence_iff_bijective _).mpr
  refine ⟨?_, fun x n ↦ HomotopyGroup.mapOfEqMonoidHom_bijective_of_homotopyEquiv E n x⟩
  refine Function.bijective_iff_has_inverse.mpr ⟨TopCat.zerothHomotopyMap (toTop.map g), ?_, ?_⟩
  · intro x
    rw [← TopCat.zerothHomotopyMap_comp_apply, h', TopCat.zerothHomotopyMap_id_apply]
  · intro y
    obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective y
    exact ZerothHomotopy.sound (h.some.evalAt z)

end SSet.IntervalRealization
