/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ThetaQuotientSources
public import MathlibExt.RingTheory.MvPolynomial.CrossingQuotient

/-!
# Opposite weights on the nodal surface

For every commutative ring `R` and every `π : R`, the weight `(1, -1)` action of `𝔾ₘ` on
`Spec R[s,t]/(st - π)` has coaction `s ↦ T ⊗ s` and `t ↦ T⁻¹ ⊗ t`.
No regularity or nonzero assumption on `π` is needed.

## References

* [J. Alper, D. Halpern-Leistner and J. Heinloth, *Existence of moduli spaces for algebraic stacks*
  (arXiv:1812.01128v5, 2024, §3.5)][ahlh181201128v5] (not read; unverified).
-/

noncomputable section

namespace WantedExt.AlgebraicGeometry.ThetaQuotientSources

open MathlibExt.AlgebraicGeometry.ThetaQuotientSources
open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open MvPolynomial (CrossingQuotient X)
open MvPolynomial.CrossingQuotient (mk)
open scoped TensorProduct

variable (R : Type) [CommRing R] (π : R)

private def weight (i : Fin 2) : ℤ := if i = 0 then 1 else -1

/-- The coaction on `R[s,t]/(st - π)` giving `s` degree one and `t` degree minus one. -/
public def nodalCoaction : NodeRing R π →ₐ[R] LaurentPolynomial R ⊗[R] NodeRing R π :=
  CrossingQuotient.lift (A := LaurentPolynomial R ⊗[R] CrossingQuotient R π) π
    (LaurentPolynomial.T 1 ⊗ₜ[R] mk π (X 0))
    (LaurentPolynomial.T (-1) ⊗ₜ[R] mk π (X 1)) (by
      rw [Algebra.TensorProduct.tmul_mul_tmul, ← LaurentPolynomial.T_add,
        CrossingQuotient.mk_X_mul_mk_X]
      change (LaurentPolynomial.T 0 : LaurentPolynomial R) ⊗ₜ[R] _ = _
      rw [LaurentPolynomial.T_zero]
      exact Algebra.TensorProduct.includeRight.commutes π)

private theorem coaction_generator (i : Fin 2) :
    nodalCoaction R π (mk π (X i)) = LaurentPolynomial.T (weight i) ⊗ₜ[R] mk π (X i) := by
  unfold nodalCoaction
  fin_cases i
  · exact CrossingQuotient.lift_U (A := LaurentPolynomial R ⊗[R] CrossingQuotient R π) π _ _ _
  · exact CrossingQuotient.lift_V (A := LaurentPolynomial R ⊗[R] CrossingQuotient R π) π _ _ _

open ΓSpec (adjunction)

private theorem coordinate_tensor {A B : Type} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    {U : Scheme} (p : U ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))) (a : A) (b : B) :
    coordinate (p ≫ (pullbackSpecIso R A B).hom) (a ⊗ₜ[R] b) =
      coordinate (p ≫ pullback.fst _ _) a * coordinate (p ≫ pullback.snd _ _) b := by
  let q := p ≫ (pullbackSpecIso R A B).hom
  have hl : coordinate q (a ⊗ₜ[R] 1) = coordinate (p ≫ pullback.fst _ _) a := by
    let j := CommRingCat.ofHom (Algebra.TensorProduct.includeLeftRingHom (R := R) (A := A) (B := B))
    calc
      _ = coordinate (q ≫ Spec.map j) a := congrArg (fun k ↦ k.unop.hom a)
        (adjunction.homEquiv_naturality_right_symm q j.op).symm
      _ = _ := by simp only [q, j, Category.assoc, pullbackSpecIso_hom_fst]
  have hr : coordinate q (1 ⊗ₜ[R] b) = coordinate (p ≫ pullback.snd _ _) b := by
    let j := CommRingCat.ofHom (Algebra.TensorProduct.includeRight (R := R) (A := A) (B := B) :
      B →+* A ⊗[R] B)
    calc
      _ = coordinate (q ≫ Spec.map j) b := congrArg (fun k ↦ k.unop.hom b)
        (adjunction.homEquiv_naturality_right_symm q j.op).symm
      _ = _ := by simp only [q, j, Category.assoc, pullbackSpecIso_hom_snd]
  rw [← hl, ← hr]
  unfold coordinate
  rw [← map_mul, Algebra.TensorProduct.tmul_mul_tmul, _root_.mul_one, _root_.one_mul]

private def actionMap : multiplicativeGroup R ⊗ nodeSurface R π ⟶ nodeSurface R π :=
  Over.homMk ((pullbackSpecIso R (LaurentPolynomial R) (NodeRing R π)).hom ≫
    Spec.map (CommRingCat.ofHom (nodalCoaction R π).toRingHom)) (by
      change (_ ≫ _) ≫ Spec.map (CommRingCat.ofHom (algebraMap R (NodeRing R π))) =
        pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom (algebraMap R (LaurentPolynomial R)))
      rw [← pullbackSpecIso_hom_fst_assoc R (LaurentPolynomial R) (NodeRing R π), Category.assoc,
        ← Spec.map_comp, ← Spec.map_comp]
      exact congrArg (fun f ↦ (pullbackSpecIso R _ _).hom ≫ Spec.map f)
        (CommRingCat.hom_ext (nodalCoaction R π).comp_algebraMap))

private theorem coordinate_of_pure_image {A B C : Type} [CommRing A] [CommRing B] [CommRing C]
    [Algebra R A] [Algebra R B] {U : Scheme}
    (p : U ⟶ pullback (Spec.map (CommRingCat.ofHom (algebraMap R A)))
      (Spec.map (CommRingCat.ofHom (algebraMap R B))))
    (φ : C →+* A ⊗[R] B) {c : C} {a : A} {b : B} (h : φ c = a ⊗ₜ[R] b) :
    coordinate (p ≫ (pullbackSpecIso R A B).hom ≫ Spec.map (CommRingCat.ofHom φ)) c =
      coordinate (p ≫ pullback.fst _ _) a * coordinate (p ≫ pullback.snd _ _) b := by
  rw [← Category.assoc]
  calc
    _ = coordinate (p ≫ (pullbackSpecIso R A B).hom) (φ c) := congrArg (fun k ↦ k.unop.hom c)
      (adjunction.homEquiv_naturality_right_symm (p ≫ (pullbackSpecIso R A B).hom)
        (CommRingCat.ofHom φ).op)
    _ = _ := by rw [h, coordinate_tensor]

private theorem action_coordinate {U : Scheme}
    (p : U ⟶ (multiplicativeGroup R ⊗ nodeSurface R π).left) (i : Fin 2) :
    coordinate (p ≫ (actionMap R π).left) (mk π (X i)) =
      coordinate (p ≫ pullback.fst _ _) (LaurentPolynomial.T (weight i)) *
        coordinate (p ≫ pullback.snd _ _) (mk π (X i)) :=
  coordinate_of_pure_image R (A := LaurentPolynomial R) (B := NodeRing R π) p
    (nodalCoaction R π).toRingHom (coaction_generator R π i)

private theorem node_hom_ext {U : Over (Spec (.of R))} {f g : U ⟶ nodeSurface R π}
    (h : ∀ i, coordinate f.left (mk π (X i)) = coordinate g.left (mk π (X i))) :
    f = g := by
  apply Over.OverMorphism.ext
  apply ext_to_Spec
  apply CommRingCat.hom_ext
  apply Ideal.Quotient.ringHom_ext
  apply MvPolynomial.ringHom_ext _ h
  intro r
  have base (p : U ⟶ nodeSurface R π) :
      coordinate p.left (algebraMap R (NodeRing R π) r) = coordinate U.hom r := by
    calc
      _ = coordinate (p.left ≫ (nodeSurface R π).hom) r :=
        congrArg (fun k ↦ k.unop.hom r) (adjunction.homEquiv_naturality_right_symm p.left
          (CommRingCat.ofHom (algebraMap R (NodeRing R π))).op).symm
      _ = _ := by rw [p.w]
  exact (base f).trans (base g).symm

private theorem coordinate_action {U : Over (Spec (.of R))}
    (p : U ⟶ multiplicativeGroup R ⊗ nodeSurface R π) (i : Fin 2) :
    coordinate (p ≫ actionMap R π).left (mk π (X i)) =
      coordinate (p ≫ fst _ _).left (LaurentPolynomial.T (weight i)) *
        coordinate (p ≫ snd _ _).left (mk π (X i)) := action_coordinate R π p.left i

private theorem coordinate_unit {U : Over (Spec (.of R))} (p : U ⟶ 𝟙_ _) (n : ℤ) :
    coordinate (p ≫ η[multiplicativeGroup R]).left (LaurentPolynomial.T n) = 1 := by
  calc
    _ = coordinate p.left
        (Coalgebra.counit (R := R) (LaurentPolynomial.T n : LaurentPolynomial R)) :=
      congrArg (fun k ↦ k.unop.hom (LaurentPolynomial.T n))
        (adjunction.homEquiv_naturality_right_symm p.left
          (CommRingCat.ofHom (Bialgebra.counitAlgHom R (LaurentPolynomial R)).toRingHom).op)
    _ = 1 := by rw [LaurentPolynomial.counit_T]; exact map_one _

private theorem coordinate_product {U : Over (Spec (.of R))}
    (p : U ⟶ multiplicativeGroup R ⊗ multiplicativeGroup R) (n : ℤ) :
    coordinate (p ≫ μ[multiplicativeGroup R]).left (LaurentPolynomial.T n) =
      coordinate (p ≫ fst _ _).left (LaurentPolynomial.T n) *
        coordinate (p ≫ snd _ _).left (LaurentPolynomial.T n) :=
  coordinate_of_pure_image R (A := LaurentPolynomial R) (B := LaurentPolynomial R) p.left
    (Bialgebra.comulAlgHom R (LaurentPolynomial R)).toRingHom (LaurentPolynomial.comul_T n)

private theorem action_assoc :
    μ[multiplicativeGroup R] ▷ _ ≫ actionMap R π =
      (α_ _ _ _).hom ≫ _ ◁ actionMap R π ≫ actionMap R π := by
  apply node_hom_ext
  intro i
  rw [← Category.assoc, coordinate_action, coordinate_action, whiskerRight_fst, whiskerRight_snd,
    coordinate_product]
  simp only [Category.assoc, whiskerLeft_fst, whiskerLeft_snd, associator_hom_fst]
  rw [_root_.mul_assoc]
  congr 1
  rw [← Category.assoc _ _ (actionMap R π), coordinate_action]
  simp only [Category.assoc, associator_hom_snd_fst, associator_hom_snd_snd]

/-- The module object on the nodal surface induced by the two opposite Laurent weights. -/
@[instance_reducible]
public def nodalModObj : ModObj (multiplicativeGroup R) (nodeSurface R π) where
  smul := actionMap R π
  one_smul := by
    change η[multiplicativeGroup R] ▷ _ ≫ actionMap R π = (λ_ _).hom
    apply node_hom_ext
    intro i
    rw [coordinate_action, whiskerRight_fst, whiskerRight_snd, coordinate_unit, _root_.one_mul,
      leftUnitor_hom]
  mul_smul := action_assoc R π

private theorem lift_action_coordinate {U : Scheme} (g : U ⟶ (multiplicativeGroup R).left)
    (x : U ⟶ (nodeSurface R π).left)
    (h : g ≫ (multiplicativeGroup R).hom = x ≫ (nodeSurface R π).hom)
    (i : Fin 2) : coordinate (pullback.lift g x h ≫ (actionMap R π).left) (mk π (X i)) =
      coordinate g (LaurentPolynomial.T (weight i)) * coordinate x (mk π (X i)) := by
  have hf : pullback.lift g x h ≫ pullback.fst _ _ = g := pullback.lift_fst ..
  have hs : pullback.lift g x h ≫ pullback.snd _ _ = x := pullback.lift_snd ..
  exact (action_coordinate R π (pullback.lift g x h) i).trans (congrArg₂ (· * ·)
    (congrArg (fun k ↦ coordinate k (LaurentPolynomial.T (weight i) : LaurentPolynomial R)) hf)
    (congrArg (fun k ↦ coordinate k (mk π (X i))) hs))

@[expose] public noncomputable section

/-- The weight `(1, -1)` action of `𝔾ₘ` on the nodal surface `st = π`. -/
@[instance_reducible]
def oppositeWeightAction (R : Type) [CommRing R] (π : R) : OppositeWeightAction R π where
  action := nodalModObj R π
  coaction := nodalCoaction R π
  coaction_s := by exact coaction_generator R π 0
  coaction_t := by exact coaction_generator R π 1
  map_normalized := by rfl
  normalized_s _ g x h := by exact lift_action_coordinate R π g x h 0
  normalized_t _ g x h := by exact lift_action_coordinate R π g x h 1

end

end WantedExt.AlgebraicGeometry.ThetaQuotientSources
