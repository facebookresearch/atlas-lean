/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveModelRetractReflection
public import MathlibExtTest.CategoryTheory.Abelian.ModFourTwoPointNativeExtReflection

/-!
# Genuine nonfull two-point coefficient reflection for arbitrary projective-model classes

The native constant diagram functor and either evaluation functor give an actual
natural retraction. The original projective model criterion reflects every native
degree-one class in its presentation, without assuming fullness or projectivity
of the coefficient image. The original published nonsplit class gives a concrete
nonzero image in the same native standard universe.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.ModFourTwoPointProjectiveModelReflectionTests

open MathlibExtTest.ModFourAllPositiveExt
open MathlibExtTest.ModFourTwoPointPostFunctorReadouts
open MathlibExtTest.ModFourTwoPointNativeExtReflection

private instance : HasExt.{1} C := HasExt.standard
private instance : HasExt.{1} (Discrete Bool ⥤ C) := HasExt.standard
private instance : twoPointPostFunctor.Additive := by infer_instance
private instance : PreservesFiniteLimits twoPointPostFunctor :=
  twoPointPostFunctor_exact_faithful_nonfull.1
private instance : PreservesFiniteColimits twoPointPostFunctor :=
  twoPointPostFunctor_exact_faithful_nonfull.2.1
private instance : Projective P := by infer_instance

/-- **The actual nonfull two-point coefficient reflects every class represented by the original
Mod Four projective presentation.**
Fix $R=\mathbb Z/4$, $C=\operatorname{ModuleCat}^{0}(R)$, $M=\mathbb Z/2$,
free $P=R$, and actual short exact $S=(M\to^{2}P\to^{\mathrm{reduction}}M)$.
Let $F=\operatorname{const}_{\mathrm{Discrete}(\mathrm{Bool})}$ and use native
standard $\mathrm{HasExt}^{1}$ for $C$ and the two-point functor category.
For arbitrary original $Y:C$, $e\in\operatorname{Ext}^{1,\{1\}}_R(M,Y)$ and
$b:\mathrm{Bool}$, $\operatorname{Ext}(F)(e)=0$ if and only if $e=0$.
The actual const-comp-evaluation isomorphism at $b$ supplies $\eta,\rho$ with
$\eta;\rho=\mathrm{id}$. The original projective presentation earns the boundary
representative and the native retraction descends its target lift. No fullness
of $F$ or projectivity of $F(P)$ is assumed.

Source: derived here. -/
lemma twoPoint_every_original_projective_model_class_zero_iff (Y : C)
    (e : Abelian.Ext.{1} M Y 1) (b : Bool) :
    (e.mapExactFunctor twoPointPostFunctor :
      Abelian.Ext.{1} (twoPointPostFunctor.obj M) (twoPointPostFunctor.obj Y) 1) = 0 ↔ e = 0 := by
  let r : twoPointPostFunctor ⋙ ((evaluation (Discrete Bool) C).obj (Discrete.mk b)) ≅ 𝟭 C :=
    Functor.constCompEvaluationObj C (Discrete.mk b)
  exact ShortComplex.ShortExact.projective_model_coefficient_zero_iff_of_functor_retract
    twoPointPostFunctor ((evaluation (Discrete Bool) C).obj (Discrete.mk b))
    r.inv r.hom r.inv_hom_id hS e

/-- **The actual nonfull two-point coefficient keeps the original nonsplit class nonzero.**
Fix $R=\mathbb Z/4$, $M=\mathbb Z/2$, free $P=R$, actual
$S=(M\to^{2}P\to^{\mathrm{reduction}}M)$ and the native exact faithful nonfull
two-point constant functor $F$. In native standard $\mathrm{HasExt}^{1}$,
$\operatorname{Ext}(F)([S])\ne0$ and $F$ is not full.
The new arbitrary-class projective model criterion reflects a zero image to the
published original nonzero class. Nonfullness is the actual two-point component
obstruction, not an assumption about mapped projective objects or an Ext factory.

Source: derived here. -/
lemma twoPoint_nonfull_original_projective_boundary_nonzero :
    ¬ twoPointPostFunctor.Full ∧
      (hS.extClass.mapExactFunctor twoPointPostFunctor :
        Abelian.Ext.{1} (twoPointPostFunctor.obj M) (twoPointPostFunctor.obj M) 1) ≠ 0 := by
  refine ⟨twoPointPostFunctor_not_full, ?_⟩
  intro hz
  exact original_standard_extClass_ne_zero
    ((twoPoint_every_original_projective_model_class_zero_iff M hS.extClass false).1 hz)

end MathlibExtTest.ModFourTwoPointProjectiveModelReflectionTests
