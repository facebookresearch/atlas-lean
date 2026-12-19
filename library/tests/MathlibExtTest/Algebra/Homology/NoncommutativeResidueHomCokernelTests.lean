/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Atlas contributors
-/
module

public import MathlibExt.CategoryTheory.Abelian.Ext.CoefficientProjectiveHomCokernel
public import MathlibExtTest.Algebra.Homology.TensorSixPolynomialYonedaMatrixTests
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.Preadditive.FunctorCategory

/-!
# Noncommutative coefficients on an original projective Hom cokernel

Let $k=\mathbb Z/6\mathbb Z$, $B=k\oplus k$, and let $G$ be the constant functor on
one object with value $B$. Its coefficient ring is the full noncommutative
$\operatorname{End}(B)$. The original positive cyclic class gives two nonzero
classes in $\operatorname{Ext}^1(B,k)$. The upper and lower source matrices act in
different orders. Transporting these classes through the existing projective
cover Hom cokernel retains both their nonzero values and the opposite-ring order.

Source: derived here.
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits
open MathlibExtTest.TensorSixCoefficientExtObject
open MathlibExtTest.TensorSixPolynomialYonedaMatrix

namespace MathlibExtTest.NoncommutativeResidueHomCokernel

attribute [local instance] MathlibExtTest.TensorSixCoefficientExtObject.nativeHasExt

/-- **The original one-object source.** Use the discrete category on one point as
the source of the constant residue-matrix functor.

Source: derived here.
-/
abbrev C₀ := Discrete PUnit.{1}

/-- **The original source point.** The constant residue-matrix functor is evaluated
at the unique point of the discrete one-object source category.

Source: derived here.
-/
abbrev point : C₀ := Discrete.mk PUnit.unit

/-- **The original constant residue-matrix functor.** For $k=\mathbb Z/6\mathbb Z$,
use the constant functor $G$ with value $B=k\oplus k$ on the one-object source.

Source: derived here.
-/
abbrev G : C₀ ⥤ D := (Functor.const C₀).obj matrixTarget

local instance : (Functor.const C₀ : D ⥤ C₀ ⥤ D).Additive where
  map_add f g := rfl

/-- **The full original matrix coefficient ring.** The native constant-functor
map on endomorphism rings gives the original ring map
$\operatorname{End}(k\oplus k)\to\operatorname{End}(G)$, with every coefficient
component equal to its original matrix endomorphism.

Source: derived here.
-/
def θ : End matrixTarget →+* End G := (Functor.const C₀).mapEndRingHom matrixTarget

/-- **The coefficient component is the original matrix.** For the constant functor
$G$ and $a\in\operatorname{End}(k\oplus k)$, its evaluated natural coefficient at
the original point is exactly $a$.

Source: derived here.
-/
@[simp] theorem θ_app (a : End matrixTarget) : (θ a).asHom.app point = a.asHom := rfl

/-- **The first original positive source class.** For $B=k\oplus k$ and the
original nonzero cyclic class $\alpha\in\operatorname{Ext}^1(k,k)$, let
$\eta_1=\operatorname{Ext}(\pi_1,k)(\alpha)$.

Source: derived here.
-/
def first : (G.coefficientExtTargetFunctor θ point 1).obj target :=
  (Ext.mk₀ biprod.fst).comp originalPositive (zero_add 1)

/-- **The second original positive source class.** For $B=k\oplus k$ and the
original nonzero cyclic class $\alpha\in\operatorname{Ext}^1(k,k)$, let
$\eta_2=\operatorname{Ext}(\pi_2,k)(\alpha)$.

Source: derived here.
-/
def second : (G.coefficientExtTargetFunctor θ point 1).obj target :=
  (Ext.mk₀ biprod.snd).comp originalPositive (zero_add 1)

/-- **The first inclusion returns the original positive class.** For the constant
residue-matrix functor, original source precomposition by $k\to k\oplus k$ sends
$\eta_1$ to $\alpha$.

Source: derived here.
-/
theorem first_inl : (Ext.mk₀ biprod.inl).comp
    (show Ext.{1} matrixTarget target 1 from first) (zero_add 1) = originalPositive := by
  simp only [first, Ext.mk₀_comp_mk₀_assoc, biprod.inl_fst, Ext.mk₀_id_comp]

/-- **The second inclusion returns the original positive class.** For the constant
residue-matrix functor, original source precomposition by the second inclusion
sends $\eta_2$ to $\alpha$.

Source: derived here.
-/
theorem second_inr : (Ext.mk₀ biprod.inr).comp
    (show Ext.{1} matrixTarget target 1 from second) (zero_add 1) = originalPositive := by
  simp only [second, Ext.mk₀_comp_mk₀_assoc, biprod.inr_snd, Ext.mk₀_id_comp]

/-- **The first positive source class is nonzero.** The original inclusion reads
$\eta_1$ as the genuine nonzero cyclic class $\alpha$ in $\operatorname{Ext}^1(k,k)$.

Source: derived here.
-/
theorem first_ne_zero : first ≠ 0 := by
  intro h
  have he := congrArg (fun ξ : Ext.{1} matrixTarget target 1 =>
    (Ext.mk₀ biprod.inl).comp ξ (zero_add 1)) h
  simp only [first_inl, Ext.comp_zero] at he
  exact originalPositive_ne_zero he

/-- **The second positive source class is nonzero.** The original inclusion reads
$\eta_2$ as the genuine nonzero cyclic class $\alpha$ in $\operatorname{Ext}^1(k,k)$.

Source: derived here.
-/
theorem second_ne_zero : second ≠ 0 := by
  intro h
  have he := congrArg (fun ξ : Ext.{1} matrixTarget target 1 =>
    (Ext.mk₀ biprod.inr).comp ξ (zero_add 1)) h
  simp only [second_inr, Ext.comp_zero] at he
  exact originalPositive_ne_zero he

/-- **The upper source matrix sends the first class to the second.** For the
constant functor $G$, the original opposite-ring coefficient action satisfies
$E_{12}\eta_1=\eta_2$ by source precomposition.

Source: derived here.
-/
theorem upper_first : (MulOpposite.op upper) • first = second := by
  rw [Functor.coefficientExtTargetFunctor_smul]
  change (Ext.mk₀ upper.asHom).comp
    ((Ext.mk₀ biprod.fst).comp originalPositive (zero_add 1)) (zero_add 1) = second
  simp only [second, upper, Ext.mk₀_comp_mk₀_assoc, Category.assoc,
    biprod.inl_fst, Category.comp_id]

/-- **The upper source matrix kills the second class.** For $G$, the original
opposite-ring coefficient action satisfies $E_{12}\eta_2=0$.

Source: derived here.
-/
theorem upper_second : (MulOpposite.op upper) • second = 0 := by
  rw [Functor.coefficientExtTargetFunctor_smul]
  change (Ext.mk₀ upper.asHom).comp
    ((Ext.mk₀ biprod.snd).comp originalPositive (zero_add 1)) (zero_add 1) = 0
  simp only [upper, Ext.mk₀_comp_mk₀_assoc, Category.assoc, biprod.inl_snd,
    comp_zero, Ext.mk₀_zero, Ext.zero_comp]

/-- **The lower source matrix sends the second class to the first.** For $G$,
the original opposite-ring coefficient action satisfies $E_{21}\eta_2=\eta_1$.

Source: derived here.
-/
theorem lower_second : (MulOpposite.op lower) • second = first := by
  rw [Functor.coefficientExtTargetFunctor_smul]
  change (Ext.mk₀ lower.asHom).comp
    ((Ext.mk₀ biprod.snd).comp originalPositive (zero_add 1)) (zero_add 1) = first
  simp only [first, lower, Ext.mk₀_comp_mk₀_assoc, Category.assoc,
    biprod.inr_snd, Category.comp_id]

/-- **The lower source matrix kills the first class.** For $G$, the original
opposite-ring coefficient action satisfies $E_{21}\eta_1=0$.

Source: derived here.
-/
theorem lower_first : (MulOpposite.op lower) • first = 0 := by
  rw [Functor.coefficientExtTargetFunctor_smul]
  change (Ext.mk₀ lower.asHom).comp
    ((Ext.mk₀ biprod.fst).comp originalPositive (zero_add 1)) (zero_add 1) = 0
  simp only [lower, Ext.mk₀_comp_mk₀_assoc, Category.assoc, biprod.inr_fst,
    comp_zero, Ext.mk₀_zero, Ext.zero_comp]

/-- **The original source coefficient order is detected in positive Ext.** For
$G$, applying $E_{21}$ and then $E_{12}$ to $\eta_2$ returns the original nonzero
class $\eta_2$.

Source: derived here.
-/
theorem ordered_source_positive :
    (MulOpposite.op upper) • ((MulOpposite.op lower) • second) = second := by
  rw [lower_second, upper_first]

/-- **The opposite original source order is zero.** For $G$, applying $E_{12}$
and then $E_{21}$ to $\eta_2$ gives zero.

Source: derived here.
-/
theorem opposite_source_zero :
    (MulOpposite.op lower) • ((MulOpposite.op upper) • second) = 0 := by
  rw [upper_second, smul_zero]

/-- **The actual abelian-group target has enough projectives.** The existing
integer-module equivalence transfers the native enough-projectives structure
of integer modules to the original additive-group category.

Source: derived here.
-/
theorem groupsEnoughProjectives : EnoughProjectives D :=
  ((forget₂ C D).asEquivalence.enoughProjectives_iff).mp inferInstance

attribute [local instance] groupsEnoughProjectives

/-- **The original Hom cokernel of the same projective cover.** For the constant
residue-matrix functor $G$, use the native Hom cokernel of the original cover of
$G(\ast)=k\oplus k$, with target $k$.

Source: derived here.
-/
abbrev H : AddCommGrpCat.{1} := G.coefficientProjectiveHomCokernel point target

/-- **The actual nonzero Hom-cokernel class.** For $G$ and its full matrix
coefficient ring, transport the original positive class $\eta_2$ through the
computed native projective Hom cokernel equivalence.

Source: derived here.
-/
def rawSecond : H := by
  letI := G.coefficientProjectiveHomCokernelModule θ point target
  exact (G.coefficientProjectiveHomCokernelLinearEquiv θ point target).symm second

/-- **The original Hom-cokernel class is genuinely nonzero.** Its native chart
returns the actual nonzero source class $\eta_2$ in $\operatorname{Ext}^1(k\oplus k,k)$.

Source: derived here.
-/
theorem rawSecond_ne_zero : rawSecond ≠ 0 := by
  letI := G.coefficientProjectiveHomCokernelModule θ point target
  intro h
  have he := congrArg (G.coefficientProjectiveHomCokernelLinearEquiv θ point target) h
  change (G.coefficientProjectiveHomCokernelLinearEquiv θ point target)
    ((G.coefficientProjectiveHomCokernelLinearEquiv θ point target).symm second) =
      (G.coefficientProjectiveHomCokernelLinearEquiv θ point target) 0 at he
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.map_zero] at he
  exact second_ne_zero he

/-- **The computed Hom cokernel retains the positive source-matrix order.** For
$G$, the original transported coefficient action of $E_{21}$ then $E_{12}$ fixes
the nonzero Hom-cokernel class corresponding to $\eta_2$.

Source: derived here.
-/
theorem ordered_Hom_cokernel_positive :
    letI := G.coefficientProjectiveHomCokernelModule θ point target
    (MulOpposite.op upper) • ((MulOpposite.op lower) • rawSecond) = rawSecond := by
  letI := G.coefficientProjectiveHomCokernelModule θ point target
  let e := G.coefficientProjectiveHomCokernelLinearEquiv θ point target
  apply e.injective
  rw [LinearEquiv.map_smul, LinearEquiv.map_smul]
  change (MulOpposite.op upper) • ((MulOpposite.op lower) •
    (e (e.symm second))) = e (e.symm second)
  rw [LinearEquiv.apply_symm_apply]
  exact ordered_source_positive

/-- **The opposite computed Hom-cokernel coefficient order is zero.** For $G$,
$E_{12}$ then $E_{21}$ kills the same nonzero original Hom-cokernel class.

Source: derived here.
-/
theorem opposite_Hom_cokernel_zero :
    letI := G.coefficientProjectiveHomCokernelModule θ point target
    (MulOpposite.op lower) • ((MulOpposite.op upper) • rawSecond) = 0 := by
  letI := G.coefficientProjectiveHomCokernelModule θ point target
  let e := G.coefficientProjectiveHomCokernelLinearEquiv θ point target
  apply e.injective
  rw [LinearEquiv.map_smul, LinearEquiv.map_smul, LinearEquiv.map_zero]
  change (MulOpposite.op lower) • ((MulOpposite.op upper) • (e (e.symm second))) = 0
  rw [LinearEquiv.apply_symm_apply]
  exact opposite_source_zero

end MathlibExtTest.NoncommutativeResidueHomCokernel
