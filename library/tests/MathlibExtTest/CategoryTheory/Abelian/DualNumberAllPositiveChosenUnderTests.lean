/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.AllPositiveBoundaryModelRepresentatives
public import MathlibExt.CategoryTheory.Abelian.Ext.ChosenUnderCoefficientBoundary
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import MathlibExtTest.CategoryTheory.Abelian.DualNumberAllPositiveNativeExtLoss

/-!
# Genuine all-positive dual-number classes in actual chosen-under boundary models

The native dual-number positive classes are nonzero in every degree and are
killed by exact faithful nonfull scalar restriction. Original projective and
actual native chosen-under injective models earn both degree-lowering boundary
representatives. Their mapped formulas and target chosen-under comparison give
an explicit zero representative without assuming a whole Ext-group isomorphism.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.DualNumberAllPositiveChosenUnderTests

open MathlibExtTest.DualNumberNativeScalarRestrictionSequence
open MathlibExtTest.DualNumberAllPositiveNativeExtLoss
open CategoryTheory.Abelian

private instance : Projective P := by infer_instance
private instance : scalarRestriction.Additive := by infer_instance
private instance : PreservesFiniteLimits scalarRestriction := by infer_instance
private instance : PreservesFiniteColimits scalarRestriction := by infer_instance

/-- **Every positive dual-number class has actual projective and native chosen-under
representatives.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, free $P=R$,
actual short exact $S=(M\to^{(0,-)}P\to^{\mathrm{fst}}M)$, and native exact
faithful nonfull $F=\operatorname{restrictScalars}(k\to R)$.
For $n\in\mathbb N$, define $e_0=[S]$, $e_{n+1}=[S];e_n$.
The actual $e_n\in\operatorname{Ext}^{n+1}_R(M,M)$ is nonzero.
With native $i_M:M\to I_M$ and $Q_M=\operatorname{coker}(i_M)$, there are
$\alpha\in\operatorname{Ext}^n_R(M,M)$, $\beta\in\operatorname{Ext}^n_R(M,Q_M)$
and the earned actual short-exact witness $h_M$ with
$[S];\alpha=e_n=\beta;[h_M]$ and
$[F(S)];\operatorname{Ext}(F)(\alpha)=0=
\operatorname{Ext}(F)(\beta);[F(h_M)]$.
The native original middle models earn the representatives and the actual
positive-class scalar-restriction result earns both zero readouts. No desired
class, mapped model property or comparison isomorphism is assumed.

Source: derived here. -/
lemma every_positive_class_actual_two_model_zero_readouts (n : ℕ) :
    positiveClass n ≠ 0 ∧
      ∃ hM : (ShortComplex.cokernelSequence (Injective.ι M)).ShortExact,
        ∃ α : Ext.{0} M M n, ∃ β : Ext.{0} M (cokernel (Injective.ι M)) n,
          originalSequence_shortExact.extClass.comp α (Nat.add_comm 1 n) = positiveClass n ∧
          β.comp hM.extClass rfl = positiveClass n ∧
          (originalSequence_shortExact.map_of_exact scalarRestriction).extClass.comp
            (α.mapExactFunctor scalarRestriction) (Nat.add_comm 1 n) = 0 ∧
          (β.mapExactFunctor scalarRestriction).comp
            (hM.map_of_exact scalarRestriction).extClass rfl = 0 := by
  have hM : (ShortComplex.cokernelSequence (Injective.ι M)).ShortExact :=
    ShortComplex.ShortExact.mk' (ShortComplex.cokernelSequence_exact _)
      (by infer_instance) (by infer_instance)
  haveI : Injective (ShortComplex.cokernelSequence (Injective.ι M)).X₂ := by infer_instance
  obtain ⟨α, β, hα, hβ, hFα, hFβ⟩ :=
    ShortComplex.ShortExact.exists_all_positive_boundary_model_representatives_with_coefficient
      originalSequence_shortExact hM scalarRestriction n (positiveClass n)
  refine ⟨positiveClass_ne_zero n, hM, α, β, hα, hβ, ?_, ?_⟩
  · exact hFα.symm.trans (scalarRestriction_positiveClass_zero n)
  · exact hFβ.symm.trans (scalarRestriction_positiveClass_zero n)

end MathlibExtTest.DualNumberAllPositiveChosenUnderTests
