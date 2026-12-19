/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.Ext.ProjectiveChosenUnderCoefficientReadout
public import MathlibExt.CategoryTheory.Abelian.Ext.RelativeCoefficientKernelRepresentatives
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import MathlibExtTest.CategoryTheory.Abelian.DualNumberFaithfulNativeExtClassLoss
public import Mathlib.Algebra.Category.ModuleCat.Projective

/-!
# A genuine nonfull scalar-restriction class in actual chosen-under models

The actual nonsplit dual-number self-extension supplies a nonzero original
class. Its exact faithful nonfull scalar restriction kills the class. The
new native two-model theorem earns an original projective representative and
an actual chosen-injective-under representative, followed by a target comparison
and a target-only lift. The original class is not replaced by an expected model
isomorphism or a vanishing input premise.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace MathlibExtTest.DualNumberChosenUnderCoefficientKernelTests

open MathlibExtTest.DualNumberNativeScalarRestrictionSequence
open MathlibExtTest.DualNumberFaithfulNativeExtClassLoss
open CategoryTheory.Abelian

private instance : scalarRestriction.Additive := by infer_instance
private instance : PreservesFiniteLimits scalarRestriction := by infer_instance
private instance : PreservesFiniteColimits scalarRestriction := by infer_instance
private instance : Projective P := by infer_instance

/-- **A nonzero dual-number class has actual projective and chosen-under coefficient
representatives.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, free $P=R$,
actual $S=(M\to^{(0,-)}P\to^{\mathrm{fst}}M)$, and native exact faithful
nonfull $F=\operatorname{restrictScalars}(k\to R)$.
Let $i_M:M\to I_M$, $i_{FM}:FM\to I_{FM}$ be native `Injective.ι`,
with actual cokernels $Q_M,Q_{FM}$ and projections $\pi_M,\pi_{FM}$.
The original $e=[S]\ne0$ has actual $f:M\to M$, $g:M\to Q_M$,
$v:F(I_M)\to I_{FM}$ and $q:F(Q_M)\to Q_{FM}$ satisfying
$[S];\operatorname{mk}_0(f)=e=\operatorname{mk}_0(g);[M\to I_M\to Q_M]$,
$F(i_M);v=i_{FM}$ and $F(\pi_M);q=v;\pi_{FM}$.
The concrete scalar-restriction result then gives
$\operatorname{mk}_0(F(g);q);[FM\to I_{FM}\to Q_{FM}]=0$.
Both chosen-under short exact sequences and all maps are earned; neither
mapped model projectivity/injectivity nor an expected Ext isomorphism is assumed.

Source: derived here. -/
lemma actual_nonzero_class_two_model_coefficient_readout :
    (originalSequence_shortExact.extClass : Ext.{0} M M 1) ≠ 0 ∧
      ∃ hM : (ShortComplex.cokernelSequence (Injective.ι M)).ShortExact,
        ∃ hFM : (ShortComplex.cokernelSequence
            (Injective.ι (scalarRestriction.obj M))).ShortExact,
          ∃ f : M ⟶ M, ∃ g : M ⟶ cokernel (Injective.ι M),
            ∃ v : scalarRestriction.obj (Injective.under M) ⟶
                Injective.under (scalarRestriction.obj M),
              ∃ q : scalarRestriction.obj (cokernel (Injective.ι M)) ⟶
                  cokernel (Injective.ι (scalarRestriction.obj M)),
                scalarRestriction.map (Injective.ι M) ≫ v =
                  Injective.ι (scalarRestriction.obj M) ∧
                scalarRestriction.map (cokernel.π (Injective.ι M)) ≫ q =
                  v ≫ cokernel.π (Injective.ι (scalarRestriction.obj M)) ∧
                originalSequence_shortExact.extClass.comp (Ext.mk₀ f) (add_zero 1) =
                  originalSequence_shortExact.extClass ∧
                (Ext.mk₀ g).comp hM.extClass (zero_add 1) =
                  originalSequence_shortExact.extClass ∧
                (Ext.mk₀ (scalarRestriction.map g ≫ q)).comp hFM.extClass (zero_add 1) = 0 := by
  obtain ⟨hM, hFM, f, g, v, q, hv, hq, hf, hg, he⟩ :=
    ShortComplex.ShortExact.exists_projective_chosen_under_coefficient_readout
      originalSequence_shortExact scalarRestriction
      (originalSequence_shortExact.extClass : Ext.{0} M M 1)
  refine ⟨original_extClass_ne_zero, hM, hFM, f, g, v, q, hv, hq, hf, hg, ?_⟩
  exact he.symm.trans scalarRestriction_extClass_zero

/-- **The genuine lost dual-number class has an earned target-only lift of an original
representative.**
Fix $k=\mathbb Z/2$, $R=k\ltimes k$, quotient $M=k$, free $P=R$,
actual $S=(M\to^{i=(0,-)}P\to^{\mathrm{fst}}M)$ and native exact faithful
nonfull $F=\operatorname{restrictScalars}(k\to R)$.
The nonzero original $e=[S]$ has an actual representative $f:M\to M$ and
an actual $k$-linear $u:F(P)\to F(M)$ with
$[S];\operatorname{mk}_0(f)=e$ and $F(i);u=F(f)$, while no original
$R$-linear $u_0:P\to M$ satisfies $i;u_0=f$.
The native coefficient-kernel criterion constructs $f,u$ from the concrete
vanishing of $\operatorname{Ext}(F)(e)$; the native original target-lift
criterion would force $e=0$ if $u_0$ existed. No failure of lift reflection
or fullness is supplied as a premise.

Source: derived here. -/
lemma actual_projective_representative_target_lift_without_original_lift :
    ∃ f : M ⟶ M,
      originalSequence_shortExact.extClass.comp (Ext.mk₀ f) (add_zero 1) =
        originalSequence_shortExact.extClass ∧
      (∃ u : scalarRestriction.obj P ⟶ scalarRestriction.obj M,
        scalarRestriction.map inclusion ≫ u = scalarRestriction.map f) ∧
      ¬ ∃ u₀ : P ⟶ M, inclusion ≫ u₀ = f := by
  obtain ⟨f, hf, u, hu⟩ :=
    (ShortComplex.ShortExact.coefficient_kernel_iff_projective_model_target_lift
      originalSequence_shortExact scalarRestriction
      (originalSequence_shortExact.extClass : Ext.{0} M M 1)).1
      scalarRestriction_extClass_zero
  refine ⟨f, hf, ⟨u, hu⟩, ?_⟩
  rintro ⟨u₀, hu₀⟩
  have hz : originalSequence_shortExact.extClass.comp (Ext.mk₀ f) (add_zero 1) = 0 := by
    have hlift : (Ext.mk₀ inclusion).comp (Ext.mk₀ u₀) (zero_add 0) = Ext.mk₀ f := by
      rw [Ext.mk₀_comp_mk₀, hu₀]
    have hzero := originalSequence_shortExact.extClass_comp
    have hc := congrArg (fun a : Ext M P 1 =>
      a.comp (Ext.mk₀ u₀) (add_zero 1)) hzero
    simpa only [Ext.comp_assoc_of_second_deg_zero, hlift, Ext.zero_comp] using hc
  exact original_extClass_ne_zero (hf.symm.trans hz)

end MathlibExtTest.DualNumberChosenUnderCoefficientKernelTests
