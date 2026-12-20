/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Abelian.ProjectivePresentation.StableKernel.SplitCharts

/-!
# Constructed stable kernel comparisons

The common pullback has two actual kernel-plus-projective charts. Reversing
the pullback exchanges the original presentations, so the second chart
uses the first kernel and the second projective object. Composing the two
native split charts constructs the Schanuel comparison. Its projective and
relation components retain the original chosen lifts.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Limits

universe u v

namespace CategoryTheory.ProjectivePresentation.StableKernel

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X : C} (P Q : ProjectivePresentation X)
  (s : P.p ⟶ Q.p) (hs : s ≫ Q.f = P.f)
  (t : Q.p ⟶ P.p) (ht : t ≫ P.f = Q.f)

/-- Reversing the actual pullback gives the first-kernel/second-projective chart. -/
def reversePullbackChart : pullbackObject P Q ≅ kernel P.f ⊞ Q.p :=
  pullbackSymmetry P.f Q.f ≪≫ pullbackChart Q P t ht

/-- The two constructed charts give the original stable kernel comparison. -/
def stableKernelIso : kernel P.f ⊞ Q.p ≅ kernel Q.f ⊞ P.p :=
  (reversePullbackChart P Q t ht).symm ≪≫ pullbackChart P Q s hs

/-- The comparison intertwines the two actual common-pullback charts. -/
@[reassoc (attr := simp)] lemma reverseChart_stableKernelIso_hom :
    (reversePullbackChart P Q t ht).hom ≫ (stableKernelIso P Q s hs t ht).hom =
      (pullbackChart P Q s hs).hom := by
  change (reversePullbackChart P Q t ht).hom ≫
    (reversePullbackChart P Q t ht).inv ≫ (pullbackChart P Q s hs).hom = _
  exact Iso.hom_inv_id_assoc _ _

/-- The inverse comparison retains the opposite actual chart equation. -/
@[reassoc (attr := simp)] lemma chart_stableKernelIso_inv :
    (pullbackChart P Q s hs).hom ≫ (stableKernelIso P Q s hs t ht).inv =
      (reversePullbackChart P Q t ht).hom := by
  change (pullbackChart P Q s hs).hom ≫ (pullbackChart P Q s hs).inv ≫
    (reversePullbackChart P Q t ht).hom = _
  exact Iso.hom_inv_id_assoc _ _

/-- The reversed chart retains the original second pullback projection. -/
@[reassoc (attr := simp)] lemma reversePullbackChart_hom_snd :
    (reversePullbackChart P Q t ht).hom ≫ biprod.snd = pullback.snd P.f Q.f := by
  simp only [reversePullbackChart, Iso.trans_hom, Category.assoc,
    pullbackChart_hom_snd, pullbackSymmetry_hom_comp_fst]

/-- Its inverse first projection is the original first-kernel inclusion plus the chosen lift. -/
@[reassoc (attr := simp)] lemma reversePullbackChart_inv_fst :
    (reversePullbackChart P Q t ht).inv ≫ pullback.fst P.f Q.f =
      biprod.desc (kernel.ι P.f) t := by
  simp only [reversePullbackChart, Iso.trans_inv, Category.assoc,
    pullbackSymmetry_inv_comp_fst, pullbackChart_inv_snd]

/-- The inverse reversed chart retains the original second projective coordinate. -/
@[reassoc (attr := simp)] lemma reversePullbackChart_inv_snd :
    (reversePullbackChart P Q t ht).inv ≫ pullback.snd P.f Q.f = biprod.snd := by
  simp only [reversePullbackChart, Iso.trans_inv, Category.assoc,
    pullbackSymmetry_inv_comp_snd, pullbackChart_inv_fst]

/-- The stable comparison's projective coordinate is the actual first kernel and chosen lift. -/
@[reassoc] lemma stableKernelIso_hom_snd :
    (stableKernelIso P Q s hs t ht).hom ≫ biprod.snd =
      biprod.desc (kernel.ι P.f) t := by
  simp only [stableKernelIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    pullbackChart_hom_snd, reversePullbackChart_inv_fst]

/-- The stable comparison's relation component has its original kernel-inclusion formula. -/
@[reassoc] lemma stableKernelIso_hom_fst_inclusion :
    (stableKernelIso P Q s hs t ht).hom ≫ biprod.fst ≫ kernel.ι Q.f =
      biprod.snd - biprod.desc (kernel.ι P.f) t ≫ s := by
  simp only [stableKernelIso, Iso.trans_hom, Iso.symm_hom, Category.assoc,
    pullbackChart_hom_fst_inclusion, Preadditive.comp_sub,
    reversePullbackChart_inv_fst, reversePullbackChart_inv_fst_assoc,
    reversePullbackChart_inv_snd]

/-- Native projective lifts instantiate the stable kernel isomorphism
without a comparison premise. -/
def canonicalStableKernelIso : kernel P.f ⊞ Q.p ≅ kernel Q.f ⊞ P.p :=
  stableKernelIso P Q (canonicalPullbackLift P Q) (canonicalPullbackLift_comp P Q)
    (canonicalPullbackLift Q P) (canonicalPullbackLift_comp Q P)

end CategoryTheory.ProjectivePresentation.StableKernel
