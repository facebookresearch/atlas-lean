/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalPrefixComplex

/-!
# Actual inclusion and nesting laws of total prefixes

The native component equations prove the inclusion, identity and composition
laws. A termwise left inverse proves each nested component monic; only the
already-constructed prefix map is used as a chain map.
-/

@[expose] public noncomputable section

namespace HomologicalComplex₂

open CategoryTheory CategoryTheory.Limits

variable {C : Type*} [Category* C] [Abelian C]
  {I₁ I₁₂ : Type*} {c₁ : ComplexShape I₁}
  (K : HomologicalComplex₂ C c₁ (ComplexShape.down ℤ))
  (c₁₂ : ComplexShape I₁₂)
  [TotalComplexShape c₁ (ComplexShape.down ℤ) c₁₂]
  [DecidableEq I₁₂] [K.HasTotal c₁₂]

lemma totalPrefixMap_inclusion (N M : ℤ) (hNM : N ≤ M) :
    K.totalPrefixMap c₁₂ N M hNM ≫ K.totalPrefixInclusion c₁₂ M =
      K.totalPrefixInclusion c₁₂ N := by
  apply HomologicalComplex.hom_ext
  intro n
  change K.totalPrefixTermMap c₁₂ N M n ≫ (K.totalPrefixInclusion c₁₂ M).f n =
    (K.totalPrefixInclusion c₁₂ N).f n
  exact K.totalPrefixTermMap_inclusion c₁₂ N M hNM n

lemma totalPrefixInclusion_mono (N : ℤ) : Mono (K.totalPrefixInclusion c₁₂ N) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  change Mono (image.ι (K.totalTermProjector c₁₂ (fun q : ℤ => q ≤ N) n))
  infer_instance

lemma totalPrefixMap_id (N : ℤ) : K.totalPrefixMap c₁₂ N N (le_refl N) = 𝟙 _ := by
  letI := K.totalPrefixInclusion_mono c₁₂ N
  apply (cancel_mono (K.totalPrefixInclusion c₁₂ N)).mp
  rw [K.totalPrefixMap_inclusion c₁₂ N N (le_refl N), Category.id_comp]

lemma totalPrefixMap_comp (N M L : ℤ) (hNM : N ≤ M) (hML : M ≤ L) :
    K.totalPrefixMap c₁₂ N M hNM ≫ K.totalPrefixMap c₁₂ M L hML =
      K.totalPrefixMap c₁₂ N L (hNM.trans hML) := by
  letI := K.totalPrefixInclusion_mono c₁₂ L
  apply (cancel_mono (K.totalPrefixInclusion c₁₂ L)).mp
  rw [Category.assoc, K.totalPrefixMap_inclusion c₁₂ M L hML,
    K.totalPrefixMap_inclusion c₁₂ N M hNM,
    K.totalPrefixMap_inclusion c₁₂ N L (hNM.trans hML)]

lemma totalPrefixTermMap_left_inverse (N M : ℤ) (hNM : N ≤ M) (n : I₁₂) :
    K.totalPrefixTermMap c₁₂ N M n ≫
        ((K.totalPrefixInclusion c₁₂ M).f n ≫ K.totalPrefixTermRetraction c₁₂ N n) =
      𝟙 ((K.totalPrefixComplex c₁₂ N).X n) := by
  rw [← Category.assoc, K.totalPrefixTermMap_inclusion c₁₂ N M hNM n,
    K.totalPrefixInclusion_retraction c₁₂ N n]

lemma totalPrefixTermMap_mono (N M : ℤ) (hNM : N ≤ M) (n : I₁₂) :
    Mono (K.totalPrefixTermMap c₁₂ N M n) := by
  constructor
  intro Z f g hfg
  have h := congrArg (fun u => u ≫
    ((K.totalPrefixInclusion c₁₂ M).f n ≫ K.totalPrefixTermRetraction c₁₂ N n)) hfg
  simpa only [Category.assoc, K.totalPrefixTermMap_left_inverse c₁₂ N M hNM n,
    Category.comp_id] using h

lemma totalPrefixMap_mono (N M : ℤ) (hNM : N ≤ M) :
    Mono (K.totalPrefixMap c₁₂ N M hNM) := by
  apply HomologicalComplex.mono_of_mono_f
  intro n
  exact K.totalPrefixTermMap_mono c₁₂ N M hNM n

end HomologicalComplex₂
