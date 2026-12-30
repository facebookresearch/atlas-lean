/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalPredicateRetract
public meta import Lean.Elab.Tactic.Omega

/-!
# Actual resolution-coordinate prefixes of a supplied total

The predicate q≤N is closed under the downward resolution differential.
Its image retraction constructs a genuine prefix complex and inclusion.
Nested projectors supply component maps between prefixes; their inclusion
characteristic and the native chain-map equations prove commutation.
The retractions used here remain termwise maps.
-/

@[expose] public noncomputable section

namespace HomologicalComplex₂

open CategoryTheory CategoryTheory.Limits

lemma down_prefix_closed (N : ℤ) :
    ∀ i j : ℤ, (ComplexShape.down ℤ).Rel i j → i ≤ N → j ≤ N := by
  intro i j hij hi
  change j + 1 = i at hij
  omega

variable {C : Type*} [Category* C] [Abelian C]
  {I₁ I₁₂ : Type*} {c₁ : ComplexShape I₁}
  (K : HomologicalComplex₂ C c₁ (ComplexShape.down ℤ))
  (c₁₂ : ComplexShape I₁₂)
  [TotalComplexShape c₁ (ComplexShape.down ℤ) c₁₂]
  [DecidableEq I₁₂] [K.HasTotal c₁₂]

noncomputable def totalPrefixRetract (N : ℤ) :
    HomologicalComplex.StableTermwiseRetract (K.total c₁₂) :=
  K.totalPredicateRetract c₁₂ (fun q : ℤ => q ≤ N) (down_prefix_closed N)

noncomputable def totalPrefixComplex (N : ℤ) : HomologicalComplex C c₁₂ :=
  (K.totalPrefixRetract c₁₂ N).complex

noncomputable def totalPrefixInclusion (N : ℤ) :
    K.totalPrefixComplex c₁₂ N ⟶ K.total c₁₂ :=
  (K.totalPrefixRetract c₁₂ N).inclusion

@[simp]
lemma totalPrefixComplex_X (N : ℤ) (n : I₁₂) :
    (K.totalPrefixComplex c₁₂ N).X n =
      image (K.totalTermProjector c₁₂ (fun q : ℤ => q ≤ N) n) := rfl

@[simp]
lemma totalPrefixInclusion_f (N : ℤ) (n : I₁₂) :
    (K.totalPrefixInclusion c₁₂ N).f n =
      image.ι (K.totalTermProjector c₁₂ (fun q : ℤ => q ≤ N) n) := rfl

noncomputable def totalPrefixTermRetraction (N : ℤ) (n : I₁₂) :
    (K.total c₁₂).X n ⟶ (K.totalPrefixComplex c₁₂ N).X n :=
  factorThruImage (K.totalTermProjector c₁₂ (fun q : ℤ => q ≤ N) n)

lemma totalPrefixRetraction_inclusion (N : ℤ) (n : I₁₂) :
    K.totalPrefixTermRetraction c₁₂ N n ≫ (K.totalPrefixInclusion c₁₂ N).f n =
      K.totalTermProjector c₁₂ (fun q : ℤ => q ≤ N) n :=
  image_projection_inclusion _

lemma totalPrefixInclusion_retraction (N : ℤ) (n : I₁₂) :
    (K.totalPrefixInclusion c₁₂ N).f n ≫ K.totalPrefixTermRetraction c₁₂ N n =
      𝟙 ((K.totalPrefixComplex c₁₂ N).X n) :=
  image_inclusion_projection _ (K.totalTermProjector_idempotent c₁₂ _ n)

lemma totalPrefixInclusion_projector (N M : ℤ) (hNM : N ≤ M) (n : I₁₂) :
    (K.totalPrefixInclusion c₁₂ N).f n ≫
        K.totalTermProjector c₁₂ (fun q : ℤ => q ≤ M) n =
      (K.totalPrefixInclusion c₁₂ N).f n := by
  letI : Epi (K.totalPrefixTermRetraction c₁₂ N n) := by
    change Epi (factorThruImage (K.totalTermProjector c₁₂ (fun q : ℤ => q ≤ N) n))
    infer_instance
  apply (cancel_epi (K.totalPrefixTermRetraction c₁₂ N n)).mp
  simpa only [← Category.assoc, K.totalPrefixRetraction_inclusion c₁₂ N n] using
    K.totalTermProjector_comp_of_le c₁₂ (fun q : ℤ => q ≤ N)
      (fun q : ℤ => q ≤ M) (fun q hq => hq.trans hNM) n

noncomputable def totalPrefixTermMap (N M : ℤ) (n : I₁₂) :
    (K.totalPrefixComplex c₁₂ N).X n ⟶ (K.totalPrefixComplex c₁₂ M).X n :=
  (K.totalPrefixInclusion c₁₂ N).f n ≫ K.totalPrefixTermRetraction c₁₂ M n

lemma totalPrefixTermMap_inclusion (N M : ℤ) (hNM : N ≤ M) (n : I₁₂) :
    K.totalPrefixTermMap c₁₂ N M n ≫ (K.totalPrefixInclusion c₁₂ M).f n =
      (K.totalPrefixInclusion c₁₂ N).f n := by
  unfold totalPrefixTermMap
  rw [Category.assoc, K.totalPrefixRetraction_inclusion c₁₂ M n]
  exact K.totalPrefixInclusion_projector c₁₂ N M hNM n

/-- The actual component maps commute with the prefix differentials by monic inclusion. -/
noncomputable def totalPrefixMap (N M : ℤ) (hNM : N ≤ M) :
    K.totalPrefixComplex c₁₂ N ⟶ K.totalPrefixComplex c₁₂ M where
  f n := K.totalPrefixTermMap c₁₂ N M n
  comm' i j _ := by
    letI : Mono ((K.totalPrefixInclusion c₁₂ M).f j) := by
      change Mono (image.ι (K.totalTermProjector c₁₂ (fun q : ℤ => q ≤ M) j))
      infer_instance
    apply (cancel_mono ((K.totalPrefixInclusion c₁₂ M).f j)).mp
    calc
      _ = K.totalPrefixTermMap c₁₂ N M i ≫
          ((K.totalPrefixComplex c₁₂ M).d i j ≫ (K.totalPrefixInclusion c₁₂ M).f j) :=
        Category.assoc _ _ _
      _ = K.totalPrefixTermMap c₁₂ N M i ≫
          ((K.totalPrefixInclusion c₁₂ M).f i ≫ (K.total c₁₂).d i j) :=
        congrArg (fun f => K.totalPrefixTermMap c₁₂ N M i ≫ f)
          ((K.totalPrefixInclusion c₁₂ M).comm i j).symm
      _ = (K.totalPrefixTermMap c₁₂ N M i ≫ (K.totalPrefixInclusion c₁₂ M).f i) ≫
          (K.total c₁₂).d i j := (Category.assoc _ _ _).symm
      _ = (K.totalPrefixInclusion c₁₂ N).f i ≫ (K.total c₁₂).d i j :=
        congrArg (fun f => f ≫ (K.total c₁₂).d i j)
          (K.totalPrefixTermMap_inclusion c₁₂ N M hNM i)
      _ = (K.totalPrefixComplex c₁₂ N).d i j ≫ (K.totalPrefixInclusion c₁₂ N).f j :=
        (K.totalPrefixInclusion c₁₂ N).comm i j
      _ = (K.totalPrefixComplex c₁₂ N).d i j ≫
          (K.totalPrefixTermMap c₁₂ N M j ≫ (K.totalPrefixInclusion c₁₂ M).f j) :=
        congrArg (fun f => (K.totalPrefixComplex c₁₂ N).d i j ≫ f)
          (K.totalPrefixTermMap_inclusion c₁₂ N M hNM j).symm
      _ = ((K.totalPrefixComplex c₁₂ N).d i j ≫ K.totalPrefixTermMap c₁₂ N M j) ≫
          (K.totalPrefixInclusion c₁₂ M).f j := (Category.assoc _ _ _).symm

end HomologicalComplex₂
