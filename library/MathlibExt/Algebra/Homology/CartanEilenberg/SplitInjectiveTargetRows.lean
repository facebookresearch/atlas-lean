/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CartanEilenberg.SplitInjectiveEmbedding
public import MathlibExt.Algebra.Homology.HomologicalComplex.SplitHomology

/-!
# Injectivity of the chosen split target's boundaries and homology

The first and last summands give generalized inverses for the native
differentials. The splitting makes homology a retract of the corresponding
term. Factoring a differential through its boundary gives another retract
of that term.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

universe u v

namespace CochainComplex.SplitInjectiveEmbedding

variable {C : Type u} [Category.{v} C] [Abelian C] [EnoughInjectives C]
variable (K : CochainComplex C ℤ)

private def reverseStep (q : ℤ) : (target K).X (q + 1) ⟶ (target K).X q :=
  biprod.fst ≫ biprod.inr ≫ biprod.inr

private def reverseComponent (i j : ℤ) : (target K).X i ⟶ (target K).X j :=
  if h : j + 1 = i then eqToHom (congrArg (target K).X h.symm) ≫ reverseStep K j else 0

private theorem reverseComponent_succ (q : ℤ) :
    reverseComponent K (q + 1) q = reverseStep K q := by
  simp only [reverseComponent, dite_eq_left rfl, eqToHom_refl, Category.id_comp]

/-- The native differentials of the target have generalized inverses. -/
@[no_expose]
def targetSplitting : Splitting (target K) where
  hom := reverseComponent K
  zero i j h := by
    change ¬ j + 1 = i at h
    simp only [reverseComponent, dite_eq_right h]
  d_h_d i j := by
    by_cases h : (ComplexShape.up ℤ).Rel i j
    · change i + 1 = j at h
      subst j
      rw [reverseComponent_succ, target_d_succ]
      let projection : term K i ⟶ boundaryTarget K (i + 1) := lastProjection K i
      let inclusion : boundaryTarget K (i + 1) ⟶ term K (i + 1) := biprod.inl
      let reverse : term K (i + 1) ⟶ term K i :=
        (biprod.fst : term K (i + 1) ⟶ boundaryTarget K (i + 1)) ≫
          (biprod.inr : boundaryTarget K (i + 1) ⟶
            homologyTarget K i ⊞ boundaryTarget K (i + 1)) ≫
          (biprod.inr : homologyTarget K i ⊞ boundaryTarget K (i + 1) ⟶ term K i)
      have hSplit : (projection ≫ inclusion) ≫ reverse ≫ (projection ≫ inclusion) =
          projection ≫ inclusion := by
        simp only [projection, inclusion, reverse, lastProjection, Category.assoc,
          biprod.inl_fst_assoc, biprod.inr_snd_assoc]
      exact hSplit
    · rw [(target K).shape i j h, zero_comp]

/-- The actual boundary of the chosen target is a retract of its term. -/
theorem target_boundary_injective (q : ℤ) : Injective (boundary (target K) q) := by
  let p : ℤ := q - 1
  have hp : p + 1 = q := sub_add_cancel q 1
  let J := target K
  let e := boundaryπ J p
  let m := boundaryι J (p + 1)
  let r := (targetSplitting K).hom (p + 1) p
  have hId : m ≫ r ≫ e = 𝟙 (boundary J (p + 1)) := by
    apply (cancel_epi e).1
    apply (cancel_mono m).1
    have hd := (targetSplitting K).d_h_d p (p + 1)
    rw [← boundaryπ_ι J p] at hd
    simpa only [e, m, r, Category.assoc, Category.comp_id, Category.id_comp] using hd
  let retract : Retract (boundary J (p + 1)) (J.X (p + 1)) := ⟨m, r ≫ e, hId⟩
  have hInjective : Injective (boundary J (p + 1)) := retract.injective
  simpa only [hp] using hInjective

/-- The native homology of the chosen target is a retract of its term. -/
theorem target_homology_injective (q : ℤ) : Injective ((target K).homology q) := by
  let J := target K
  let s := targetSplitting K
  have hId : s.homologyInclusion.f q ≫ s.homologyProjection.f q = 𝟙 (J.homology q) :=
    HomologicalComplex.congr_hom (s.homologyInclusion_homologyProjection) q
  let retract : Retract (J.homology q) (J.X q) :=
    ⟨s.homologyInclusion.f q, s.homologyProjection.f q, hId⟩
  exact retract.injective

end CochainComplex.SplitInjectiveEmbedding
