/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Homology.HomotopyCofiber
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Tactic

/-! The homotopy cofiber lies in a degreewise split short exact sequence of chain complexes. -/

@[expose] public noncomputable section

open CategoryTheory Limits HomologicalComplex

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]

private lemma cofiber_down_rel (i : ℤ) :
    (ComplexShape.down ℤ).Rel i (i - 1) := by
  simp only [ComplexShape.down_Rel]
  omega

noncomputable def cofiberShift (F : ChainComplex C ℤ) : ChainComplex C ℤ where
  X i := F.X (i - 1)
  d i j := -F.d (i - 1) (j - 1)
  shape i j hij := by
    have hshift : ¬ (ComplexShape.down ℤ).Rel (i - 1) (j - 1) := by
      intro h
      apply hij
      simp only [ComplexShape.down_Rel] at h ⊢
      omega
    rw [F.shape (i - 1) (j - 1) hshift, neg_zero]
  d_comp_d' i j k := by
    intros
    simp only [Preadditive.neg_comp, Preadditive.comp_neg, neg_neg, F.d_comp_d]

variable {F G : ChainComplex C ℤ} (φ : F ⟶ G)

/-- The right inclusion is the homotopy-cofiber chain map. -/
noncomputable abbrev cofiberInr : G ⟶ homotopyCofiber φ := homotopyCofiber.inr φ

noncomputable def cofiberProjection : homotopyCofiber φ ⟶ cofiberShift F :=
  ChainComplex.ofHom
    (fun i => homotopyCofiber.fstX φ i (i - 1) (by exact cofiber_down_rel i)) (by
      intro i
      have h₁ : (ComplexShape.down ℤ).Rel (i + 1) i := by
        simpa only [show i + 1 - 1 = i by omega] using cofiber_down_rel (i + 1)
      have h₂ : (ComplexShape.down ℤ).Rel i (i - 1) := cofiber_down_rel i
      change homotopyCofiber.fstX φ (i + 1) (i + 1 - 1) (cofiber_down_rel (i + 1)) ≫
          (-F.d (i + 1 - 1) (i - 1)) =
        (homotopyCofiber φ).d (i + 1) i ≫
          homotopyCofiber.fstX φ i (i - 1) (cofiber_down_rel i)
      simpa only [show i + 1 - 1 = i by omega, Preadditive.comp_neg,
        Preadditive.neg_comp] using
        (homotopyCofiber.d_fstX φ (i + 1) i (i - 1) h₁ h₂).symm)

lemma cofiberInr_projection : cofiberInr φ ≫ cofiberProjection φ = 0 := by
  dsimp only [cofiberInr, cofiberProjection, ChainComplex.ofHom]
  apply HomologicalComplex.hom_ext
  intro i
  change homotopyCofiber.inrX φ i ≫
    homotopyCofiber.fstX φ i (i - 1) (cofiber_down_rel i) = 0
  exact homotopyCofiber.inrX_fstX φ i (i - 1) (cofiber_down_rel i)

noncomputable def cofiberSequence : ShortComplex (ChainComplex C ℤ) :=
  ShortComplex.mk (cofiberInr φ) (cofiberProjection φ) (cofiberInr_projection φ)

noncomputable def cofiberSequence_termSplitting (i : ℤ) :
    ((cofiberSequence φ).map
      (HomologicalComplex.eval C (ComplexShape.down ℤ) i)).Splitting where
  r := homotopyCofiber.sndX φ i
  s := homotopyCofiber.inlX φ (i - 1) i (by exact cofiber_down_rel i)
  f_r := by
    dsimp only [cofiberSequence, cofiberInr, cofiberProjection, ChainComplex.ofHom,
      cofiberShift, ShortComplex.map, ShortComplex.mk, HomologicalComplex.eval]
    change homotopyCofiber.inrX φ i ≫ homotopyCofiber.sndX φ i = 𝟙 _
    exact homotopyCofiber.inrX_sndX φ i
  s_g := by
    dsimp only [cofiberSequence, cofiberInr, cofiberProjection, ChainComplex.ofHom,
      cofiberShift, ShortComplex.map, ShortComplex.mk, HomologicalComplex.eval]
    change homotopyCofiber.inlX φ (i - 1) i (cofiber_down_rel i) ≫
      homotopyCofiber.fstX φ i (i - 1) (cofiber_down_rel i) = 𝟙 _
    exact homotopyCofiber.inlX_fstX φ (i - 1) i (cofiber_down_rel i)
  id := by
    dsimp only [cofiberSequence, cofiberInr, cofiberProjection, ChainComplex.ofHom,
      cofiberShift, ShortComplex.map, ShortComplex.mk, HomologicalComplex.eval]
    change homotopyCofiber.sndX φ i ≫ homotopyCofiber.inrX φ i +
      homotopyCofiber.fstX φ i (i - 1) (cofiber_down_rel i) ≫
        homotopyCofiber.inlX φ (i - 1) i (cofiber_down_rel i) = 𝟙 _
    apply homotopyCofiber.ext_from_X φ (i - 1) i (cofiber_down_rel i)
    · simp only [Preadditive.comp_add, ← Category.assoc,
        homotopyCofiber.inlX_sndX, homotopyCofiber.inlX_fstX,
        Limits.zero_comp, Category.id_comp, Category.comp_id, zero_add]
    · simp only [Preadditive.comp_add, ← Category.assoc,
        homotopyCofiber.inrX_sndX, homotopyCofiber.inrX_fstX,
        Limits.zero_comp, Category.id_comp, Category.comp_id, add_zero]

lemma cofiberSequence_shortExact : (cofiberSequence φ).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro i
  exact (cofiberSequence_termSplitting φ i).shortExact

end HomologicalComplex
