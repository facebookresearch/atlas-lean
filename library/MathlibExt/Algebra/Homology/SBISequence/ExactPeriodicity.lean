/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.SBISequence.Periodicity

/-!
# Periodicity across vanishing ranges of ordinary homology

Exact SBI diagrams give monicity and epicity of each periodicity arrow from the
adjacent ordinary homology groups. Finite vanishing ranges give iterated periodicity
isomorphisms. Every zero-preserving coefficient functor retains these earned
isomorphisms, independently of preservation of exactness.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v uD vD

namespace CategoryTheory.NatSBIDiagram

open CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Abelian C]
  (X : NatSBIDiagram (A := C)) (hX : X.Exact)

include hX

/-- Vanishing ordinary homology in the upper degree makes the original S map monic. -/
lemma mono_S_of_isZero_H (n : ℕ) (h : IsZero (X.H (n + 2))) : Mono (X.S n) := by
  have hI : X.I (n + 2) = 0 := h.eq_of_src _ _
  exact (hX.exact_IS n).mono_g hI

/-- Vanishing ordinary homology in the middle degree makes the original S map epic. -/
lemma epi_S_of_isZero_H (n : ℕ) (h : IsZero (X.H (n + 1))) : Epi (X.S n) := by
  have hB : X.B n = 0 := h.eq_of_tgt _ _
  exact (hX.exact_SB n).epi_f hB

/-- The two adjacent vanishing groups make the original periodicity arrow invertible. -/
lemma isIso_S_of_isZero_H (n : ℕ)
    (h₁ : IsZero (X.H (n + 1))) (h₂ : IsZero (X.H (n + 2))) : IsIso (X.S n) := by
  letI : Mono (X.S n) := X.mono_S_of_isZero_H hX n h₂
  letI : Epi (X.S n) := X.epi_S_of_isZero_H hX n h₁
  exact isIso_of_mono_of_epi (X.S n)

/-- Every two-degree step in a vanishing interval is an original periodicity isomorphism. -/
lemma isIso_iteratedS_of_isZero_H (n k : ℕ)
    (h₁ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 1)))
    (h₂ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 2))) :
    IsIso (X.iteratedS n k) := by
  induction k with
  | zero =>
    change IsIso (𝟙 (X.HC n))
    infer_instance
  | succ k ih =>
    letI : IsIso (X.iteratedS n k) := ih
      (fun r hr => h₁ r (Nat.lt_trans hr (Nat.lt_succ_self k)))
      (fun r hr => h₂ r (Nat.lt_trans hr (Nat.lt_succ_self k)))
    letI : IsIso (X.S (evenDegree n k)) :=
      X.isIso_S_of_isZero_H hX (evenDegree n k)
        (h₁ k (Nat.lt_succ_self k)) (h₂ k (Nat.lt_succ_self k))
    change IsIso (X.S (evenDegree n k) ≫ X.iteratedS n k)
    infer_instance

/-- Exactness and the actual vanishing interval give an isomorphism with hom equal to iterated S. -/
def periodicityIso (n k : ℕ)
    (h₁ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 1)))
    (h₂ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 2))) :
    X.HC (evenDegree n k) ≅ X.HC n := by
  letI := X.isIso_iteratedS_of_isZero_H hX n k h₁ h₂
  exact asIso (X.iteratedS n k)

/-- The earned periodicity isomorphism retains the original iterated S map. -/
@[simp]
lemma periodicityIso_hom (n k : ℕ)
    (h₁ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 1)))
    (h₂ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 2))) :
    (X.periodicityIso hX n k h₁ h₂).hom = X.iteratedS n k := rfl

/-- The periodicity inverse cancels the actual original iterated map. -/
@[reassoc (attr := simp)]
lemma periodicityIso_hom_inv (n k : ℕ)
    (h₁ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 1)))
    (h₂ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 2))) :
    X.iteratedS n k ≫ (X.periodicityIso hX n k h₁ h₂).inv = 𝟙 _ :=
  (X.periodicityIso hX n k h₁ h₂).hom_inv_id

/-- The inverse periodicity map cancels with the original iterated map in the other order. -/
@[reassoc (attr := simp)]
lemma periodicityIso_inv_hom (n k : ℕ)
    (h₁ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 1)))
    (h₂ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 2))) :
    (X.periodicityIso hX n k h₁ h₂).inv ≫ X.iteratedS n k = 𝟙 _ :=
  (X.periodicityIso hX n k h₁ h₂).inv_hom_id

/-- Original SBI morphisms retain the earned periodicity square for independent vanishing data. -/
@[reassoc]
lemma periodicityIso_hom_naturality {Y : NatSBIDiagram (A := C)}
    (hY : Y.Exact) (f : X ⟶ Y) (n k : ℕ)
    (hX₁ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 1)))
    (hX₂ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 2)))
    (hY₁ : ∀ r, r < k → IsZero (Y.H (evenDegree n r + 1)))
    (hY₂ : ∀ r, r < k → IsZero (Y.H (evenDegree n r + 2))) :
    (X.periodicityIso hX n k hX₁ hX₂).hom ≫ f.hcMap n =
      f.hcMap (evenDegree n k) ≫ (Y.periodicityIso hY n k hY₁ hY₂).hom :=
  X.iteratedS_naturality f n k

/-- Vanishing above one cutoff gives the original periodicity isomorphism in every later degree. -/
def eventualPeriodicityIso (N : ℕ) (hH : ∀ m, N < m → IsZero (X.H m))
    (n k : ℕ) (hn : N ≤ n) : X.HC (evenDegree n k) ≅ X.HC n :=
  X.periodicityIso hX n k
    (fun r _ => hH _ (by rw [evenDegree_eq]; omega))
    (fun r _ => hH _ (by rw [evenDegree_eq]; omega))

/-- Eventual periodicity still has the original iterated S component. -/
@[simp]
lemma eventualPeriodicityIso_hom (N : ℕ) (hH : ∀ m, N < m → IsZero (X.H m))
    (n k : ℕ) (hn : N ≤ n) :
    (X.eventualPeriodicityIso hX N hH n k hn).hom = X.iteratedS n k := rfl

variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]
  (F : C ⥤ D) [F.PreservesZeroMorphisms]

/-- Coefficients preserve earned iterated periodicity without an exactness-preservation premise. -/
lemma isIso_mapCoefficientObj_iteratedS (n k : ℕ)
    (h₁ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 1)))
    (h₂ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 2))) :
    IsIso ((mapCoefficientObj F X).iteratedS n k) := by
  rw [X.mapCoefficientObj_iteratedS F n k]
  letI : IsIso (X.iteratedS n k) := X.isIso_iteratedS_of_isZero_H hX n k h₁ h₂
  exact F.map_isIso (X.iteratedS n k)

/-- Apply the coefficient functor to the earned original periodicity isomorphism. -/
def coefficientPeriodicityIso (n k : ℕ)
    (h₁ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 1)))
    (h₂ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 2))) :
    (mapCoefficientObj F X).HC (evenDegree n k) ≅ (mapCoefficientObj F X).HC n :=
  F.mapIso (X.periodicityIso hX n k h₁ h₂)

/-- The coefficient isomorphism retains the iterated S of the mapped diagram. -/
@[simp]
lemma coefficientPeriodicityIso_hom (n k : ℕ)
    (h₁ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 1)))
    (h₂ : ∀ r, r < k → IsZero (X.H (evenDegree n r + 2))) :
    (X.coefficientPeriodicityIso hX F n k h₁ h₂).hom =
      (mapCoefficientObj F X).iteratedS n k := by
  change F.map (X.iteratedS n k) = (mapCoefficientObj F X).iteratedS n k
  exact (X.mapCoefficientObj_iteratedS F n k).symm

end CategoryTheory.NatSBIDiagram
