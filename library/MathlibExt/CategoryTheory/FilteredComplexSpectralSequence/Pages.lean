/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.FilteredComplexSpectralSequence.Graded

/-!
# Bigraded pages

For an integer-indexed chain complex of modules over a ring with an increasing integer-indexed
filtration by subcomplexes, page zero has the associated graded complexes as columns. On later
pages the differential on quotients lowers filtration by `r` and total degree by one.
-/

@[expose] public noncomputable section

namespace MathlibExt.CategoryTheory.FilteredComplexesWanted.Construction

open _root_.CategoryTheory

universe u v

variable {R : Type u} [Ring R] {C : ChainComplex (ModuleCat.{v} R) ℤ} (F : Filtration C ℤ)

/-- Shape of the homological differential in bidegree coordinates. -/
abbrev shape (r : ℤ) := ComplexShape.up' ((-r, r - 1) : ℤ × ℤ)

/-- Total chain degree of a bidegree. -/
abbrev total (i : ℤ × ℤ) := i.1 + i.2

/-- The first coordinate decreases by the page index along a differential. -/
lemma step_p {r : ℤ} {i j : ℤ × ℤ} (h : (shape r).Rel i j) : j.1 = i.1 - r := by
  obtain rfl := h
  exact (sub_eq_add_neg ..).symm

/-- The total degree decreases by one along a differential. -/
lemma step_n {r : ℤ} {i j : ℤ × ℤ} (h : (shape r).Rel i j) : total j = total i - 1 := by
  obtain rfl := h
  change (i.1 + -r) + (i.2 + (r - 1)) = i.1 + i.2 - 1
  omega

/-- The stated target of the page differential is adjacent for the bigraded complex shape. -/
lemma step_rel (r p q : ℤ) : (shape r).Rel (p, q) (p - r, q + r - 1) := by
  apply Prod.ext <;> dsimp <;> omega

/-- The column differential, extended by zero between distinct columns. -/
def zeroD (i j : ℤ × ℤ) :
    (gradedComplex F i.1).X (total i) ⟶ (gradedComplex F j.1).X (total j) :=
  if h : i.1 = j.1 then (gradedComplex F i.1).d _ _ ≫
    eqToHom (congrArg (fun p => (gradedComplex F p).X (total j)) h) else 0

/-- The graded complexes arranged in columns, with their own differentials. -/
def zeroPage : HomologicalComplex (ModuleCat.{v} R) (shape 0) where
  X i := (gradedComplex F i.1).X (total i)
  d := zeroD F
  shape := by
    rintro ⟨p, q⟩ ⟨t, s⟩ h
    by_cases hp : p = t
    · subst t
      simp only [zeroD, dite_true, eqToHom_refl, Category.comp_id]
      apply HomologicalComplex.shape
      intro hn
      apply h
      change p + s + 1 = p + q at hn
      apply Prod.ext <;> dsimp <;> omega
    · simp [zeroD, hp]
  d_comp_d' := by
    rintro ⟨p, q⟩ ⟨t, s⟩ ⟨u, v⟩ h₁ h₂
    have ht : t = p := by simpa using step_p h₁
    have hu : u = t := by simpa using step_p h₂
    subst t u
    simp [zeroD]

/-- Within a column the zeroth differential is the actual graded differential. -/
lemma zeroPage_d (p q q' : ℤ) :
    (zeroPage F).d (p, q) (p, q') = (gradedComplex F p).d (p + q) (p + q') := by
  simp [zeroPage, zeroD]

/-- The complex of page quotients with differential induced by the ambient boundary. -/
def quotientPage (r : ℤ) : HomologicalComplex (ModuleCat.{v} R) (shape r) where
  X i := ModuleCat.of R (Q F r i.1 (total i))
  d i j := if h : (shape r).Rel i j then
    ModuleCat.ofHom (quotientD F r _ _ _ _ (step_p h) (step_n h)) else 0
  shape i j h := dite_eq_right h
  d_comp_d' i j k hij hjk := by
    rw [dite_eq_left hij, dite_eq_left hjk]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro a
    obtain ⟨x, rfl⟩ := (pageRelations F r _ _).mkQ_surjective a
    change cl F r _ _ (boundary F r _ _ _ _ _ _ (boundary F r _ _ _ _ _ _ x)) = 0
    rw [← (cl F r k.1 (total k)).map_zero]
    apply congrArg
    exact Subtype.ext (C.d_comp_d_apply _ _ _ _)

/-- Choose the actual graded column at zero, and quotient modules thereafter. -/
def page : (r : ℤ) → HomologicalComplex (ModuleCat.{v} R) (shape r)
  | .ofNat 0 => zeroPage F
  | .ofNat (n + 1) => quotientPage F (.ofNat (n + 1))
  | .negSucc n => quotientPage F (.negSucc n)

/-- Objectwise coordinates on each bigraded page. -/
def pageEquiv : (r : ℤ) → (i : ℤ × ℤ) → Q F r i.1 (total i) ≃ₗ[R] (page F r).X i
  | .ofNat 0, i => gradedEquiv F _ (total i)
  | .ofNat (_ + 1), _ => LinearEquiv.refl R _
  | .negSucc _, _ => LinearEquiv.refl R _

private lemma quotientPage_d {r : ℤ} {i j : ℤ × ℤ} (h : (shape r).Rel i j) :
    (quotientPage F r).d i j = ModuleCat.ofHom (quotientD F r _ _ _ _ (step_p h) (step_n h)) :=
  dite_eq_left h

/-- The page coordinates intertwine the actual and quotient differentials. -/
lemma pageEquiv_comm {r : ℤ} {i j : ℤ × ℤ} (h : (shape r).Rel i j) (a : Q F r i.1 (total i)) :
    (page F r).d i j (pageEquiv F r i a) =
      pageEquiv F r j (quotientD F r _ _ _ _ (step_p h) (step_n h) a) := by
  match r with
  | .ofNat 0 =>
    obtain ⟨p, q⟩ := i
    obtain ⟨t, s⟩ := j
    have ht : t = p := by simpa using step_p h
    subst t
    change (zeroPage F).d (p, q) (p, s) (gradedEquiv F p _ a) = _
    rw [zeroPage_d]
    exact gradedEquiv_comm F (step_n h) a
  | .ofNat (_ + 1) | .negSucc _ =>
    exact congrArg (fun f => ModuleCat.Hom.hom f a) (quotientPage_d F h)

/-- The bigraded coordinates used to compute the transition isomorphisms. -/
def pageCoordinates (r : ℤ) : Coordinates F r (page F r) where
  p := Prod.fst
  n := total
  e := pageEquiv F r
  prev i := by
    have h : (shape r).Rel (i - (-r, r - 1)) i := sub_add_cancel ..
    rwa [(shape r).prev_eq' h]
  next i := by
    have h : (shape r).Rel i (i + (-r, r - 1)) := rfl
    rwa [(shape r).next_eq' h]
  hp := step_p
  hn := step_n
  comm := pageEquiv_comm F

/-- Assemble the page complexes and the representative-preserving transitions. -/
def sequence : SpectralSequence (ModuleCat.{v} R) shape 0 where
  page r _ := page F r
  iso r _ i h _ := by
    subst_vars
    exact (pageCoordinates F r).successor i ≪≫ (pageEquiv F (r + 1) i).toModuleIso

end MathlibExt.CategoryTheory.FilteredComplexesWanted.Construction
