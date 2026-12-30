/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.CohomologicalCoupleDerivation
public import Mathlib.Algebra.Homology.SpectralSequence.Basic
public meta import Lean.Elab.Tactic.Omega

/-!
# The cohomological spectral sequence of the actual exact couple

Natural stages are constructed by the proved-source derivation. Their next
objects are the current native page homology objects. Reindexing by the
natural number r-r0 constructs the native SpectralSequence record. The
cohomological degree vector is then identified by integer arithmetic.
This constructs the spectral sequence, not an infinity/convergence witness.
-/

@[expose] public noncomputable section

namespace CategoryTheory.CohomologicalCouple

open CategoryTheory.Limits

universe uC vC

variable {C : Type uC} [Category.{vC} C] [Abelian C]

/-- Transport a homological complex along an equality of complex shapes. -/
noncomputable def castComplexShape {κ : Type*}
    {c c' : ComplexShape κ} (h : c = c') (K : HomologicalComplex C c) :
    HomologicalComplex C c' := h ▸ K

/-- Transporting the complex shape preserves the object in each degree. -/
lemma castComplexShape_X {κ : Type*}
    {c c' : ComplexShape κ} (h : c = c') (K : HomologicalComplex C c) (x : κ) :
    (castComplexShape h K).X x = K.X x := by
  cases h
  rfl

/-- Identify the homology of a transported complex with that of the original complex. -/
noncomputable def castComplexShapeHomologyIso {κ : Type*}
    {c c' : ComplexShape κ} (h : c = c') (K : HomologicalComplex C c) (x : κ) :
    (castComplexShape h K).homology x ≅ K.homology x := by
  cases h
  exact Iso.refl _

/-- Above the starting page, actual shape equalities relabel a native spectral sequence. -/
noncomputable def relabelSpectralSequenceShapes {κ : Type*}
    {c c' : ℤ → ComplexShape κ} {r₀ : ℤ}
    (E : SpectralSequence C c r₀) (h : ∀ r, r₀ ≤ r → c r = c' r) :
    SpectralSequence C c' r₀ where
  page r hr := castComplexShape (h r hr) (E.page r hr)
  iso r r' x hrr hr := by
    have hr' : r₀ ≤ r' := by omega
    exact castComplexShapeHomologyIso (h r hr) (E.page r hr) x ≪≫
      E.iso r r' x hrr hr ≪≫
      eqToIso ((castComplexShape_X (h r' hr') (E.page r' hr') x).symm)

/-- The actual natural stages construct every native page above r0. -/
noncomputable def Stage.spectralSequenceNatShape {κ : Type*} [AddCommGroup κ]
    {s a : κ} (S : Stage (C := C) s a) (r₀ : ℤ) :
    SpectralSequence C
      (fun r => ComplexShape.up' (degreeStep s a (r - r₀).toNat)) r₀ where
  page r hr := (S.iterate (r - r₀).toNat).page
  iso r r' x hrr hr := by
    have hn : (r' - r₀).toNat = (r - r₀).toNat + 1 := by omega
    exact S.iterateHomologyIso (r - r₀).toNat x ≪≫
      eqToIso ((congrArg (fun n => (S.iterate n).page.X x) hn).symm)

private lemma degreeStep_cohomological (n : ℕ) :
    degreeStep ((1 : ℤ), (-1 : ℤ)) ((1 : ℤ), (0 : ℤ)) n =
      ((n : ℤ) + 1, -(n : ℤ)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      change degreeStep ((1 : ℤ), (-1 : ℤ)) ((1 : ℤ), (0 : ℤ)) n +
          ((1 : ℤ), (-1 : ℤ)) =
        ((((n + 1 : ℕ) : ℤ) + 1), -((n + 1 : ℕ) : ℤ))
      rw [ih]
      apply Prod.ext
      · change ((n : ℤ) + 1) + 1 = ((n + 1 : ℕ) : ℤ) + 1
        omega
      · change -(n : ℤ) + (-1 : ℤ) = -((n + 1 : ℕ) : ℤ)
        omega

/-- The actual exact couple constructs the native cohomological spectral sequence. -/
noncomputable def Stage.cohomologicalSpectralSequence
    (S : Stage (C := C) ((1 : ℤ), (-1 : ℤ)) ((1 : ℤ), (0 : ℤ))) :
    CohomologicalSpectralSequence C 1 :=
  relabelSpectralSequenceShapes (S.spectralSequenceNatShape 1) (by
    intro r hr
    change ComplexShape.up'
        (degreeStep ((1 : ℤ), (-1 : ℤ)) ((1 : ℤ), (0 : ℤ)) (r - 1).toNat) =
      ComplexShape.up' (⟨r, 1 - r⟩ : ℤ × ℤ)
    apply congrArg ComplexShape.up'
    rw [degreeStep_cohomological]
    have hz : 0 ≤ r - 1 := by omega
    apply Prod.ext
    · change (((r - 1).toNat : ℤ) + 1) = r
      omega
    · change -((r - 1).toNat : ℤ) = 1 - r
      omega)

/-- The constructed second-page objects are the actual homology of the original page. -/
noncomputable def Stage.cohomologicalPageTwoIso
    (S : Stage (C := C) ((1 : ℤ), (-1 : ℤ)) ((1 : ℤ), (0 : ℤ)))
    (x : ℤ × ℤ) :
    ((S.cohomologicalSpectralSequence).page 2 (by omega)).X x ≅
      S.page.homology x :=
  eqToIso (by
    let n : ℕ := ((2 : ℤ) - 1).toNat
    let P := (S.iterate n).page
    have hn : n = 1 := rfl
    have h₂ : ComplexShape.up'
        (degreeStep ((1 : ℤ), (-1 : ℤ)) ((1 : ℤ), (0 : ℤ)) n) =
        ComplexShape.up' ((2, 1 - 2) : ℤ × ℤ) :=
      Eq.trans (congrArg (fun m : ℕ => ComplexShape.up'
        (degreeStep ((1 : ℤ), (-1 : ℤ)) ((1 : ℤ), (0 : ℤ)) m)) hn)
        (congrArg ComplexShape.up' (degreeStep_cohomological 1))
    unfold Stage.cohomologicalSpectralSequence
    change (castComplexShape h₂ P).X x = S.page.homology x
    have hP : (S.iterate 1).page.X x = S.page.homology x :=
      Eq.trans ((S.iterate 1).page_X x) (S.iterate_succ_E 0 x)
    exact Eq.trans (castComplexShape_X h₂ P x)
      (Eq.trans (congrArg (fun m : ℕ => (S.iterate m).page.X x) hn) hP))

end CategoryTheory.CohomologicalCouple
