/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.Exact
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Projective.Basic

/-!
# Original cycle lifting detected by a separating projective family

For a short complex in an abelian category, exactness is equivalent to epimorphy of
the actual map to cycles. Projectivity lifts original cycles through this map.
A separating family reflects its epimorphy from these same lifts. This gives an
exactness criterion for indexed projective generators, including finite families,
without an assumed homology comparison or chosen resolution model.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.ShortComplex

universe u v uI

variable {C : Type u} [Category.{v} C] [Abelian C]
  {ι : Type uI} (P : ι → C)

private lemma epi_of_separating_family_lifts
    (hP : ObjectProperty.IsSeparating (.ofObj P)) {X Y : C} (e : X ⟶ Y)
    (hlift : ∀ j, ∀ q : P j ⟶ Y, ∃ p : P j ⟶ X, p ≫ e = q) : Epi e := by
  constructor
  intro Z f g h
  apply hP f g
  intro G hG q
  obtain ⟨j, rfl⟩ := (ObjectProperty.ofObj_iff P G).1 hG
  obtain ⟨p, hp⟩ := hlift j q
  calc
    q ≫ f = (p ≫ e) ≫ f := by rw [hp]
    _ = p ≫ (e ≫ f) := Category.assoc _ _ _
    _ = p ≫ (e ≫ g) := by rw [h]
    _ = (p ≫ e) ≫ g := (Category.assoc _ _ _).symm
    _ = q ≫ g := by rw [hp]

/-- **A separating projective family detects exactness by actual original cycle lifts.**
Fix abelian $C:\mathrm{Type}\,u$ with Hom world $v$, an indexed projective family
$P_j$ for $j\in I:\mathrm{Type}\,u_I$, and the native separating property of its
object range. For an original short complex $S=(S_1\xrightarrow{d}S_2\xrightarrow{e}S_3)$,
exactness is equivalent to: every $f:P_j\to S_2$ with $f;e=0$ has
$g:P_j\to S_1$ with $g;d=f$. The proof lifts through the actual map to cycles
and uses separation to reflect its epimorphy. Finite families are a special case.

Source: derived here. -/
lemma exact_iff_projective_family_cycle_lifts [∀ j, Projective (P j)]
    (hP : ObjectProperty.IsSeparating (.ofObj P)) (S : ShortComplex C) :
    S.Exact ↔ ∀ j, ∀ f : P j ⟶ S.X₂, f ≫ S.g = 0 →
      ∃ g : P j ⟶ S.X₁, g ≫ S.f = f := by
  constructor
  · intro hS j f hf
    letI : Epi S.toCycles := hS.epi_toCycles
    refine ⟨Projective.factorThru (S.liftCycles f hf) S.toCycles, ?_⟩
    have h := congrArg (fun q : P j ⟶ S.cycles => q ≫ S.iCycles)
      (Projective.factorThru_comp (S.liftCycles f hf) S.toCycles)
    simpa only [Category.assoc, S.toCycles_i, S.liftCycles_i] using h
  · intro hlift
    haveI : Epi S.toCycles := epi_of_separating_family_lifts P hP S.toCycles (by
      intro j q
      obtain ⟨g, hg⟩ := hlift j (q ≫ S.iCycles)
        (by rw [Category.assoc, S.iCycles_g, comp_zero])
      refine ⟨g, ?_⟩
      apply S.cycles_ext
      rw [Category.assoc, S.toCycles_i]
      exact hg)
    exact (S.exact_iff_epi_toCycles).2 inferInstance

/-- **Exactness gives original cycle lifts for any projective source object.**
Fix abelian $C$ with independent object and Hom worlds, an original short complex
$S$ with $S$ exact, and a projective object $Q$. For $f:Q\to S_2$ with $f;S.g=0$,
the native actual epimorphism $S_1\to Z(S)$ gives $g:Q\to S_1$ with $g;S.f=f$.
No generator hypothesis is needed for this direction.

Source: derived here. -/
lemma Exact.projective_cycle_lift {Q : C} [Projective Q] {S : ShortComplex C}
    (hS : S.Exact) (f : Q ⟶ S.X₂) (hf : f ≫ S.g = 0) :
    ∃ g : Q ⟶ S.X₁, g ≫ S.f = f := by
  letI : Epi S.toCycles := hS.epi_toCycles
  refine ⟨Projective.factorThru (S.liftCycles f hf) S.toCycles, ?_⟩
  have h := congrArg (fun q : Q ⟶ S.cycles => q ≫ S.iCycles)
    (Projective.factorThru_comp (S.liftCycles f hf) S.toCycles)
  simpa only [Category.assoc, S.toCycles_i, S.liftCycles_i] using h

end CategoryTheory.ShortComplex
