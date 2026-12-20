/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.ExactEvaluation
public import Mathlib.Algebra.Homology.ExactSequence

/-!
# Evaluation of exact finite sequences in functor categories

A finite sequence of natural transformations is exact precisely when all evaluated
sequences are exact. This applies to arbitrary category-indexed families of exact
sequences after flipping the family, and retains the full sequence length.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe vJ uJ vE uE

namespace CategoryTheory.ComposableArrows

open CategoryTheory Limits

variable {J : Type uJ} [Category.{vJ} J]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {n : ℕ} (S : ComposableArrows (J ⥤ E) n)

/-- Exactness of a natural-transformation sequence is equivalent to pointwise exactness. -/
theorem exact_iff_evaluation :
    S.Exact ↔ ∀ j : J, (S ⋙ (evaluation J E).obj j).Exact := by
  constructor
  · intro h j
    refine { toIsComplex := ?_, exact := ?_ }
    · constructor
      intro i hi
      simpa only [NatTrans.comp_app, NatTrans.zero_app] using
        congrArg (fun q => q.app j) (h.toIsComplex.zero i hi)
    · intro i hi
      exact (ShortComplex.exact_iff_evaluation (S.sc h.toIsComplex i hi)).1
        (h.exact i hi) j
  · intro h
    have hc : S.IsComplex := {
      zero := by
        intro i hi
        ext j
        exact (h j).toIsComplex.zero i hi }
    refine { toIsComplex := hc, exact := ?_ }
    intro i hi
    apply (ShortComplex.exact_iff_evaluation (S.sc hc i hi)).2
    intro j
    exact (h j).exact i hi

variable (Q : J ⥤ ComposableArrows E n)

/-- An arbitrary family of exact finite sequences is exact as a sequence in the functor category. -/
theorem exact_flip_of_pointwise (hQ : ∀ j : J, (Q.obj j).Exact) : Q.flip.Exact := by
  apply (exact_iff_evaluation Q.flip).2
  intro j
  exact hQ j

end CategoryTheory.ComposableArrows
