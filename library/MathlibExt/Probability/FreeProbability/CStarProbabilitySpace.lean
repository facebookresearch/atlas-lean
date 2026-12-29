/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Complex.Order

/-!
# $C^*$-probability spaces

A $C^*$-probability space `(A, φ)` is a unital $C^*$-algebra `A` together with a state `φ`: a
positive linear functional `φ : A → ℂ` with `φ 1 = 1`.

## Main definitions

* `MathlibExt.Probability.FreeProbability.IsCStarProbabilitySpace φ`: the linear functional `φ`
  on the unital $C^*$-algebra `A` is a state, so that `(A, φ)` is a $C^*$-probability space.

## References

* [G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices* (Chapter 5,
  Section 5.2, Definitions 5.2.9 and 5.2.11)][anderson2010randommatrices] (not read; unverified).
-/

@[expose] public section

open scoped ComplexOrder

namespace MathlibExt.Probability.FreeProbability

variable {A : Type*} [CStarAlgebra A]

/-- **$C^*$-probability space.** Let `A` be a unital $C^*$-algebra and let `φ : A → ℂ` be a
complex-linear functional. Then `(A, φ)` is a $C^*$-probability space when `φ` is a state: it is
positive, that is, `φ (star b * b)` is a nonnegative real number for every `b` in `A`, and
`φ 1 = 1`.

Source: [G. W. Anderson, A. Guionnet and O. Zeitouni, *An Introduction to Random Matrices*
(Chapter 5, Section 5.2, Definitions 5.2.9 and 5.2.11)][anderson2010randommatrices] (not read;
unverified). -/
def IsCStarProbabilitySpace (φ : A →ₗ[ℂ] ℂ) : Prop :=
  (∀ b : A, 0 ≤ φ (star b * b)) ∧ φ 1 = 1

end MathlibExt.Probability.FreeProbability
