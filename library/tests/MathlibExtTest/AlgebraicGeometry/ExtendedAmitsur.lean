/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ExtendedAmitsur

@[expose] public section

open scoped TensorProduct

open WantedExt.AlgebraicGeometry.ExtendedAmitsur

universe u v

/-- The statement of the page, with the hypotheses as the source states them. -/
private theorem exactSource (R : Type u) (A M : Type v) [CommRing R] [CommRing A] [Algebra R A]
    [Module.FaithfullyFlat R A] [AddCommGroup M] [Module R M] :
    Function.Injective (differential R A M 0) ∧
      ∀ n : ℕ, Function.Exact (differential R A M n) (differential R A M (n + 1)) :=
  extendedAmitsur_exact R A M

/-- The first two maps form the equalizer sequence of faithfully flat descent:
`M → A ⊗ M ⇉ A ⊗ (A ⊗ M)`. -/
private theorem descent_equalizer (R : Type u) (A M : Type v) [CommRing R] [CommRing A]
    [Algebra R A] [Module.FaithfullyFlat R A] [AddCommGroup M] [Module R M] :
    Function.Exact (differential R A M 0) (differential R A M 1) :=
  (extendedAmitsur_exact R A M).2 0
