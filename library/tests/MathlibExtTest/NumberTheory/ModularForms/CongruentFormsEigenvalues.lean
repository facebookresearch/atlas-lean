/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ModularForms.CongruentFormsEigenvalues

open UpperHalfPlane CongruenceSubgroup ModularFormClass MetaMathlibExt.CongruentForms

-- A form is congruent to itself, so it is nonzero modulo `𝔪` if and only if it is.
example (O : Subring ℂ) [IsLocalRing O] {N : ℕ} {k : ℤ}
    (f : ModularForm ((Gamma1 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) k)
    (hf : ∀ n, qCoeff f n ∈ O) :
    (∃ n, ¬InMax O (qCoeff f n)) ↔ ∃ n, ¬InMax O (qCoeff f n) :=
  (congruent_forms_coeff_recurrence_transfer f f hf fun n => by simpa using InMax.zero (O := O)).1

-- `0` lies in the maximal ideal.
example (O : Subring ℂ) [IsLocalRing O] : InMax O 0 := InMax.zero
