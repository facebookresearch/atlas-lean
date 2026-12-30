/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.FiniteStateConjugacy.Signal

open Cslib.FiniteStateConjugacy

-- Conjugating a shear by a second-coordinate translation produces a first-coordinate signal.
example (r : Vec Bool) :
    affine 0 0 (-r) * affine 1 0 0 * affine 0 0 r = affine 1 r 0 := by
  simp [affine_mul]

-- The first translation is not lost when the two tracks use the numbered alphabet.
example (r : Vec Bool) (h : number (affine 0 r 0) = 1) : r = 0 := by
  apply affine_injective
  apply number.injective
  simpa using h
