/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.LeastAuxiliaryPrimesForSixtyFiveDefiniteQuaternionDiscriminants

import Mathlib

open MetaMathlibExt

example : ∃ s : Finset (Fin 65), s.card = 24 :=
  ⟨_, least_auxiliary_primes_for_sixty_five_definite_quaternion_discriminants.2.2 (1 : Fin 13)⟩
