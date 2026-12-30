/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.FrobeniusSplittingOfPrimitiveCharacterOrbitsModuloTwoHundred

import Mathlib

example : (Finset.univ : Finset (Fin 2 × Fin 2 × Fin 20)).card = 80 :=
  MetaMathlibExt.frobenius_splitting_of_primitive_character_orbits_modulo_two_hundred.2.1
