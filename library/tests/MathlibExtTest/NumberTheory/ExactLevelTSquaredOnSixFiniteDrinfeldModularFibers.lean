/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.ExactLevelTSquaredOnSixFiniteDrinfeldModularFibers

import Mathlib

open MetaMathlibExt

example (K : Type) [Field K] [Fintype K] [CharP K 2] (h : Fintype.card K = 64) :=
  (exact_level_t_squared_on_six_finite_drinfeld_modular_fibers K 5 h).2.2
