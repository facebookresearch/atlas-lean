/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Coding.BSCSpectrumErrorBound

open Cslib.CodingTheory

-- A one-coordinate code is allowed, including a perfect tie at crossover one-half.
example (C : LinearCode (ZMod 2) (Fin 1)) [Fintype C] (d : (Fin 1 → ZMod 2) → C) (c : C) :=
  bsc_spectrum_error_bound C (1/2) (by constructor <;> norm_num) d c
