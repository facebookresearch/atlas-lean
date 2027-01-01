/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Kolmogorov.Solomonoff.Diagonal

open Cslib.Solomonoff

open Cslib.Decidability

example (U : Machine Bool) (hu : Universal U) :
    TM2Recognizable (strictCut (prior U)) ∧ ¬ TM2Recognizable (upperCut (prior U)) :=
  ⟨tm2Recognizable_iff_rePred.mpr (sigma_one_eq_re.mp (prior_sigma U)),
    not_recognizable_upperCut U hu⟩

example (U : Machine (Fin 3)) (hu : Universal U) :
    ¬ UniformlyComputable (prior U) :=
  prior_not_computable U hu
