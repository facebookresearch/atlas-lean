/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.FisherCoordinatePullback

open Real

-- Applying the coordinate reversal to a positive exponential weight uses a negative Jacobian.
example := InformationTheory.fisher_coordinate_pullback
  (X := Unit) (J := Fin 1) (fun u _ => exp (u 0)) (fun v i => -v i) 0
  (fun _ => exp_pos _) (by intro; fun_prop) (by fun_prop)
