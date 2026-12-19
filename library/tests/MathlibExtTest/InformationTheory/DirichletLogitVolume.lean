/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.DirichletLogitVolume

open InformationTheory Real Matrix

-- The free categories have shape parameters 1 and 2; the reference category has shape 3.
example := (dirichlet_logit_volume (fun _ : Fin 2 => (0 : ℝ))
  (fun i => (i.val : ℝ) + 1) 3).2
