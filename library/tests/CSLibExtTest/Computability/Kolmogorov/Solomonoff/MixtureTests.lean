/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Kolmogorov.Solomonoff.Mixture

open Cslib.Solomonoff

open Filter Topology

example (U : Machine Bool) (hu : Universal U) (x : List Bool) : 0 < prior U x :=
  (mixture_pos U hu x).trans_le (mixture_le_prior U x)

example (U : Machine Bool) :
    Tendsto (fun n : ℕ => ∑ y : Fin n → Bool, prior U (List.ofFn y)) atTop
      (𝓝 (mixture U [])) :=
  tendsto_prior_sum U []
