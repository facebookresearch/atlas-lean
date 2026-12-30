/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Kolmogorov.Solomonoff.Machine

open Cslib.Solomonoff

private def repeatTrue : Machine Bool :=
  ⟨0, fun _ => (false, some true, 0, 0), .const _⟩

example : writes repeatTrue [] [true, true] :=
  ⟨2, List.prefix_refl _⟩

example (p : List Bool) : writes repeatTrue p [true, true] :=
  writes_mono repeatTrue List.nil_prefix ⟨2, List.prefix_refl _⟩

example (U : Machine Bool) : Computable₂ (out U) := computable_out U
