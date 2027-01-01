/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.TatamibariHardness.Bars

open MetaMathlibExt.Complexity.NPComplete.Tatamibari.Block

-- A free input to a vertical wire.
example : (bus 1 (fun _ => false) (fun _ => true)).Realizes
    (fun u v => ∃ b, u = [none] ∧ v = [some b]) :=
  bus_realizes (by decide) (fun _ => Or.inr rfl)

-- A single upper contact fans out to two lower ones.
example : (bus 3 (fun j => j == 1) (fun j => j != 1)).Realizes
    (fun u v => ∃ b, u = [none, some b, none] ∧ v = [some b, none, some b]) :=
  bus_realizes (by decide) (by decide)

-- A blank gap can also be empty.
example : (blanks 0).Realizes (fun u v => u = [] ∧ v = []) := blanks_realizes 0
