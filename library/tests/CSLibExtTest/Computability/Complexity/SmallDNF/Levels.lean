/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Computability.Complexity.SmallDNF.Levels

open Cslib.Complexity.Classes Cslib.Complexity.Classes.SmallDNF Cslib.Circuits Finset

private def direct : Circuit acSignature 2 1 := Circuit.wiring acSignature fun _ => 1

private theorem allowed_direct : Allowed direct := fun j => Fin.elim0 j

example : Cover (fun x => direct.eval acInterpretation x 0) univ 3 :=
  cover_one allowed_direct (by decide)

example : Cover (fun x => direct.eval acInterpretation x 0) univ 12 :=
  cover_levels (t := 1) (r := 0) (k := 1) allowed_direct (by decide) (by decide)
    (by decide) (by intro h; omega)
