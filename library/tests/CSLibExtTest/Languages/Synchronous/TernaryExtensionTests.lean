/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.Synchronous.TernaryExtension

/-! # Examples of ternary extension on partially specified inputs -/

namespace Cslib.Languages.Synchronous.Tests

open Cslib.Logic.Kleene

example : ![true, false] ∈ resolutions ![.unknown, .false] := by decide

example : ![false, true] ∉ resolutions ![.unknown, .false] := by decide

example : ![true, false] ∈ resolutions ![.unknown, .unknown] := by decide

example : ![false, true] ∈ resolutions ![.unknown, .unknown] := by decide

example : ternaryExtension (fun _ : Fin 0 → Bool => false) ![] = .false :=
  ternaryExtension_zero _ _

example : ternaryExtension (fun y : Fin 2 → Bool => y 0 || y 1) ![.unknown, .true] = .true :=
  ternaryExtension_or _ _

example : ternaryExtension (fun y : Fin 2 → Bool => y 0 && y 1) ![.false, .unknown] = .false :=
  ternaryExtension_and _ _

example : ternaryExtension (fun y : Fin 1 → Bool => !y 0) ![.unknown] = .unknown :=
  ternaryExtension_not _

example : ternaryExtension (fun y : Fin 2 → Bool => y 0 ^^ y 1) ![.true, .unknown] =
    .unknown := by decide

-- Repeated occurrences use the same resolved bit.
example : ternaryExtension (fun y : Fin 1 → Bool => y 0 || !y 0) ![.unknown] = .true := by
  decide

end Cslib.Languages.Synchronous.Tests
