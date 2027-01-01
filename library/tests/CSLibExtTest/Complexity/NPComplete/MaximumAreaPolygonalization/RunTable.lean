/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.RunTable

/-!
# Returns, mask selections and pins
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization
open Layout Streets

example : (binary ⟨.w, 0⟩ false 2).runs.length = 3 := by decide +kernel
example : (binary ⟨.n, 42⟩ true 3).runs.length = 3 := by decide +kernel
example : (binary ⟨.e, 1⟩ true 2).runs = [] := by decide +kernel

example : (body false false 84).stop = (body true true 84).stop := by decide +kernel
example : (body false false 84).start ≠ (body true true 84).start := by decide +kernel
example : (target true true 102).pose.addr = (85, 123) := by decide +kernel
example : (target false false 102).pose.addr = (85, 124) := by decide +kernel
