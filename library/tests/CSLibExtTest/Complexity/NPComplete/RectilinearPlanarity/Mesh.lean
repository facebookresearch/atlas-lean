/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.RectilinearPlanarity.Mesh

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity

open Mesh

example (m : Mesh) : m.Balanced (fun _ => 0) :=
  ⟨by simp, by simp, by simp, by simp [curl]⟩

example (m : Mesh) : north m.w m.h ∉ m.links := by simp [mem_north]

end MetaMathlibExt.Complexity.NPComplete.RectilinearPlanarity
