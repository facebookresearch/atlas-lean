/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Chart

/-!
# Matching and separating tracks across square boundaries
-/

open MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout
open Lanes

private def lower : Socket := ⟨⟨(2, 3), .east⟩, (Source.four 0).mouth⟩
private def dest (i : Fin 4) : Socket := ⟨⟨(2, 4), .east⟩, (Sink.double i).mouth⟩

example : ¬Meets lower (dest 2) := by decide +kernel

example (v : Z) (i : Fin 6) :
    lower.pose.put v (lower.mouth.send i) = (dest 3).pose.put v ((dest 3).mouth.take i) :=
  (Meets.joint (a := lower) (b := dest 3) (by decide +kernel) v i).1

example (i : Fin 6) :
    lower.pose.keeps (lower.mouth.send i) = true ∧
    (dest 3).pose.keeps ((dest 3).mouth.take i) = false := by
  revert i
  decide +kernel
