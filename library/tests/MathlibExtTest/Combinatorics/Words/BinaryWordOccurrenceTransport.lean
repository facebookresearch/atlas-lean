/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.BinaryWordOccurrenceTransport
public meta import MathlibExt.Combinatorics.Words.BinaryWordOccurrenceTransport

open BitTransport
private def x : Word 6 2 := ⟨fun i => if i.val=0 then 0 else 5,by decide,by decide⟩
private def y : Word 6 2 := ⟨fun i => if i.val=0 then 2 else 3,by decide,by decide⟩
#guard distance x y == 4
example : Path 4 x y := (minimum x y).1
example : ¬ Path 3 x y := by
  intro h; have le := (minimum x y).2 h; change 4≤3 at le; omega
