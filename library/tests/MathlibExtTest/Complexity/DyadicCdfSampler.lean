/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Complexity.DyadicCdfSampler
public meta import MathlibExt.Complexity.DyadicCdfSampler

open CdfProbe
private def c : Nat → Nat | 0 => 0 | 1 => 2 | 2 => 2 | 3 => 5 | _ => 8
#guard search c 1 2 0 == (0,[2,1])
#guard search c 2 2 0 == (2,[2,3])
#guard search c 4 2 0 == (2,[2,3])
#guard search c 5 2 0 == (3,[2,3])
#guard (List.range 8).map (fun t => (search c t 2 0).1) == [0,0,2,2,2,3,3,3]
example (C : Nat → Nat) (h : Monotone C) (z : C 0 = 0) :
    ((Finset.range (C 4)).filter fun t => (search C t 2 0).1 = 1).card = C 2-C 1 :=
  ticket_count C h z 2 1 (by decide)
