/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.QuantumInformation.ToricCodeChecks

/-!
# Toric code check tests

These examples exercise all five conclusions of
`Cslib.CodingTheory.toricCode_checks_commute` at `L = 2` and `L = 3`, including
wrapped edges, an overlap of two edges, and disjoint check supports.
-/

namespace CSLibExtTest.QuantumInformation.ToricCodeChecks

open Cslib.CodingTheory ToricCode

example : Commute (vertexCheck (0 : ZMod 2) 0).toMatrix
    (faceCheck (1 : ZMod 2) 1).toMatrix :=
  (toricCode_checks_commute 2 (by decide)).1 0 0 1 1

example : Commute (vertexCheck (0 : ZMod 2) 0).toMatrix
    (vertexCheck (1 : ZMod 2) 0).toMatrix :=
  (toricCode_checks_commute 2 (by decide)).2.1 0 0 1 0

example : Commute (faceCheck (0 : ZMod 2) 0).toMatrix
    (faceCheck (0 : ZMod 2) 1).toMatrix :=
  (toricCode_checks_commute 2 (by decide)).2.2.1 0 0 0 1

example : ((Finset.univ : Finset (ZMod 2 × ZMod 2)).toList.map
    (fun s ↦ (vertexCheck s.1 s.2).toMatrix)).prod = 1 :=
  (toricCode_checks_commute 2 (by decide)).2.2.2.1

example : ((Finset.univ : Finset (ZMod 2 × ZMod 2)).toList.map
    (fun p ↦ (faceCheck p.1 p.2).toMatrix)).prod = 1 :=
  (toricCode_checks_commute 2 (by decide)).2.2.2.2

example : Commute (vertexCheck (0 : ZMod 3) 0).toMatrix
    (faceCheck (2 : ZMod 3) 2).toMatrix :=
  (toricCode_checks_commute 3 (by decide)).1 0 0 2 2

example : Commute (vertexCheck (0 : ZMod 3) 0).toMatrix
    (faceCheck (1 : ZMod 3) 1).toMatrix :=
  (toricCode_checks_commute 3 (by decide)).1 0 0 1 1

example : Commute (vertexCheck (0 : ZMod 3) 0).toMatrix
    (vertexCheck (2 : ZMod 3) 0).toMatrix :=
  (toricCode_checks_commute 3 (by decide)).2.1 0 0 2 0

example : Commute (faceCheck (0 : ZMod 3) 0).toMatrix
    (faceCheck (0 : ZMod 3) 2).toMatrix :=
  (toricCode_checks_commute 3 (by decide)).2.2.1 0 0 0 2

example : ((Finset.univ : Finset (ZMod 3 × ZMod 3)).toList.map
    (fun s ↦ (vertexCheck s.1 s.2).toMatrix)).prod = 1 :=
  (toricCode_checks_commute 3 (by decide)).2.2.2.1

example : ((Finset.univ : Finset (ZMod 3 × ZMod 3)).toList.map
    (fun p ↦ (faceCheck p.1 p.2).toMatrix)).prod = 1 :=
  (toricCode_checks_commute 3 (by decide)).2.2.2.2

example : (ToricCode.star (0 : ZMod 2) 0 ∩ plaquette 1 1).card = 2 := by
  decide

example : (ToricCode.star (0 : ZMod 3) 0 ∩ plaquette 2 2).card = 2 := by
  decide

example : (ToricCode.star (0 : ZMod 3) 0 ∩ plaquette 1 1).card = 0 := by
  decide

example : edgeEquiv 2 (((0 : ZMod 2), 0), false) ≠
    edgeEquiv 2 (((1 : ZMod 2), 0), false) := by
  intro h
  have he := (edgeEquiv 2).injective h
  have hx := congrArg (fun e : Edge 2 ↦ e.1.1) he
  exact zero_ne_one hx

end CSLibExtTest.QuantumInformation.ToricCodeChecks
