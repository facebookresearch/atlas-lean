/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Complexity.FramedDomino
meta import CSLibExt.Complexity.FramedDomino

/-! # Orientation, four independent boundary strings, interior matches and binary decoding -/
open Cslib.Complexity.FramedDomino Cslib.Decidability
private def z := #v[false]
private def o := #v[true]
private def A : WangTile (Vector Bool 1) := ⟨z,o,o,z⟩
private def B : WangTile (Vector Bool 1) := ⟨o,z,z,o⟩
private def F : Frame 1 3 2 := ⟨#v[A,B,B],#v[z,o],#v[z,o],#v[z,o],#v[z,o]⟩
private def cb (i j : Fin 2) : Fin 3 := if i = j then 0 else 1
private def s := encode cb
#guard s == [false,false,true,false,true,false,false,false]
#guard (verify F s).1
#guard !(verify {F with north := #v[o,o]} s).1
#guard !(verify {F with south := #v[o,o]} s).1
#guard !(verify {F with west := #v[o,o]} s).1
#guard !(verify {F with east := #v[o,o]} s).1
#guard !(verify F (true::true::s.drop 2)).1
#guard !(verify F s.dropLast).1
#guard !(verify F (s++[false])).1
private def mono : Frame 1 1 2 := ⟨#v[A],#v[z,z],#v[o,o],#v[z,z],#v[o,o]⟩
-- All external boundaries match; the internal seams alone prevent this tiling.
#guard !(verify mono []).1
private def small : Frame 1 1 1 := ⟨#v[A],#v[z],#v[o],#v[z],#v[o]⟩
#guard (verify small []).1
#guard !(verify small [false]).1
