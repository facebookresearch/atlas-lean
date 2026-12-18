/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Languages.ContextFree.MirrorImage

/-! # Tests of mirrored images and their root restrictions -/

open Cslib.Language

namespace CSLibExtTest.MirrorImage

private def lastOne : DFA Bool Bool := ⟨fun _ a => a, false, {true}⟩

-- 0110 is generated from its accepted root 01, although 0110 itself ends in zero.
example : [false, true, true, false] ∈ (mirrorGrammar lastOne).language := by
  rw [mirrorGrammar_language]
  exact (mem_mirrorImage_self_iff _ [false, true]).mpr rfl

example : [true, false, false, true] ∉ (mirrorGrammar lastOne).language := by
  rw [mirrorGrammar_language]
  intro h
  exact Bool.false_ne_true ((mem_mirrorImage_self_iff _ [true, false]).mp h)

example : [] ∉ (mirrorGrammar lastOne).language := by
  rw [mirrorGrammar_language]
  intro h
  exact Bool.false_ne_true ((mem_mirrorImage_self_iff _ []).mp h)

-- The empty root works in the balanced example, as does 0011, while 001 does not.
example : [] ∈ mirrorImage (eqPowLang false true) := ⟨[], ⟨0, rfl⟩, rfl⟩

example : [false, false, true, true, true, true, false, false] ∈
    mirrorImage (eqPowLang false true) := ⟨_, ⟨2, rfl⟩, rfl⟩

example : [false, false, true, true, false, false] ∉ mirrorImage (eqPowLang false true) := by
  intro h
  obtain ⟨n, hn⟩ := (mem_mirrorImage_self_iff _ [false, false, true]).mp h
  have hh := congrArg List.length hn
  simp only [List.length_cons, List.length_nil, List.length_append, List.length_replicate] at hh
  omega

-- Intersecting root predicates is legitimate in the regular positive case, not a CFL closure step.
example (F G : Language Bool) (hf : F.IsRegular) (hg : G.IsRegular) :
    (mirrorImage (F ⊓ G)).IsContextFree := mirrorImage_two_root_tests.1 F G hf hg

end CSLibExtTest.MirrorImage
