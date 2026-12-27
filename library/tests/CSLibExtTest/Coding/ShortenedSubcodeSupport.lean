/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ShortenedSubcodeSupport
public import CSLibExt.Coding.Hadamard

/-!
# Shortening improves on generalized Singleton

For a binary code of length $16$ and dimension four, generalized Singleton only gives $d_2\le14$.
Shorten once and use the rank-two witness in dimension three: its support has size at most $12$.
The length-sixteen Hadamard code gives an actual input of those dimensions.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

namespace ShortenedSubcodeSupportTest

open Cslib.CodingTheory Cslib.CodingTheory.LinearCode Cslib.CodingTheory.ShortenedSubcodeSupport
  Module Finset

/-- **Binary length-sixteen witness.**
Every binary length-sixteen code of dimension four contains a rank-two subcode supported on at
most twelve positions. This applies the shortening result with intermediate dimension three.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §7.6, Exercise 7.16(3), p. 156. The exercise asks for an asymptotic
rate converse. The length-16, dimension-four binary calculation producing a rank-two support of
size at most 12 is a test derived here. -/
theorem binary_sixteen (C : LinearCode (ZMod 2) (Fin 16)) (hk : finrank (ZMod 2) C = 4) :
    ∃ D : Submodule (ZMod 2) C, finrank (ZMod 2) D = 2 ∧ (subcodeSupport D).card ≤ 12 := by
  obtain ⟨D, hd, h⟩ := exists_small C (by decide : 0 < 2) (by decide : 2 ≤ 3) (by omega)
  rw [hk, ZMod.card] at h
  exact ⟨D, hd, by omega⟩

example : ∃ C : LinearCode (ZMod 2) (Fin 16), finrank (ZMod 2) C = 4 ∧
    ∃ D : Submodule (ZMod 2) C, finrank (ZMod 2) D = 2 ∧ (subcodeSupport D).card ≤ 12 := by
  let e := Fintype.equivFinOfCardEq (Hadamard.card_positions 4)
  let u := LinearEquiv.piCongrLeft' (ZMod 2) (fun _ : Fin 4 → ZMod 2 ↦ ZMod 2) e
  let C := (Hadamard.code 4).map u.toLinearMap
  have hk : finrank (ZMod 2) C = 4 := (u.finrank_map_eq _).trans (Hadamard.finrank_code 4)
  exact ⟨C, hk, binary_sixteen C hk⟩

-- If 56 of 64 binary symbols can be erased, dimension at least 8 forces list size at least 8.
example (C : LinearCode (ZMod 2) (Fin 64)) (hk : 8 ≤ finrank (ZMod 2) C) {L : ℕ}
    (h : ∀ E : Finset (Fin 64), E.card ≤ 56 → Nat.card {x : C // ∀ i ∉ E, x.val i = 0} ≤ L) :
    8 ≤ L := by
  have H := erasure_list C (m := 8) (by decide) (by decide) (by exact hk)
    (fun E hE ↦ h E (by omega))
  exact H.1

end ShortenedSubcodeSupportTest
