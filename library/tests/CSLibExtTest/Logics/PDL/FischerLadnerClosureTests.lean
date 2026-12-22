/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.PDL.FischerLadnerClosure

/-!
# Tests for the Fischer–Ladner closure

Every formula belongs to its closure. The defining clauses alone give the closures of
`[a*]p`, `[a;c]p` and `[q?]p` as explicit sets: the iteration clause adds `[a][a*]p`, the
sequence clause adds `[a][c]p` and `[c]p`, and the test clause adds the tested formula `q`.
-/

set_option autoImplicit false

open Cslib.PDL

namespace CSLibExtTest.Logics.PDL.FischerLadnerClosure

variable {Atom Label : Type*} [DecidableEq (Formula Atom Label)]

-- Every formula belongs to its closure.
example (φ : Formula Atom Label) :
    φ ∈ (fischerLadnerClosure (Atom := Atom) (Label := Label)).1 φ := by
  obtain ⟨b, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    (fischerLadnerClosure (Atom := Atom) (Label := Label)).2
  have hb : ∀ (α : Program Atom Label) (ψ : Formula Atom Label), Formula.box α ψ ∈ b α ψ := by
    intro α ψ
    cases α <;> simp [h5, h6, h7, h8, h9]
  cases φ with
  | atom a => simp [h1]
  | bot => simp [h2]
  | imp φ ψ => simp [h3]
  | box α ψ => rw [h4]; exact Finset.mem_union_left _ (hb α ψ)

-- The closure of `[a*]p` is `{[a*]p, [a][a*]p, p}`.
example (a : Label) (p : Atom) :
    (fischerLadnerClosure (Atom := Atom) (Label := Label)).1 (.box (.star (.atomic a)) (.atom p)) =
      {.box (.star (.atomic a)) (.atom p), .box (.atomic a) (.box (.star (.atomic a)) (.atom p)),
        .atom p} := by
  obtain ⟨b, h1, -, -, h4, h5, -, -, h8, -⟩ :=
    (fischerLadnerClosure (Atom := Atom) (Label := Label)).2
  rw [h4, h8, h5, h1]
  ext χ
  simp

-- The closure of `[a;c]p` is `{[a;c]p, [a][c]p, [c]p, p}`.
example (a c : Label) (p : Atom) :
    (fischerLadnerClosure (Atom := Atom) (Label := Label)).1
        (.box (.seq (.atomic a) (.atomic c)) (.atom p)) =
      {.box (.seq (.atomic a) (.atomic c)) (.atom p),
        .box (.atomic a) (.box (.atomic c) (.atom p)), .box (.atomic c) (.atom p), .atom p} := by
  obtain ⟨b, h1, -, -, h4, h5, -, h7, -, -⟩ :=
    (fischerLadnerClosure (Atom := Atom) (Label := Label)).2
  rw [h4, h7, h5, h5, h1]
  ext χ
  simp

-- The closure of `[q?]p` is `{[q?]p, q, p}`.
example (p q : Atom) :
    (fischerLadnerClosure (Atom := Atom) (Label := Label)).1 (.box (.test (.atom q)) (.atom p)) =
      {.box (.test (.atom q)) (.atom p), .atom q, .atom p} := by
  obtain ⟨b, h1, -, -, h4, -, -, -, -, h9⟩ :=
    (fischerLadnerClosure (Atom := Atom) (Label := Label)).2
  rw [h4, h9, h1, h1]
  ext χ
  simp

end CSLibExtTest.Logics.PDL.FischerLadnerClosure
