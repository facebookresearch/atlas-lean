/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.ConstructiveSeparation
public import CSLibExt.Computability.Complexity.Karp.Color
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
public import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-!
# Framing unary graph encodings

A single scan of `encodeE` separates the vertex count from the edge list. Each edge has
its own frame so that a reduction can select an edge by index and read both endpoints.
-/

@[expose] public section

namespace Cslib.Complexity.Karp.UnaryGraphFrames

open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits)
open Cslib.Complexity.PolynomialEncoding.StreamScan

export Cslib.Complexity.Refuters (unary)

/-- An ordered list of pairs of vertex indices. -/
abbrev Edges : Type := List (ℕ × ℕ)

/-- The framed unary first endpoint followed by the unary second endpoint. -/
def payload (e : ℕ × ℕ) : Bits := delimit (unary e.1) ++ unary e.2

/-- The concatenated frames of the edge payloads, in input order. -/
def edgeFrames (es : Edges) : Bits := ((es.map payload).map delimit).flatten

-- The three states read the vertex count, then alternately the two endpoints.
/-- One transition of the graph parser, returning the new state and emitted bits. -/
def frameStep : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [true, true])
  | none, false => (some false, [false])
  | some false, true => (some false, [true, true, true, true])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, true])
  | some true, false => (some false, [false])

/-- Scan from a given parser state, with no extra output at end of input. -/
def reframe : Option Bool → Bits → Bits := scan frameStep (fun _ => [])

private theorem reframe_edge (u v : ℕ) (r : Bits) :
    reframe (some false) (unary u ++ false :: (unary v ++ false :: r)) =
      delimit (payload (u, v)) ++ reframe (some false) r := by
  have second (m : ℕ) : reframe (some true) (unary m ++ false :: r) =
      delimit (unary m) ++ reframe (some false) r := by
    induction m with
    | zero => rfl
    | succ m ih =>
      change true :: true :: reframe (some true) (unary m ++ false :: r) = _
      rw [ih]
      rfl
  induction u with
  | zero =>
    change true :: false :: reframe (some true) (unary v ++ false :: r) = _
    rw [second]
    rfl
  | succ u ih =>
    change true :: true :: true :: true :: reframe (some false)
      (unary u ++ false :: (unary v ++ false :: r)) = _
    rw [ih]
    rfl

/-- Starting in the vertex-count state, the scan of `encodeE n es` produces the framed
unary vertex count followed by the frames of the edges. -/
theorem reframe_correct (n : ℕ) (es : Edges) :
    reframe none (encodeE n es) = delimit (unary n) ++ edgeFrames es := by
  have he : reframe (some false) (edgeBits es) = edgeFrames es := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append,
        List.nil_append] at *
      rw [show List.replicate e.1 true = unary e.1 from rfl,
        show List.replicate e.2 true = unary e.2 from rfl, reframe_edge, ih]
      rfl
  induction n with
  | zero =>
    change false :: reframe (some false) (edgeBits es) = _
    rw [he]
    rfl
  | succ n ih =>
    change true :: true :: reframe none (encodeE n es) = _
    rw [ih]
    rfl

end Cslib.Complexity.Karp.UnaryGraphFrames
