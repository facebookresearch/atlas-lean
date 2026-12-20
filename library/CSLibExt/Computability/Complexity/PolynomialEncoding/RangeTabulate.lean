/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRange
public import CSLibExt.Computability.Complexity.Karp.Color
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Polynomial-time grid tabulation, unary helpers, and unary edge-list scanning

Shared polynomial-time combinators built on
`CSLibExt.Computability.Complexity.PolynomialEncoding.UnaryRange` for reductions operating on
unary graph encodings (`Cslib.Complexity.Karp.encodeE`):

* `polyGrid` concatenates outputs of a polynomial-time body over a rectangular unary grid by two
  nested applications of `polyRange`.
* `polyZeros` and `polyUnaryMul` build unary words from lengths and products of lengths.
* `unaryEdgePresent`, `unaryEdgePresent_encode`, and `polyUnaryEdgePresent` test membership of a
  pair `(u, v)` in the edge list of `Karp.encodeE n es` in polynomial time.
-/

namespace Cslib.Complexity.PolynomialEncoding.FrameLoop

open Cslib.Complexity.Karp
open MetaMathlibExt BitstringEncoding ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polySize polyLengthLe polyDecode polyEncode)

/-! ### Grid tabulation and unary helpers -/

-- Concatenate a polynomial-time body over a rectangular unary grid `0 .. r - 1` by `0 .. t - 1`.
public theorem polyGrid {r t : List Bool → List Bool} (hr : IsPolyTime r) (ht : IsPolyTime t)
    {f : List Bool → ℕ → ℕ → List Bool}
    (hf : ∀ {c i j : List Bool → List Bool}, IsPolyTime c → IsPolyTime i →
      IsPolyTime j → IsPolyTime (fun s => f (c s) (i s).length (j s).length)) :
    IsPolyTime (fun s => (List.range (r s).length).flatMap fun i =>
      (List.range (t s).length).flatMap (f s i)) := by
  have hid : IsPolyTime (fun s : Bits => s) := polyDecode polyEncode
  refine polyRange (f := fun s i => (List.range (t s).length).flatMap (f s i)) ?_ hid hr
  exact polyRange (f := fun p j => f (firstFrame p) (afterFrame p).length j)
    (hf (polyFirstFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame) polyAfterFrame)
    hid (polyFirstFrame.comp ht)

-- Replace every bit of a polynomial-time word by `false`, keeping its length.
public theorem polyZeros {f : List Bool → List Bool} (hf : IsPolyTime f) :
    IsPolyTime (fun s => List.replicate (f s).length false) := by
  convert hf.comp (polySize Polynomial.X) using 2 with s
  simp

-- Build a unary word whose length is the product of the lengths of two polynomial-time words.
public theorem polyUnaryMul {a b : List Bool → List Bool} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime (fun s => List.replicate ((a s).length * (b s).length) false) := by
  have h := polyRange (f := fun c _ => List.replicate c.length false)
    (polyZeros polyFirstFrame) hb ha
  convert h using 2 with s
  have hrep (m k : ℕ) : (List.range m).flatMap (fun _ => List.replicate k false) =
      List.replicate (m * k) false := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.flatMap_append, ih, List.flatMap_singleton, Nat.succ_mul,
        List.replicate_add]
  exact (hrep (a s).length (b s).length).symm

/-! ### Testing edge membership in a unary graph encoding -/

private def frameEdge : Option Bool → Bool → Option Bool × Bits
  | none, b => (if b then none else some false, [])
  | some false, true => (some false, [true, true, true, false])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, false])
  | some true, false => (some false, [false])

private def edgePayload (e : ℕ × ℕ) :=
  delimit (List.replicate e.1 false) ++ List.replicate e.2 false

private theorem read_edges (n : ℕ) (es : List (ℕ × ℕ)) :
    scan frameEdge (fun _ => []) none (encodeE n es) =
      ((es.map edgePayload).map delimit).flatten := by
  let read := scan frameEdge (fun _ => [])
  have snd (v : ℕ) (r : Bits) : read (some true) (List.replicate v true ++ false :: r) =
      delimit (List.replicate v false) ++ read (some false) r := by
    induction v with
    | zero => rfl
    | succ v ih => simpa [read, List.replicate_succ, scan, frameEdge, delimit] using ih
  have edge (u v : ℕ) (r : Bits) : read (some false) (List.replicate u true ++ false ::
      (List.replicate v true ++ false :: r)) =
      delimit (edgePayload (u, v)) ++ read (some false) r := by
    induction u with
    | zero => exact congrArg (fun t => true :: false :: t) (snd v r)
    | succ u ih =>
      simpa [read, edgePayload, List.replicate_succ, scan, frameEdge, delimit] using ih
  rw [encodeE_eq]
  induction n with
  | succ n ih => simpa [List.replicate_succ, scan, frameEdge] using ih
  | zero =>
    change read (some false) (edgeBits es) = _
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [edgeBits, List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      unfold edgeBits at ih
      rw [edge, ih]
      rfl

private def matchesEdge (key p : Bits) : Bool :=
  decide ((firstFrame key).length = (firstFrame p).length) &&
    decide ((afterFrame key).length = (afterFrame p).length)

-- Test whether `(u, v)` appears in the edge list of a unary graph encoding `s`.
public def unaryEdgePresent (s : List Bool) (u v : ℕ) : Bool :=
  anyF matchesEdge (edgePayload (u, v)) (scan frameEdge (fun _ => []) none s)

-- On `encodeE n es`, `unaryEdgePresent` agrees with edge-list membership.
public theorem unaryEdgePresent_encode (n u v : ℕ) (es : List (ℕ × ℕ)) :
    unaryEdgePresent (encodeE n es) u v = decide ((u, v) ∈ es) := by
  apply Bool.eq_iff_iff.mpr
  simp only [unaryEdgePresent, read_edges, anyF, undelimitBlocks_flatten_delimit, List.any_eq_true,
    List.mem_map, decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨⟨a, b⟩, h, rfl⟩, hp⟩
    have he : u = a ∧ v = b := by simpa [matchesEdge, edgePayload] using hp
    rwa [he.1, he.2]
  · exact fun h => ⟨_, ⟨_, h, rfl⟩, by simp [matchesEdge]⟩

-- Testing edge membership in a unary graph encoding is polynomial-time.
public theorem polyUnaryEdgePresent {s u v : List Bool → List Bool} (hs : IsPolyTime s)
    (hu : IsPolyTime u) (hv : IsPolyTime v) :
    IsPolyTime (fun x => unaryEdgePresent (s x) (u x).length (v x).length) := by
  have eqLen {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime (fun x => decide ((f x).length = (g x).length)) := by
    convert IsPolyTime.combine Bool.and ((polyPair hg hf).comp polyLengthLe)
      ((polyPair hf hg).comp polyLengthLe) using 2 with x
    simp [le_antisymm_iff]
  have hz : IsPolyTime (fun x : Bits => List.replicate x.length false) := by
    simpa using polySize Polynomial.X
  exact polyAnyF (IsPolyTime.combine Bool.and
    (eqLen (polyFirstFrame.comp polyFirstFrame) (polyAfterFrame.comp polyFirstFrame))
    (eqLen (polyFirstFrame.comp polyAfterFrame) (polyAfterFrame.comp polyAfterFrame)))
    (polyPack (hu.comp hz) (hv.comp hz)) (hs.comp (polyScan frameEdge _ _))

end Cslib.Complexity.PolynomialEncoding.FrameLoop
