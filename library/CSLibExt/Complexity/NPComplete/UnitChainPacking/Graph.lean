/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
public import CSLibExt.Complexity.NPComplete.UnitChainPacking.Counts
public import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.HamiltonianPathUndirected.Internal.Paths
import CSLibExt.Computability.Complexity.DenseToBinary
import CSLibExt.Computability.Complexity.Karp.HamPathCheck

/-!
# Reading the unary graph encoding

Double each one and retain each zero to frame the zero-terminated runs of ones.
An unterminated final run makes every indexed payload length zero.
Count the even-numbered zeros to determine the number of edge pairs.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.UnitChainPacking

open ComplexityTheory BitstringEncoding
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open HamiltonianPathUndirected.Internal (scan_run scan_edgeBits)

private abbrev Word := List Bool

/-- Double each one and keep each zero. Each zero-terminated run of ones becomes
a unary frame. A trailing run without a zero leaves an incomplete frame. -/
def runs : List Bool → List Bool :=
  scan (fun () b => ((), if b then [true, true] else [false])) (fun _ => []) ()

/-- The vertex count is the number of leading ones, even if there is no zero. -/
abbrev vertices := GraphColoring.Transducer.ones

/-- Number of disjoint pairs of successive zeros in the zero subsequence,
one pair per edge of an encoded graph. -/
def edgeCount (s : List Bool) :=
  (scan (fun p b => if b then (p, []) else (!p, if p then [true] else []))
    (fun _ => []) false s).length

/-- Payload length at zero-based index `i` if the entire converted word parses into frames
and the index is in range, and zero otherwise. An incomplete suffix gives zero at every index. -/
def runLength (s : List Bool) (i : ℕ) := (frameAt (bitEncode i) (runs s)).length

/-- Pair successive payload lengths after the vertex count, using `edgeCount s` pairs.
A missing endpoint has length zero. An incomplete suffix makes every pair `(0, 0)`. -/
def edges (s : List Bool) :=
  (List.range (edgeCount s)).map fun i => (runLength s (2 * i + 1), runLength s (2 * i + 2))

private theorem delimit_ones (n : ℕ) :
    delimit (List.replicate n true) = List.replicate (2 * n) true ++ [false] := by
  rw [Cslib.Complexity.DenseSAT.ToBinary.delimit_replicate, Nat.mul_comm]
  exact congrArg (· ++ [false]) (List.flatten_replicate_replicate (n := n) (m := 2) (a := true))

private theorem runs_cons (n : ℕ) (x : Word) :
    runs (List.replicate n true ++ false :: x) =
      delimit (List.replicate n true) ++ runs x := by
  rw [delimit_ones]
  exact scan_run (step := fun (_ : Unit) b => ((), if b then [true, true] else [false]))
    (q := ()) (q' := ()) (k := 2) (a := true) (w := [false]) rfl rfl n x

private theorem count_run (p : Bool) (n : ℕ) (x : Word) :
    let g := scan (fun p b => if b then (p, []) else (!p, if p then [true] else []))
      (fun _ => [])
    g p (List.replicate n true ++ false :: x) = (if p then [true] else []) ++ g (!p) x := by
  simpa only [Nat.zero_mul, List.replicate_zero, List.nil_append] using
    (scan_run (step := fun p b => if b then (p, []) else (!p, if p then [true] else []))
      (q := p) (q' := !p) (k := 0) (a := true) (w := if p then [true] else []) rfl rfl n x)

/-- The first run of an encoded graph recovers its vertex count. -/
theorem vertices_encodeE (n : ℕ) (es : List (ℕ × ℕ)) : vertices (encodeE n es) = n := by
  rw [vertices, encodeE_eq, GraphColoring.Hardness.ones_unary]

/-- The even-numbered zero count recovers the edge count on any encoded graph. -/
theorem edgeCount_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    edgeCount (encodeE n es) = es.length := by
  rw [edgeCount, encodeE_eq, count_run]
  change (scan _ _ true (edgeBits es)).length = _
  induction es with
  | nil => rfl
  | cons p es ih =>
    obtain ⟨u, v⟩ := p
    rw [HamVerify.edgeBits_cons, count_run, count_run]
    simpa only [Bool.not_true, Bool.not_false, ↓reduceIte, Bool.false_eq_true, List.nil_append,
      List.cons_append, List.length_cons, Nat.succ.injEq] using ih

private def endpoints (es : List (ℕ × ℕ)) :=
  es.flatMap fun p => [List.replicate p.1 true, List.replicate p.2 true]

private theorem runs_edges (es : List (ℕ × ℕ)) :
    runs (edgeBits es) = ((endpoints es).map delimit).flatten := by
  rw [runs, scan_edgeBits (q₂ := ()) (k := 2) (c₁ := 0) (c₂ := 0) rfl rfl rfl rfl,
    edgeBits, List.flatMap_map, ← List.flatMap_def, endpoints, List.flatMap_assoc]
  simp only [Nat.add_zero, List.flatMap_cons, List.flatMap_nil, List.append_nil, delimit_ones,
    List.append_assoc, List.cons_append, List.nil_append]

private theorem read_pair (es : List (ℕ × ℕ)) (i : ℕ) :
    (((endpoints es).getD (2 * i) []).length, ((endpoints es).getD (2 * i + 1) []).length) =
      es.getD i (0, 0) := by
  induction es generalizing i with
  | nil => simp [endpoints]
  | cons p es ih =>
    cases i with
    | zero => simp [endpoints]
    | succ i =>
      rw [Nat.mul_succ]
      exact ih i

/-- Reading the endpoint pairs inverts the public graph encoding, also for empty
graphs and endpoints equal to zero. -/
theorem edges_encodeE (n : ℕ) (es : List (ℕ × ℕ)) : edges (encodeE n es) = es := by
  have h (i : ℕ) : runLength (encodeE n es) (i + 1) =
      ((endpoints es).getD i []).length := by
    have he : runs (encodeE n es) =
        ((List.replicate n true :: endpoints es).map delimit).flatten := by
      rw [encodeE_eq, runs_cons, runs_edges]
      rfl
    rw [runLength, frameAt, he, undelimitBlocks_flatten_delimit, BinaryNatEncoding.bitEncode_nat,
      Computability.decode_encodeNat]
    rfl
  rw [edges, edgeCount_encodeE]
  apply List.ext_getElem (by simp)
  intro i _ hi
  rw [List.getElem_map, List.getElem_range, h, h, read_pair, List.getD_eq_getElem _ _ hi]

/-- Apply `PolyCount.length` to the first frame to compute the vertex count in unary. -/
theorem poly_vertices : PolyCount vertices := by
  have he : vertices = fun s => (firstFrame (runs s)).length := by
    funext s
    induction s with
    | nil => rfl
    | cons b s ih =>
      cases b
      · change 0 = (firstFrame (delimit [] ++ runs s)).length
        rw [firstFrame_delimit]
        rfl
      · change vertices s + 1 = (true :: firstFrame (runs s)).length
        exact congrArg Nat.succ ih
  rw [he]
  exact PolyCount.length ((show IsPolyTime runs from polyScan _ _ ()).comp polyFirstFrame)

/-- Apply `PolyCount.length` to the output of `polyScan` to count edges in unary. -/
theorem poly_edgeCount : PolyCount edgeCount := PolyCount.length (polyScan _ _ false)

/-- By `poly_edgeCount`, the length of the decoded edge list is polynomial in unary. -/
theorem poly_edges_length : PolyCount (fun s => (edges s).length) := by
  simpa only [edges, List.length_map, List.length_range] using poly_edgeCount

/-- For a polynomial word source and polynomial unary index, both endpoint values
at that index are computable in unary in polynomial time, defaulting to zero. -/
theorem poly_endpoints {s : List Bool → List Bool} {i : List Bool → ℕ}
    (hs : IsPolyTime s) (hi : PolyCount i) :
    PolyCount (fun w => ((edges (s w)).getD (i w) (0, 0)).1) ∧
    PolyCount (fun w => ((edges (s w)).getD (i w) (0, 0)).2) := by
  have he (w : Word) : (edges (s w)).getD (i w) (0, 0) =
      if i w < edgeCount (s w) then
        (runLength (s w) (2 * i w + 1), runLength (s w) (2 * i w + 2)) else (0, 0) := by
    by_cases h : i w < edgeCount (s w)
    · rw [edges, List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map, List.getElem_range]
      simp [h]
    · simp [edges, List.getD_eq_getElem?_getD, h]
  have ht (k : ℕ) : PolyCount (fun w => runLength (s w) (2 * i w + k)) :=
    PolyCount.length (polyFrameAt (((PolyCount.const 2).mul hi).add (PolyCount.const k)).binary
      (hs.comp (show IsPolyTime runs from polyScan _ _ ())))
  have hp : IsPolyTime (fun w => decide (i w < edgeCount (s w))) :=
    (hi.add (PolyCount.const 1)).le (poly_edgeCount.precomp hs)
  simp only [he, apply_ite Prod.fst, apply_ite Prod.snd]
  exact ⟨PolyCount.branch hp (ht 1) (PolyCount.const 0),
    PolyCount.branch hp (ht 2) (PolyCount.const 0)⟩

end MetaMathlibExt.Complexity.NPComplete.UnitChainPacking
