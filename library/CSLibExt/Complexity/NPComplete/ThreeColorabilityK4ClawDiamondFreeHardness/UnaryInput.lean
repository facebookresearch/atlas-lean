/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PermutationGeneration.Internal.UnaryRM
public import CSLibExt.Computability.Complexity.PolynomialEncoding.Range

/-!
# Reading the endpoints of an occurrence in a unary graph

Insert one payload bit after each one of the input. Each unary run, including an
empty run, then becomes one frame. Its length is the number it encoded.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree.Circuit

open PermutationGeneration.Internal MetaMathlibExt.BitstringEncoding ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding StreamScan FrameLoop

/-- A bit string represented as a list of Booleans. -/
abbrev Bits := List Bool

/-- Insert a false bit after each true bit, leaving each original false bit in place. -/
def frames : Bits → Bits :=
  scan (fun (_ : Unit) b => ((), if b then [true, false] else [false])) (fun _ => []) ()

/-- The length of frame `j` in the framed tail after the unary vertex count, or zero if the frames
cannot be decoded or the index is out of range. -/
def endpoint (x : Bits) (j : ℕ) : ℕ := (frameAt (bitEncode j) (frames (unTail x))).length

/-- The pair of endpoint lengths at indices `2 * j` and `2 * j + 1` in the framed input tail. -/
def input (x : Bits) (j : ℕ) := (endpoint x (2 * j), endpoint x (2 * j + 1))

private def payloads (es : List (ℕ × ℕ)) : List Bits :=
  es.flatMap fun p => [List.replicate p.1 false, List.replicate p.2 false]

private theorem frames_edges (es : List (ℕ × ℕ)) :
    frames (edgeBits es) = ((payloads es).map delimit).flatten := by
  have run (k : ℕ) (r : Bits) : frames (List.replicate k true ++ false :: r) =
      delimit (List.replicate k false) ++ frames r := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, List.replicate_succ, List.cons_append]
      exact congrArg (fun l => true :: false :: l) ih
  induction es with
  | nil => rfl
  | cons p es ih =>
    have h : edgeBits (p :: es) = List.replicate p.1 true ++ false ::
        (List.replicate p.2 true ++ false :: edgeBits es) := by
      simp [edgeBits, List.append_assoc]
    rw [h, run, run, ih]
    simp [payloads]

/-- On `encodeE n es`, the input function returns the edge at each index of `es` and `(0, 0)` at
every other index. -/
theorem input_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    input (encodeE n es) = fun j => es.getD j (0, 0) := by
  funext j
  simp only [input, endpoint, unTail_encodeE, frames_edges, frameAt,
    undelimitBlocks_flatten_delimit, BinaryNatEncoding.bitEncode_nat,
    Computability.decode_encodeNat]
  induction es generalizing j with
  | nil => simp [payloads, List.getD]
  | cons p es ih =>
    change (((List.replicate p.1 false :: List.replicate p.2 false :: payloads es).getD
        (2 * j) []).length,
      ((List.replicate p.1 false :: List.replicate p.2 false :: payloads es).getD
        (2 * j + 1) []).length) = _
    cases j with
    | zero => simp
    | succ j => simpa only [Nat.mul_succ, List.getD_cons_succ] using ih j

/-- If the input string is computable in polynomial time and the index is computable in polynomial
time in unary, so is the selected endpoint length in unary. -/
theorem polyEndpoint {x : Bits → Bits} {j : Bits → ℕ} (hx : IsPolyTime x) (hj : PolyCount j) :
    PolyCount fun w => endpoint (x w) (j w) := by
  have ht : IsPolyTime unTail := polyScan _ _ _
  have hf : IsPolyTime frames := polyScan _ _ _
  exact PolyCount.length (polyFrameAt hj.binary ((hx.comp ht).comp hf))

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityK4ClawDiamondFree.Circuit
