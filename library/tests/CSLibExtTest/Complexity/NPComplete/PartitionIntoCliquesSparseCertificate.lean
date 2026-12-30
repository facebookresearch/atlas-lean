/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import all CSLibExt.Complexity.NPComplete.PartitionIntoCliquesSparseCertificate

/-!
# The sparse-certificate verifier for PARTITION INTO CLIQUES

These examples run the verifier on encoded instances and certificates, with a check of the edge
list that accepts everything or nothing: acceptance at the exact bound, rejection just below it,
structurally invalid certificates and malformed encodings. They also exercise the edge lookup and
the checks over all pairs and triples of list entries.
-/

namespace CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesSparseCertificate

open Computability MetaMathlibExt.BitstringEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.NPComplete.PartitionIntoCliquesSparseCertificate

private def accepts (ok : List Bool → Bool) (n : ℕ) (E : List (ℕ × ℕ)) (K : ℕ)
    (R : List (ℕ × ℕ)) : Bool :=
  verifyWith ok (bitEncode (n, E, K), bitEncode (R.length, R))

-- A triangle and an isolated vertex: two blocks, with vertices 0 and 2 redirected to 1.
example : accepts (fun _ => true) 4 [(0, 1), (1, 2), (2, 0)] 2 [(0, 1), (2, 1)] = true := by
  decide

-- The check of the edge list is consulted.
example : accepts (fun _ => false) 4 [(0, 1), (1, 2), (2, 0)] 2 [(0, 1), (2, 1)] = false := by
  decide

-- One block fewer fails: the isolated vertex cannot be redirected along an edge.
example : accepts (fun _ => true) 4 [(0, 1), (1, 2), (2, 0)] 1 [(0, 1), (2, 1), (3, 1)] =
    false := by
  decide

-- With no savings required, even a very large edgeless graph needs no redirections.
example : accepts (fun _ => true) 1000000 [] 1000000 [] = true := by decide

-- A redirection must join two vertices of the same block; chains and two targets are rejected.
example : accepts (fun _ => true) 3 [(0, 1), (1, 2)] 1 [(0, 1), (2, 1)] = false := by decide
example : accepts (fun _ => true) 3 [(0, 1), (1, 2)] 1 [(0, 1), (1, 2)] = false := by decide
example : accepts (fun _ => true) 3 [(0, 1), (1, 2)] 1 [(1, 0), (1, 2)] = false := by decide

-- A zero bound, duplicate edges, a false count and malformed encodings are rejected.
example : accepts (fun _ => true) 0 [] 0 [] = false := by decide
example : accepts (fun _ => true) 2 [(0, 1), (1, 0)] 2 [] = false := by decide
example : verifyWith (fun _ => true)
    (bitEncode (2, [(0, 1)], 1), bitEncode (1, ([] : List (ℕ × ℕ)))) = false := by
  decide
example : verifyWith (fun _ => true) ([], bitEncode (0, ([] : List (ℕ × ℕ)))) = false := by
  decide

-- The edge lookup finds an edge in either orientation, and a missing high bit on 2 still
-- matches it.
example : joined (bitEncode ([(0, 2)] : List (ℕ × ℕ))) [false] [] = true := by decide
example : joined (bitEncode ([(0, 2)] : List (ℕ × ℕ))) (bitEncode 2) (bitEncode 0) = true := by
  decide
example : joined (bitEncode ([(0, 2)] : List (ℕ × ℕ))) (bitEncode 1) (bitEncode 0) = false := by
  decide

-- The pair check ranges over all ordered pairs: the first coordinates do not increase from
-- `(2, 3)` to `(0, 1)`.
example : pairs (fun _ a b => decide (decodeNat (firstFrame a) ≤ decodeNat (firstFrame b))) []
    (bitEncode ([(0, 1), (2, 3)] : List (ℕ × ℕ))) = false := by
  decide
example : pairs (fun _ a b => decide (decodeNat (firstFrame a) ≤ decodeNat (firstFrame b))) []
    (bitEncode ([(1, 0), (1, 3)] : List (ℕ × ℕ))) = true := by
  decide

-- The triple check ranges over all ordered triples: three entries with distinct first
-- coordinates are found only when the list has three of them.
private def repeats (_ a b d : List Bool) : Bool :=
  decide (decodeNat (firstFrame a) = decodeNat (firstFrame b) ∨
    decodeNat (firstFrame a) = decodeNat (firstFrame d) ∨
      decodeNat (firstFrame b) = decodeNat (firstFrame d))

example : triples repeats [] (bitEncode ([(0, 5), (1, 5)] : List (ℕ × ℕ))) = true := by decide
example : triples repeats [] (bitEncode ([(0, 5), (1, 5), (2, 5)] : List (ℕ × ℕ))) = false := by
  decide

end CSLibExtTest.Complexity.NPComplete.PartitionIntoCliquesSparseCertificate
