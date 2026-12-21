/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Indexing.CanonicalKmerHashing
meta import CSLibExt.Bioinformatics.Indexing.CanonicalKmerHashing

/-! # Quotiented bijective hashing tests

Codes and canonical codes on the source's example, the count of canonical codes at small
lengths, the affine hash and its inverse at `k = 1` and `k = 2`, and the weak-k-mer marking
against a direct evaluation of `IsWeak` on small tables.
-/

namespace Cslib.Bioinformatics.Indexing.CanonicalKmerHashingTest

open CanonicalKmerHashing Cslib.Bioinformatics.Assembly.BidirectedDeBruijn

private abbrev Word := List (Fin 4)
private abbrev A : Fin 4 := 0
private abbrev C : Fin 4 := 1
private abbrev G : Fin 4 := 2
private abbrev T : Fin 4 := 3

-- The source's example: AGCG reads as 38, its reverse complement CGCT as 103, the canonical code.
example : kmerCode [A, G, C, G] = 38 := by decide
example : rc dnaComplement [A, G, C, G] = [C, G, C, T] := by decide
example : kmerCode [C, G, C, T] = 103 := by decide
example : canonicalCode [A, G, C, G] = 103 := by decide
example : canonicalCode [C, G, C, T] = 103 := by decide

private def wordsOfLength : ℕ → List Word
  | 0 => [[]]
  | n + 1 => (wordsOfLength n).flatMap fun w => [A, C, G, T].map (· :: w)

-- Exactly `4 ^ k / 2` canonical codes at odd lengths, all below `4 ^ k`.
#guard ((wordsOfLength 1).map canonicalCode).dedup.length == 2
#guard ((wordsOfLength 3).map canonicalCode).dedup.length == 32
#guard ((wordsOfLength 5).map canonicalCode).dedup.length == 512
#guard (wordsOfLength 5).all fun w => canonicalCode w < 4 ^ 5
-- At even length the self-reverse-complementary words (AT, CG, GC, TA) break the halving.
#guard ((wordsOfLength 2).map canonicalCode).dedup.length == 10

example : {x : ℕ | ∃ w : List (Fin 4), w.length = 3 ∧ canonicalCode w = x}.ncard = 32 :=
  ncard_canonicalCodes (by decide)

-- The rotation exchanges the two `k`-bit halves: `01 11` becomes `11 01` at `k = 2`.
example : rotHalves 2 7 = 13 := by decide
example : ∀ x < 16, rotHalves 2 (rotHalves 2 x) = x := by decide

-- At `k = 1` every odd multiplier and every offset give a bijection of `{0, 1, 2, 3}`.
example : ∀ a < 4, a % 2 = 1 → ∀ b < 4,
    ((List.range 4).map (affineHash 1 a b)).Perm (List.range 4) := by decide

-- At `k = 2`, `5 * 13 = 65 ≡ 1 (mod 16)`, and the inverse formula undoes the hash.
example : ((List.range 16).map (affineHash 2 5 9)).Perm (List.range 16) := by decide
example : ∀ x < 16, affineHashInv 2 13 9 (affineHash 2 5 9 x) = x := by decide
example : ∀ y < 16, affineHash 2 5 9 (affineHashInv 2 13 9 y) = y := by decide
-- An even multiplier is not a bijection.
example : ¬ ((List.range 16).map (affineHash 2 6 9)).Perm (List.range 16) := by decide

-- Quotienting by `p = 3` at `k = 2`: bucket and quotient determine the key.
example : ∀ x < 16, affineHashInv 2 13 9
    (3 * (affineHash 2 5 9 x / 3) + affineHash 2 5 9 x % 3) = x := by decide

-- Hamming distance one.
example : HammingOne [A, C, G] [A, C, T] := by decide
example : ¬ HammingOne [A, C, G] [A, G, T] := by decide
example : ¬ HammingOne [A, C, G] [A, C, G] := by decide
example : ¬ HammingOne [A, C, G] [A, C] := by decide

-- Weak-k-mer marking at `ℓ = 1` (3-mers).
private def hostACG : Word × Origin := ([A, C, G], .host)

-- A difference in the suffix marks both exclusive entries.
#guard weakEntries 1 [hostACG, ([A, C, T], .graft)] == [hostACG, ([A, C, T], .graft)]
-- A difference in the prefix is found through the reverse complements.
#guard weakEntries 1 [hostACG, ([T, C, G], .graft)] == [hostACG, ([T, C, G], .graft)]
-- A difference in the middle letter is found by the second scan.
#guard weakEntries 1 [hostACG, ([A, A, G], .graft)] == [hostACG, ([A, A, G], .graft)]
-- The neighbour may be the reverse complement of the stored word: rc AGT = ACT.
#guard weakEntries 1 [hostACG, ([A, G, T], .graft)] == [hostACG, ([A, G, T], .graft)]
-- A neighbour occurring in both species marks the exclusive entry only.
#guard weakEntries 1 [hostACG, ([A, C, T], .both)] == [hostACG]
-- Neighbours of the same species, or at distance two, mark nothing.
#guard weakEntries 1 [hostACG, ([A, C, T], .host)] == []
#guard weakEntries 1 [hostACG, ([A, T, T], .graft)] == []

-- The marking agrees with a direct evaluation of `IsWeak` on every table of two 3-mers with
-- values host and graft, and on tables of three 3-mers with mixed values.
private def origins : List Origin := [.host, .graft, .both]

#guard (wordsOfLength 3).all fun u => (wordsOfLength 3).all fun v =>
  let tab : List (Word × Origin) := [(u, .host), (v, .graft)]
  weakEntries 1 tab == tab.filter fun e => decide (IsWeak tab e)

#guard ((wordsOfLength 3).take 24).all fun u => ((wordsOfLength 3).drop 24).all fun v =>
  origins.all fun o => origins.all fun o' =>
  let tab : List (Word × Origin) := [(u, o), (v, o'), ([C, A, T], .graft)]
  weakEntries 1 tab == tab.filter fun e => decide (IsWeak tab e)

-- At `ℓ = 2` (5-mers), on the neighbours of one word.
#guard (wordsOfLength 5).all fun v =>
  let tab : List (Word × Origin) := [([A, C, G, T, T], .graft), (v, .host)]
  weakEntries 2 tab == tab.filter fun e => decide (IsWeak tab e)

end Cslib.Bioinformatics.Indexing.CanonicalKmerHashingTest
