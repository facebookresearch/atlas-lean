/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Log

/-!
# Bit cost of correcting a single error with a Hamming check matrix

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.5, Algorithm 2.5.3 and Theorem 2.5.1, p. 42; The book gives a syndrome decoder and an O(n log
n) one-error correction theorem for the full binary Hamming family. Here a two-pass scan is
correct for any distinct nonzero column labels and has an explicit bit-operation bound at
Hamming lengths. -/

public section

namespace Cslib.CodingTheory.LinearCode.HammingScan

open Finset Matrix

local notation "B" => ZMod 2
variable {n r : ℕ}

/-- **Charged syndrome scan.** For a binary matrix with $r$ rows and $n$ columns, fix a word
of length $n$ and a list of positions. Sum the column labels at listed positions carrying a
one; repeated positions are processed with multiplicity. The charge is one bit test per
listed position and $r$ additional bit operations per selected label.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.5, Algorithm 2.5.3, p. 42; the book computes the syndrome using the Hamming check matrix.
Here a scan accumulates selected columns of an arbitrary binary matrix and charges one bit test
per visited position plus r additions per selected column, including repeat visits. -/
@[expose] def scan (H : Matrix (Fin r) (Fin n) B) (y : Fin n → B) :
    List (Fin n) → (Fin r → B) × ℕ
  | [] => (0, 0)
  | i :: is =>
    let s := scan H y is
    if y i = 0 then (s.1, s.2 + 1) else (H.col i + s.1, s.2 + 1 + r)

private lemma scan_spec (H : Matrix (Fin r) (Fin n) B) (y : Fin n → B) (l : List (Fin n))
    (hl : l.Nodup) : (∀ j, (scan H y l).1 j = ∑ i ∈ l.toFinset, H j i * y i) ∧
      (scan H y l).2 ≤ l.length * (r + 1) := by
  induction l with
  | nil => simp [scan]
  | cons i is ih =>
    obtain ⟨hs,hc⟩ := ih hl.of_cons
    have hn : i ∉ is.toFinset := by simpa using (List.nodup_cons.mp hl).1
    by_cases hi : y i = 0
    · have hc' : (scan H y is).2 + 1 ≤ is.length * (r + 1) + (r + 1) := by omega
      simpa [scan, hi, hn, hs, Nat.succ_mul] using hc'
    · have hb : y i = 1 := (show ∀ x : B, x ≠ 0 → x = 1 by decide) _ hi
      have hc' : (scan H y is).2 + 1 + r ≤ is.length * (r + 1) + (r + 1) := by omega
      simpa [scan, hb, hn, hs, Matrix.col_apply, Nat.succ_mul] using hc'

/-- **Two-pass Hamming correction.** Let $H$ be a binary check matrix with $r$ rows and $n$
columns. On input word $y$, scan its bits and add the column label for each one to the syndrome
accumulator. In a second pass complement a bit exactly when its column label equals the
syndrome. Return the output word together with its bit-operation charge: one test per input
bit, $r$ additions per selected column, and $r+2$ units per output bit for comparing its
label and producing the output. This model does not charge allocation or indexing.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.5, Algorithm 2.5.3 and Theorem 2.5.1, p. 42; The book identifies the error index from the
Hamming syndrome and checks the candidate word. Here the second pass compares every column label
against the syndrome, with explicit charges for those comparisons and the output bits rather
than an inverse-label lookup. -/
@[expose] def countedDecode (H : Matrix (Fin r) (Fin n) B) (y : Fin n → B) : (Fin n → B) × ℕ :=
  let z := scan H y (List.finRange n)
  (fun i ↦ if H.col i = z.1 then y i + 1 else y i, z.2 + n * (r + 2))

private lemma computed (H : Matrix (Fin r) (Fin n) B) (y : Fin n → B) :
    (scan H y (List.finRange n)).1 = syndrome H y := by
  funext j
  simpa only [List.toFinset_finRange, syndrome, mulVec, dotProduct] using
    (scan_spec H y _ (List.nodup_finRange n)).1 j

/-- **Single-error recovery for distinct nonzero labels.** Suppose the columns of a binary
$r$-by-$n$ matrix $H$ are nonzero and pairwise distinct. Take any codeword $c$ in its kernel
and add an error word $e$ with at most one nonzero bit. The two-pass decoder returns $c$.
Neither a table of coset leaders nor a search over possible error words is required.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.5, Theorem 2.5.1, p. 42; the theorem gives one-error correction for the Hamming matrix
containing every nonzero r-bit column. Here any binary kernel code with distinct nonzero check
columns is recovered after at most one error, even if some labels are omitted. -/
theorem countedDecode_correct (H : Matrix (Fin r) (Fin n) B) (hn : ∀ i, H.col i ≠ 0)
    (hi : Function.Injective H.col) {c : Fin n → B} (hc : c ∈ ofParityCheck H)
    (e : Fin n → B) (he : hammingNorm e ≤ 1) : (countedDecode H (c + e)).1 = c := by
  funext j
  change (if H.col j = (scan H (c + e) (List.finRange n)).1 then (c+e) j + 1 else (c+e) j) = _
  rw [computed, syndrome_add_of_mem hc]
  by_cases hz : e = 0
  · subst e; simp [syndrome, hn]
  · have hc1 : (univ.filter (fun i ↦ e i ≠ 0)).card = 1 := by
      change (univ.filter (fun i ↦ e i ≠ 0)).card ≤ 1 at he
      have hp : 0 < hammingNorm e := Nat.pos_of_ne_zero (fun h ↦ hz (hammingNorm_eq_zero.mp h))
      change 0 < (univ.filter (fun i ↦ e i ≠ 0)).card at hp; omega
    obtain ⟨i,hh⟩ := card_eq_one.mp hc1
    have hmem (k : Fin n) : e k ≠ 0 ↔ k = i := by
      simpa only [mem_filter, mem_univ, true_and, mem_singleton] using
        (show k ∈ univ.filter (fun v ↦ e v ≠ 0) ↔ k ∈ ({i} : Finset (Fin n)) by rw [hh])
    have ei : e = Pi.single i 1 := by
      funext k; by_cases h : k = i
      · subst k; simpa using (show ∀ x : B, x ≠ 0 → x = 1 by decide) _ ((hmem i).mpr rfl)
      · simp [Pi.single_eq_of_ne h, not_ne_iff.mp (mt (hmem k).mp h)]
    rw [ei]; simp only [syndrome, mulVec_single_one, hi.eq_iff, Pi.add_apply]
    by_cases h : j = i
    · subst j; simp [add_assoc, show (1 : B) + 1 = 0 by decide]
    · simp [h]

/-- **Bit bound at every Hamming length.** Let the columns of a binary check matrix $H$ enumerate
all nonzero $r$-bit labels once, and let $n$ be its length. For every received word the
charged work of the two-pass decoder is at most $n(2\log_2(n+1)+3)$. The logarithm here is
integral because $n+1=2^r$. A selected column costs $r$ bit additions, and the bound charges
all $r$ comparisons even for a label that could be rejected early.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§2.5, Algorithm 2.5.3 and Theorem 2.5.1, p. 42; The book proves O(n log n) decoding time at
lengths n=2^r−1. Here scanning and comparing labels costs at most n(2 log₂(n+1)+3) in the
specified bit-operation model; the explicit constant and charging convention belong to this
implementation. -/
theorem countedDecode_cost (H : Matrix (Fin r) (Fin n) B) (hn : ∀ i, H.col i ≠ 0)
    (hlabels : Function.Bijective (fun i ↦ (⟨H.col i, hn i⟩ : {v : Fin r → B // v ≠ 0})))
    (y : Fin n → B) : (countedDecode H y).2 ≤ n * (2 * Nat.log 2 (n + 1) + 3) := by
  have card := Fintype.card_congr (Equiv.ofBijective _ hlabels)
  simp [Fintype.card_subtype_compl] at card
  have hp : 0 < 2 ^ r := by positivity
  have hc : n + 1 = 2 ^ r := by omega
  rw [hc, Nat.log_pow (by decide : 1 < 2)]
  have h := (scan_spec H y _ (List.nodup_finRange n)).2
  simp only [List.length_finRange] at h
  change (scan H y (List.finRange n)).2 + _ ≤ _
  nlinarith only [h]

end Cslib.CodingTheory.LinearCode.HammingScan
