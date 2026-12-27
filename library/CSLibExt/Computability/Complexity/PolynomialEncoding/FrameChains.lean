/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
public import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat

/-!
# Marks of frames and lists of Booleans in polynomial-time verifiers

A verifier in a proof of membership in NP reads its input as frames: the self-delimiting forms
`δ(p) = (true, p₁, …, true, pₙ, false)` of bit strings `p = (p₁, …, pₙ)`, which the loops of
`Cslib.Complexity.PolynomialEncoding.FrameLoop` run over. This module holds lemmas that such
verifiers share when they count bits.

* **Marks.** The frame transformer `StreamScan.blocks` writes one frame for each frame whose
  payload ends in `true` (`trueMarks`, `trueMarks_flatten_delimit`): one for each entry `true` of
  a raw list of Booleans (`trueMarks_of_bitDecode_bools`), which is the concatenation of the
  one-bit frames of its entries (`eq_flatten_of_bitDecode_bools`). FrameLoop's `frameLt` and
  `frameCountEq` compare such counts with binary numbers (`frameLt_replicate`,
  `frameCountEq_replicate`).
* **Lists.** `all_zip_map_self` and `decide_length_eq_and_all_zip_beq`, two special cases of
  Mathlib's `List.forall₂_iff_zip`.

Source: derived here.
-/

public section

namespace Cslib.Complexity.PolynomialEncoding.FrameChains

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan (blocks blocks_frame polyBlocks)

/-! ### Decoded lists -/

/-- **A raw list of Booleans is a sequence of one-bit frames.** Write $uv$ for the concatenation of
bit strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. The canonical bitstring encoding of a
Boolean $b$ is the one-bit string $(b)$, and that of lists of Booleans decodes a bit string $y$ as
the list $(b_1, \dots, b_k)$ exactly when $y = \delta((b_1)) \cdots \delta((b_k))$. So a bit string
that decodes as $(b_1, \dots, b_k)$ is $\delta((b_1)) \cdots \delta((b_k))$, the concatenation of
the frames whose payloads are the single bits $b_1, \dots, b_k$.

Source: derived here. -/
theorem eq_flatten_of_bitDecode_bools {y B : List Bool}
    (h : bitDecode (α := List Bool) y = some B) : y = (B.map fun b => delimit [b]).flatten := by
  change (undelimitBlocks y).bind (List.mapM bitDecode) = some B at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [blocks_decode_sound hps]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hps hm
  induction hf with
  | nil => rfl
  | cons hba _ ih => simp [bool_eq_of_decode hba, ih]

/-! ### Marks of the frames that end in `true` -/

/-- **One mark for each frame that ends in true.** Write $uv$ for the concatenation of bit strings
$u$ and $v$, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for
the self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Every bit string $x$ is
$\delta(x_1) \cdots \delta(x_k) t$ for some $k \ge 0$, bit strings $x_1, \dots, x_k$ and a tail $t$
that holds no complete frame: $t = (\mathrm{true}, q_1, \dots, \mathrm{true}, q_m)$ or
$t = (\mathrm{true}, q_1, \dots, \mathrm{true}, q_m, \mathrm{true})$ for some $m \ge 0$ and bits
$q_1, \dots, q_m$. The map $\mathrm{trueMarks}$ sends $x$ to the bit string that has one entry
$\mathrm{false}$ for each $i \le k$ such that $x_i$ is nonempty and ends in $\mathrm{true}$, and no
other entries: the other frames and the tail $t$ produce nothing. The mark $(\mathrm{false})$ is
$\delta$ of the empty bit string, so $\mathrm{trueMarks}(x)$ is again a sequence of frames, one
empty frame for each frame of $x$ that ends in $\mathrm{true}$.

Source: derived here. -/
def trueMarks : List Bool → List Bool :=
  blocks [] (fun _ => []) (fun o => if o = some true then [false] else [])

-- `trueMarks` as the frame transformer it is defined as.
theorem trueMarks_def :
    trueMarks = blocks [] (fun _ => []) (fun o => if o = some true then [false] else []) := by
  rw [trueMarks]

/-- **Marking the frames that end in true is polynomial-time.** Write $uv$ for the concatenation of
bit strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Every bit string $x$ is
$\delta(x_1) \cdots \delta(x_k) t$ for some $k \ge 0$, bit strings $x_1, \dots, x_k$ and a tail $t$
that holds no complete frame: $t = (\mathrm{true}, q_1, \dots, \mathrm{true}, q_m)$ or
$t = (\mathrm{true}, q_1, \dots, \mathrm{true}, q_m, \mathrm{true})$ for some $m \ge 0$ and bits
$q_1, \dots, q_m$. The map $\mathrm{trueMarks}$ sends $x$ to the bit string that has one entry
$\mathrm{false}$ for each $i \le k$ such that $x_i$ is nonempty and ends in $\mathrm{true}$, and no
other entries: the other frames and the tail $t$ produce nothing. The map $\mathrm{trueMarks}$ is
polynomial-time computable with respect to the canonical bitstring encodings of bit strings. This
is the instance of `StreamScan.polyBlocks`, by which every frame transformer `StreamScan.blocks`
is polynomial-time.

Source: derived here. -/
theorem isPolyTime_trueMarks : IsPolyTime trueMarks := polyBlocks _ _ _

/-- **The marks of a sequence of frames.** Write $uv$ for the concatenation of bit strings $u$ and
$v$, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Let $\mathrm{trueMarks}$ be the map
that sends a bit string to one entry $\mathrm{false}$ for each of its complete frames whose payload
is nonempty and ends in $\mathrm{true}$, and to nothing else. For bit strings $p_1, \dots, p_k$,
$\mathrm{trueMarks}(\delta(p_1) \cdots \delta(p_k))$ is the bit string of $m$ entries
$\mathrm{false}$, where $m$ is the number of indices $i$ such that $p_i$ is nonempty and its last
bit is $\mathrm{true}$.

Source: derived here. -/
theorem trueMarks_flatten_delimit (ps : List (List Bool)) :
    trueMarks (ps.map delimit).flatten =
      List.replicate (ps.countP fun p => p.getLast? = some true) false := by
  induction ps with
  | nil => simp [trueMarks]
  | cons p ps ih =>
    rw [List.map_cons, List.flatten_cons, trueMarks, blocks_frame, ← trueMarks, ih,
      List.countP_cons]
    by_cases hp : p.getLast? = some true <;> simp [hp, List.replicate_succ]

/-- **The marks of a raw list of Booleans.** Write $uv$ for the concatenation of bit strings $u$ and
$v$, and $\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. The canonical bitstring encoding of a
Boolean $b$ is the one-bit string $(b)$, and that of lists of Booleans decodes a bit string $y$ as
the list $(b_1, \dots, b_k)$ exactly when $y = \delta((b_1)) \cdots \delta((b_k))$. Let
$\mathrm{trueMarks}$ be the map that sends a bit string to one entry $\mathrm{false}$ for each of
its complete frames whose payload is nonempty and ends in $\mathrm{true}$, and to nothing else. If a
bit string $y$ decodes as the list $(b_1, \dots, b_k)$ of Booleans, then $\mathrm{trueMarks}(y)$ is
the bit string of $m$ entries $\mathrm{false}$, where $m$ is the number of indices $i$ with
$b_i = \mathrm{true}$.

Source: derived here. -/
theorem trueMarks_of_bitDecode_bools {y B : List Bool}
    (h : bitDecode (α := List Bool) y = some B) :
    trueMarks y = List.replicate (B.count true) false := by
  rw [eq_flatten_of_bitDecode_bools h]
  have he : (B.map fun b => delimit [b]).flatten = ((B.map fun b => [b]).map delimit).flatten := by
    rw [List.map_map]
    rfl
  rw [he, trueMarks_flatten_delimit, List.countP_map, List.count_eq_countP]
  congr 2
  funext b
  cases b <;> rfl

/-- **The encoding of a list of zeros.** Under the canonical bitstring encoding of natural numbers,
$0$ is encoded as the empty bit string, and under that of lists of natural numbers a list
$(a_1, \dots, a_n)$ is encoded as the concatenation of the self-delimiting forms of the encodings of
$a_1, \dots, a_n$, where the self-delimiting form of a bit string $p = (p_1, \dots, p_m)$ is
$(\mathrm{true}, p_1, \dots, \mathrm{true}, p_m, \mathrm{false})$. So the list of $n$ zeros is
encoded as the bit string of $n$ entries $\mathrm{false}$.

Source: derived here. -/
theorem bitEncode_replicate_zero (n : ℕ) :
    bitEncode (List.replicate n (0 : ℕ)) = List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change delimit (bitEncode (0 : ℕ)) ++ bitEncode (List.replicate n (0 : ℕ)) = _
    rw [ih]
    rfl

/-- **A binary number below a count of empty frames.** Write $uv$ for the concatenation of bit
strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Write $\mathrm{val}(p)$ for the
natural number that the binary decoding of natural numbers assigns to a bit string $p$, canonical or
not: reading $\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$,
and $p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. For bit strings $j$ and $x$, $\mathrm{frameLt}(j, x)$
is $\mathrm{true}$ exactly when $x = \delta(x_1) \cdots \delta(x_k)$ for some $k \ge 0$ and bit
strings $x_1, \dots, x_k$ with $\mathrm{val}(j) < k$, and $\mathrm{false}$ otherwise. The bit string
of $n$ entries $\mathrm{false}$ is $n$ frames with empty payloads, so on it
$\mathrm{frameLt}(j, \cdot)$ is $\mathrm{true}$ exactly when $\mathrm{val}(j) < n$.

Source: derived here. -/
theorem frameLt_replicate (n : ℕ) (j : List Bool) :
    frameLt j (List.replicate n false) = decide (decodeNat j < n) := by
  have hc : bitDecode (α := List ℕ) (List.replicate n false) = some (List.replicate n 0) := by
    rw [← bitEncode_replicate_zero, bitDecode_bitEncode]
  rw [frameLt_decode hc, List.length_replicate]

/-- **A binary number equal to a count of empty frames.** Write $uv$ for the concatenation of bit
strings $u$ and $v$, and
$\delta(p) = (\mathrm{true}, p_1, \dots, \mathrm{true}, p_n, \mathrm{false})$ for the
self-delimiting form of a bit string $p = (p_1, \dots, p_n)$. Write $\mathrm{val}(p)$ for the
natural number that the binary decoding of natural numbers assigns to a bit string $p$, canonical or
not: reading $\mathrm{true}$ as $1$ and $\mathrm{false}$ as $0$, the empty bit string has value $0$,
and $p = (p_0, \dots, p_m)$ has value $\sum_{i < m} p_i 2^i + 2^m$ if $p_m = 1$ and
$\sum_{i < m} p_i 2^i + 2^{m+1}$ if $p_m = 0$. For bit strings $d$ and $x$,
$\mathrm{frameCountEq}(d, x)$ is $\mathrm{true}$ exactly when $x = \delta(x_1) \cdots \delta(x_k)$
for some $k \ge 0$ and bit strings $x_1, \dots, x_k$ with $k = \mathrm{val}(d)$, and
$\mathrm{false}$ otherwise. The bit string of $n$ entries $\mathrm{false}$ is $n$ frames with empty
payloads, so on it $\mathrm{frameCountEq}(d, \cdot)$ is $\mathrm{true}$ exactly when
$n = \mathrm{val}(d)$.

Source: derived here. -/
theorem frameCountEq_replicate (n : ℕ) (d : List Bool) :
    frameCountEq d (List.replicate n false) = decide (n = decodeNat d) := by
  have hc : bitDecode (α := List ℕ) (List.replicate n false) = some (List.replicate n 0) := by
    rw [← bitEncode_replicate_zero, bitDecode_bitEncode]
  rw [frameCountEq_decode hc, List.length_replicate]

/-! ### Lists -/

/-- **A list zipped with its own image.** Let $\ell = (a_1, \dots, a_k)$ be a list with entries in a
type $\alpha$, let $g$ be a map from $\alpha$ to a type $\beta$, and let $P$ be a map from pairs of
an element of $\alpha$ and an element of $\beta$ to the Booleans. The zip of $\ell$ with
$(g(a_1), \dots, g(a_k))$ is $((a_1, g(a_1)), \dots, (a_k, g(a_k)))$, so checking $P$ on every pair
of that zip gives the same Boolean as checking $P(a_i, g(a_i))$ for every $i \le k$. This is the
case of Mathlib's `List.forall₂_iff_zip` for the relation $P(a, b) = \mathrm{true}$ between $\ell$
and $(g(a_1), \dots, g(a_k))$.

Source: derived here. -/
theorem all_zip_map_self {α β : Type} (l : List α) (g : α → β) (P : α → β → Bool) :
    ((l.zip (l.map g)).all fun q => P q.1 q.2) = l.all fun a => P a (g a) := by
  apply Bool.eq_iff_iff.mpr
  simpa [Prod.forall] using
    (List.forall₂_iff_zip (R := fun a b => P a b = true) (l₁ := l) (l₂ := l.map g)).symm

/-- **Equal lists, entry by entry.** Let $\alpha$ be a type with decidable equality, and let
$\ell = (a_1, \dots, a_k)$ and $\ell' = (a'_1, \dots, a'_{k'})$ be lists with entries in $\alpha$.
The Boolean that is $\mathrm{true}$ exactly when $k = k'$ and $a_i = a'_i$ for every
$i \le \min(k, k')$, the positions of the zip of $\ell$ and $\ell'$, equals the Boolean that is
$\mathrm{true}$ exactly when $\ell = \ell'$. This is the case of Mathlib's `List.forall₂_iff_zip`
for the equality relation.

Source: derived here. -/
theorem decide_length_eq_and_all_zip_beq {α : Type} [DecidableEq α] (l l' : List α) :
    (decide (l.length = l'.length) && (l.zip l').all fun q => q.1 == q.2) = decide (l = l') := by
  apply Bool.eq_iff_iff.mpr
  simpa [Prod.forall] using (List.forall₂_iff_zip (R := Eq) (l₁ := l) (l₂ := l')).symm

end Cslib.Complexity.PolynomialEncoding.FrameChains
