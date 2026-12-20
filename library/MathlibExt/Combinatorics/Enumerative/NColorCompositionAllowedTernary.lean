/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Enumerative.NColorCompositionBinomialSum
import Init.Data.List.SplitOn.Lemmas

/-!
# Ternary words for compositions with two consecutive colors

The cut–join bijection of Hopkins and Wang, Theorem 2, writes a part of size `k` as
`k - 1` identical joins (`1` for color `b`, `2` for color `b + 1`). A `0` marks each
cut. The inverse keeps every segment, including empty ones at cuts or endpoints.

The public declarations retain their original `NColorCompositionsWanted` namespace.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted

/-- **Splitting a ternary string at its zeros, with a prefix.** For strings $w$ and $a$ over
$\{0, 1, 2\}$, write $w = s_0 \, 0 \, s_1 \, 0 \cdots 0 \, s_m$ where $m$ is the number of $0$s
in $w$ and each $s_i$ is a (possibly empty) string without $0$. The result is the list of strings
$a s_0, s_1, \dots, s_m$, in this order, where $a s_0$ is the concatenation of $a$ and $s_0$. -/
def splitZerosAux : List (Fin 3) → List (Fin 3) → List (List (Fin 3))
  | [], acc => [acc]
  | x :: xs, acc =>
      if x = 0 then acc :: splitZerosAux xs [] else
        splitZerosAux xs (acc ++ [x])

/-- **Splitting a ternary string at its zeros.** For a string $w$ over $\{0, 1, 2\}$, the list of
the segments of $w$ obtained by cutting at every $0$: the part before the first $0$, the parts
between consecutive $0$s and the part after the last $0$, in order and including empty parts.
A string with $m$ zeros gives $m + 1$ segments; the empty string gives one empty segment. -/
def splitZeros (w : List (Fin 3)) : List (List (Fin 3)) :=
  splitZerosAux w []

/-- **Admissible ternary strings.** For natural numbers $b$ and $n$, the strings $w$ over
$\{0, 1, 2\}$ of length $n - 1$ (truncated subtraction, so length $0$ when $n = 0$) such that
every segment of $w$ obtained by cutting at its zeros (before the first zero, between
consecutive zeros and after the last zero, empty segments included) either consists only of
$1$s and has length at least $b - 1$, or consists only of $2$s and has length at least $b$.
In particular an empty segment is allowed exactly when $b \le 1$.

This is the segment form of the conditions in Theorem 2 of Hopkins and Wang (no $12$ or $21$
subwords, run-length bounds, and separation of successive zeros). -/
def TernaryAdmissible (b n : ℕ) : Type :=
  { w : List (Fin 3) // w.length = n - 1 ∧
    ∀ seg ∈ splitZeros w,
      ((∀ x ∈ seg, x = 1) ∧ b - 1 ≤ seg.length) ∨
        ((∀ x ∈ seg, x = 2) ∧ b ≤ seg.length) }

private theorem splitZerosAux_eq_splitOnPPrepend (w acc : List (Fin 3)) :
    splitZerosAux w acc = List.splitOnPPrepend (· == 0) w acc.reverse := by
  induction w generalizing acc with
  | nil => simp [splitZerosAux]
  | cons x xs ih =>
    simp only [splitZerosAux, List.splitOnPPrepend_cons_eq_ite, beq_iff_eq]
    split_ifs <;> simp [ih, List.reverse_append]

private theorem splitZeros_eq_splitOn (w : List (Fin 3)) :
    splitZeros w = w.splitOn 0 := by
  simp [splitZeros, splitZerosAux_eq_splitOnPPrepend, List.splitOn_eq_splitOnP]

-- Adding one counts the last segment's terminal position without putting a zero in the word.
private theorem length_intercalate_zero_add_one {segs : List (List (Fin 3))} (h : segs ≠ []) :
    ([0].intercalate segs).length + 1 = (segs.map (fun s => s.length + 1)).sum := by
  induction segs with
  | nil => exact (h rfl).elim
  | cons s ss ih =>
    cases ss with
    | nil => simp
    | cons t ts =>
      have htail := ih (by simp)
      simp only [List.intercalate_cons_cons, List.length_append, List.length_singleton,
        List.map_cons, List.sum_cons] at htail ⊢
      omega

private def partSegment (b : ℕ) (p : ℕ × ℕ) : List (Fin 3) :=
  List.replicate (p.1 - 1) (if p.2 = b then 1 else 2)

-- An empty segment represents a part of size one in the first color, never the second.
private def segmentPart (b : ℕ) (s : List (Fin 3)) : ℕ × ℕ :=
  (s.length + 1, if s.head? = some 2 then b + 1 else b)

private theorem zero_not_mem_partSegment (b : ℕ) (p : ℕ × ℕ) : 0 ∉ partSegment b p := by
  by_cases hc : p.2 = b <;> simp [partSegment, hc, List.mem_replicate]

private theorem partSegment_spec {b : ℕ} {p : ℕ × ℕ}
    (hp : 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ (p.2 = b ∨ p.2 = b + 1)) :
    ((∀ x ∈ partSegment b p, x = 1) ∧ b - 1 ≤ (partSegment b p).length) ∨
      ((∀ x ∈ partSegment b p, x = 2) ∧ b ≤ (partSegment b p).length) := by
  rcases hp with ⟨_, hle, hc | hc⟩
  · left
    simp only [partSegment, hc, ite_true, List.length_replicate]
    exact ⟨fun _ hx => (List.mem_replicate.mp hx).2, by omega⟩
  · right
    have hne : p.2 ≠ b := by omega
    simp only [partSegment, ite_eq_right hne, List.length_replicate]
    exact ⟨fun _ hx => (List.mem_replicate.mp hx).2, by omega⟩

private theorem segmentPart_partSegment {b : ℕ} {p : ℕ × ℕ} (hb : 1 ≤ b)
    (hp : 1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ (p.2 = b ∨ p.2 = b + 1)) :
    segmentPart b (partSegment b p) = p := by
  rcases hp with ⟨hpos, hle, hc | hc⟩
  · apply Prod.ext
    · simp [segmentPart, partSegment]
      omega
    · simp [segmentPart, partSegment, hc, List.head?_replicate]
  · have hk : p.1 - 1 ≠ 0 := by omega
    apply Prod.ext
    · simp [segmentPart, partSegment]
      omega
    · simp [segmentPart, partSegment, hk, hc, List.head?_replicate]

private theorem segmentPart_spec {b : ℕ} {s : List (Fin 3)} (hb : 1 ≤ b)
    (hs : ((∀ x ∈ s, x = 1) ∧ b - 1 ≤ s.length) ∨ ((∀ x ∈ s, x = 2) ∧ b ≤ s.length)) :
    let p := segmentPart b s
    (1 ≤ p.2 ∧ p.2 ≤ p.1 ∧ (p.2 = b ∨ p.2 = b + 1)) ∧ partSegment b p = s := by
  rcases hs with ⟨hmem, hlen⟩ | ⟨hmem, hlen⟩
  · have hh : s.head? ≠ some 2 := by
      rw [List.eq_replicate_of_mem hmem, List.head?_replicate]
      split <;> decide
    exact ⟨⟨by simpa [segmentPart, hh] using hb, by simp only [segmentPart, ite_eq_right hh]; omega,
      Or.inl (by simp [segmentPart, hh])⟩,
      by simpa [partSegment, segmentPart, hh] using (List.eq_replicate_of_mem hmem).symm⟩
  · have hh : s.head? = some 2 := by
      rw [List.eq_replicate_of_mem hmem, List.head?_replicate, ite_eq_right (by omega)]
    exact ⟨⟨by simp [segmentPart, hh], by simpa [segmentPart, hh] using hlen,
      Or.inr (by simp [segmentPart, hh])⟩,
      by simpa [partSegment, segmentPart, hh] using (List.eq_replicate_of_mem hmem).symm⟩

private theorem splitZeros_intercalate_parts {b : ℕ} {parts : List (ℕ × ℕ)}
    (h : parts ≠ []) :
    splitZeros ([0].intercalate (parts.map (partSegment b))) = parts.map (partSegment b) := by
  rw [splitZeros_eq_splitOn]
  apply List.splitOn_intercalate _ _ (by simpa using h)
  simp only [List.forall_mem_map]
  exact fun p _ => zero_not_mem_partSegment b p

private theorem parts_ne_nil {b n : ℕ} (hn : 1 ≤ n) (c : ColorCompAllowed b n) : c.val ≠ [] := by
  intro h
  have := c.property.2
  simp [h] at this
  omega

private def encodeTernary {b n : ℕ} (hn : 1 ≤ n) (c : ColorCompAllowed b n) :
    TernaryAdmissible b n := by
  let segs := c.val.map (partSegment b)
  have hparts := parts_ne_nil hn c
  have hsegs : segs ≠ [] := by simpa [segs] using hparts
  refine ⟨[0].intercalate segs, ?_, ?_⟩
  · have hsum : (segs.map (fun s => s.length + 1)).sum = n := by
      rw [← c.property.2]
      congr 1
      dsimp only [segs]
      rw [List.map_map]
      apply List.map_congr_left
      intro p hp
      have h := c.property.1 p hp
      simp [partSegment]
      omega
    have := length_intercalate_zero_add_one hsegs
    omega
  · dsimp only [segs]
    rw [splitZeros_intercalate_parts hparts]
    simp only [List.forall_mem_map]
    exact fun p hp => partSegment_spec (c.property.1 p hp)

private def decodeTernary {b n : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (w : TernaryAdmissible b n) :
    ColorCompAllowed b n := by
  refine ⟨(splitZeros w.val).map (segmentPart b), ?_, ?_⟩
  · simp only [List.forall_mem_map]
    exact fun s hs => (segmentPart_spec hb (w.property.2 s hs)).1
  · have hsegs : splitZeros w.val ≠ [] := by simp [splitZeros_eq_splitOn]
    have hlen := length_intercalate_zero_add_one hsegs
    rw [splitZeros_eq_splitOn, List.intercalate_splitOn] at hlen
    simpa only [List.map_map, Function.comp_def, segmentPart] using
      (show ((splitZeros w.val).map (fun s => s.length + 1)).sum = n by
        rw [splitZeros_eq_splitOn]
        have := w.property.1
        omega)

private def colorCompAllowedTernaryEquiv {b n : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) :
    ColorCompAllowed b n ≃ TernaryAdmissible b n where
  toFun := encodeTernary hn
  invFun := decodeTernary hb hn
  left_inv c := by
    apply Subtype.ext
    change (splitZeros ([0].intercalate (c.val.map (partSegment b)))).map (segmentPart b) = c.val
    rw [splitZeros_intercalate_parts (parts_ne_nil hn c), List.map_map]
    simpa only [List.map_id] using
      (List.map_congr_left (f := segmentPart b ∘ partSegment b) (g := id)
        fun p hp => segmentPart_partSegment hb (c.property.1 p hp))
  right_inv w := by
    apply Subtype.ext
    change [0].intercalate (((splitZeros w.val).map (segmentPart b)).map (partSegment b)) = w.val
    rw [List.map_map]
    calc
      _ = [0].intercalate (splitZeros w.val) := by
        congr 1
        simpa only [List.map_id] using
          (List.map_congr_left (f := partSegment b ∘ segmentPart b) (g := id)
            fun s hs => (segmentPart_spec hb (w.property.2 s hs)).2)
      _ = w.val := by simp [splitZeros_eq_splitOn]

/-- **Bijection between n-color compositions with colors b, b+1 and ternary strings.** For all
natural numbers $b \ge 1$ and $n \ge 1$, there is a bijection between $\mathrm{CCo}_{b,b+1}(n)$,
the $n$-color compositions of $n$ using only the colors $b$ and $b+1$, and the set of strings of
length $n-1$ over the alphabet $\{0, 1, 2\}$ such that, when the string is cut at each of its
$0$s, every resulting segment (including the possibly empty segments before the first $0$, after
the last $0$, and between adjacent $0$s) either consists only of $1$s and has length at least
$b-1$, or consists only of $2$s and has length at least $b$.

The paper states the condition as: no subword $12$ or $21$, runs of $1$s of length at least
$b-1$, runs of $2$s of length at least $b$, and successive $0$s separated by at least $b-1$
digits. The segment form above also constrains the segments before the first and after the last
$0$; without that, the string $0$ would be a counterexample at $n = 2$, $b = 3$.

Source: Brian Hopkins and Hua Wang, "Allowing or Prohibiting
Two Consecutive Colors in `n`-Color Compositions",
Theorem 2. -/
theorem nonempty_equiv_colorCompAllowed_ternary
    (b n : ℕ) (hb : 1 ≤ b) (hn : 1 ≤ n) :
    Nonempty (ColorCompAllowed b n ≃ TernaryAdmissible b n) :=
  ⟨colorCompAllowedTernaryEquiv hb hn⟩

end MathlibExt.Combinatorics.Enumerative.NColorCompositionsWanted
