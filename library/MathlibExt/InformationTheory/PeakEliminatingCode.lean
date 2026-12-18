/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Bool.Basic
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.Lex
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Instances.ENNReal.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Removing large atoms by a bitstring injection

A nonempty list represents the law of a uniformly drawn entry; duplicates are separate
probability tickets. Computing both cumulative endpoints takes one count scan of the list,
not a unit-cost oracle for real numbers. The heavy case locates the first dyadic midpoint
strictly inside the interval. Equality with an endpoint descends into the occupied half,
so the construction does not depend on how a dyadic rational is written in binary.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
January 2007 web draft, Lemma 15.9, printed p. 275, <https://theory.cs.princeton.edu/complexity/book.pdf>.
The representation here is an explicit finite table, not an oracle for a general distribution.
-/

public section

namespace InformationTheory.PeakElimination

private abbrev Word := List Bool

-- Integers a and m represent the interval [a/N,(a+m)/N] in the current unit cell.
-- The second component counts integer comparisons that select a half of this cell.
private def descend (N : ℕ) : ℕ → ℕ → ℕ → Word × ℕ
  | 0, _, _ => ([], 0)
  | d + 1, a, m =>
    if 2 * (a + m) ≤ N then
      let recResult := descend N d (2 * a) (2 * m)
      (false :: recResult.1, recResult.2 + 1)
    else if N ≤ 2 * a then
      let recResult := descend N d (2 * a - N) (2 * m)
      (true :: recResult.1, recResult.2 + 2)
    else ([], 2)

private def center : Word → ℚ
  | [] => 1 / 2
  | false :: s => center s / 2
  | true :: s => (1 + center s) / 2

private theorem work_bound (N d a m : ℕ) : (descend N d a m).2 ≤ 2 * d ∧
    (descend N d a m).1.length ≤ d := by
  induction d generalizing a m with
  | zero => simp [descend]
  | succ d ih =>
    rw [descend]
    split
    · obtain ⟨hc, hl⟩ := ih (2 * a) (2 * m); exact ⟨by dsimp only; omega, by simpa using hl⟩
    · split
      · obtain ⟨hc, hl⟩ := ih (2 * a - N) (2 * m); exact ⟨by dsimp only; omega, by simpa using hl⟩
      · exact ⟨by omega, by simp⟩

private theorem locate (N d a m : ℕ) (ha : a + m ≤ N) (hm : N < m * 2 ^ d) :
    let s := (descend N d a m).1
    m * 2 ^ s.length ≤ N ∧ (a : ℚ) < N * center s ∧ N * center s < a + m := by
  induction d generalizing a m with
  | zero => simp at hm; omega
  | succ d ih =>
    have hh : N < (2 * m) * 2 ^ d := by simpa only [pow_succ, mul_left_comm, mul_assoc,
      mul_comm] using hm
    rw [descend]
    split
    · rename_i h
      obtain ⟨hsize, hlo, hhi⟩ := ih (2 * a) (2 * m) (by omega) hh
      dsimp only [List.length_cons, center, Prod.fst] at *
      push_cast at hlo hhi
      refine ⟨?_, by linarith, by linarith⟩
      simpa only [pow_succ, mul_left_comm, mul_assoc, mul_comm] using hsize
    · split
      · rename_i h
        obtain ⟨hsize, hlo, hhi⟩ := ih (2 * a - N) (2 * m) (by omega) hh
        dsimp only [List.length_cons, center, Prod.fst] at *
        rw [Nat.cast_sub h] at hlo hhi
        push_cast at hlo hhi
        refine ⟨?_, by linarith, by linarith⟩
        simpa only [pow_succ, mul_left_comm, mul_assoc, mul_comm] using hsize
      · rename_i hn
        dsimp only [List.length_nil, center, Prod.fst]
        refine ⟨by simpa using (show m ≤ N by omega), ?_, ?_⟩
        · have h : (2 : ℚ) * a < N := by exact_mod_cast (show 2 * a < N by omega)
          linarith
        · have h : (N : ℚ) < 2 * (a + m) := by exact_mod_cast (show N < 2 * (a + m) by omega)
          linarith

private def lower (T : List Word) (x : Word) := T.countP fun a ↦ decide (a < x)

private theorem upper_count (T : List Word) (x : Word) :
    lower T x + T.count x = T.countP (fun a ↦ decide (a ≤ x)) := by
  induction T with
  | nil => rfl
  | cons a T ih =>
    simp only [lower, List.countP_cons, List.count_cons, decide_eq_true_eq, beq_iff_eq] at *
    rcases lt_trichotomy a x with h | rfl | h
    · simp [h, h.le, h.ne, ih, Nat.add_right_comm]
    · simp [← Nat.add_assoc, ih]
    · simp [h.not_ge, h.not_gt, h.ne', ih]

private theorem bounded (T : List Word) (x : Word) : lower T x + T.count x ≤ T.length :=
  (upper_count T x).trans_le List.countP_le_length

private theorem ordered (T : List Word) {x z : Word} (hxz : x < z) :
    lower T x + T.count x ≤ lower T z := by
  rw [upper_count]
  exact List.countP_mono_left fun _ _ h ↦ decide_eq_true ((of_decide_eq_true h).trans_lt hxz)

-- Compute the two endpoint counts in one scan, keeping the actual number of word comparisons.
private def tally (x : Word) : List Word → (ℕ × ℕ) × ℕ
  | [] => ((0, 0), 0)
  | a :: T =>
    let ((l, m), c) := tally x T
    if a < x then ((l + 1, m), c + 1)
    else if a = x then ((l, m + 1), c + 2) else ((l, m), c + 2)

private theorem tally_spec (x : Word) (T : List Word) :
    (tally x T).1 = (lower T x, T.count x) ∧ (tally x T).2 ≤ 2 * T.length := by
  induction T with
  | nil => exact ⟨rfl, le_refl 0⟩
  | cons a T ih =>
    obtain ⟨h, hc⟩ := ih
    cases hr : tally x T with | mk p c =>
      cases p with | mk l m =>
        simp only [hr, Prod.mk.injEq] at h hc
        obtain ⟨rfl, rfl⟩ := h
        by_cases ha : a < x
        · simp [tally, hr, lower, ha, ha.ne, Nat.mul_add]; omega
        · by_cases he : a = x
          · subst a; simp [tally, hr, lower, Nat.mul_add]; omega
          · simp [tally, hr, lower, ha, he, Nat.mul_add]; omega

-- Test the threshold by doubling the mass until either it is too big or the length runs out.
-- No exponentially large denominator is materialized.
private def light (N : ℕ) : ℕ → ℕ → Bool × ℕ
  | 0, m => (decide (m ≤ N), 1)
  | d + 1, m => if N < m then (false, 1) else
      let p := light N d (2 * m)
      (p.1, p.2 + 1)

private theorem light_spec (N d m : ℕ) : ((light N d m).1 = true ↔ m * 2 ^ d ≤ N) ∧
    (light N d m).2 ≤ d + 1 := by
  induction d generalizing m with
  | zero => simp [light]
  | succ d ih =>
    obtain ⟨hr, hc⟩ := ih (2 * m)
    rw [light]
    split
    · rename_i h
      have hm : m ≤ m * 2 ^ (d + 1) := Nat.le_mul_of_pos_right _ (by positivity)
      simp [show ¬m * 2 ^ (d + 1) ≤ N by omega]
    · simpa only [pow_succ, mul_comm, mul_assoc, mul_left_comm] using
        And.intro hr (Nat.succ_le_succ hc)

/-- **Encoding from exact rational cumulative endpoints.**
For a binary word $x$ of length $d$, let its adjacent cumulative probabilities be $a/N$ and
$(a+m)/N$, with natural $a,m,N$, $N>0$, and $a+m\le N$. Given these integers, test the light
condition $2^d m\le N$ by bounded doubling. A light word becomes $0x$. A heavy word becomes a
one tag followed by the dyadic cell whose midpoint first splits the interval strictly. The
second component counts integer comparisons after the endpoints have been supplied.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §15.2, Lemma 15.9, p. 275,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For a polynomial-time computable distribution the text gives an injective code of length at
most $|x|+1$ with each output mass at most $2^{1-|y|}$. The exact integer-endpoint bisection
algorithm and the count of comparisons after receiving those endpoints are defined here. -/
def fromInterval (x : List Bool) (N a m : ℕ) : List Bool × ℕ :=
  let l := light N x.length m
  if l.1 then (false :: x, l.2) else
    let s := descend N x.length a m
    (true :: s.1, l.2 + s.2)

private theorem interval_descr (x : Word) (N a m : ℕ) : (fromInterval x N a m).1 =
    if m * 2 ^ x.length ≤ N then false :: x else true :: (descend N x.length a m).1 := by
  simp only [fromInterval, (light_spec ..).1]; split <;> rfl

/-- **Peak-eliminating binary code with a comparison count.**
Let $T$ be an explicit list of binary words, with repetitions allowed, and $x$ any binary word.
Scan $T$ in lexicographic comparison with $x$ to obtain the counts $a$ below $x$ and $m$ equal
to $x$. Write $N=|T|$ and $d=|x|$. If $2^d m\le N$, return $0x$. Otherwise start with the unit
cell and bisect while the interval $[a/N,(a+m)/N]$ fits in one half. Stop at an interior
midpoint and return $1$ followed by the path of left and right choices. At equality use the
containing half; no binary expansion of an endpoint is chosen. For $N=0$ all words are light.
The second result counts word comparisons in the scan and integer comparisons in the threshold
and midpoint tests, not comparisons performed internally by a word comparison.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §15.2, Lemma 15.9, p. 275,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For a polynomial-time computable distribution the text gives an injective code of length at
most $|x|+1$ with each output mass at most $2^{1-|y|}$. The ticket-list model, repeated
tickets, strict interior separator and operational count are specified here. -/
def encodeWithCost (T : List (List Bool)) (x : List Bool) : List Bool × ℕ :=
  let p := tally x T
  let r := fromInterval x T.length p.1.1 p.1.2
  (r.1, p.2 + r.2)

/-- **Bitstring injection obtained by eliminating large atoms.**
For an explicit list of equally weighted binary-word tickets $T$, keep the word component
of the peak-elimination algorithm. Light words (including absent ones) receive a zero tag;
heavy words receive a one tag and a dyadic cell name. The domain consists of all binary words,
including the empty word, not just entries of $T$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §15.2, Lemma 15.9, p. 275,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For a polynomial-time computable distribution the text gives an injective code of length at
most $|x|+1$ with each output mass at most $2^{1-|y|}$. The executable code on all finite
words induced by an explicit finite ticket table is defined here. -/
def encode (T : List (List Bool)) (x : List Bool) := (encodeWithCost T x).1

private theorem descr (T : List Word) (x : Word) : encode T x =
    if T.count x * 2 ^ x.length ≤ T.length then false :: x
    else true :: (descend T.length x.length (lower T x) (T.count x)).1 := by
  simp only [encode, encodeWithCost, (tally_spec x T).1, interval_descr]

private theorem distinct_heavy (T : List Word) {x z : Word} (hlt : x < z)
    (hx : T.length < T.count x * 2 ^ x.length) (hz : T.length < T.count z * 2 ^ z.length) :
    (descend T.length x.length (lower T x) (T.count x)).1 ≠
      (descend T.length z.length (lower T z) (T.count z)).1 := by
  intro h
  have h₁ := (locate _ _ _ _ (bounded T x) hx).2.2
  have h₂ := (locate _ _ _ _ (bounded T z) hz).2.1
  have h₃ : (lower T x : ℚ) + T.count x ≤ lower T z := by exact_mod_cast ordered T hlt
  rw [h] at h₁
  linarith

/-- **Injectivity and length control on every binary input.**
For an explicit list $T$ of binary-word tickets, encoding is injective on all finite binary
words and increases the length of any word by at most one. Repeated tickets do not denote
distinct input words. The two endpoints of any heavy atom straddle the midpoint of its returned
cell strictly; thus even adjacent atoms with a common endpoint cannot share that cell.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §15.2, Lemma 15.9, p. 275,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For a polynomial-time computable distribution the text gives an injective code of length at
most $|x|+1$ with each output mass at most $2^{1-|y|}$. The length and injectivity claims are
proved here for the explicit table representation, including endpoint ties. -/
theorem injective_length (T : List (List Bool)) : Function.Injective (encode T) ∧
    ∀ x, (encode T x).length ≤ x.length + 1 := by
  constructor
  · intro x z h
    rw [descr, descr] at h
    split at h <;> split at h <;> simp_all only [List.cons.injEq, Bool.false_eq_true,
      Bool.true_eq_false, false_and, true_and, not_le]
    rename_i hx hz
    rcases lt_trichotomy x z with hs | he | hs
    · exact (distinct_heavy T hs hx hz h).elim
    · exact he
    · exact (distinct_heavy T hs hz hx h.symm).elim
  · intro x
    rw [descr]; split
    · rfl
    · exact Nat.succ_le_succ (work_bound ..).2

/-- **Comparison budget for the explicit-table encoder.**
On a word of length $d$ with $N$ explicitly listed tickets, the algorithm uses at most
$2N+3d+1$ comparisons: at most two word comparisons per ticket, at most $d+1$ integer tests
of the heavy threshold and at most $2d$ midpoint comparisons. Each word comparison inspects at
most $d+1$ paired positions. The arithmetic uses counting, doubling and subtraction of
nonnegative integers; the current interval endpoints are at most $N$ before doubling. Thus
this is a polynomial procedure in the explicit input size, not a bound for succinct tables.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §15.2, Lemma 15.9, p. 275,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For a polynomial-time computable distribution the text gives an injective code of length at
most $|x|+1$ with each output mass at most $2^{1-|y|}$. The bound of $2N+3d+1$ word or integer
comparisons is proved here for $N$ listed tickets; no such cost is stated by the source. -/
theorem comparisons_le (T : List (List Bool)) (x : List Bool) :
    (encodeWithCost T x).2 ≤ 2 * T.length + 3 * x.length + 1 := by
  have h₁ := (tally_spec x T).2
  have h₂ := (light_spec T.length x.length (tally x T).1.2).2
  have h₃ := (work_bound T.length x.length (tally x T).1.1 (tally x T).1.2).1
  simp only [encodeWithCost, fromInterval]; split <;> dsimp only <;> omega

/-- **Every output atom of the coded distribution is small.**
Draw one position uniformly from a nonempty finite list $T$ of binary words, allowing repeated
words. Apply the peak-eliminating code to that word. For every finite binary string $y$, the
probability of obtaining $y$ is at most $2/2^{|y|}$, including when no word maps to $y$. The
probability is its multiplicity in the transformed ticket list divided by the original size.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §15.2, Lemma 15.9, p. 275,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For a polynomial-time computable distribution the text gives an injective code of length at
most $|x|+1$ with each output mass at most $2^{1-|y|}$. The output-mass inequality is proved
here for the uniform ticket experiment with possible repeated words. -/
theorem output_probability_le (T : List (List Bool)) (hT : T ≠ []) (y : List Bool) :
    (((T.map (encode T)).count y : ℚ) / T.length) ≤ 2 / 2 ^ y.length := by
  have hN : 0 < T.length := List.length_pos_iff.mpr hT
  rw [div_le_div_iff₀ (by exact_mod_cast hN) (by positivity)]
  suffices h : (T.map (encode T)).count y * 2 ^ y.length ≤ 2 * T.length by exact_mod_cast h
  by_cases hy : ∃ x, encode T x = y
  · obtain ⟨x, rfl⟩ := hy
    rw [List.count_map_of_injective T _ (injective_length T).1]
    rw [descr]; split
    · rename_i h
      simp only [List.length_cons, pow_succ, ← Nat.mul_assoc]; omega
    · rename_i h
      have hsize := (locate _ _ _ _ (bounded T x) (Nat.lt_of_not_ge h)).1
      simp only [List.length_cons, pow_succ, ← Nat.mul_assoc]; omega
  · rw [List.count_eq_zero_of_not_mem (fun hm ↦ by
      obtain ⟨x, _, hx⟩ := List.mem_map.mp hm; exact hy ⟨x, hx⟩)]
    simp

/-- **Peak elimination for a binary-word law with exact rational cumulative intervals.**
Let $P$ be any probability mass function on finite binary words. For each word $x$ let its
interval have endpoints $a_x/N_x$ and $(a_x+m_x)/N_x$ in $[0,1]$, with nonnegative integer
numerators, positive denominator, and width equal to the atom probability. Suppose intervals
occur without interior overlap in lexicographic order. Encoding from those integers gives an
injection $g$ on all words, with $|g(x)|\le |x|+1$ and output mass at any $y$ at most
$2/2^{|y|}$. After obtaining the endpoints, at most $3|x|+1$ integer comparisons are needed;
endpoint computation is additional. The ticket-list implementation computes those endpoints
and counts its comparisons. No time bound is presumed for an arbitrary presentation of $P$.

Source: Sanjeev Arora and Boaz Barak, *Computational Complexity: A Modern Approach*,
8 January 2007 web draft, §15.2, Lemma 15.9, p. 275,
<https://theory.cs.princeton.edu/complexity/book.pdf>.
For a polynomial-time computable distribution the text gives an injective code of length at
most $|x|+1$ with each output mass at most $2^{1-|y|}$. The arbitrary-PMF version under
supplied exact ordered rational endpoints and the $3|x|+1$ post-acquisition comparison bound
are proved here. The source's polynomial running time is not asserted without endpoint access
costs. -/
theorem rational_interval_law (P : PMF (List Bool)) (N a m : List Bool → ℕ)
    (hN : ∀ x, 0 < N x) (hb : ∀ x, a x + m x ≤ N x)
    (hm : ∀ x, P x = ENNReal.ofReal ((m x : ℝ) / N x))
    (ho : ∀ x z, x < z → (a x + m x) * N z ≤ a z * N x) :
    let g := fun x ↦ (fromInterval x (N x) (a x) (m x)).1
    Function.Injective g ∧ (∀ x, (g x).length ≤ x.length + 1 ∧
      (fromInterval x (N x) (a x) (m x)).2 ≤ 3 * x.length + 1) ∧
      ∀ y, (P.map g) y ≤ ENNReal.ofReal (2 / (2 : ℝ) ^ y.length) := by
  intro g
  let s (x : Word) := (descend (N x) x.length (a x) (m x)).1
  have hd (x : Word) : g x = if m x * 2 ^ x.length ≤ N x then false :: x else true :: s x :=
    interval_descr ..
  have sep {x z : Word} (h : x < z) (hx : N x < m x * 2 ^ x.length)
      (hz : N z < m z * 2 ^ z.length) : s x ≠ s z := by
    intro he
    have h₁ : center (s x) < ((a x : ℚ) + m x) / N x :=
      (lt_div_iff₀ (by exact_mod_cast hN x)).2 (by simpa only [mul_comm] using
        (locate _ _ _ _ (hb x) hx).2.2)
    have h₂ : (a z : ℚ) / N z < center (s z) :=
      (div_lt_iff₀ (by exact_mod_cast hN z)).2 (by simpa only [mul_comm] using
        (locate _ _ _ _ (hb z) hz).2.1)
    have h₃ : ((a x : ℚ) + m x) / N x ≤ a z / N z :=
      (div_le_div_iff₀ (by exact_mod_cast hN x) (by exact_mod_cast hN z)).2 (by
        exact_mod_cast ho x z h)
    rw [he] at h₁; exact (h₁.trans_le h₃).not_ge h₂.le
  have hi : Function.Injective g := by
    intro x z h
    rw [hd, hd] at h
    split at h <;> split at h <;> simp_all only [List.cons.injEq, Bool.false_eq_true,
      Bool.true_eq_false, false_and, true_and, not_le]
    rename_i hx hz
    exact (lt_trichotomy x z).elim (fun l ↦ (sep l hx hz h).elim)
      (fun o ↦ o.elim id (fun l ↦ (sep l hz hx h.symm).elim))
  refine ⟨hi, fun x ↦ ?_, fun y ↦ ?_⟩
  · have h₁ := (light_spec (N x) x.length (m x)).2
    obtain ⟨hc, hl⟩ := work_bound (N x) x.length (a x) (m x)
    dsimp only [g, fromInterval]; split <;> dsimp only [List.length_cons] <;> omega
  · classical
    rw [PMF.map_apply]
    by_cases hy : ∃ x, y = g x
    · obtain ⟨x, rfl⟩ := hy
      simp only [hi.eq_iff, tsum_ite_eq', hm]
      apply ENNReal.ofReal_le_ofReal
      rw [div_le_div_iff₀ (by exact_mod_cast hN x) (by positivity)]
      suffices m x * 2 ^ (g x).length ≤ 2 * N x by exact_mod_cast this
      rw [hd]; split
      · rename_i h; simp only [List.length_cons, pow_succ, ← Nat.mul_assoc]; omega
      · rename_i h
        have hs := (locate _ _ _ _ (hb x) (Nat.lt_of_not_ge h)).1
        simp only [s, List.length_cons, pow_succ, ← Nat.mul_assoc]; omega
    · simp [show ∀ x, y ≠ g x from fun x h ↦ hy ⟨x, h⟩]

end InformationTheory.PeakElimination
