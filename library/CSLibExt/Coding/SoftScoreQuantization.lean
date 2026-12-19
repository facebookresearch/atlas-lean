/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Log
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-!
# Quantizing soft-decision scores

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.13(2), p. 269; the exercise asks for polynomial-time soft decoding with
positive real weights and suggests scaling and flooring; the reduction here proves bounded
quantization and exact filtering for nonnegative weights, conditional on a complete integer
oracle. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace Cslib.CodingTheory.SoftScoreQuantization

open Finset Real

variable {n : ℕ} {A M : Type*} [Fintype A]

/-- **Soft score of a word.**
For a length-$n$ word $x$ on an alphabet $A$ and table $w$, sum the $n$ entries $w_{i,x_i}$.
The weights may lie in any additive commutative monoid, in particular the naturals or reals.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.13(2), p. 269; the polynomial-list criterion uses the sum of weights at the
evaluation symbols; here the same score is defined for arbitrary words with weights in an
additive commutative monoid. -/
def score {R : Type*} [AddCommMonoid R] (w : Fin n → A → R) (x : Fin n → A) : R := ∑ i, w i (x i)

/-- **Weight norm.**
For a real table on $n$ positions and a finite alphabet, $W$ is the square root of the sum of
squares over all position-symbol pairs, not just the entries selected by one word.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.13(2), p. 269; its real-score threshold uses the sum of squares of all
position–symbol weights; here W denotes the Euclidean norm of the whole finite table, not of the
entries along one word. -/
noncomputable def weightNorm (w : Fin n → A → ℝ) := √(∑ i, ∑ a, w i a ^ 2)

/-- **Normalized floor weights.**
For a nonnegative real table $w$ of positive norm $W$ and natural scale $B$, the new integer
entry is $\lfloor Bw_{i,a}/W\rfloor$. At zero norm use the all-zero table (division by zero in
Lean is zero).

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.13(2), p. 269; the exercise asks for polynomial-time soft decoding with
positive real weights and suggests scaling and flooring; the rounding rule here divides by the
full Euclidean norm before flooring at scale B; the zero table stays zero. -/
noncomputable def quantize (B : ℕ) (w : Fin n → A → ℝ) (i : Fin n) (a : A) : ℕ :=
  ⌊(B / weightNorm w) * w i a⌋₊

private lemma norm_sq (w : Fin n → A → ℝ) : weightNorm w ^ 2 = ∑ i, ∑ a, w i a ^ 2 :=
  Real.sq_sqrt (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _)

private lemma entry_le (w : Fin n → A → ℝ) (i : Fin n) (a : A) : w i a ≤ weightNorm w := by
  have h := (single_le_sum (f := fun b ↦ w i b ^ 2) (fun b _ ↦ sq_nonneg _) (mem_univ a)).trans
    (single_le_sum (f := fun j ↦ ∑ b, w j b ^ 2) (fun j _ ↦ sum_nonneg fun b _ ↦ sq_nonneg _)
      (mem_univ i))
  nlinarith [Real.sqrt_nonneg (∑ i, ∑ a, w i a ^ 2), norm_sq w, show 0 ≤ weightNorm w from
    Real.sqrt_nonneg _]

private lemma floor_upper (B : ℕ) (w : Fin n → A → ℝ) (hw : ∀ i a, 0 ≤ w i a) (i : Fin n) (a : A) :
    (quantize B w i a : ℝ) ≤ B / weightNorm w * w i a :=
  Nat.floor_le (mul_nonneg (div_nonneg (Nat.cast_nonneg B) (Real.sqrt_nonneg _)) (hw i a))

/-- **Integer table size bounds.**
For a nonnegative table $w$ on a finite alphabet, positive norm $W$, and natural scale $B$,
every rounded weight is between zero and $B$, so it fits in $\lceil\log_2(B+1)\rceil$ bits.
The sum of all rounded entries and their sum of squares are each at most $B^2$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.13(2), p. 269; the exercise asks for polynomial-time soft decoding with
positive real weights and suggests scaling and flooring; here each normalized floor is at most
B, and both its table sum and its squared-norm sum are at most B². -/
theorem size_bounds (B : ℕ) (w : Fin n → A → ℝ) (hw : ∀ i a, 0 ≤ w i a) (hW : 0 < weightNorm w) :
    let u := quantize B w
    (∀ i a, u i a ≤ B ∧ u i a < 2 ^ Nat.clog 2 (B + 1)) ∧
      (∑ i, ∑ a, u i a) ≤ B ^ 2 ∧ (∑ i, ∑ a, u i a ^ 2) ≤ B ^ 2 := by
  intro u
  let s := (B : ℝ) / weightNorm w
  have hs : 0 ≤ s := div_nonneg (Nat.cast_nonneg _) hW.le
  have he : s * weightNorm w = B := div_mul_cancel₀ _ hW.ne'
  have hb i a : u i a ≤ B := by
    exact_mod_cast (floor_upper B w hw i a).trans
      ((mul_le_mul_of_nonneg_left (entry_le w i a) hs).trans_eq he)
  have hsq : (∑ i, ∑ a, u i a ^ 2) ≤ B ^ 2 := by
    have hreal : (∑ i, ∑ a, (u i a : ℝ) ^ 2) ≤ (B : ℝ) ^ 2 := calc
      _ ≤ ∑ i, ∑ a, (s * w i a) ^ 2 := sum_le_sum fun i _ ↦ sum_le_sum fun a _ ↦
        pow_le_pow_left₀ (Nat.cast_nonneg _) (floor_upper B w hw i a) 2
      _ = _ := by simp_rw [mul_pow, ← mul_sum]; rw [← norm_sq, ← mul_pow, he]
    exact_mod_cast hreal
  refine ⟨fun i a ↦ ⟨hb i a, (Nat.lt_succ_of_le (hb i a)).trans_le (Nat.le_pow_clog (by decide) _)⟩,
    le_trans (sum_le_sum fun i _ ↦ sum_le_sum fun a _ ↦ ?_) hsq, hsq⟩
  exact Nat.le_self_pow (by decide) _

private lemma score_loss (B : ℕ) (w : Fin n → A → ℝ) (x : Fin n → A) :
    B / weightNorm w * score w x ≤ (score (R := ℕ) (quantize B w) x : ℝ) + n := by
  rw [score, mul_sum, score, Nat.cast_sum]
  have h := sum_le_sum (s := univ) (fun i _ ↦ (Nat.lt_floor_add_one
    ((B : ℝ) / weightNorm w * w i (x i))).le)
  simpa [sum_add_distrib, quantize] using h

/-- **Score transfer with a strict real margin.**
For a finite alphabet $A$, let $w$ be nonnegative with norm $W>0$, $k\ge2$, $\varepsilon>0$, and a
positive integer scale $B$ satisfying $n\le\varepsilon B$. If a word's score exceeds
$(1+\varepsilon)\sqrt{k-1}\,W$, its rounded integer score squared strictly exceeds $k-1$ times the
sum of squares of the rounded table. All scores are nonnegative, so this is the strict
integer-oracle threshold with the square root removed.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.13(1)–(2), p. 269; the integer and slackened real list problems are posed for
polynomial evaluations; here k≥2, W>0 and εB≥n suffice for the strict real margin on any word to
imply the squared integer threshold. -/
theorem transfer {k B : ℕ} (hk : 2 ≤ k) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε)
    (hn : (n : ℝ) ≤ ε * B) (w : Fin n → A → ℝ) (hw : ∀ i a, 0 ≤ w i a) (hW : 0 < weightNorm w)
    (x : Fin n → A) (hx : (1 + ε) * √((k - 1 : ℕ) : ℝ) * weightNorm w < score w x) :
    let u := quantize B w
    (k - 1) * (∑ i, ∑ a, u i a ^ 2) < score u x ^ 2 := by
  intro u
  let K := √((k - 1 : ℕ) : ℝ)
  have hK : 1 ≤ K := by
    exact (Real.one_le_sqrt).mpr (by exact_mod_cast (show 1 ≤ k - 1 by omega))
  have hbig := mul_lt_mul_of_pos_left hx (div_pos (by exact_mod_cast hB) hW : 0 < (B : ℝ) / _)
  have hfactor : (B : ℝ) / weightNorm w * ((1 + ε) * K * weightNorm w) = (1 + ε) * K * B := by
    field_simp [hW.ne']
  have hcore : K * B < (score (R := ℕ) u x : ℝ) := by
    have hgap := mul_le_mul_of_nonneg_left hK (mul_nonneg hε.le (Nat.cast_nonneg B))
    rw [hfactor] at hbig
    linarith [score_loss B w x]
  have hs := (size_bounds B w hw hW).2.2
  have hKsq : K ^ 2 = ((k - 1 : ℕ) : ℝ) := Real.sq_sqrt (Nat.cast_nonneg _)
  have hpow : (K * B) ^ 2 < (score (R := ℕ) u x : ℝ) ^ 2 :=
    sq_lt_sq' (by nlinarith [mul_nonneg (by linarith : 0 ≤ K) (Nat.cast_nonneg B)]) hcore
  rw [mul_pow, hKsq] at hpow
  have hnat : (k - 1) * B ^ 2 < score u x ^ 2 := by exact_mod_cast hpow
  exact (Nat.mul_le_mul_left _ hs).trans_lt hnat

/-- **Square-root threshold for the rounded score.**
For a finite alphabet $A$, given a nonnegative real table of positive norm, $k\ge2$,
$\varepsilon>0$, and an integer $B>0$ with $\varepsilon B\ge n$, every word exceeding the real
multiplicative-margin threshold has integer score strictly above $\sqrt{(k-1)\sum_{i,a}u_{i,a}^2}$
for $u=\lfloor Bw/W\rfloor$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.13(1)–(2), p. 269; the integer and slackened real list problems are posed for
polynomial evaluations; here nonnegativity converts that strict squared inequality to the
integer square-root score test. -/
theorem transfer_sqrt {k B : ℕ} (hk : 2 ≤ k) (hB : 0 < B) {ε : ℝ} (hε : 0 < ε)
    (hn : (n : ℝ) ≤ ε * B) (w : Fin n → A → ℝ) (hw : ∀ i a, 0 ≤ w i a) (hW : 0 < weightNorm w)
    (x : Fin n → A) (hx : (1 + ε) * √((k - 1 : ℕ) : ℝ) * weightNorm w < score w x) :
    let u := quantize B w
    √(((k - 1) * (∑ i, ∑ a, u i a ^ 2) : ℕ) : ℝ) < (score (R := ℕ) u x : ℝ) := by
  intro u
  have hs := transfer hk hB hε hn w hw hW x hx
  apply (Real.sqrt_lt (by positivity) (Nat.cast_nonneg _)).mpr
  exact_mod_cast hs

/-- **Explicit rounding scale.**
For $n$ positions and slack $\varepsilon>0$, take $B=1+\lceil n/\varepsilon\rceil$. This is
positive even for $n=0$ and is at most $n/\varepsilon+2$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.13(2), p. 269; the exercise asks for polynomial-time soft decoding with
positive real weights and suggests scaling and flooring; the scale chosen here is 1+⌈n/ε⌉,
positive even at length zero. -/
noncomputable def scale (n : ℕ) (ε : ℝ) := ⌈(n : ℝ) / ε⌉₊ + 1

/-- **Scale bounds in terms of the requested slack.**
For $\varepsilon>0$ and length $n$, the chosen natural scale $B$ satisfies $n\le\varepsilon B$
and $B<n/\varepsilon+2$. Thus a bound in terms of $B$ is independent of the original real weights.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.13(2), p. 269; the exercise asks for polynomial-time soft decoding with
positive real weights and suggests scaling and flooring; here the chosen integer scale satisfies
n≤εB and B<n/ε+2 independently of the weights. -/
theorem scale_bounds (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    (n : ℝ) ≤ ε * scale n ε ∧ (scale n ε : ℝ) < n / ε + 2 := by
  constructor
  · rw [mul_comm, ← div_le_iff₀ hε]
    exact (Nat.le_ceil _).trans (by unfold scale; push_cast; linarith)
  · have h := Nat.ceil_lt_add_one (div_nonneg (Nat.cast_nonneg n) hε.le)
    unfold scale; push_cast; linarith

/-- **Integer input to the oracle.**
For a nonnegative table $w$, $k\ge1$, and $\varepsilon>0$, use normalized floor weights at
$B=1+\lceil n/\varepsilon\rceil$ when $k\ge2$. At $k=1$ the required score threshold is zero:
use the indicator of strictly positive entries, so a tiny positive entry need not survive flooring.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.13(2), p. 269; the exercise asks for polynomial-time soft decoding with
positive real weights and suggests scaling and flooring; here k≥2 uses normalized floors, while
k=1 uses support indicators to preserve strictly positive scores. -/
noncomputable def integerTable (k : ℕ) (ε : ℝ) (w : Fin n → A → ℝ) (i : Fin n) (a : A) : ℕ :=
  if k ≤ 1 then (if 0 < w i a then 1 else 0) else quantize (scale n ε) w i a

private lemma complete_table {k : ℕ} {ε : ℝ} (hε : 0 < ε) (w : Fin n → A → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (x : Fin n → A)
    (hx : (1 + ε) * √((k - 1 : ℕ) : ℝ) * weightNorm w < score w x) :
    let u := integerTable k ε w
    (k - 1) * (∑ i, ∑ a, u i a ^ 2) < score u x ^ 2 := by
  by_cases hk : k ≤ 1
  · have hpos : 0 < score w x := by simpa [Nat.sub_eq_zero_of_le hk] using hx
    obtain ⟨i, _, hi⟩ := (sum_pos_iff_of_nonneg (s := univ) (fun i _ ↦ hw i (x i))).mp hpos
    have hle := single_le_sum (f := fun j ↦ integerTable k ε w j (x j))
      (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
    have hone : 1 ≤ score (integerTable k ε w) x := by simpa [integerTable, hk, hi, score] using hle
    simp only [Nat.sub_eq_zero_of_le hk, zero_mul]
    exact pow_pos hone 2
  · have hW : 0 < weightNorm w := by
      by_contra! h
      have he i a := le_antisymm ((entry_le w i a).trans h) (hw i a)
      simp [score, he, weightNorm] at hx
    have hn := (scale_bounds n hε).1
    simpa only [score, integerTable, ite_eq_right hk] using transfer (by omega : 2 ≤ k)
      (by unfold scale; omega) hε hn w hw hW x hx

/-- **Filtered integer-oracle list.**
Given an encoding $E$ of candidate messages, an admissibility test, a real table $w$, and an
integer oracle returning a finite set, call it on the converted table. Keep precisely those
returned admissible messages whose original score exceeds $(1+\varepsilon)\sqrt{k-1}\,W$, for
$k\ge1$ and $W$ the norm of $w$. This uses exact real comparisons, not a bit-cost model.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.13(1)–(2), p. 269; the integer and slackened real list problems are posed for
polynomial evaluations; here the proposed filter checks admissibility and the original strict
real score on every returned candidate using exact comparisons. -/
noncomputable def filteredList (k : ℕ) (ε : ℝ) (w : Fin n → A → ℝ) (E : M → Fin n → A)
    (valid : M → Prop) (oracle : (Fin n → A → ℕ) → Finset M) : Finset M := by
  classical
  exact (oracle (integerTable k ε w)).filter fun m ↦ valid m ∧
    (1 + ε) * √((k - 1 : ℕ) : ℝ) * weightNorm w < score w (E m)

/-- **Exact recovery from a complete integer oracle.**
Let $E$ assign a word of length $n$ over a finite alphabet to each candidate message, subject to
an admissibility predicate. Fix $k\ge1$, $\varepsilon>0$ and nonnegative real weights of norm
$W$. Assume that on the converted integer table $u$ the finite oracle list includes each
admissible $m$ with integer score squared greater than $(k-1)\sum_{i,a}u_{i,a}^2$. Then the
filtered list contains exactly the admissible messages with original score strictly above
$(1+\varepsilon)\sqrt{k-1}\,W$. Extra oracle outputs are allowed; at $W=0$ no word qualifies.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.13(1)–(2), p. 269; the integer and slackened real list problems are posed for
polynomial evaluations; here a complete integer list, even with extra outputs, suffices for
exact recovery for arbitrary word maps; W=0 gives an empty list. -/
theorem mem_filteredList {k : ℕ} {ε : ℝ} (hε : 0 < ε) (w : Fin n → A → ℝ)
    (hw : ∀ i a, 0 ≤ w i a) (E : M → Fin n → A) (valid : M → Prop)
    (oracle : (Fin n → A → ℕ) → Finset M)
    (hc : let u := integerTable k ε w
      ∀ m, valid m → (k - 1) * (∑ i, ∑ a, u i a ^ 2) < score u (E m) ^ 2 → m ∈ oracle u) (m : M) :
    m ∈ filteredList k ε w E valid oracle ↔
      valid m ∧ (1 + ε) * √((k - 1 : ℕ) : ℝ) * weightNorm w < score w (E m) := by
  classical
  unfold filteredList
  rw [mem_filter]
  exact ⟨And.right, fun h ↦ ⟨hc m h.1 (complete_table hε w hw (E m) h.2), h⟩⟩

/-- **Exact soft-decision list for polynomial evaluation words.**
Fix evaluation points $\alpha_i$ in a finite field, an integer $k\ge1$, nonnegative weights,
and $\varepsilon>0$. A finite integer oracle need only include all polynomials of degree below
$k$ that pass the rounded squared-score test; it may also return other polynomials. Filtering
recovers exactly those polynomials of degree below $k$ whose score along $P(\alpha_i)$ exceeds
$(1+\varepsilon)\sqrt{k-1}$ times the original weight norm. No interpolation algorithm,
distinctness of the evaluation points, or time bound is assumed for this reduction.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.13(1)–(2), p. 269; the integer and slackened real list problems are posed for
polynomial evaluations; here filtering a complete integer oracle recovers exactly the qualifying
degree-<k polynomials without requiring distinct points or proving runtime. -/
theorem polynomial_list {F : Type*} [Field F] [Fintype F] {k : ℕ} {ε : ℝ} (hε : 0 < ε)
    (α : Fin n → F) (w : Fin n → F → ℝ) (hw : ∀ i a, 0 ≤ w i a)
    (oracle : (Fin n → F → ℕ) → Finset (Polynomial F))
    (hc : let u := integerTable k ε w
      ∀ P : Polynomial F, P.degree < k → (k - 1) * (∑ i, ∑ a, u i a ^ 2) <
        score u (fun i ↦ P.eval (α i)) ^ 2 → P ∈ oracle u) (P : Polynomial F) :
    P ∈ filteredList k ε w (fun Q : Polynomial F ↦ fun i ↦ Q.eval (α i)) (fun Q ↦ Q.degree < k)
      oracle ↔ P.degree < k ∧ (1 + ε) * √((k - 1 : ℕ) : ℝ) * weightNorm w <
        score w (fun i ↦ P.eval (α i)) :=
  mem_filteredList hε w hw _ _ oracle hc P

end Cslib.CodingTheory.SoftScoreQuantization
