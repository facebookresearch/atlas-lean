/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.ReedSolomon
public import MathlibExt.Combinatorics.Coding.ListDecoding
public import Mathlib.Algebra.Order.Floor.Div
public import Mathlib.FieldTheory.Finite.GaloisField
import MathlibExt.Combinatorics.BinomialPowerBounds
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Large lists for high-rate full-length Reed–Solomon codes

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.8(1)–(2), p. 265; the exercise asks for a mean-list lower bound and large
lists beyond half the distance at high RS rates. Here exact averaging gives a finite family of
witnesses at specified integer radii, not at every radius above half distance. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace Cslib.CodingTheory.HighRateReedSolomonLists

open Finset Module ReedSolomon

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {n b a : ℕ}

/-- **List size in a closed Hamming ball.**
For a finite code $C$ of length $n$, a received word $y$ and natural $e$, count the distinct
codewords at Hamming distance at most $e$ from $y$. No linearity of $C$ is required.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.8(1), p. 265; the exercise counts codewords near a random center. Here list
size is defined for any finite code as the count of distinct words in a closed Hamming ball. -/
def hits {A : Type*} [DecidableEq A] (C : Finset (Fin n → A)) (e : ℕ) (y : Fin n → A) : ℕ :=
  (C.filter fun c ↦ hammingDist y c ≤ e).card

/-- **Mean list size over uniform centers.**
For a finite code over a finite alphabet of size $q$, the sum of the radius-$e$ list sizes,
divided by $q^n$, equals $|C|q^{-n}\sum_{j=0}^e\binom nj\max\{q-1,0\}^j$. When there is at
least one received word this is the mean list size; Lean interprets division by zero as zero.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.8(1), p. 265; the exercise asks for a lower estimate using a single shell for
an [n,k,d] code. Here the exact mean is the full ball volume times |C|/q^n for any finite code
over a nonempty alphabet, without a linearity hypothesis. -/
theorem mean_hits {A : Type*} [Fintype A] [DecidableEq A]
    (C : Finset (Fin n → A)) (e : ℕ) :
    let q := Fintype.card A
    ((∑ y, hits C e y : ℕ) : ℝ) / q ^ n =
      ((C.card * ∑ j ∈ range (e + 1), n.choose j * (q - 1) ^ j : ℕ) : ℝ) / q ^ n := by
  intro q
  congr 2
  let r := fun (c y : Fin n → A) ↦ hammingDist c y ≤ e
  have he (y : Fin n → A) : hits C e y = (C.bipartiteBelow r y).card := by
    simp only [hits, bipartiteBelow, r, hammingDist_comm y]
  rw [sum_congr rfl (fun y _ ↦ he y), ← sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
  change (∑ c ∈ C, (Hamming.ball c e).card) = _
  simp [q]

/-- **Reed–Solomon evaluation words.**
Given $n$ evaluation points in a finite field $F$ and a dimension parameter $k$, collect the
words of the Reed–Solomon code, the evaluations of polynomials of degree below $k$.
A word is counted once even if it has multiple representations.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.8(2), p. 265; The exercise concerns full-length RS codes over a field of size
n. Here the finite set of evaluation words is defined for any given nodes and degree cutoff,
counting a word once even if its polynomial representation is not unique. -/
noncomputable def words (α : Fin n → F) (k : ℕ) : Finset (Fin n → F) := by
  classical exact univ.filter (· ∈ code α k)

/-- **A full-length Reed–Solomon list from one shell.**
Let $F$ be a finite field with $n$ elements and $\alpha$ enumerate them all once. For redundancy
$0\le b\le n$, the code of dimension $n-b$ has a radius-$e$ list of size at least $\binom
ne(n-1)^e/n^b$. This is stated without division and holds even if the lower bound is less than one;
it need not be large at every radius above half distance.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.8(1)–(2), p. 265; the exercise proposes a shell bound in expectation followed
by a high-rate RS application. Here for full length n, redundancy b and radius e, one center has
list size at least binom(n,e)(n−1)^e/n^b; this need not exceed one for arbitrary e. -/
theorem exists_shell (α : Fin n ≃ F) (hb : b ≤ n) (e : ℕ) :
    ∃ y, n.choose e * (n - 1) ^ e ≤ n ^ b * hits (words α (n - b)) e y := by
  classical
  have hq := (Fintype.card_congr α.symm).trans (Fintype.card_fin n)
  have hn : 0 < n := hq ▸ Fintype.card_pos (α := F)
  have hc : (words α (n - b)).card = n ^ (n - b) := by
    unfold words
    rw [LinearCode.card_filter_mem, finrank_code α.injective (Nat.sub_le ..), hq]
  obtain ⟨y, hy⟩ := MathlibExt.Combinatorics.Coding.ListDecoding.exists_mul_card_filter_ge
    (words α (n - b)) e
  rw [hc, hq] at hy
  have hs := single_le_sum (f := fun j ↦ n.choose j * (n - 1) ^ j) (fun j _ ↦ Nat.zero_le _)
    (self_mem_range_succ e)
  refine ⟨y, Nat.le_of_mul_le_mul_left ?_ (Nat.pow_pos hn : 0 < n ^ (n - b))⟩
  rw [← Nat.mul_assoc (n ^ (n - b)) (n ^ b), ← pow_add, Nat.sub_add_cancel hb]
  exact (Nat.mul_le_mul_left _ hs).trans hy

private lemma shell_large (ha : 2 ≤ a) (hb : 2 * a ≤ b) {e : ℕ} (he : 0 < e) (heb : e ≤ b)
    (hcross : a * b ≤ 2 * (a - 1) * e) :
    2 ^ e * (b ^ a) ^ b ≤ (b ^ a).choose e * (b ^ a - 1) ^ e := by
  let t := b ^ (a - 1)
  have hb₀ : 0 < b := by omega
  have ht : 0 < t := Nat.pow_pos hb₀
  have hn : b ^ a = t * b := by
    rw [show a = (a - 1) + 1 from (Nat.sub_add_cancel (by omega)).symm] at ⊢
    simp [t, pow_succ]
  have hbn : b ≤ b ^ a := hn ▸ Nat.le_mul_of_pos_left b ht
  have hs : t ^ e ≤ (b ^ a).choose e := by
    have hdiv : (t : ℝ) ≤ (b ^ a : ℕ) / (e : ℝ) := by
      apply (le_div_iff₀ (by exact_mod_cast he)).mpr
      exact_mod_cast (Nat.mul_le_mul_left t heb).trans_eq hn.symm
    exact_mod_cast (pow_le_pow_left₀ (Nat.cast_nonneg t) hdiv e).trans
      (Nat.div_pow_le_choose (heb.trans hbn))
  have hletters : 2 * t ≤ b ^ a - 1 := by
    rw [hn]
    have h3 : 3 * t ≤ t * b :=
      (Nat.mul_le_mul_right t (by omega : 3 ≤ b)).trans_eq (Nat.mul_comm ..)
    omega
  rw [Nat.mul_assoc, two_mul] at hcross
  calc
    _ = 2 ^ e * b ^ (a * b) := by rw [pow_mul]
    _ ≤ 2 ^ e * b ^ ((a - 1) * e + (a - 1) * e) :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb₀ (by omega))
    _ = t ^ e * (2 * t) ^ e := by rw [pow_add, pow_mul, mul_pow]; dsimp [t]; ring
    _ ≤ _ := Nat.mul_le_mul hs (Nat.pow_le_pow_left hletters e)

/-- **Exponential lists at a specified radius above half distance.**
Take integers $a\ge2$, $b\ge2a$, and a finite field of size $n=b^a$. Enumerate all field
elements by $\alpha$ and use dimension $k=n-b$. Put $e=\lceil ab/(2(a-1))\rceil$.
The minimum distance is $b+1<2e$, and some closed ball of radius $e$ contains at least $2^e$
codewords, hence exponentially many in $b$. For fixed $a$ the rate is $1-b^{1-a}$, tending
to one; $e$ is the rounded value of $b/(2(1-1/a))$, not a claim about every larger-than-half
radius. An alphabet of this size exists, for example, whenever $b$ is a power of two.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.8(2), p. 265; The exercise asks for exponential lists with redundancy n^ε at
a radius specified using the minimum distance. Here n=b^a, a≥2 and b≥2a give at least 2^e words
at e=⌈ab/(2(a−1))⌉, defined using redundancy b rather than distance b+1; the proof establishes
2e>b+1. -/
theorem high_rate {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a b : ℕ) (ha : 2 ≤ a) (hb : 2 * a ≤ b) (α : Fin (b ^ a) ≃ F) :
    let n := b ^ a
    let e := (a * b) ⌈/⌉ (2 * (a - 1))
    finrank F (code α (n - b)) = n - b ∧
      (code α (n - b)).minDist = (b + 1 : ℕ) ∧ b + 1 < 2 * e ∧
      ∃ y, 2 ^ e ≤ hits (words α (n - b)) e y := by
  intro n e
  have hpos : 0 < 2 * (a - 1) := by omega
  have ht : a * b ≤ 2 * (a - 1) * e := (ceilDiv_le_iff_le_mul hpos).mp le_rfl
  have hb₀ : 1 < b := by omega
  have heb : e ≤ b := (ceilDiv_le_iff_le_mul hpos).mpr
    (Nat.mul_le_mul_right b (by omega))
  have hgap : b + 1 < 2 * e := by
    by_contra! he
    have hh := Nat.mul_le_mul_left (a - 1) he
    have ha' := Nat.sub_add_cancel (show 1 ≤ a by omega)
    nlinarith
  have hn : b < n := (by simpa [n] using
    (Nat.pow_lt_pow_right hb₀ (by omega : 1 < a)))
  have hk : 1 ≤ n - b := by omega
  refine ⟨finrank_code α.injective (Nat.sub_le ..), ?_, hgap, ?_⟩
  · rw [minDist_code α.injective hk (Nat.sub_le ..), Nat.sub_sub_self hn.le]
  obtain ⟨y, hy⟩ := exists_shell α hn.le e
  have hlow := shell_large ha hb (by omega : 0 < e) heb ht
  exact ⟨y, Nat.le_of_mul_le_mul_right (hlow.trans (hy.trans_eq (Nat.mul_comm ..)))
    (Nat.pow_pos (Nat.pow_pos hb₀.le))⟩

/-- **Relative excess of the rounded radius.**
Let $a\ge2$, $b\ge2a$, $d=b+1$ and $e=\lceil ab/(2(a-1))\rceil$. Then $2e/d$ is strictly
less than $1+2/(a-1)$, as expressed without division below. Thus any fixed positive relative
excess over half the distance can be met by choosing $a$ sufficiently large before growing $b$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.8(2), p. 265; The exercise asks how close an exponential-list witness can
come to half distance in a high-rate family. Here the chosen ceiling obeys 2e/(b+1)<1+2/(a−1);
this controls the relative excess by first choosing a large, not by quantifying over all radii.
-/
theorem radius_close (a b : ℕ) (ha : 2 ≤ a) (hb : 2 * a ≤ b) :
    let e := (a * b) ⌈/⌉ (2 * (a - 1))
    2 * e * (a - 1) < (b + 1) * (a + 1) := by
  intro e
  have hceil : e * (2 * (a - 1)) ≤ a * b + 2 * (a - 1) :=
    (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ 1)
  have ha' := Nat.sub_add_cancel (show 1 ≤ a by omega)
  nlinarith

open scoped Classical in
/-- **An explicit growing family of finite fields.**
For each integer $a\ge2$ and each $s$ with $b=2^s\ge2a$, use the field with $2^{sa}=b^a$
elements. There is a full-length evaluation code of dimension $b^a-b$ and distance $b+1$ in
this field and a received word with at least $2^e$ codewords within $e=\lceil ab/(2(a-1))\rceil$
errors. The strict inequality $2e>b+1$ is part of the conclusion. Thus $a$ may be chosen large
before increasing $s$ to bring this prescribed radius proportionally close to half distance.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.8(2), p. 265; The exercise asks for a high-rate full-length RS obstruction.
Here fields of size 2^(sa) realize n=b^a with b=2^s≥2a and a≥2, yielding distance b+1 and a
radius-⌈ab/(2(a−1))⌉ list with at least 2^e members, where e is that radius. -/
theorem power_family (a s : ℕ) (ha : 2 ≤ a) (hs : 2 * a ≤ 2 ^ s) :
    let b := 2 ^ s
    let n := b ^ a
    let e := (a * b) ⌈/⌉ (2 * (a - 1))
    let K := GaloisField 2 (s * a)
    letI : Fintype K := Fintype.ofFinite _
    ∃ α : Fin n ≃ K, finrank K (code α (n - b)) = n - b ∧
      (code α (n - b)).minDist = (b + 1 : ℕ) ∧ b + 1 < 2 * e ∧
      ∃ y, 2 ^ e ≤ hits (words α (n - b)) e y := by
  classical
  intro b n e K
  let : Fintype K := Fintype.ofFinite _
  have hne : s ≠ 0 := by rintro rfl; simp at hs; omega
  have hc : Fintype.card K = n := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 _ (Nat.mul_ne_zero hne (by omega)), pow_mul]
  let α : Fin n ≃ K := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨α, high_rate a b ha hs α⟩

/-- **Exact rate of the power-parameter family.**
For $a\ge2$, positive $b$, length $n=b^a$, and redundancy $b$, the rate $(n-b)/n$ is
$1-1/b^{a-1}$. The division is real, so this describes a high-rate family for fixed $a$
as $b$ increases.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
§12.4, Exercise 12.8(2), p. 265; The exercise uses sublinear redundancy n^ε. Here the particular
sequence n=b^a with redundancy b has exact rate 1−1/b^(a−1) and hence tends to rate one for
fixed a≥2. -/
theorem power_rate (a b : ℕ) (ha : 2 ≤ a) (hb : 0 < b) :
    ((b ^ a - b : ℕ) : ℝ) / b ^ a = 1 - 1 / (b : ℝ) ^ (a - 1) := by
  have hpow : b ^ (a - 1) * b = b ^ a := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hle : b ≤ b ^ a := (Nat.le_mul_of_pos_left _ (Nat.pow_pos hb)).trans_eq hpow
  have hp : (b : ℝ) ^ (a - 1) * b = b ^ a := by exact_mod_cast hpow
  rw [Nat.cast_sub hle, Nat.cast_pow]
  field_simp
  linarith

end Cslib.CodingTheory.HighRateReedSolomonLists
