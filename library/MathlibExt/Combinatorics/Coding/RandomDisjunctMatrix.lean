/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Powerset
public import MathlibExt.Combinatorics.Coding.DisjunctColumns
public import MathlibExt.Probability.Statistics.BernoulliMLE
import MathlibExt.Combinatorics.BinomialPowerBounds

/-!
# Random disjunct Boolean matrices

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.7, Exercise 22.4, p. 429.
-/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

@[expose] public section

namespace MathlibExt.Combinatorics.Coding.RandomDisjunctMatrix

open Finset Real

variable {N t d : ℕ}

/-- **Independent Bernoulli row weight.**
For $0\le p\le1$, a Boolean row on $N$ columns has probability equal to the product of $p$ for
each one and $1-p$ for each zero. Matrix atoms are products of these weights over rows.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.7, Exercise 22.4, p. 429 (independent entry distribution). -/
noncomputable def rowWeight (p : ℝ) (r : Fin N → Bool) : ℝ :=
  MathlibExt.Probability.Statistics.BernoulliMLE.bernoulliLikelihood r p

private lemma row_sum (p : ℝ) : ∑ r : Fin N → Bool, rowWeight p r = 1 := by
  unfold rowWeight MathlibExt.Probability.Statistics.BernoulliMLE.bernoulliLikelihood
  rw [← Fintype.prod_sum (fun (_ : Fin N) (b : Bool) ↦ if b then p else 1 - p)]
  simp

/-- **One-row isolation probability.**
For independent Bernoulli entries with one-probability $p\in[0,1]$, a row separates a fixed
column from a set $S$ excluding it with probability $p(1-p)^{|S|}$. Unspecified entries are
free.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.7, Exercise 22.4, p. 429, suggests choosing entries
independently with a common bias. The exact isolation probability $p(1-p)^{|S|}$ for one target
and competitor set is derived here. -/
theorem isolation_mass (p : ℝ) (j : Fin N) (S : Finset (Fin N)) (hj : j ∉ S) :
    ∑ r ∈ univ.filter (fun r : Fin N → Bool ↦ r j = true ∧ ∀ k ∈ S, r k = false), rowWeight p r =
      p * (1 - p) ^ S.card := by
  classical
  let V (k : Fin N) : Finset Bool := if k = j then {true} else if k ∈ S then {false} else univ
  have he : univ.filter (fun r : Fin N → Bool ↦ r j = true ∧ ∀ k ∈ S, r k = false) =
      Fintype.piFinset V := by
    ext r
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h, hS⟩ k
      by_cases hk : k = j <;> by_cases hs : k ∈ S <;> simp_all [V]
    · intro h
      refine ⟨by simpa [V] using h j, fun k hk ↦ ?_⟩
      have hn : k ≠ j := fun e ↦ hj (e ▸ hk)
      simpa [V, hn, hk] using h k
  rw [he]
  unfold rowWeight MathlibExt.Probability.Statistics.BernoulliMLE.bernoulliLikelihood
  rw [← prod_univ_sum V (fun _ b ↦ if b then p else 1 - p)]
  have hv (k : Fin N) : (∑ b ∈ V k, if b then p else 1 - p) =
      (if k = j then p else 1) * (if k ∈ S then 1 - p else 1) := by
    by_cases hk : k = j <;> by_cases hs : k ∈ S <;> simp_all [V]
  simp_rw [hv, prod_mul_distrib]
  simp

open Classical in
/-- **Failure probability.**
For a Boolean matrix $M$ with $t$ rows and $N$ columns and a budget $d$, failure means that the
column sets $\{i : M_{ij}=1\}$ are not $d$-disjunct (`DisjunctColumns.IsDisjunct`). With
independent Bernoulli entries of parameter $p\in[0,1]$, sum the atom weights of all failures.

Source: defined here, following the hint of V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.7, Exercise 22.4, p. 429, to choose the entries independently. -/
noncomputable def failure (p : ℝ) (N d t : ℕ) : ℝ :=
  ∑ M ∈ univ.filter (fun M : Fin t → Fin N → Bool ↦
      ¬DisjunctColumns.IsDisjunct (fun j ↦ univ.filter (fun i ↦ M i j = true)) d),
    ∏ i, rowWeight p (M i)

/-- **Normalization of the matrix distribution.**
For $t$ rows and $N$ columns, the sum over Boolean matrices of their product weights is one.
The identity holds algebraically for any real $p$; for $0\le p\le1$ the weights are
nonnegative and define the joint law of independent Bernoulli entries.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.7, Exercise 22.4, p. 429, suggests an independent-bit
distribution. The normalization identity is proved here algebraically for arbitrary real $p$;
only $0\le p\le1$ is used for the probability interpretation. -/
theorem matrix_sum (p : ℝ) :
    ∑ M : Fin t → Fin N → Bool, (∏ i, rowWeight p (M i)) = 1 := by
  rw [← Fintype.prod_sum (fun (_ : Fin t) r ↦ rowWeight p r)]
  simp [row_sum]

private lemma cover_sum {X J : Type*} (s : Finset X) (u : Finset J)
    (E : J → Finset X) (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (h : ∀ x ∈ s, ∃ j ∈ u, x ∈ E j) :
    ∑ x ∈ s, w x ≤ ∑ j ∈ u, ∑ x ∈ E j, w x := by
  classical
  calc
    _ ≤ ∑ x ∈ s, ∑ j ∈ u, if x ∈ E j then w x else 0 := by
      refine sum_le_sum fun x hx ↦ ?_
      obtain ⟨j, hj, hm⟩ := h x hx
      simpa only [ite_eq_left hm] using single_le_sum (f := fun i ↦ if x ∈ E i then w x else 0)
        (fun i _ ↦ by split <;> simp [hw]) hj
    _ = ∑ j ∈ u, ∑ x ∈ s.filter (· ∈ E j), w x := by rw [sum_comm]; simp [sum_filter]
    _ ≤ _ := sum_le_sum fun j _ ↦ sum_le_sum_of_subset_of_nonneg
      (fun _ hx ↦ (mem_filter.mp hx).2) (fun x _ _ ↦ hw x)

/-- **Union bound for a random test matrix.**
Let $0\le d<N$ and $0\le p\le1$. For $t$ independent rows of $N$ independent Bernoulli bits
with parameter $p$, the probability of failing $d$-disjunctness is at most
$N\binom{\max\{N-1,0\}}{d}(1-p(1-p)^d)^t$. Smaller competitor sets can be enlarged away from
the target.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.7, Exercise 22.4, p. 429, asks for an asymptotic existence
bound and suggests iid bits. The displayed finite union bound, with $N\binom{N-1}{d}$
target–competitor choices for $d<N$, is derived here. -/
theorem failure_le (hd : d < N) {p : ℝ} (hp : p ∈ Set.Icc 0 1) (t : ℕ) :
    failure p N d t ≤ N * ((N - 1).choose d : ℝ) * (1 - p * (1 - p) ^ d) ^ t := by
  classical
  let T (j : Fin N) := (univ.erase j).powersetCard d
  let G (j : Fin N) (S : Finset (Fin N)) :=
    univ.filter (fun r : Fin N → Bool ↦ r j = true ∧ ∀ k ∈ S, r k = false)
  let E (j : Fin N) (S : Finset (Fin N)) := Fintype.piFinset (fun _ : Fin t ↦ (G j S)ᶜ)
  let W (M : Fin t → Fin N → Bool) := ∏ i, rowWeight p (M i)
  have hw (M) : 0 ≤ W M := by
    unfold W rowWeight MathlibExt.Probability.Statistics.BernoulliMLE.bernoulliLikelihood
    exact prod_nonneg fun _ _ ↦ prod_nonneg fun _ _ ↦ by split <;> linarith [hp.1, hp.2]
  have hm (j : Fin N) (S : Finset (Fin N)) (hS : S ∈ T j) :
      ∑ M ∈ E j S, W M = (1 - p * (1 - p) ^ d) ^ t := by
    obtain ⟨hs, hcard⟩ := mem_powersetCard.mp hS
    have hj : j ∉ S := fun h ↦ (mem_erase.mp (hs h)).1 rfl
    have hrow := sum_compl_add_sum (G j S) (rowWeight p)
    rw [row_sum, show (∑ r ∈ G j S, rowWeight p r) = _ from isolation_mass p j S hj] at hrow
    change (∑ M ∈ Fintype.piFinset _, ∏ i, rowWeight p (M i)) = _
    rw [← prod_univ_sum _ (fun (_ : Fin t) r ↦ rowWeight p r)]
    simp [hcard ▸ (show ∑ r ∈ (G j S)ᶜ, rowWeight p r = 1 - p * (1-p)^S.card by linarith)]
  let B := univ.filter (fun M : Fin t → Fin N → Bool ↦
    ¬DisjunctColumns.IsDisjunct (fun j ↦ univ.filter (fun i ↦ M i j = true)) d)
  have cov (M) (hM : M ∈ B) : ∃ j ∈ (univ : Finset (Fin N)), M ∈ (T j).biUnion (E j) := by
    have hh := (mem_filter.mp hM).2
    simp only [DisjunctColumns.IsDisjunct, mem_filter, mem_univ, true_and] at hh
    push Not at hh
    obtain ⟨S, hs, j, hj, hf⟩ := hh
    have hsub : S ⊆ univ.erase j := fun k hk ↦ mem_erase.mpr ⟨fun e ↦ hj (e ▸ hk), mem_univ _⟩
    obtain ⟨S', hin, hout, hcard⟩ := exists_subsuperset_card_eq hsub hs
      (by simpa using (show d ≤ N - 1 by omega))
    refine ⟨j, mem_univ _, mem_biUnion.mpr ⟨S', mem_powersetCard.mpr ⟨hout, hcard⟩, ?_⟩⟩
    apply Fintype.mem_piFinset.mpr
    intro i
    refine mem_compl.mpr fun hg ↦ ?_
    obtain ⟨k, hk, hik⟩ := hf i (mem_filter.mp hg).2.1
    simp [(mem_filter.mp hg).2.2 k (hin hk)] at hik
  calc
    _ ≤ _ := cover_sum B univ (fun j ↦ (T j).biUnion (E j)) W hw cov
    _ ≤ ∑ j, ∑ S ∈ T j, ∑ M ∈ E j S, W M := sum_le_sum fun j _ ↦
      cover_sum _ _ _ W hw (fun _ hx ↦ mem_biUnion.mp hx)
    _ = ∑ j : Fin N, ∑ _S ∈ T j, (1 - p * (1 - p) ^ d) ^ t :=
      sum_congr rfl fun j _ ↦ sum_congr rfl fun S hS ↦ hm j S hS
    _ = _ := by simp [T, mul_assoc]

private lemma pair_bound (hd : 0 < d) (hN : d ≤ N) :
    (N : ℝ) * ((N - 1).choose d : ℝ) ≤ exp (2 * d * (1 + log (N / d : ℝ))) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hd₀ : (0 : ℝ) < d := by positivity
  have hN₀ : (0 : ℝ) < N := by exact_mod_cast hd.trans_le hN
  let L := log ((N : ℝ) / d)
  have hL : 0 ≤ L := log_nonneg ((le_div_iff₀ hd₀).mpr (by rw [one_mul]; exact_mod_cast hN))
  have hc : ((N - 1).choose d : ℝ) ≤ exp (d * (1 + L)) := calc
    _ ≤ (N.choose d : ℝ) := by exact_mod_cast Nat.choose_le_choose d (Nat.sub_le N 1)
    _ ≤ (exp 1 * N / d) ^ d := Nat.choose_le_exp_mul_div_pow hd hN
    _ = _ := by rw [exp_nat_mul, exp_add, exp_log (div_pos hN₀ hd₀), mul_div_assoc]
  have hn : (N : ℝ) ≤ exp (d * (1 + L)) := by
    rw [← log_le_iff_le_exp hN₀]
    have he : log N = log d + L := by dsimp [L]; rw [log_div hN₀.ne' hd₀.ne']; ring
    rw [he]; nlinarith [log_le_self hd₀.le, mul_nonneg (sub_nonneg.mpr hd') hL]
  calc
    _ ≤ _ := mul_le_mul hn hc (by positivity) (exp_pos _).le
    _ = _ := by rw [← exp_add]; congr 1; dsimp [L]; ring

/-- **Explicit existence bound for disjunct matrices.**
For integers $1\le d\le N$, there is a Boolean matrix with $1+\lceil 8d^2(1+\ln(N/d))\rceil$
rows and $N$ columns whose column sets $\{i : M_{ij}=1\}$ are $d$-disjunct
(`DisjunctColumns.IsDisjunct`): for every column $j$ and every set of at most $d$ columns
not containing $j$, some row has a one at $j$ and zeros on that set. For
$d<N$ take success probability $p=1/(2d)$ for each independent entry; when $d=N$, padded
singleton tests suffice. The logarithm uses the real ratio, not integer division.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §22.7, Exercise 22.4, p. 429, asks for $O(d^2\log(N/d))$ rows for
sufficiently large $N$. Here $p=1/(2d)$ for $d<N$ yields the explicit finite prescription
$1+\lceil8d^2(1+\ln(N/d))\rceil$, including $d=N$ by a separate construction. -/
theorem exists_disjunct (hd : 0 < d) (hN : d ≤ N) :
    ∃ M : Fin (⌈8 * (d : ℝ) ^ 2 * (1 + log ((N : ℝ) / d))⌉₊ + 1) → Fin N → Bool,
      DisjunctColumns.IsDisjunct (fun j ↦ univ.filter (fun i ↦ M i j = true)) d := by
  classical
  let L := 1 + log ((N : ℝ) / d)
  let t := ⌈8 * (d : ℝ) ^ 2 * L⌉₊ + 1
  have hd₀ : (0 : ℝ) < d := by exact_mod_cast hd
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have ht : 8 * (d : ℝ) ^ 2 * L < t := by
    have hh := Nat.le_ceil (8 * (d : ℝ) ^ 2 * L)
    dsimp only [t]; push_cast; linarith
  rcases hN.lt_or_eq with hlt | rfl
  · let p : ℝ := 1 / (2 * d)
    have hp : p ∈ Set.Icc 0 1 :=
      ⟨by dsimp [p]; positivity, (div_le_one (by positivity)).mpr (by linarith)⟩
    let a := p * (1 - p) ^ d
    have h₁ : 1 / 2 ≤ (1 - p) ^ d := by
      have he : (d : ℝ) * p = 1 / 2 := by dsimp [p]; field_simp
      have hb := one_add_mul_le_pow (a := -p) (by linarith [hp.2]) d
      rw [← sub_eq_add_neg] at hb; linarith
    have ha : 1 / (4 * d : ℝ) ≤ a := calc
      _ = p * (1 / 2) := by dsimp [p]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h₁ hp.1
    have ha₁ : a ≤ 1 := (mul_le_mul hp.2 (pow_le_one₀ (by linarith [hp.2])
      (by linarith [hp.1])) (pow_nonneg (by linarith [hp.2]) _) zero_le_one).trans_eq (one_mul 1)
    have hmiss : (1 - a) ^ t ≤ exp (-a * t) := by
      rw [mul_comm, exp_nat_mul]
      exact pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-a)]) _
    have hn : 2 * (d : ℝ) * L < a * t := by
      have he : 2 * (d : ℝ) * L < t / (4 * d) := (lt_div_iff₀ (by positivity)).mpr (by nlinarith)
      exact he.trans_le (by simpa only [div_eq_inv_mul, mul_one] using
        mul_le_mul_of_nonneg_right ha (Nat.cast_nonneg t))
    have hfail : failure p N d t < 1 := calc
      _ ≤ _ := failure_le hlt hp t
      _ ≤ exp (2 * d * L) * exp (-a * t) :=
        mul_le_mul (pair_bound hd hlt.le) hmiss (pow_nonneg (by linarith) _) (exp_pos _).le
      _ < 1 := by rw [← exp_add, exp_lt_one_iff]; linarith
    by_contra! hnone
    have hbad : univ.filter (fun M : Fin t → Fin N → Bool ↦
        ¬DisjunctColumns.IsDisjunct (fun j ↦ univ.filter (fun i ↦ M i j = true)) d) = univ :=
      filter_true_of_mem fun M _ ↦ hnone M
    rw [failure, hbad, matrix_sum] at hfail
    exact (lt_irrefl _ hfail)
  · have hdt : d ≤ t := by
      have hL : L = 1 := by simp [L, hd₀.ne']
      rw [hL, mul_one] at ht
      exact_mod_cast (by nlinarith [sq_nonneg ((d : ℝ) - 1)] : (d : ℝ) ≤ t)
    refine ⟨fun i j ↦ decide (i.val = j.val), fun S _ j hj ↦ ?_⟩
    refine ⟨⟨j.val, j.isLt.trans_le hdt⟩, by simp, fun k hk ↦ ?_⟩
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq]
    exact fun e ↦ hj (Fin.ext e ▸ hk)

end MathlibExt.Combinatorics.Coding.RandomDisjunctMatrix
