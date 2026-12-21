/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.InformationTheory.PrefixFree
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.Interval.Finset.Fin

/-!
# The constructive binary Kraft converse

`binary_kraft_converse` states that when natural-number lengths $\ell_1, \dots, \ell_n$ satisfy
$\sum_i 2^{-\ell_i} \le 1$, the following binary code is prefix-free with those lengths: list the
symbols by nondecreasing length and give each symbol the first $\ell_i$ binary digits of the sum
of $2^{-\ell_j}$ over the symbols listed before it. Each such codeword is the lexicographically
least word of its length that no earlier codeword is a prefix of, that is, the leftmost free node
at that depth of the binary tree. The examples below compute this code for the lengths $1, 2, 2$.

## References

* D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms* (not read; unverified)
-/

@[expose] public section

namespace WantedExt.ComputerScience.BinaryKraftConverseWanted

open MathlibExt.InformationTheory

/-- **Constructive binary Kraft converse.** Let $\ell_0, \dots, \ell_{n-1}$ be natural numbers.
For a real number $x$ and $l \in \mathbb{N}$, let $d_l(x) \in \{0, 1\}^l$ be the word whose
$m$-th letter ($1 \le m \le l$) is $1$ exactly when $\lfloor 2^m x \rfloor$ is odd; for
$0 \le x < 1$ these are the first $l$ digits of the binary expansion of $x$ that does not end in
repeated $1$s. Bits are Boolean values, with false for $0$ and true for $1$.

Suppose $\sum_{i} 2^{-\ell_i} \le 1$, and let $\sigma$ be a permutation of the indices that lists
them by nondecreasing length, $\ell_{\sigma(0)} \le \ell_{\sigma(1)} \le \cdots$. Put
$S_k = \sum_{j < k} 2^{-\ell_{\sigma(j)}}$ and give the index $\sigma(k)$ the codeword
$c(\sigma(k)) = d_{\ell_{\sigma(k)}}(S_k)$. Then $c$ is prefix-free (no codeword of one index is a
prefix of the codeword of another), each $c(i)$ has length $\ell_i$, and for every $k$, every
binary word $w$ of length $\ell_{\sigma(k)}$ that is lexicographically smaller than
$c(\sigma(k))$ (with $0 < 1$) has some earlier codeword $c(\sigma(j))$, $j < k$, as a prefix:
$c(\sigma(k))$ is the leftmost node at depth $\ell_{\sigma(k)}$ of the binary tree that lies
below no earlier codeword.

Sources:
- D. J. C. MacKay, *Information Theory, Inference, and Learning Algorithms*, Cambridge
  University Press 2003, online version 7.2 of March 28, 2005, §5.2, p. 95, and the solution to
  Exercise 5.14, pp. 104–105 (not read; unverified). Section 5.2 states that codeword lengths
  satisfying the Kraft inequality are the lengths of a prefix code, attributes this to Kraft, and
  sets its proof as Exercise 5.14. Its solution buys codewords in order of increasing length,
  starting from one side of the "codeword supermarket" of Figure 5.8 and taking each time the
  codeword adjacent to the last purchase, so that the $k$-th purchase starts at distance $S_k$
  from that side. The source does not write the codewords as binary digits of $S_k$, nor state
  the leftmost-free-node clause; these are read off from that layout here. Its codeword lengths
  are positive: the empty family ($n = 0$) and the single empty codeword ($n = 1$, $\ell_0 = 0$)
  are extensions made here, not cases taken from the source.
- L. G. Kraft, *A Device for Quantizing, Grouping, and Coding Amplitude-Modulated Pulses*, MS
  thesis, Massachusetts Institute of Technology, 1949 (not read; unverified), to which MacKay
  (§5.2, p. 95) (not read; unverified) attributes the converse. -/
theorem_wanted binary_kraft_converse {n : ℕ} (ℓ : Fin n → ℕ) :
    let digits : ℝ → ℕ → List Bool := fun x l =>
      (List.range l).map fun m => decide (⌊(2 : ℝ) ^ (m + 1) * x⌋ % 2 = 1)
    ∀ σ : Equiv.Perm (Fin n), Monotone (ℓ ∘ σ) → ∑ i, 1 / (2 : ℝ) ^ ℓ i ≤ 1 →
      let code : Fin n → List Bool := fun i =>
        digits (∑ j ∈ Finset.Iio (σ.symm i), 1 / (2 : ℝ) ^ ℓ (σ j)) (ℓ i)
      IsPrefixFree code ∧ (∀ i, (code i).length = ℓ i) ∧
        ∀ k : Fin n, ∀ w : List Bool, w.length = ℓ (σ k) →
          List.Lex (· < ·) w (code (σ k)) → ∃ j < k, code (σ j) <+: w

/-- For the lengths $1, 2, 2$, listed in this order, the sums $S_k$ are $0, 1/2, 3/4$: the
first $\ell_{\sigma(k)}$ binary digits of these give the codewords $0$, $10$ and $11$. -/
example :
    let digits : ℝ → ℕ → List Bool := fun x l =>
      (List.range l).map fun m => decide (⌊(2 : ℝ) ^ (m + 1) * x⌋ % 2 = 1)
    digits 0 1 = [false] ∧ digits (1 / 2) 2 = [true, false] ∧
      digits (1 / 2 + 1 / 4) 2 = [true, true] := by
  intro digits
  refine ⟨?_, ?_, ?_⟩ <;>
    simp only [digits, List.range_succ, List.range_zero, List.nil_append, List.map_cons,
      List.map_nil, List.cons_append] <;> norm_num [Int.floor_eq_iff]

/-- For the lengths $1, 2, 2$ the Kraft sum is exactly $1$. -/
example : ∑ i : Fin 3, 1 / (2 : ℝ) ^ (![1, 2, 2] : Fin 3 → ℕ) i = 1 := by
  simp [Fin.sum_univ_three]
  norm_num

end WantedExt.ComputerScience.BinaryKraftConverseWanted
