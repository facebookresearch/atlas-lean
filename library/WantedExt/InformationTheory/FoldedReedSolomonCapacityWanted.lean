/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Coding.FoldedReedSolomon
public import MathlibExt.Computability.BinaryNatEncoding
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.InformationTheory.Hamming
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Topology.Defs.Filter

set_option autoImplicit false

/-!
# Guruswami–Rudra: folded Reed–Solomon codes achieve list-decoding capacity

This module states, as a wanted theorem, that for every `ε > 0` and `0 < R < 1` there are
folded Reed–Solomon codes with folding parameter `Θ(1/ε²)` and rate at least `R` that one
multi-stack Turing machine list decodes from a `1 - R - ε` fraction of errors in time
`n ^ O(1/ε)`, with lists of size `n ^ O(1/ε)`, over alphabets of size `n ^ O(1/ε²)`, where `n`
is the block length and tends to infinity along the family. The asymptotic bounds are taken as
`ε → 0⁺`, with constants that depend on neither `ε` nor `R`.

## References

* [Venkatesan Guruswami, Atri Rudra, *Explicit codes achieving list decoding capacity:
  error-correction with optimal redundancy*, arXiv:cs/0511072v2 (version of 8 October 2007),
  Theorems 4.3 and 4.4][guruswami2007explicitv2]; journal version:
  [IEEE Transactions on Information Theory 54(1) (2008)][guruswami2008explicit]
  (not read; unverified).
* [Venkatesan Guruswami, Atri Rudra, *Explicit capacity-achieving list-decodable codes*,
  Proceedings of the 38th Annual ACM Symposium on Theory of Computing (STOC 2006),
  pp. 1–10][guruswami2006capacity] (not read; unverified).
-/

namespace Cslib.CodingTheory.FoldedReedSolomon

open Filter Topology MetaMathlibExt

/-- **Guruswami–Rudra: folded Reed–Solomon codes achieve list-decoding capacity.** There are
functions $s : \mathbb{R} \to \mathbb{N}$ and $a, b, c : \mathbb{R} \to \mathbb{R}$ such that,
as $\varepsilon \to 0^+$, $s(\varepsilon) = \Theta(1/\varepsilon^2)$,
$a(\varepsilon) = O(1/\varepsilon)$, $b(\varepsilon) = O(1/\varepsilon)$ and
$c(\varepsilon) = O(1/\varepsilon^2)$, with the following property. Let $\varepsilon > 0$ and
$0 < R < 1$ be real numbers, and write $s$ for $s(\varepsilon)$. Then there are, for each
$i \in \mathbb{N}$, a finite field $F_i$ with a bijection
$e_i : F_i \to \{0, \dots, |F_i| - 1\}$, natural numbers $n_i$ and $k_i$, and nonzero elements
$\gamma_i$ and $\alpha_{i,0}, \dots, \alpha_{i,n_i - 1}$ of $F_i$, where $n_i \to \infty$ as
$i \to \infty$, and a function $\mathrm{dec}$ computed by one multi-stack Turing machine with a
time bound $T : \mathbb{N} \to \mathbb{N}$, such that for every $i$ the folded Reed–Solomon code
$C_i = \mathrm{FRS}^{(s)}_{k_i}(\gamma_i, \alpha_i) \subseteq (F_i^{s})^{n_i}$ of the polynomials
of degree less than $k_i$ satisfies:

* its rate is at least $R$, that is, $R \le \dim_{F_i} C_i / (n_i s)$;
* its alphabet $F_i^{s}$ has at most $n_i^{c(\varepsilon)}$ symbols;
* for every received word $y \in (F_i^{s})^{n_i}$, the list $\mathrm{dec}(i, \langle y \rangle)$
  contains $\langle x \rangle$ for every codeword $x \in C_i$ with
  $\Delta(y, x) \le (1 - R - \varepsilon)\, n_i$, has as entries only words $\langle x \rangle$
  with $x \in C_i$, and has at most $n_i^{b(\varepsilon)}$ entries, and
  $T(\ell) \le n_i^{a(\varepsilon)}$, where $\ell$ is the length of the encoding of the input
  $(i, \langle y \rangle)$.

Here $\langle y \rangle$ is the list of the $n_i$ blocks of $y$, each written as the list of the
numbers that $e_i$ gives its $s$ entries, and $\Delta(y, x)$ is the number of blocks in which
$y$ and $x$ differ. Powers with real exponents are real powers. As $x / 0 = 0$, the rate bound
forces $n_i s > 0$, so if $1 - R - \varepsilon < 0$, no codeword meets the distance bound. The
machine, a multi-stack Turing machine in Mathlib's model of computation within a time bound,
halts on every input $u$ within $T(\ell)$ steps, where $\ell$ is the length of the encoding of
$u$, with the encoding of $\mathrm{dec}(u)$ as its output. Inputs and outputs are bit strings in
the library's canonical encoding: a natural number in binary, a pair as the self-delimited
encoding of its first component followed by the encoding of its second, and a list as the
concatenation of the self-delimited encodings of its entries.

Theorem 4.4 of the source (arXiv:cs/0511072v2) states the running time and the list size as
$(N/\varepsilon^2)^{O(\varepsilon^{-1}\log(1/R))}$, with exponents that depend on $R$, and the
alphabet size as $(N/\varepsilon^2)^{O(1/\varepsilon^2)}$, for block length $N$; its proof takes
the folding parameter $O(1/\varepsilon^2)$. The source's Theorem 4.3 gives, for every
$0 < \delta \le 1$, integer $t \ge 1$ and $0 < R < 1$, folded Reed–Solomon codes with folding
parameter $m = O(t/\delta)$ and rate at least $R$, list decoded from a
$1 - (1 + \delta) R^{t/(t+1)}$ fraction of errors in time $(Nm)^{O(t)}$, with lists of size at
most $(Nm)^{O(t)}$, over alphabets of size $(Nm)^{O(m)}$. Since
$R^{t/(t+1)} \le R + 1/(t + 1)$ for $0 < R < 1$, the choice $t = \lceil 2/\varepsilon \rceil$ and
$\delta = \min(1, \varepsilon/2)$, which does not depend on $R$, reaches the fraction
$1 - R - \varepsilon$ with $m = O(1/\varepsilon^2)$, running time and list size
$(Nm)^{O(1/\varepsilon)}$ and alphabet size $(Nm)^{O(1/\varepsilon^2)}$, with constants that do
not depend on $R$ (derived here). Neither theorem states a lower bound on the folding parameter,
and the source bounds the running time of its decoding algorithm, not of a machine in the model
and encoding above: the exact statement above remains to be proved.

Source: [Venkatesan Guruswami, Atri Rudra, *Explicit codes achieving list decoding capacity:
error-correction with optimal redundancy*, arXiv:cs/0511072v2, version of 8 October
2007][guruswami2007explicitv2] (Theorem 4.4: codes of rate at least $R$ list decoded from a
$1 - R - \varepsilon$ fraction of errors, with the bounds recalled above; Theorem 4.3: the folded
codes and bounds recalled above, which its proof instantiates and from which the choice of
parameters above is derived). Journal version:
[IEEE Transactions on Information Theory 54(1) (2008)][guruswami2008explicit]
(not read; unverified). Preliminary version: [Venkatesan Guruswami, Atri Rudra, *Explicit
capacity-achieving list-decodable codes*, Proceedings of the 38th Annual ACM Symposium on Theory
of Computing (STOC 2006), pp. 1–10][guruswami2006capacity] (not read; unverified). -/
public theorem_wanted achieves_list_decoding_capacity :
    ∃ (s : ℝ → ℕ) (a b c : ℝ → ℝ),
      (fun ε => (s ε : ℝ)) =Θ[𝓝[>] 0] (fun ε => 1 / ε ^ 2) ∧
      a =O[𝓝[>] 0] (fun ε => 1 / ε) ∧ b =O[𝓝[>] 0] (fun ε => 1 / ε) ∧
      c =O[𝓝[>] 0] (fun ε => 1 / ε ^ 2) ∧
      ∀ ε : ℝ, 0 < ε → ∀ R : ℝ, 0 < R → R < 1 →
        ∃ (F : ℕ → Type) (_ : ∀ i, Field (F i)) (_ : ∀ i, Finite (F i))
          (_ : ∀ i, DecidableEq (F i)) (e : ∀ i, F i ≃ Fin (Nat.card (F i)))
          (n k : ℕ → ℕ) (γ : ∀ i, (F i)ˣ) (α : ∀ i, Fin (n i) → (F i)ˣ)
          (dec : ℕ × List (List ℕ) → List (List (List ℕ)))
          (T : Turing.TM2ComputableInTime BitstringEncoding.bitEncode
            BitstringEncoding.bitEncode dec),
          Tendsto n atTop atTop ∧
          ∀ i : ℕ,
            let C := foldedLinearCode (γ i) (α i) (s ε) (k i)
            let word : (Fin (n i) → Fin (s ε) → F i) → List (List ℕ) :=
              fun y => List.ofFn fun j => List.ofFn fun t => (e i (y j t) : ℕ)
            R ≤ (Module.finrank (F i) C : ℝ) / (n i * s ε) ∧
            (Nat.card (Fin (s ε) → F i) : ℝ) ≤ (n i : ℝ) ^ c ε ∧
            ∀ y : Fin (n i) → Fin (s ε) → F i,
              (∀ x ∈ C, (hammingDist y x : ℝ) ≤ (1 - R - ε) * n i →
                word x ∈ dec (i, word y)) ∧
              (∀ l ∈ dec (i, word y), ∃ x ∈ C, word x = l) ∧
              ((dec (i, word y)).length : ℝ) ≤ (n i : ℝ) ^ b ε ∧
              (T.time (BitstringEncoding.bitEncode (i, word y)).length : ℝ) ≤
                (n i : ℝ) ^ a ε

end Cslib.CodingTheory.FoldedReedSolomon
