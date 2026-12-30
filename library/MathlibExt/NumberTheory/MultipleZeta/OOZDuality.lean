/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.LinearAlgebra.Finsupp.Supported
public import Mathlib.RingTheory.PowerSeries.Inverse
public import MathlibExt.NumberTheory.MultipleZeta.BradleyZhaoQuasiShuffle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import MathlibExt.Combinatorics.Enumerative.GaussianBinomial

/-!
# Duality for Schlesinger–Zudilin and Ohno–Okuda–Zudilin q-multiple zeta values

For Schlesinger–Zudilin values, reversing a word and exchanging its letters amounts to
reversing the block list and exchanging the two entries of each block. OOZ evaluation is
invariant under the duality transported from Schlesinger–Zudilin words by the binomial
change of basis.

The OOZ-to-Bradley–Zhao map is a bijection on the rational linear combinations of
indices that are empty or have first entry at least two and all remaining entries
positive. On each such word it is the identity plus a combination of admissible
words of strictly smaller weight (the sum of the entries). On the same indices,
OOZ evaluation agrees with Bradley–Zhao evaluation after this map. The OOZ-to-SZ map $V$ is
likewise a bijection on rational linear combinations of indices that are empty or
have first entry at least one, with zero entries allowed after the first. On each
such index it is the identity plus a combination of admissible indices of strictly
smaller weight.

For any number $r \ge 0$ of blocks with positive entries $k_j, d_j$, the coefficient of $q^N$
in the Schlesinger–Zudilin qMZV of $(k_1, \{0\}^{d_1-1}, \dots, k_r, \{0\}^{d_r-1})$ is a sum
of binomial products over $m_1 > \dots > m_r > 0$ and $n_j \ge 1$ with $\sum_j m_j n_j = N$,
where the last gap is measured from $m_{r+1} = 0$. The paper states the generating series for
$r \ge 1$; at $r = 0$ both sides give the coefficient of the constant series $1$.

To check the coefficient of degree `N`, we work modulo `X ^ (N + 1)`. In an SZ word,
a letter `p` multiplies by a geometric series and a letter `y` sums over smaller indices.
These operations are adjoint for the symmetric pairing with kernel `X ^ (m * n)`.
Moving the letters across the pairing reverses the word and exchanges `p` and `y`.
For Bradley–Zhao words the same argument uses the summation weight $(1-X^m)^{-1}$ and
multiplies the kernel by $(X;X)_m (X;X)_n / (X;X)_{m+n}$, where $(X;X)_m$ denotes the
finite q-Pochhammer symbol. Transport along the OOZ-to-Bradley–Zhao map gives duality
for restricted OOZ values.

## References

* Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
  pp. 1–41, Theorems 4 and 5 (SZ generating series and SZ duality), and Proposition 12(i)–(ii),
  p. 23 (the bijectivity of $U$ and $V$, and their evaluation identities with Bradley–Zhao
  and Schlesinger–Zudilin qMZVs, respectively). <https://math.colgate.edu/~integers/y6/y6.pdf>
* Kurusch Ebrahimi-Fard, Dominique Manchon, and Johannes Singer, *Duality and
  (q-)multiple zeta values*, Advances in Mathematics 298 (2016), pp. 254–285,
  Proposition 5.7(1) and (3), https://doi.org/10.1016/j.aim.2016.04.015.
* Benjamin Brindle, *Dualities of q-analogs of multiple zeta values*, Master's thesis,
  University of Hamburg (2021), Theorem 2.9 (the source of Theorem 4).
* Jianqiang Zhao, *Uniform Approach to Double Shuffle and Duality Relations of Various
  q-Analogs of Multiple Zeta Values via Rota–Baxter Algebras*, in *Periods in Quantum
  Field Theory and Arithmetic*, Springer Proceedings in Mathematics & Statistics 314
  (2020), pp. 259–292, Theorem 8.3 (SZ duality).
* The Bradley–Zhao conversion adapts the Schlesinger–Zudilin proofs `eval_tail` and
  `conversion` in this module.
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

/-- **Partial sums of Schlesinger–Zudilin qMZVs.** For an index $(k_1, \dots, k_r)$ of natural
numbers and a natural number $M$, the partial sum is the formal power series in $q$ over
$\mathbb{Q}$
$$\sum_{M > m_1 > \dots > m_r > 0} \prod_{j=1}^{r} \frac{q^{m_j k_j}}{(1 - q^{m_j})^{k_j}},$$
where the sum runs over integers $m_1, \dots, m_r$ and $1/(1 - q^m)$ is the inverse in
$\mathbb{Q}[[q]]$. For the empty index it equals $1$ for every $M$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of Schlesinger–Zudilin qMZVs (defining sum truncated at
`m₁ < M`). -/
public noncomputable def szQMZVPartial : List ℕ → ℕ → ℚ⟦X⟧
  | [], _ => 1
  | k :: ks, M => ∑ m ∈ Finset.Ioo 0 M, (X ^ m * (1 - X ^ m)⁻¹) ^ k * szQMZVPartial ks m

/-- **Schlesinger–Zudilin qMZVs.** For an index $k = (k_1, \dots, k_r)$ of natural numbers, the
Schlesinger–Zudilin qMZV $\zeta_q^{SZ}(k)$ is the formal power series in $q$ over $\mathbb{Q}$
whose coefficient of $q^N$, for each $N \ge 0$, is the coefficient of $q^N$ in the partial sum
$$\sum_{N \ge m_1 > \dots > m_r > 0} \prod_{j=1}^{r} \frac{q^{m_j k_j}}{(1 - q^{m_j})^{k_j}}$$
over integers $m_1, \dots, m_r$. In particular $\zeta_q^{SZ}(\emptyset) = 1$.

When the index is empty or $k_1 \ge 1$, the summands with $m_1 > N$ have no term of degree at
most $N$, so $\zeta_q^{SZ}(k)$ is the full series
$\sum_{m_1 > \dots > m_r > 0} \prod_{j} q^{m_j k_j} / (1 - q^{m_j})^{k_j}$. The paper does not
define the value when $k_1 = 0$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of Schlesinger–Zudilin qMZVs (extended version of
Ebrahimi-Fard, Manchon and Singer, allowing `kⱼ = 0` for `j ≥ 2`). -/
public noncomputable def szQMZV (k : List ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun N => coeff N (szQMZVPartial k (N + 1))

/-- **Empty partial Schlesinger–Zudilin sum.** For every natural number $M$, the partial
Schlesinger–Zudilin qMZV sum at bound $M$ and empty index is the constant series $1$:
$Z_M(\varnothing) = 1$. -/
public theorem szQMZVPartial_nil (M : ℕ) : szQMZVPartial [] M = 1 := rfl

/-- **Schlesinger–Zudilin coefficients from finite partial sums.** For every list $k$ of
natural numbers and every natural number $N$, the coefficient of $q^N$ in $\zeta_q^{SZ}(k)$
is the coefficient of $q^N$ in the partial sum $Z_{N+1}(k)$, taken over first indices $m < N+1$. -/
public theorem coeff_szQMZV_eq_coeff_partial (k : List ℕ) (N : ℕ) :
    coeff N (szQMZV k) = coeff N (szQMZVPartial k (N + 1)) :=
  coeff_mk _ _

/-- **The empty Schlesinger–Zudilin qMZV.** The Schlesinger–Zudilin qMZV of the empty index is
$1$: $\zeta_q^{SZ}(\emptyset) = 1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of Schlesinger–Zudilin qMZVs. -/
public theorem szQMZV_nil : szQMZV [] = 1 := by
  ext N
  simp [szQMZV, szQMZVPartial]

/-- **Recursion for partial sums of Schlesinger–Zudilin qMZVs.** For natural numbers $k_1$ and
$M$ and an index $\kappa = (k_2, \dots, k_r)$ (possibly empty), write $Z_M(k_1, \kappa)$ and
$Z_m(\kappa)$ for the partial sums of Schlesinger–Zudilin qMZVs with bounds $M$ and $m$. Then
$$Z_M(k_1, \kappa) = \sum_{0 < m < M} \left(\frac{q^m}{1 - q^m}\right)^{k_1} Z_m(\kappa).$$

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of Schlesinger–Zudilin qMZVs. -/
public theorem szQMZVPartial_cons (k : ℕ) (ks : List ℕ) (M : ℕ) :
    szQMZVPartial (k :: ks) M =
      ∑ m ∈ Finset.Ioo 0 M, (X ^ m * (1 - X ^ m)⁻¹) ^ k * szQMZVPartial ks m :=
  rfl

/-- **Nonempty Schlesinger–Zudilin qMZVs have no constant term.** For every nonempty index
$(k_1, \dots, k_r)$ of natural numbers, the constant term of the Schlesinger–Zudilin qMZV
$\zeta_q^{\mathrm{SZ}}(k_1, \dots, k_r)$ is $0$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of Schlesinger–Zudilin qMZVs. -/
public theorem coeff_zero_szQMZV_cons (k : ℕ) (ks : List ℕ) :
    coeff 0 (szQMZV (k :: ks)) = 0 := by
  have h : Finset.Ioo 0 1 = ∅ := by decide
  simp [szQMZV, szQMZVPartial, h]

/-- **The coefficient of $q$ in $\zeta_q^{\mathrm{SZ}}(1)$.** The coefficient of $q$ in the
Schlesinger–Zudilin qMZV $\zeta_q^{\mathrm{SZ}}(1) = \sum_{m > 0} q^m / (1 - q^m)$ is $1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of Schlesinger–Zudilin qMZVs. -/
public theorem coeff_one_szQMZV_singleton_one : coeff 1 (szQMZV [1]) = 1 := by
  have h : Finset.Ioo 0 2 = {1} := by decide
  simp [szQMZV, szQMZVPartial, h, coeff_succ_X_mul, constantCoeff_inv]

/-- **Partial Ohno–Okuda–Zudilin sums.** For an index $(k_1, \dots, k_r)$ of natural numbers and a
natural number $M$, the partial OOZ sum is the formal power series in $q$ over $\mathbb{Q}$
$$\sum_{M > m_1 > \dots > m_r > 0} \prod_{j=1}^{r} \frac{1}{(1 - q^{m_j})^{k_j}},$$
the defining sum of $\zeta_q^{\mathrm{OOZ}}(k_1, \dots, k_r)$ with the factor $q^{m_1}$ removed and
truncated to $m_1 < M$. For the empty index it is $1$, for every $M$ (including $M = 0$).

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of OOZ-qMZVs (inner sums of the defining series). -/
public noncomputable def oozQMZVPartial : List ℕ → ℕ → ℚ⟦X⟧
  | [], _ => 1
  | k :: ks, M => ∑ m ∈ Finset.Ioo 0 M, ((1 - X ^ m)⁻¹) ^ k * oozQMZVPartial ks m

/-- **Empty partial OOZ sum.** The partial OOZ sum at the empty index is $1$ for every cutoff
`M`. -/
public theorem oozQMZVPartial_nil (M : ℕ) : oozQMZVPartial [] M = 1 := rfl

/-- **Ohno–Okuda–Zudilin q-multiple zeta values.** For an index $(k_1, \dots, k_r)$ of natural
numbers with $r \ge 1$, the (extended) Ohno–Okuda–Zudilin qMZV is the formal power series in $q$
over $\mathbb{Q}$
$$\zeta_q^{\mathrm{OOZ}}(k_1, \dots, k_r) = \sum_{m_1 > \dots > m_r > 0}
\frac{q^{m_1}}{(1 - q^{m_1})^{k_1} \cdots (1 - q^{m_r})^{k_r}},$$
and $\zeta_q^{\mathrm{OOZ}}(\varnothing) = 1$ for the empty index. The summands with $m_1 > N$
have $q$-adic order greater than $N$, so the coefficient of $q^N$ is computed from the finitely
many summands with $m_1 \le N$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of OOZ-qMZVs (extended version, `k₁ ≥ 1`, `kᵢ ≥ 0`). -/
public noncomputable def oozQMZV : List ℕ → ℚ⟦X⟧
  | [] => 1
  | k :: ks => PowerSeries.mk fun N =>
      coeff N (∑ m ∈ Finset.Ioo 0 (N + 1), X ^ m * ((1 - X ^ m)⁻¹) ^ k * oozQMZVPartial ks m)

/-- **Coefficients of a nonempty OOZ-qMZV.** The degree-`N` coefficient at `k :: w` is the
coefficient of the same degree in the sum over `0 < m ≤ N` of $q^m/(1-q^m)^k$ times the partial
OOZ sum for `w` at cutoff `m`. -/
public theorem coeff_oozQMZV_cons (N k : ℕ) (w : List ℕ) :
    coeff N (oozQMZV (k :: w)) =
      coeff N (∑ m ∈ Finset.Ioo 0 (N + 1),
        X ^ m * ((1 - X ^ m)⁻¹) ^ k * oozQMZVPartial w m) := by
  simp only [oozQMZV, coeff_mk]

/-- **The OOZ-qMZV of the empty index.** The Ohno–Okuda–Zudilin qMZV of the empty index is $1$:
$\zeta_q^{\mathrm{OOZ}}(\varnothing) = 1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of OOZ-qMZVs. -/
public theorem oozQMZV_nil : oozQMZV [] = 1 := rfl

/-- **Nonempty Ohno–Okuda–Zudilin qMZVs have no constant term.** For every nonempty index
$(k_1, \dots, k_r)$ of natural numbers, the constant term of the Ohno–Okuda–Zudilin qMZV
$\zeta_q^{\mathrm{OOZ}}(k_1, \dots, k_r)$ is $0$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of OOZ-qMZVs. -/
public theorem coeff_zero_oozQMZV_cons (k : ℕ) (ks : List ℕ) :
    coeff 0 (oozQMZV (k :: ks)) = 0 := by
  have h : Finset.Ioo 0 1 = ∅ := by decide
  simp [coeff_oozQMZV_cons, h]

/-- **Block indices for Schlesinger–Zudilin qMZVs.** For a list of pairs of natural numbers
$(k_1, d_1), \dots, (k_r, d_r)$, the block index is the index
$(k_1, \{0\}^{d_1 - 1}, \dots, k_r, \{0\}^{d_r - 1})$ obtained by concatenating, for
$j = 1, \dots, r$, the entry $k_j$ followed by $d_j - 1$ zeros (no zeros when $d_j = 0$).

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Theorem 4 and Theorem 5 (SZ duality), index notation. -/
public def szBlockIndex (kd : List (ℕ × ℕ)) : List ℕ :=
  (kd.map fun p => p.1 :: List.replicate (p.2 - 1) 0).flatten

/-- **Word of an index.** The word of an index $(k_1, \dots, k_r)$ of natural numbers is the word
$p^{k_1} y \cdots p^{k_r} y$ in the letters $p$ and $y$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, identification of SZ-admissible indices with words of `𝔎¹`. -/
public def szWord (k : List ℕ) : List Bool :=
  (k.map fun n => List.replicate n true ++ [false]).flatten

/-- **Word of the empty index.** The word of the empty index is the empty word.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, identification of SZ-admissible indices with words of `𝔎¹`. -/
public theorem szWord_nil : szWord [] = [] := rfl

/-- **Reading an index off a word in $p$ and $y$.** For $c \in \mathbb{N}$ and a word $w$ in the
letters $p$ and $y$, the index $R_c(w)$, a finite sequence of natural numbers, is defined
recursively by $R_c(\mathbf{1}) = ()$ for the empty word $\mathbf{1}$, $R_c(p w) = R_{c+1}(w)$,
and $R_c(y w) = (c, R_0(w))$, the index with first entry $c$ followed by the entries of
$R_0(w)$. Thus $R_c(p^{k_1} y\, p^{k_2} y \cdots p^{k_r} y\, p^j) = (c + k_1, k_2, \dots, k_r)$
for $r \ge 1$ and $R_c(p^j) = ()$: the entries are the lengths of the blocks of $p$s before
each $y$, with $c$ added to the first, and trailing $p$s are dropped.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, identification of SZ-admissible indices with words of `𝔎¹`. -/
public def szIndexOfWordAux : ℕ → List Bool → List ℕ
  | _, [] => []
  | c, true :: w => szIndexOfWordAux (c + 1) w
  | c, false :: w => c :: szIndexOfWordAux 0 w

/-- **Reading off a leading block of $p$s.** Write $R_c(w)$ for the index read off a word $w$ in
the letters $p$ and $y$ when $c$ letters $p$ have already been read. For all $c, n \in \mathbb{N}$
and every word $w$, $R_c(p^n y w)$ is the index whose first entry is $c + n$ and whose remaining
entries are those of $R_0(w)$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, identification of SZ-admissible indices with words of `𝔎¹`. -/
public theorem szIndexOfWordAux_replicate_append (c n : ℕ) (w : List Bool) :
    szIndexOfWordAux c (List.replicate n true ++ false :: w) = (c + n) :: szIndexOfWordAux 0 w := by
  induction n generalizing c with
  | zero => simp [szIndexOfWordAux]
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append, szIndexOfWordAux, ih]
    congr 1
    omega

/-- **The SZ dual index.** Identify an index $k = (k_1, \dots, k_r)$ of natural numbers with the
word $p^{k_1} y \cdots p^{k_r} y$ in the letters $p$ and $y$, and let $\tilde\tau$ be the
anti-automorphism of words with $\tilde\tau(p) = y$ and $\tilde\tau(y) = p$ (reverse the word and
swap the letters). Write $\tilde\tau(p^{k_1} y \cdots p^{k_r} y)$ as $p^{a_1} y \cdots p^{a_s} y$
followed by a possibly empty run of letters $p$ (nonempty only when $k_1 = 0$); that run is
dropped, and the SZ dual index is $k^\dagger = (a_1, \dots, a_s)$.

For $k = (k_1, \{0\}^{d_1 - 1}, \dots, k_r, \{0\}^{d_r - 1})$ with all $k_i, d_i \ge 1$, where
$\{0\}^m$ stands for $m$ zeros, this gives
$k^\dagger = (d_r, \{0\}^{k_r - 1}, \dots, d_1, \{0\}^{k_1 - 1})$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 5 (SZ duality, the map `τ̃` and the SZ dual index). -/
public def szDualIndex (k : List ℕ) : List ℕ :=
  szIndexOfWordAux 0 ((szWord k).reverse.map not)

/-- **The SZ dual of $(2)$.** The SZ dual index of the one-entry index $(2)$ is $(1, 0)$, that
is, $(2)^\dagger = (1, 0)$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 5 (SZ dual index). -/
public theorem szDualIndex_two : szDualIndex [2] = [1, 0] := by decide

/-- **The tail part of the map $V$.** Identify an index $(k_1, \dots, k_s)$ of natural numbers
with the word $p^{k_1} y \cdots p^{k_s} y$ in the letters $p$ and $y$. This map sends the empty
word to itself and, for $s \ge 1$, sends $p^{k_1} y \cdots p^{k_s} y$ to the formal
$\mathbb{Q}$-linear combination of words
$$\sum \binom{k_1}{n_1} \cdots \binom{k_s}{n_s} \, p^{n_1} y \cdots p^{n_s} y$$
over $0 \le n_j \le k_j$ for $1 \le j \le s$. The map $V$ from OOZ to SZ words applies it to the
blocks $p^{k_j} y$ after the first.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 12 (ii) (after Ebrahimi-Fard, Manchon and Singer, the map `V`). -/
public noncomputable def oozToSZTail : List ℕ → (List ℕ →₀ ℚ)
  | [] => Finsupp.single [] 1
  | b :: k => ∑ n ∈ Finset.range (b + 1),
      ((b.choose n : ℕ) : ℚ) • (oozToSZTail k).mapDomain (List.cons n)

/-- **The map $V$ from OOZ to SZ words.** Identify an index $(k_1, \dots, k_r)$ of natural
numbers with the word $p^{k_1} y \cdots p^{k_r} y$ in the letters $p$ and $y$. The map $V$ sends
each such word to a formal $\mathbb{Q}$-linear combination of words: $V(\mathbf{1}) = \mathbf{1}$
for the empty word $\mathbf{1}$, and for $r \ge 1$
$$V(p^{k_1} y \cdots p^{k_r} y) = \sum \binom{k_1 - 1}{n_1 - 1} \binom{k_2}{n_2} \cdots
\binom{k_r}{n_r} \, p^{n_1} y \cdots p^{n_r} y$$
where the sum runs over $1 \le n_1 \le k_1$ and $0 \le n_j \le k_j$ for $2 \le j \le r$ (an empty
sum is $0$).

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 12 (ii) (after Ebrahimi-Fard, Manchon and Singer, the map `V`). -/
public noncomputable def oozToSZ : List ℕ → (List ℕ →₀ ℚ)
  | [] => Finsupp.single [] 1
  | a :: k => ∑ n ∈ Finset.Icc 1 a,
      (((a - 1).choose (n - 1) : ℕ) : ℚ) • (oozToSZTail k).mapDomain (List.cons n)

/-- **The map $V$ fixes the empty index.** Its image is the empty index with coefficient $1$. -/
public theorem oozToSZ_nil : oozToSZ [] = Finsupp.single [] 1 := rfl

/-- **The map $V$ fixes $py$.** The map $V$ from OOZ to SZ words sends the word $py$ (the index
$(1)$) to itself with coefficient $1$: $V(py) = py$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 12 (ii). -/
public theorem oozToSZ_one : oozToSZ [1] = Finsupp.single [1] 1 := by
  simp [oozToSZ, oozToSZTail]

end

namespace sum_oozQMZV_eq_of_oozToSZ_eq_szDual

open Finset
noncomputable section

private abbrev Truncation (N : ℕ) := ℚ⟦X⟧ ⧸ Ideal.span {(X : ℚ⟦X⟧) ^ (N + 1)}

private abbrev residue (N : ℕ) : ℚ⟦X⟧ →+* Truncation N := Ideal.Quotient.mk _

private abbrev geom (m : ℕ) : ℚ⟦X⟧ := X ^ m * (1 - X ^ m)⁻¹

private lemma unit_factor {m : ℕ} (hm : 0 < m) :
    (1 - X ^ m : ℚ⟦X⟧) * (1 - X ^ m)⁻¹ = 1 := by
  apply PowerSeries.mul_inv_cancel
  simp [hm.ne']

-- Modulo X^(N+1), the tail of the geometric series is a finite sum.
private lemma kernel_tail (N m n : ℕ) (hm : 0 < m) (hn : n ≤ N) :
    (∑ j ∈ Ico (n + 1) (N + 1), residue N (X ^ (m * j))) =
      residue N (X ^ (m * n) * geom m) := by
  let x := residue N (X ^ m)
  have hnil : x ^ (N + 1) = 0 := by
    rw [← map_pow, ← pow_mul, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    apply pow_dvd_pow
    exact Nat.le_mul_of_pos_left _ hm
  have hunit := congrArg (residue N) (unit_factor hm)
  simp only [map_mul, map_sub, map_one] at hunit
  simp only [pow_mul, map_mul, map_pow, geom]
  change (∑ j ∈ Ico (n + 1) (N + 1), x ^ j) = x ^ n * (x * _)
  calc
    _ = (∑ j ∈ Ico (n + 1) (N + 1), x ^ j) *
          ((1 - x) * residue N ((1 - X ^ m)⁻¹)) := by rw [hunit, mul_one]
    _ = _ := by
      rw [← mul_assoc, geom_sum_Ico_mul_neg _ (by omega), hnil, sub_zero, pow_succ x n, mul_assoc]

-- The tail identity makes geometric multiplication adjoint to weighted summation.
private structure DualKernel where
  weight : ℕ → ℚ⟦X⟧
  conn : ℕ → ℕ → ℚ⟦X⟧
  symm : ∀ m n, conn m n = conn n m
  boundary : ∀ m, conn m 0 = 1
  tail : ∀ N m n, 0 < m → n ≤ N →
    (∑ j ∈ Ico (n + 1) (N + 1), residue N (conn m j) * residue N (weight j)) =
      residue N (conn m n) * residue N (geom m)

private def szKernel : DualKernel where
  weight _ := 1
  conn m n := X ^ (m * n)
  symm m n := by rw [Nat.mul_comm]
  boundary m := by simp
  tail N m n hm hn := by simpa using kernel_tail N m n hm hn

variable (D : DualKernel)

private def letter (N : ℕ) : Bool → (ℕ → Truncation N) → ℕ → Truncation N
  | true, f, m => residue N (geom m) * f m
  | false, f, m => ∑ j ∈ Ico 1 m, residue N (D.weight j) * f j

private def act (N : ℕ) (w : List Bool) (f : ℕ → Truncation N) : ℕ → Truncation N :=
  w.foldr (letter D N) f

private def pairing (N : ℕ) (f g : ℕ → Truncation N) : Truncation N :=
  ∑ m ∈ Ico 1 (N + 1), ∑ n ∈ Ico 1 (N + 1),
    residue N (D.conn m n) * residue N (D.weight n) * (residue N (D.weight m) * f m) * g n

private lemma pairing_comm (N : ℕ) (f g : ℕ → Truncation N) :
    pairing D N f g = pairing D N g f := by
  unfold pairing
  rw [sum_comm]
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro m _
  rw [D.symm m n]
  ac_rfl

private lemma pairing_true (N : ℕ) (f g : ℕ → Truncation N) :
    pairing D N (letter D N true f) g = pairing D N f (letter D N false g) := by
  apply sum_congr rfl
  intro m hm
  simp only [letter, mul_sum]
  rw [← sum_Ico_Ico_comm']
  apply sum_congr rfl
  intro n hn
  rw [← sum_mul, ← sum_mul, D.tail N m n (mem_Ico.mp hm).1 (by
    have := (mem_Ico.mp hn).2
    omega)]
  ac_rfl

private lemma pairing_letter (N : ℕ) (b : Bool) (f g : ℕ → Truncation N) :
    pairing D N (letter D N b f) g = pairing D N f (letter D N (!b) g) := by
  cases b
  · exact (pairing_comm D N _ _).trans ((pairing_true D N g f).symm.trans (pairing_comm D N _ _))
  · exact pairing_true D N f g

private lemma pairing_act (N : ℕ) (w : List Bool) (f g : ℕ → Truncation N) :
    pairing D N (act D N w f) g = pairing D N f (act D N (w.reverse.map (!·)) g) := by
  induction w generalizing g with
  | nil => rfl
  | cons b w ih =>
    simpa [act, List.foldr_append] using (pairing_letter D N b (act D N w f) g).trans (ih _)

private lemma word_cons (a : ℕ) (ks : List ℕ) :
    szWord (a :: ks) = List.replicate a true ++ false :: szWord ks := by
  simp [szWord]

private lemma decode_word (k : List ℕ) : szIndexOfWordAux 0 (szWord k) = k := by
  induction k with
  | nil => rfl
  | cons a ks ih => simp [word_cons, szIndexOfWordAux_replicate_append, ih]

private lemma word_ends (ks : List ℕ) : ∃ u, false :: szWord ks = u ++ [false] := by
  induction ks with
  | nil => exact ⟨[], rfl⟩
  | cons a ks ih =>
    obtain ⟨u, hu⟩ := ih
    exact ⟨false :: (List.replicate a true ++ u), by simp [word_cons, hu, List.append_assoc]⟩

section

variable (S : List ℕ → ℕ → ℚ⟦X⟧) (h₀ : ∀ M, S [] M = 1)
  (hs : ∀ c w M, S (c :: w) M = ∑ m ∈ Ioo 0 M, D.weight m * geom m ^ c * S w m)

include h₀ hs

private lemma partial_decode (N c : ℕ) (u : List Bool) (M : ℕ) :
    residue N (S (szIndexOfWordAux c (u ++ [false])) M) =
      ∑ m ∈ Ico 1 M, residue N (D.weight m) * residue N (geom m) ^ c *
        act D N u (fun _ => 1) m := by
  have hI (b : ℕ) : Ioo 0 b = Ico 1 b := by ext; simp; omega
  induction u generalizing c M with
  | nil => simp [szIndexOfWordAux, hs, h₀, hI, act]
  | cons b u ih =>
    cases b
    · simp only [List.cons_append, szIndexOfWordAux, hs, hI, map_sum, map_mul,
        map_pow, ih, pow_zero, mul_one]
      rfl
    · simpa [szIndexOfWordAux, act, letter, pow_succ, mul_assoc] using ih (c + 1) M

-- The outer letters in p u y supply the two boundary vectors of the pairing.
private lemma partial_word (N : ℕ) (u : List Bool) :
    residue N (S (szIndexOfWordAux 0 (true :: (u ++ [false]))) (N + 1)) =
      pairing D N (act D N u (fun _ => 1)) (fun _ => 1) := by
  rw [szIndexOfWordAux, partial_decode D S h₀ hs]
  apply sum_congr rfl
  intro m hm
  simp only [Nat.zero_add, pow_one, mul_one, ← sum_mul]
  rw [D.tail N m 0 (mem_Ico.mp hm).1 (Nat.zero_le N), D.boundary, map_one, one_mul]
  ac_rfl

private lemma dual_coeff (k : List ℕ) (hk : ∀ a ∈ k.head?, 1 ≤ a) (N : ℕ) :
    coeff N (S (szDualIndex k) (N + 1)) = coeff N (S k (N + 1)) := by
  cases k with
  | nil => rfl
  | cons a ks =>
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := by
      have := hk a (by simp)
      exact ⟨a - 1, by omega⟩
    obtain ⟨u, hu⟩ := word_ends ks
    let v := List.replicate b true ++ u
    have hv : szWord ((b + 1) :: ks) = true :: (v ++ [false]) := by
      simp [word_cons, List.replicate_succ, hu, v, List.append_assoc]
    have hr : szDualIndex ((b + 1) :: ks) =
        szIndexOfWordAux 0 (true :: (v.reverse.map (!·) ++ [false])) := by
      simp [szDualIndex, hv]
    have hv_decode := decode_word ((b + 1) :: ks)
    rw [hv] at hv_decode
    apply sub_eq_zero.mp
    rw [← map_sub]
    apply (X_pow_dvd_iff.mp _ N (Nat.lt_succ_self N))
    apply Ideal.mem_span_singleton.mp
    apply (Ideal.Quotient.eq_zero_iff_mem (I := Ideal.span {(X : ℚ⟦X⟧) ^ (N + 1)})).mp
    change residue N (_ - _) = 0
    rw [map_sub, sub_eq_zero, hr, partial_word D S h₀ hs, ← hv_decode, partial_word D S h₀ hs]
    exact (pairing_comm D N _ _).trans (pairing_act D N v _ _).symm

end

private lemma dual_value (k : List ℕ) (hk : ∀ a ∈ k.head?, 1 ≤ a) :
    szQMZV (szDualIndex k) = szQMZV k := by
  ext N
  rw [coeff_szQMZV_eq_coeff_partial, coeff_szQMZV_eq_coeff_partial]
  exact dual_coeff szKernel szQMZVPartial szQMZVPartial_nil
    (by intros; simp [szKernel, geom, szQMZVPartial_cons]) k hk N

-- The inverse denominator is 1 + geom m. The first block has an extra factor of geom m.
private lemma binomial_tail (b m : ℕ) (hm : 0 < m) :
    ∑ n ∈ range (b + 1), (b.choose n : ℚ) • geom m ^ n = ((1 - X ^ m)⁻¹ : ℚ⟦X⟧) ^ b := by
  have h : geom m + 1 = (1 - X ^ m : ℚ⟦X⟧)⁻¹ := by
    linear_combination -(unit_factor hm)
  rw [← h, add_pow]
  apply sum_congr rfl
  intro n _
  simp [Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_comm]

private lemma binomial_head (b m : ℕ) (hm : 0 < m) :
    ∑ n ∈ Icc 1 (b + 1), (b.choose (n - 1) : ℚ) • geom m ^ n =
      X ^ m * ((1 - X ^ m)⁻¹ : ℚ⟦X⟧) ^ (b + 1) := by
  have hs : Icc 1 (b + 1) = Ico 1 (b + 2) := by ext; simp; omega
  rw [hs, sum_Ico_eq_sum_range]
  simp only [Nat.reduceSubDiff, Nat.add_comm 1, Nat.add_sub_cancel,
    pow_succ (geom m), ← smul_mul_assoc, ← sum_mul]
  rw [binomial_tail b m hm, pow_succ]
  unfold geom
  ring

private lemma eval_cons {S : List ℕ → ℕ → ℚ⟦X⟧} {W : ℕ → ℕ → ℚ⟦X⟧}
    (hS : ∀ n w M, S (n :: w) M = ∑ m ∈ Ioo 0 M, W n m * S w m)
    (n M : ℕ) (t : List ℕ →₀ ℚ) :
    Finsupp.linearCombination ℚ ((fun w => S w M) ∘ List.cons n) t =
      ∑ m ∈ Ioo 0 M, W n m * Finsupp.linearCombination ℚ (fun w => S w m) t := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, Function.comp_apply, hS,
    smul_sum, mul_sum, mul_smul_comm]
  rw [sum_comm]

private lemma eval_blocks {S : List ℕ → ℕ → ℚ⟦X⟧} {W : ℕ → ℕ → ℚ⟦X⟧}
    (hS : ∀ n w M, S (n :: w) M = ∑ m ∈ Ioo 0 M, W n m * S w m)
    (s : Finset ℕ) (c : ℕ → ℚ) (t : List ℕ →₀ ℚ) (M : ℕ) :
    Finsupp.linearCombination ℚ (fun w => S w M)
        (∑ n ∈ s, c n • t.mapDomain (List.cons n)) =
      ∑ m ∈ Ioo 0 M, (∑ n ∈ s, c n • W n m) *
        Finsupp.linearCombination ℚ (fun w => S w m) t := by
  simp only [map_sum, map_smul, Finsupp.linearCombination_mapDomain, eval_cons hS,
    smul_sum, sum_mul, smul_mul_assoc]
  rw [sum_comm]

private lemma eval_tail (ks : List ℕ) (M : ℕ) :
    Finsupp.linearCombination ℚ (fun w => szQMZVPartial w M) (oozToSZTail ks) =
      oozQMZVPartial ks M := by
  induction ks generalizing M with
  | nil => simp [oozToSZTail, szQMZVPartial, oozQMZVPartial]
  | cons b ks ih =>
    rw [oozToSZTail, eval_blocks szQMZVPartial_cons, oozQMZVPartial]
    apply sum_congr rfl
    intro m hm
    rw [binomial_tail b m (mem_Ioo.mp hm).1, ih]

private lemma conversion (k : List ℕ) (hk : ∀ a ∈ k.head?, 1 ≤ a) :
    Finsupp.linearCombination ℚ szQMZV (oozToSZ k) = oozQMZV k := by
  cases k with
  | nil => simp [oozToSZ_nil, szQMZV_nil, oozQMZV_nil]
  | cons a ks =>
    obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := by
      have := hk a (by simp)
      exact ⟨a - 1, by omega⟩
    ext N
    have h (z : List ℕ →₀ ℚ) :
        coeff N (Finsupp.linearCombination ℚ szQMZV z) =
          coeff N (Finsupp.linearCombination ℚ (fun w => szQMZVPartial w (N + 1)) z) := by
      simp [Finsupp.linearCombination_apply, Finsupp.sum, szQMZV]
    rw [h, oozQMZV, coeff_mk, oozToSZ, eval_blocks szQMZVPartial_cons]
    congr 1
    apply sum_congr rfl
    intro m hm
    simp only [Nat.add_sub_cancel, binomial_head b m (mem_Ioo.mp hm).1, eval_tail]

private lemma eval_dual_image (w : List ℕ) :
    Finsupp.linearCombination ℚ szQMZV ((oozToSZ w).mapDomain szDualIndex) =
      Finsupp.linearCombination ℚ szQMZV (oozToSZ w) := by
  rw [Finsupp.linearCombination_mapDomain]
  cases w with
  | nil => simp [oozToSZ, szDualIndex, szWord, szIndexOfWordAux]
  | cons a ks =>
    simp only [oozToSZ, map_sum, map_smul, Finsupp.linearCombination_mapDomain]
    apply sum_congr rfl
    intro n hn
    congr 3
    funext v
    exact dual_value (n :: v) (by simpa using (mem_Icc.mp hn).1)

end

end sum_oozQMZV_eq_of_oozToSZ_eq_szDual

open sum_oozQMZV_eq_of_oozToSZ_eq_szDual

private lemma szWord_replicate_zero_append (n : ℕ) (ks : List ℕ) :
    szWord (List.replicate n 0 ++ ks) = List.replicate n false ++ szWord ks := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, word_cons, ih]

private lemma szWord_szBlockIndex (kd : List (ℕ × ℕ)) (hd : ∀ p ∈ kd, 1 ≤ p.2) :
    szWord (szBlockIndex kd) =
      kd.flatMap (fun p => List.replicate p.1 true ++ List.replicate p.2 false) := by
  induction kd with
  | nil => rfl
  | cons p kd ih =>
    obtain ⟨k, d⟩ := p
    have h := hd (k, d) List.mem_cons_self
    have ht : ∀ p ∈ kd, 1 ≤ p.2 := fun p hp => hd p (List.mem_cons_of_mem _ hp)
    change szWord (k :: (List.replicate (d - 1) 0 ++ szBlockIndex kd)) = _
    rw [word_cons, szWord_replicate_zero_append, ih ht, ← List.cons_append,
      ← List.replicate_succ, Nat.sub_add_cancel h, ← List.append_assoc, List.flatMap_cons]

/-- For a list of blocks with positive entries, reversing the word of the SZ block index
and exchanging its two letters gives the word of the SZ block index of the reversed list
with each pair swapped. -/
public lemma szWord_szBlockIndex_dual (kd : List (ℕ × ℕ))
    (hkd : ∀ p ∈ kd, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    (szWord (szBlockIndex kd)).reverse.map not =
      szWord (szBlockIndex (kd.reverse.map Prod.swap)) := by
  have hd : ∀ p ∈ kd.reverse.map Prod.swap, 1 ≤ p.2 := by
    intro p hp
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact (hkd q (List.mem_reverse.mp hq)).1
  rw [szWord_szBlockIndex kd (fun p hp => (hkd p hp).2), szWord_szBlockIndex _ hd]
  simp [-List.map_reverse, List.reverse_flatMap, List.map_flatMap, List.flatMap_map,
    Function.comp_def]

/-- **OOZ-qMZVs via SZ-qMZVs.** Write $\zeta_q^{\mathrm{OOZ}}$ and $\zeta_q^{\mathrm{SZ}}$ for the
Ohno–Okuda–Zudilin and Schlesinger–Zudilin qMZVs. Let $k = (k_1, \dots, k_r)$ be an index of
natural numbers that is empty or has $k_1 \ge 1$ (the entries $k_2, \dots, k_r$ may be $0$).
Write the image of $k$ under the map $V$ from OOZ to SZ indices as a $\mathbb{Q}$-linear
combination $V(k) = \sum_w c_w \, w$ of indices. Then
$\zeta_q^{\mathrm{OOZ}}(k) = \sum_w c_w \, \zeta_q^{\mathrm{SZ}}(w)$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 12 (ii) (`integers-2024-A6-prop-12`). -/
public theorem oozQMZV_eq_sum_szQMZV_oozToSZ (k : List ℕ) (hk₁ : ∀ a ∈ k.head?, 1 ≤ a) :
    oozQMZV k = (oozToSZ k).sum fun w c => c • szQMZV w := by
  simpa only [Finsupp.linearCombination_apply] using (conversion k hk₁).symm

/-- **Schlesinger–Zudilin duality.** Let $\zeta_q^{SZ}$ denote the Schlesinger–Zudilin qMZV, let
$(k_1, d_1), \dots, (k_r, d_r)$ be pairs of natural numbers with $k_j \ge 1$ and $d_j \ge 1$
for all $j$, and let $\{0\}^n$ denote $n$ zeros. Then
$$\zeta_q^{SZ}(k_1, \{0\}^{d_1 - 1}, \dots, k_r, \{0\}^{d_r - 1}) =
\zeta_q^{SZ}(d_r, \{0\}^{k_r - 1}, \dots, d_1, \{0\}^{k_1 - 1}).$$
That is, $\zeta_q^{SZ}$ takes the same value at the block index of the list of pairs and at
the block index of the reversed list with each pair swapped.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Theorem 5 (SZ duality, Zhao) (`integers-2024-A6-thm-5`). -/
public theorem szQMZV_szBlockIndex_dual (kd : List (ℕ × ℕ))
    (hkd : ∀ p ∈ kd, 1 ≤ p.1 ∧ 1 ≤ p.2) :
    szQMZV (szBlockIndex kd) = szQMZV (szBlockIndex (kd.reverse.map Prod.swap)) := by
  have hhead : ∀ a ∈ (szBlockIndex kd).head?, 1 ≤ a := by
    cases kd with
    | nil => simp [szBlockIndex]
    | cons p kd =>
      have hp := (hkd p List.mem_cons_self).1
      simpa [szBlockIndex] using hp
  simpa only [szDualIndex, szWord_szBlockIndex_dual kd hkd, decode_word] using
    (dual_value (szBlockIndex kd) hhead).symm

/-- **Duality for OOZ-qMZVs.** Call an index $(k_1, \dots, k_r)$ of natural numbers SZ-admissible
if it is empty or $k_1 \ge 1$. Extend $\zeta_q^{\mathrm{OOZ}}$ and the map $V$ linearly to formal
$\mathbb{Q}$-linear combinations of indices, and let $\tilde\tau$ act on such a combination by
replacing each index with its SZ dual index. Let $w$ be an SZ-admissible index and let $x$ be a
$\mathbb{Q}$-linear combination of SZ-admissible indices with $V(x) = \tilde\tau(V(w))$. Then
$\zeta_q^{\mathrm{OOZ}}(x) = \zeta_q^{\mathrm{OOZ}}(w)$.

Since $V$ is a bijection on combinations of SZ-admissible indices (Proposition 12 (ii) of the
source), this is the identity
$\zeta_q^{\mathrm{OOZ}} = \zeta_q^{\mathrm{OOZ}} \circ V^{-1} \circ \tilde\tau \circ V$ on
SZ-admissible indices.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 17 (ii) (after Ebrahimi-Fard, Manchon and Singer) (`integers-2024-A6-thm-17`). -/
public theorem sum_oozQMZV_eq_of_oozToSZ_eq_szDual (w : List ℕ)
    (hw₁ : ∀ a ∈ w.head?, 1 ≤ a) (x : List ℕ →₀ ℚ)
    (hx : x ∈ Finsupp.supported ℚ ℚ {v : List ℕ | ∀ a ∈ v.head?, 1 ≤ a})
    (hVx : Finsupp.linearCombination ℚ oozToSZ x = (oozToSZ w).mapDomain szDualIndex) :
    (x.sum fun v c => c • oozQMZV v) = oozQMZV w := by
  let Z := Finsupp.linearCombination ℚ szQMZV
  calc
    _ = Finsupp.linearCombination ℚ (Z ∘ oozToSZ) x := by
      apply Finset.sum_congr rfl
      intro v hv
      change x v • oozQMZV v = x v • Finsupp.linearCombination ℚ szQMZV (oozToSZ v)
      rw [conversion v ((Finsupp.mem_supported ℚ x).mp hx hv)]
    _ = Z (Finsupp.linearCombination ℚ oozToSZ x) :=
      (Finsupp.apply_linearCombination ℚ Z oozToSZ x).symm
    _ = _ := by
      rw [hVx]
      exact (eval_dual_image w).trans (conversion w hw₁)

@[expose] public section

/-- **The tail part of the map $U$.** A word is a finite sequence $z_{k_1} \cdots z_{k_s}$ of
letters $z_k$, $k \in \mathbb{N}$. This map sends the empty word to itself and, for $s \ge 1$,
sends $z_{k_1} \cdots z_{k_s}$ to the formal $\mathbb{Q}$-linear combination of words
$$\sum \binom{k_1 - 1}{n_1 - 1} \cdots \binom{k_s - 1}{n_s - 1} \, z_{n_1} \cdots z_{n_s}$$
over $1 \le n_j \le k_j$ for $1 \le j \le s$ (an empty sum is $0$). The map $U$ from OOZ to BZ
words applies it to the letters after the first.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 12 (i) (after Ebrahimi-Fard, Manchon and Singer, the map `U`). -/
public noncomputable def oozToBZTail : List ℕ → (List ℕ →₀ ℚ)
  | [] => Finsupp.single [] 1
  | b :: k => ∑ n ∈ Finset.Icc 1 b,
      (((b - 1).choose (n - 1) : ℕ) : ℚ) • (oozToBZTail k).mapDomain (List.cons n)

/-- **The map $U$ from OOZ to BZ words.** A word is a finite sequence $z_{k_1} \cdots z_{k_r}$ of
letters $z_k$, $k \in \mathbb{N}$. The map $U$ sends each word to a formal $\mathbb{Q}$-linear
combination of words: $U(\mathbf{1}) = \mathbf{1}$ for the empty word $\mathbf{1}$, and for
$r \ge 1$
$$U(z_{k_1} \cdots z_{k_r}) = \sum \binom{k_1 - 2}{n_1 - 2} \binom{k_2 - 1}{n_2 - 1} \cdots
\binom{k_r - 1}{n_r - 1} \, z_{n_1} \cdots z_{n_r}$$
where the sum runs over $2 \le n_1 \le k_1$ and $1 \le n_j \le k_j$ for $2 \le j \le r$ (an empty
sum is $0$).

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 12 (i) (after Ebrahimi-Fard, Manchon and Singer, the map `U`). -/
public noncomputable def oozToBZ : List ℕ → (List ℕ →₀ ℚ)
  | [] => Finsupp.single [] 1
  | a :: k => ∑ n ∈ Finset.Icc 2 a,
      (((a - 2).choose (n - 2) : ℕ) : ℚ) • (oozToBZTail k).mapDomain (List.cons n)

/-- **$U$ fixes the empty index.** Write $\mathbf{1}$ for the empty index. The map $U$ from OOZ to
BZ indices sends $\mathbf{1}$ to the $\mathbb{Q}$-linear combination of indices consisting of
$\mathbf{1}$ with coefficient $1$; that is, $U(\mathbf{1}) = \mathbf{1}$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 12 (i). -/
public theorem oozToBZ_nil : oozToBZ [] = Finsupp.single [] 1 := rfl

private lemma binomial_cons_apply (lo b : ℕ) (f : List ℕ →₀ ℚ) (v : List ℕ) :
    (∑ n ∈ Finset.Icc lo b, (((b - lo).choose (n - lo) : ℕ) : ℚ) •
      f.mapDomain (List.cons n)) v =
    match v with
    | [] => 0
    | n :: v => if n ∈ Finset.Icc lo b then (((b - lo).choose (n - lo) : ℕ) : ℚ) • f v else 0 := by
  cases v with
  | nil =>
    rw [Finset.sum_apply']
    exact Finset.sum_eq_zero fun n _ => by
      rw [Finsupp.smul_apply, Finsupp.mapDomain_of_notMem_range _ _ (by simp [Set.mem_range]),
        smul_zero]
  | cons n v =>
    have hmap (m : ℕ) (hmn : m ≠ n) : f.mapDomain (List.cons m) (n :: v) = 0 :=
      Finsupp.mapDomain_of_notMem_range _ _ fun ⟨_, h⟩ => hmn (List.cons.inj h).1
    simp only [Finset.sum_apply', Finsupp.smul_apply]
    split_ifs with hn
    · rw [Finset.sum_eq_single_of_mem n hn]
      · rw [Finsupp.mapDomain_apply_of_injective (List.cons_injective (a := n))]
      · intro m _ hmn
        rw [hmap m hmn, smul_zero]
    · exact Finset.sum_eq_zero fun m hm => by rw [hmap m (fun h => hn (h ▸ hm)), smul_zero]

/-- **Coefficients for the tail of $U$.** The empty input gives coefficient $1$ at the empty
output and $0$ elsewhere. For nonempty input $(b,w)$ and output $(n,v)$ with $1 \le n \le b$,
the coefficient is $\binom{b-1}{n-1}$ times the coefficient of $v$ in the tail transform of $w$.
All other coefficients are zero. -/
public theorem oozToBZTail_apply (w v : List ℕ) :
    oozToBZTail w v =
      match w, v with
      | [], [] => 1
      | b :: w, n :: v =>
        if n ∈ Finset.Icc 1 b then (((b - 1).choose (n - 1) : ℕ) : ℚ) • oozToBZTail w v else 0
      | _, _ => 0 := by
  cases w with
  | nil => cases v <;> simp [oozToBZTail]
  | cons b w => cases v <;> exact binomial_cons_apply 1 b (oozToBZTail w) _

/-- **Coefficients of $U$ on a nonempty index.** For input $(b,w)$ and output $(n,v)$ with
$2 \le n \le b$, the coefficient is $\binom{b-2}{n-2}$ times the coefficient of $v$ in the
tail transform of $w$. The empty output and heads outside $[2,b]$ have coefficient zero. -/
public theorem oozToBZ_cons_apply (b : ℕ) (w v : List ℕ) :
    oozToBZ (b :: w) v =
      match v with
      | [] => 0
      | n :: v =>
        if n ∈ Finset.Icc 2 b then (((b - 2).choose (n - 2) : ℕ) : ℚ) • oozToBZTail w v else 0 :=
  binomial_cons_apply 2 b (oozToBZTail w) v

/-- **The map $U$ fixes $z_2$.** The map $U$ from OOZ to BZ words sends the one-letter word $z_2$
to itself with coefficient $1$: $U(z_2) = z_2$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 12 (i). -/
public theorem oozToBZ_two : oozToBZ [2] = Finsupp.single [2] 1 := by
  simp [oozToBZ, oozToBZTail]

end

/-- **Bradley–Zhao partial qMZV sum.** For a list of natural-number weights
$w = (k_1, \dots, k_r)$ and cutoff $M \in \mathbb{N}$, `bzPartial w M` is the formal power series
$\sum_{0 < m_r < \cdots < m_1 < M} \prod_{j=1}^{r} (q^{m_j})^{k_j - 1} (1 - q^{m_j})^{-k_j}$
in $\mathbb{Q}[[q]]$, where `k_j - 1` uses truncated natural-number subtraction (so a weight $0$
contributes the factor $1$, giving e.g. `bzPartial [0] 2 = 1`). -/
public noncomputable abbrev bzPartial (w : List ℕ) (M : ℕ) : ℚ⟦X⟧ :=
  qMZVPartial (w.map fun k => (k, Polynomial.X ^ (k - 1))) M

private noncomputable abbrev bzWeight (n m : ℕ) : ℚ⟦X⟧ :=
  ((X : ℚ⟦X⟧) ^ m) ^ (n - 1) * ((1 - X ^ m)⁻¹) ^ n

/-- **Head-part recurrence for Bradley–Zhao partial sums.** For any $n, M \in \mathbb{N}$ and
weight list $w$, splitting according to the largest part $0 < m < M$ gives
$\mathrm{bzPartial}(n :: w, M) = \sum_{0 < m < M} (q^m)^{n - 1} (1 - q^m)^{-n}\,
\mathrm{bzPartial}(w, m)$, where $n - 1$ uses truncated subtraction in $\mathbb{N}$. -/
public lemma bzPartial_cons (n : ℕ) (w : List ℕ) (M : ℕ) :
    bzPartial (n :: w) M = ∑ m ∈ Finset.Ioo 0 M,
      (X ^ m) ^ (n - 1) * ((1 - X ^ m)⁻¹) ^ n * bzPartial w m := by
  simp only [bzPartial, List.map_cons, qMZVPartial_cons, map_pow, Polynomial.aeval_X]

/- Shifting the BZ letter by `i` multiplies its weight by `geom m ^ i`. Thus both the head
and tail transformations use the existing binomial expansion with a different base letter. -/
private lemma binomial_bz (lo b m : ℕ) (hlo : 1 ≤ lo) (hm : 0 < m) :
    ∑ n ∈ Finset.Icc lo (lo + b), (b.choose (n - lo) : ℚ) • bzWeight n m =
      ((X : ℚ⟦X⟧) ^ m) ^ (lo - 1) * ((1 - X ^ m)⁻¹) ^ (lo + b) := by
  have hW (i : ℕ) : bzWeight (lo + i) m = geom m ^ i * bzWeight lo m := by
    have he : lo + i - 1 = i + (lo - 1) := by omega
    simp only [bzWeight, he, pow_add, geom, mul_pow]
    ring
  have hs : Finset.Ico lo (lo + b + 1) = Finset.Icc lo (lo + b) :=
    Finset.Ico_succ_right_eq_Icc lo (lo + b)
  rw [← hs, Finset.sum_Ico_eq_sum_range, show lo + b + 1 - lo = b + 1 by omega]
  simp_rw [Nat.add_sub_cancel_left, hW, ← smul_mul_assoc]
  rw [← Finset.sum_mul, binomial_tail b m hm]
  simp only [bzWeight, pow_add]
  ring

private lemma eval_bz_tail (w : List ℕ) (hw : ∀ a ∈ w, 1 ≤ a) (M : ℕ) :
    Finsupp.linearCombination ℚ (fun v => bzPartial v M) (oozToBZTail w) =
      oozQMZVPartial w M := by
  induction w generalizing M with
  | nil => simp [oozToBZTail, oozQMZVPartial_nil, bzPartial, qMZVPartial_nil]
  | cons a w ih =>
    obtain ⟨b, rfl⟩ : ∃ b, a = 1 + b := ⟨a - 1, by have := hw a (by simp); omega⟩
    rw [oozToBZTail, eval_blocks bzPartial_cons, oozQMZVPartial]
    apply Finset.sum_congr rfl
    intro m hm
    rw [Nat.add_sub_cancel_left, binomial_bz 1 b m (by decide) (Finset.mem_Ioo.mp hm).1,
      ih (fun a ha => hw a (List.mem_cons_of_mem _ ha))]
    simp

private lemma coeff_bz_evaluation (k : List ℕ) (N : ℕ) :
    coeff N ((oozToBZ k).sum fun w c => c • bzQMZV w) =
      coeff N (Finsupp.linearCombination ℚ (fun w => bzPartial w (N + 1)) (oozToBZ k)) := by
  simp only [Finsupp.linearCombination_apply, Finsupp.sum, map_sum, map_smul]
  apply Finset.sum_congr rfl
  intro w hw
  congr 1
  apply coeff_bzQMZV_eq_coeff_partial _ ?_ (Nat.lt_succ_self N)
  cases w with
  | nil => simp
  | cons n w =>
    intro j hj
    have he : n = j := by simpa using hj
    subst j
    have hn := Finsupp.mem_support_iff.mp hw
    cases k with
    | nil => simp [oozToBZ_nil] at hn
    | cons a k =>
      rw [oozToBZ_cons_apply] at hn
      by_cases h : n ∈ Finset.Icc 2 a
      · exact (Finset.mem_Icc.mp h).1
      · simp [h] at hn

/-- **OOZ-qMZVs of admissible indices via BZ-qMZVs.** Write $\zeta_q^{\mathrm{OOZ}}$ and
$\zeta_q^{\mathrm{BZ}}$ for the Ohno–Okuda–Zudilin and Bradley–Zhao qMZVs. Let
$k = (k_1, \dots, k_r)$ be an index of natural numbers with all $k_i \ge 1$ and, when $r \ge 1$,
$k_1 \ge 2$ (the empty index is allowed). Write the image of $k$ under the map $U$ from OOZ to BZ
indices as a $\mathbb{Q}$-linear combination $U(k) = \sum_w c_w \, w$ of indices. Then
$\zeta_q^{\mathrm{OOZ}}(k) = \sum_w c_w \, \zeta_q^{\mathrm{BZ}}(w)$.

On admissible indices $\zeta_q^{\mathrm{OOZ}}$ is the restricted OOZ-qMZV
$\zeta_q^{\mathrm{OBZ}}$ of the source.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 12 (i) (`integers-2024-A6-prop-12`). -/
public theorem oozQMZV_eq_sum_bzQMZV_oozToBZ (k : List ℕ) (hk : ∀ a ∈ k, 1 ≤ a)
    (hk₁ : ∀ a ∈ k.head?, 2 ≤ a) :
    oozQMZV k = (oozToBZ k).sum fun w c => c • bzQMZV w := by
  ext N
  rw [coeff_bz_evaluation]
  cases k with
  | nil => simp [oozQMZV_nil, oozToBZ_nil, bzPartial, qMZVPartial_nil]
  | cons a w =>
    obtain ⟨b, rfl⟩ : ∃ b, a = 2 + b := ⟨a - 2, by have := hk₁ a (by simp); omega⟩
    rw [coeff_oozQMZV_cons, oozToBZ, eval_blocks bzPartial_cons]
    congr 1
    apply Finset.sum_congr rfl
    intro m hm
    rw [Nat.add_sub_cancel_left, binomial_bz 2 b m (by decide) (Finset.mem_Ioo.mp hm).1,
      eval_bz_tail w (fun a ha => hk a (List.mem_cons_of_mem _ ha))]
    simp

private lemma binomial_cons_triangular (minEntry lo b : ℕ) (w : List ℕ)
    (f g : List ℕ →₀ ℚ) (hlo : minEntry ≤ lo) (hb : lo ≤ b) (hdiag : f w = 1)
    (hsupp : ∀ v, f v ≠ 0 → (∀ a ∈ v, minEntry ≤ a) ∧ (v = w ∨ v.sum < w.sum))
    (hcoeff : ∀ v, g v = match v with
      | [] => 0
      | n :: v => if n ∈ Finset.Icc lo b then (((b - lo).choose (n - lo) : ℕ) : ℚ) • f v else 0) :
    g (b :: w) = 1 ∧ ∀ v, g v ≠ 0 →
      ((∀ a ∈ v, minEntry ≤ a) ∧ ∀ a ∈ v.head?, lo ≤ a) ∧
        (v = b :: w ∨ v.sum < (b :: w).sum) := by
  refine ⟨?_, ?_⟩
  · simp only [hcoeff, ite_eq_left (Finset.mem_Icc.mpr ⟨hb, le_rfl⟩), Nat.choose_self,
      Nat.cast_one, one_smul, hdiag]
  · intro v hv
    cases v with
    | nil => exact (hv (hcoeff [])).elim
    | cons n v =>
      have hn : n ∈ Finset.Icc lo b := by
        by_contra h
        exact hv (by simp [hcoeff, h])
      have hne : f v ≠ 0 := fun h => hv (by simp [hcoeff, hn, h])
      obtain ⟨hln, hnb⟩ := Finset.mem_Icc.mp hn
      obtain ⟨hpos, hsum⟩ := hsupp v hne
      refine ⟨⟨?_, by simpa using hln⟩, ?_⟩
      · simp only [List.mem_cons, forall_eq_or_imp]
        exact ⟨hlo.trans hln, hpos⟩
      · rcases hsum with heq | hlt
        · subst v
          rcases eq_or_lt_of_le hnb with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr (by simpa using Nat.add_lt_add_right hlt w.sum)
        · exact Or.inr (by simpa using Nat.add_lt_add_of_le_of_lt hnb hlt)

private lemma binomial_tail_triangular (lo : ℕ) (T : List ℕ → List ℕ →₀ ℚ)
    (hnil : T [] = Finsupp.single [] 1)
    (hcons : ∀ b w v, T (b :: w) v = match v with
      | [] => 0
      | n :: v => if n ∈ Finset.Icc lo b then (((b - lo).choose (n - lo) : ℕ) : ℚ) • T w v else 0)
    (w : List ℕ) (hw : ∀ a ∈ w, lo ≤ a) :
    T w w = 1 ∧ ∀ v, T w v ≠ 0 →
      (∀ a ∈ v, lo ≤ a) ∧ (v = w ∨ v.sum < w.sum) := by
  induction w with
  | nil =>
    refine ⟨by simp [hnil], fun v hv => ?_⟩
    have : v = [] := by simpa [hnil, Finsupp.single_apply, Ne.symm] using hv
    subst v
    simp
  | cons b w ih =>
    have hb := hw b (by simp)
    obtain ⟨hdiag, hsupp⟩ := ih (fun a ha => hw a (List.mem_cons_of_mem b ha))
    obtain ⟨hd, hs⟩ := binomial_cons_triangular lo lo b w (T w) (T (b :: w))
      le_rfl hb hdiag hsupp (hcons b w)
    exact ⟨hd, fun v hv => ⟨(hs v hv).1.1, (hs v hv).2⟩⟩

private lemma oozToBZTail_triangular (w : List ℕ) (hw : ∀ a ∈ w, 1 ≤ a) :
    oozToBZTail w w = 1 ∧ ∀ v, oozToBZTail w v ≠ 0 →
      (∀ a ∈ v, 1 ≤ a) ∧ (v = w ∨ v.sum < w.sum) :=
  binomial_tail_triangular 1 oozToBZTail rfl
    (fun b w v => by cases v <;> exact oozToBZTail_apply (b :: w) _) w hw

private lemma oozToBZ_triangular (w : List ℕ)
    (hw : (∀ a ∈ w, 1 ≤ a) ∧ ∀ a ∈ w.head?, 2 ≤ a) :
    oozToBZ w w = 1 ∧ ∀ v, oozToBZ w v ≠ 0 →
      ((∀ a ∈ v, 1 ≤ a) ∧ ∀ a ∈ v.head?, 2 ≤ a) ∧ (v = w ∨ v.sum < w.sum) := by
  cases w with
  | nil =>
    refine ⟨by simp [oozToBZ_nil], fun v hv => ?_⟩
    have : v = [] := by simpa [oozToBZ_nil, Finsupp.single_apply, Ne.symm] using hv
    subst v
    simp
  | cons b w =>
    have hb := hw.2 b (by simp)
    obtain ⟨hdiag, hsupp⟩ := oozToBZTail_triangular w
      (fun a ha => hw.1 a (List.mem_cons_of_mem b ha))
    exact binomial_cons_triangular 1 2 b w (oozToBZTail w) (oozToBZ (b :: w))
      (by decide) hb hdiag hsupp (oozToBZ_cons_apply b w)

section BradleyZhaoDuality

open Finset MathlibExt

-- In the BZ pairing, each summation carries an extra factor (1 - X^j)⁻¹.
-- The ratio of finite q-Pochhammer symbols restores adjointness.
private noncomputable def bzConnector (m n : ℕ) : ℚ⟦X⟧ :=
  X ^ (m * n) * qPochFin X m * qPochFin X n * (qPochFin X (m + n))⁻¹

private lemma bzConnector_step (m n : ℕ) (hm : 0 < m) :
    bzConnector m (n + 1) * (1 - X ^ (n + 1))⁻¹ =
      bzConnector m n * geom m - bzConnector m (n + 1) * geom m := by
  have h : bzConnector m (n + 1) = bzConnector m n * X ^ m * (1 - X ^ (n + 1)) *
      (1 - X ^ (m + (n + 1)))⁻¹ := by
    unfold bzConnector
    rw [Nat.mul_succ, pow_add, qPochFin_succ, ← Nat.add_assoc m n 1, qPochFin_succ,
      PowerSeries.mul_inv_rev]
    ac_rfl
  have hu := unit_factor (show 0 < m + (n + 1) by omega)
  rw [h, pow_add X m (n + 1)]
  rw [pow_add X m (n + 1)] at hu
  unfold geom
  linear_combination
    bzConnector m n * X ^ m * (1 - X ^ m * X ^ (n + 1))⁻¹ *
      (unit_factor (show 0 < n + 1 by omega) - unit_factor hm) +
    bzConnector m n * X ^ m * (1 - X ^ m)⁻¹ * hu

private noncomputable def bzKernel : DualKernel where
  weight j := (1 - X ^ j)⁻¹
  conn := bzConnector
  symm m n := by
    unfold bzConnector
    rw [Nat.mul_comm m n, Nat.add_comm m n]
    ac_rfl
  boundary m := by
    simp only [bzConnector, Nat.mul_zero, pow_zero, one_mul, qPochFin_zero, mul_one, Nat.add_zero]
    apply PowerSeries.mul_inv_cancel
    simp [qPochFin, map_prod]
  tail N m n hm hn := by
    -- The final term vanishes since its order is at least m(N+1).
    have hzero : residue N (bzConnector m N * geom m) = 0 := by
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
      refine dvd_trans (pow_dvd_pow (X : ℚ⟦X⟧) (Nat.le_mul_of_pos_left (N + 1) hm)) ?_
      rw [Nat.mul_succ, pow_add]
      exact mul_dvd_mul (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
        (dvd_mul_right _ _)
    rw [← sum_Ico_add' _ n N 1]
    simp only [← map_mul, bzConnector_step m _ hm, map_sub]
    have ht := sum_Ico_sub (fun i => residue N (bzConnector m i * geom m)) hn
    rw [hzero, zero_sub] at ht
    simpa only [← sum_neg_distrib, neg_sub, neg_neg] using congrArg Neg.neg ht

@[expose] public section

/-- **Bradley–Zhao dual index.** For an index $k = (k_1, \dots, k_r)$ of natural numbers, form the
word $x^{k_1 - 1} y \cdots x^{k_r - 1} y$ in two letters $x$ and $y$ (each $k_i - 1$ truncated at
$0$); when all $k_i \ge 1$ this is $z_{k_1} \cdots z_{k_r}$ with $z_k = x^{k-1} y$. Apply the
anti-automorphism $\tau$ of words with $\tau(x) = y$ and $\tau(y) = x$, which reverses a word and
swaps its letters, and write the result as $x^{n_1} y \cdots x^{n_s} y \, x^e$. The BZ dual index
of $k$ is $(n_1 + 1, \dots, n_s + 1)$; the trailing $x^e$ is dropped. For an admissible index
($k_1 \ge 2$ and all $k_i \ge 1$, or empty) $e = 0$, so the dual index is the index of
$\tau(z_{k_1} \cdots z_{k_r})$.

Equivalently, it is the SZ dual index of $(k_1 - 1, \dots, k_r - 1)$ with every entry increased
by one.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 7 (BZ duality, the map `τ`). -/
public def bzDualIndex (k : List ℕ) : List ℕ :=
  (szDualIndex (k.map (· - 1))).map (· + 1)

/-- **Bradley–Zhao dual of $(3)$.** The Bradley–Zhao dual index of $(3)$ is $(2, 1)$. In terms of
words in the letters $x$ and $y$, with $z_k = x^{k-1} y$ and $\tau$ the anti-automorphism of words
that reverses a word and swaps $x$ and $y$, this says $\tau(z_3) = \tau(x x y) = x y y = z_2 z_1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 7 (BZ duality). -/
public theorem bzDualIndex_three : bzDualIndex [3] = [2, 1] := by decide

end

private lemma bzQMZV_dual (w : List ℕ) (hw : ∀ a ∈ w, 1 ≤ a) (hw₁ : ∀ a ∈ w.head?, 2 ≤ a) :
    bzQMZV (bzDualIndex w) = bzQMZV w := by
  -- Removing one from each entry gives the run lengths of the first letter.
  let k := w.map (· - 1)
  have hk : ∀ a ∈ k.head?, 1 ≤ a := by
    cases w with
    | nil => simp [k]
    | cons a w =>
      have := hw₁ a (by simp)
      simp [k]
      omega
  have hrestore : k.map (· + 1) = w := by
    rw [List.map_map]
    exact List.map_congr_left (fun a ha => Nat.sub_add_cancel (hw a ha)) |>.trans (List.map_id _)
  let S := fun v : List ℕ => bzPartial (v.map (· + 1))
  have hs (c : ℕ) (v : List ℕ) (M : ℕ) :
      S (c :: v) M = ∑ m ∈ Ioo 0 M, bzKernel.weight m * geom m ^ c * S v m := by
    simp only [S, List.map_cons, bzPartial_cons, Nat.add_sub_cancel, bzKernel, geom,
      mul_pow, pow_succ]
    exact sum_congr rfl fun _ _ => by ring
  have hc (v : List ℕ) (N : ℕ) : coeff N (bzQMZV v) = coeff N (bzPartial v (N + 1)) := by
    cases v <;> simp [bzQMZV, qMZV, bzPartial, qMZVPartial]
  ext N
  rw [hc, hc]
  have h := dual_coeff bzKernel S (fun _ => rfl) hs k hk N
  simpa only [S, hrestore, bzDualIndex] using h

/-- **Duality for restricted OOZ-qMZVs.** Call an index $(k_1, \dots, k_r)$ of natural numbers
admissible if $k_j \ge 1$ for all $j$ and, when $r \ge 1$, $k_1 \ge 2$. Extend
$\zeta_q^{\mathrm{OOZ}}$ and the map $U$ linearly to formal $\mathbb{Q}$-linear combinations of
indices, and let $\tau$ act on such a combination by replacing each index with its BZ dual index.
Let $w$ be an admissible index and let $x$ be a $\mathbb{Q}$-linear combination of admissible
indices with $U(x) = \tau(U(w))$. Then $\zeta_q^{\mathrm{OOZ}}(x) = \zeta_q^{\mathrm{OOZ}}(w)$.

Since $U$ is a bijection on combinations of admissible indices (Proposition 12 (i) of the source),
this is the identity
$\zeta_q^{\mathrm{OOZ}} = \zeta_q^{\mathrm{OOZ}} \circ U^{-1} \circ \tau \circ U$ on
admissible indices.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 17 (i) (after Ebrahimi-Fard, Manchon and Singer) (`integers-2024-A6-thm-17`). -/
public theorem sum_oozQMZV_eq_of_oozToBZ_eq_bzDual (w : List ℕ) (hw : ∀ a ∈ w, 1 ≤ a)
    (hw₁ : ∀ a ∈ w.head?, 2 ≤ a) (x : List ℕ →₀ ℚ)
    (hx : x ∈ Finsupp.supported ℚ ℚ {v : List ℕ | (∀ a ∈ v, 1 ≤ a) ∧ ∀ a ∈ v.head?, 2 ≤ a})
    (hUx : Finsupp.linearCombination ℚ oozToBZ x = (oozToBZ w).mapDomain bzDualIndex) :
    (x.sum fun v c => c • oozQMZV v) = oozQMZV w := by
  let Z := Finsupp.linearCombination ℚ bzQMZV
  calc
    _ = Finsupp.linearCombination ℚ (Z ∘ oozToBZ) x := by
      apply sum_congr rfl
      intro v hv
      obtain ⟨hv₀, hv₁⟩ := (Finsupp.mem_supported ℚ x).mp hx hv
      exact congrArg (x v • ·) (oozQMZV_eq_sum_bzQMZV_oozToBZ v hv₀ hv₁)
    _ = Z (Finsupp.linearCombination ℚ oozToBZ x) :=
      (Finsupp.apply_linearCombination ℚ Z oozToBZ x).symm
    _ = Z (oozToBZ w) := by
      rw [hUx, Finsupp.linearCombination_mapDomain]
      apply sum_congr rfl
      intro v hv
      obtain ⟨hv₀, hv₁⟩ := ((oozToBZ_triangular w ⟨hw, hw₁⟩).2 v (Finsupp.mem_support_iff.mp hv)).1
      exact congrArg (oozToBZ w v • ·) (bzQMZV_dual v hv₀ hv₁)
    _ = _ := (oozQMZV_eq_sum_bzQMZV_oozToBZ w hw hw₁).symm

end BradleyZhaoDuality

private lemma bijOn_linearCombination_of_triangular (A : Set (List ℕ))
    (T : List ℕ → List ℕ →₀ ℚ)
    (hT : ∀ w ∈ A, T w w = 1 ∧ ∀ v, T w v ≠ 0 → v ∈ A ∧ (v = w ∨ v.sum < w.sum)) :
    Set.BijOn (Finsupp.linearCombination ℚ T)
      (Finsupp.supported ℚ ℚ A) (Finsupp.supported ℚ ℚ A) := by
  let S := Finsupp.supported ℚ ℚ A
  let L := Finsupp.linearCombination ℚ T
  change Set.BijOn L (S : Set _) (S : Set _)
  have hbasis (w : List ℕ) (hw : w ∈ A) : Finsupp.single w 1 ∈ S :=
    Finsupp.single_mem_supported ℚ 1 hw
  refine ⟨?_, ?_, ?_⟩
  · have hmap : S.map L ≤ S := by
      change Submodule.map (Finsupp.linearCombination ℚ T) (Finsupp.supported ℚ ℚ A) ≤ S
      rw [← Finsupp.span_image_eq_map_linearCombination, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      exact (Finsupp.mem_supported ℚ _).2 fun _ hv =>
        ((hT w hw).2 _ (Finsupp.mem_support_iff.mp hv)).1
    exact fun x hx => hmap ⟨x, hx, rfl⟩
  · intro x hx y hy hxy
    let z := x - y
    have hz : z ∈ S := S.sub_mem hx hy
    have hLz : L z = 0 := by rw [show z = x - y from rfl, map_sub, hxy, sub_self]
    by_contra hne
    -- At a maximal-weight word of the difference, only the diagonal contributes.
    obtain ⟨w, hw, hmax⟩ := Finset.exists_max_image z.support List.sum
      (Finsupp.support_nonempty_iff.mpr (sub_ne_zero.mpr hne))
    have hcoeff : L z w = z w := by
      change (Finsupp.linearCombination ℚ T z) w = z w
      rw [Finsupp.linearCombination_apply, Finsupp.sum_apply, Finsupp.sum,
        Finset.sum_eq_single_of_mem w hw]
      · have hw' := (Finsupp.mem_supported ℚ z).mp hz hw
        simp [Finsupp.smul_apply, (hT w hw').1]
      · intro v hv hne'
        have hz' : T v w = 0 := by
          by_contra hnonzero
          have hv' := (Finsupp.mem_supported ℚ z).mp hz hv
          rcases ((hT v hv').2 w hnonzero).2 with heq | hlt
          · exact hne' heq.symm
          · exact (not_lt_of_ge (hmax v hv)) hlt
        simp [Finsupp.smul_apply, hz']
    exact (Finsupp.mem_support_iff.mp hw) (by simpa [hLz] using hcoeff.symm)
  · have hsingle (w : List ℕ) : w ∈ A → Finsupp.single w 1 ∈ S.map L := by
      induction w using (measure (List.sum : List ℕ → ℕ)).wf.induction with
      | h w ih =>
        intro hw
        have hgen : T w ∈ S.map L :=
          ⟨Finsupp.single w 1, hbasis w hw, by simp [L]⟩
        -- The error on a basis word belongs to the span of previously lifted words.
        let lower : Set (List ℕ) := {v | v ∈ A ∧ v.sum < w.sum}
        have hspan : Finsupp.supported ℚ ℚ lower ≤ S.map L := by
          rw [Finsupp.supported_eq_span_single, Submodule.span_le]
          rintro _ ⟨v, hv, rfl⟩
          exact ih v hv.2 hv.1
        have hrem : T w - Finsupp.single w 1 ∈ Finsupp.supported ℚ ℚ lower := by
          rw [Finsupp.mem_supported]
          intro v hv
          have hnv := Finsupp.mem_support_iff.mp hv
          have hne : v ≠ w := by
            intro heq
            subst v
            exact hnv (by simp [(hT w hw).1])
          have hn : T w v ≠ 0 := by
            simpa [Finsupp.sub_apply, Finsupp.single_eq_of_ne hne] using hnv
          obtain ⟨ha, heq | hlt⟩ := (hT w hw).2 v hn
          · exact (hne heq).elim
          · exact ⟨ha, hlt⟩
        simpa using (S.map L).sub_mem hgen (hspan hrem)
    have hsurj : S ≤ S.map L := by
      change Finsupp.supported ℚ ℚ A ≤ S.map L
      rw [Finsupp.supported_eq_span_single, Submodule.span_le]
      rintro _ ⟨w, hw, rfl⟩
      exact hsingle w hw
    exact fun y hy => hsurj hy

/-- **The map $U$ is a bijection on combinations of admissible indices.** Call an index
$(k_1, \dots, k_r)$ of natural numbers admissible if all $k_i \ge 1$ and, when $r \ge 1$,
$k_1 \ge 2$; the empty index is admissible. Extend the map $U$ from OOZ to BZ indices
$\mathbb{Q}$-linearly to finite $\mathbb{Q}$-linear combinations of indices. This extension maps
the set of $\mathbb{Q}$-linear combinations of admissible indices bijectively onto itself.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 12 (i) (`integers-2024-A6-prop-12`). -/
public theorem bijOn_linearCombination_oozToBZ :
    Set.BijOn (Finsupp.linearCombination ℚ oozToBZ)
      (Finsupp.supported ℚ ℚ {w : List ℕ | (∀ a ∈ w, 1 ≤ a) ∧ ∀ a ∈ w.head?, 2 ≤ a})
      (Finsupp.supported ℚ ℚ {w : List ℕ | (∀ a ∈ w, 1 ≤ a) ∧ ∀ a ∈ w.head?, 2 ≤ a}) :=
  bijOn_linearCombination_of_triangular _ oozToBZ oozToBZ_triangular

private lemma oozToSZ_triangular (w : List ℕ) (hw : ∀ a ∈ w.head?, 1 ≤ a) :
    oozToSZ w w = 1 ∧ ∀ v, oozToSZ w v ≠ 0 →
      (∀ a ∈ v.head?, 1 ≤ a) ∧ (v = w ∨ v.sum < w.sum) := by
  cases w with
  | nil =>
      refine ⟨by simp [oozToSZ], fun v hv => ?_⟩
      have h : v = [] := by
        by_contra h
        exact hv (by rw [oozToSZ, Finsupp.single_eq_of_ne h])
      subst v
      simp
  | cons b w =>
      have hb : 1 ≤ b := hw b (by simp)
      have htail := binomial_tail_triangular 0 oozToSZTail rfl
        (fun b w v => by
          simpa only [oozToSZTail, Nat.range_succ_eq_Icc_zero, Nat.sub_zero] using
            binomial_cons_apply 0 b (oozToSZTail w) v) w (fun a _ => Nat.zero_le a)
      obtain ⟨hd, hs⟩ := binomial_cons_triangular 0 1 b w (oozToSZTail w) (oozToSZ (b :: w))
        (Nat.zero_le 1) hb htail.1 htail.2 (binomial_cons_apply 1 b (oozToSZTail w))
      exact ⟨hd, fun v hv => ⟨(hs v hv).1.2, (hs v hv).2⟩⟩

/-- **The map $V$ is a bijection on combinations of SZ-admissible indices.** Call an index
$(k_1, \dots, k_r)$ of natural numbers SZ-admissible if it is empty or $k_1 \ge 1$ (the entries
$k_2, \dots, k_r$ may be $0$). Extend the map $V$ from OOZ to SZ indices $\mathbb{Q}$-linearly to
finite $\mathbb{Q}$-linear combinations of indices. This extension maps the set of
$\mathbb{Q}$-linear combinations of SZ-admissible indices bijectively onto itself.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Proposition 12 (ii) (`integers-2024-A6-prop-12`). -/
public theorem bijOn_linearCombination_oozToSZ :
    Set.BijOn (Finsupp.linearCombination ℚ oozToSZ)
      (Finsupp.supported ℚ ℚ {w : List ℕ | ∀ a ∈ w.head?, 1 ≤ a})
      (Finsupp.supported ℚ ℚ {w : List ℕ | ∀ a ∈ w.head?, 1 ≤ a}) :=
  bijOn_linearCombination_of_triangular _ oozToSZ oozToSZ_triangular

section Partitions

open Finset

-- At positive depth there are not enough possible sizes if the depth exceeds the bound.
private lemma partial_replicate_one_eq_zero {r M : ℕ} (h : M < r) :
    szQMZVPartial (List.replicate r 1) (M + 1) = 0 := by
  induction r generalizing M with
  | zero => omega
  | succ r ih =>
    rw [List.replicate_succ, szQMZVPartial_cons]
    apply sum_eq_zero
    intro m hm
    obtain ⟨hm₀, hmM⟩ := mem_Ioo.mp hm
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₀.ne'
    rw [ih (by omega), mul_zero]

-- A new largest size `M + 1` can be skipped, or used with positive multiplicity.
private lemma partial_replicate_one_succ_bound (r M : ℕ) :
    szQMZVPartial (List.replicate (r + 1) 1) (M + 2) =
      szQMZVPartial (List.replicate (r + 1) 1) (M + 1) +
        geom (M + 1) * szQMZVPartial (List.replicate r 1) (M + 1) := by
  have hI : Ioo 0 (M + 2) = insert (M + 1) (Ioo 0 (M + 1)) := by
    ext m
    simp only [mem_Ioo, mem_insert]
    omega
  simp only [List.replicate_succ, szQMZVPartial_cons, hI, pow_one]
  rw [sum_insert (by simp), add_comm]

private lemma sum_partial_replicate_one (M : ℕ) :
    (∑ r ∈ range (M + 1), szQMZVPartial (List.replicate r 1) (M + 1)) =
      ∏ m ∈ Icc 1 M, (1 + geom m) := by
  induction M with
  | zero => simp [szQMZVPartial]
  | succ M ih =>
    have hI : Icc 1 (M + 1) = insert (M + 1) (Icc 1 M) := by
      ext m
      simp only [mem_Icc, mem_insert]
      omega
    rw [hI, prod_insert (by simp), add_mul, one_mul, ← ih]
    rw [sum_range_succ' (fun r => szQMZVPartial (List.replicate r 1) (M + 2)) (M + 1)]
    simp_rw [partial_replicate_one_succ_bound, sum_add_distrib, ← mul_sum]
    have hnil : szQMZVPartial (List.replicate 0 1) (M + 2) =
        szQMZVPartial (List.replicate 0 1) (M + 1) := rfl
    rw [add_right_comm, hnil,
      ← sum_range_succ' (fun r => szQMZVPartial (List.replicate r 1) (M + 1)) (M + 1),
      sum_range_succ (fun r => szQMZVPartial (List.replicate r 1) (M + 1)) (M + 1),
      partial_replicate_one_eq_zero (Nat.lt_succ_self M), add_zero]

-- The coefficient is one precisely when a nonnegative multiplicity of size `m` gives degree `d`.
private lemma coeff_one_add_geom {m : ℕ} (hm : 0 < m) (d : ℕ) :
    coeff d (1 + geom m) = if m ∣ d then 1 else 0 := by
  let g : ℚ⟦X⟧ := PowerSeries.mk fun n => if m ∣ n then 1 else 0
  have hg : (1 - X ^ m) * g = 1 := by
    ext n
    rw [sub_mul, one_mul, map_sub, coeff_X_pow_mul', coeff_one]
    by_cases hn : m ≤ n
    · have hd : m ∣ n - m ↔ m ∣ n := by
        constructor
        · intro h
          simpa [Nat.sub_add_cancel hn] using Nat.dvd_add h (dvd_refl m)
        · exact fun h => Nat.dvd_sub h (dvd_refl m)
      simp [hn, hd, g, show n ≠ 0 by omega]
    · obtain rfl | hn₀ := Nat.eq_zero_or_pos n
      · simp [g, hm.ne']
      · have hd : ¬ m ∣ n := fun h => hn (Nat.le_of_dvd hn₀ h)
        simp [hn, hd, g, hn₀.ne']
  have hgeom : (1 - X ^ m) * (1 + geom m) = 1 := by
    unfold geom
    linear_combination (X ^ m : ℚ⟦X⟧) * unit_factor hm
  have hunit : IsUnit (1 - X ^ m : ℚ⟦X⟧) := IsUnit.of_mul_eq_one _ (unit_factor hm)
  rw [hunit.mul_left_cancel (hgeom.trans hg.symm)]
  exact coeff_mk _ _

-- Divide the degree allocated to each size by that size to recover its multiplicity.
private lemma exists_partition_of_weights {N : ℕ} {w : ℕ →₀ ℕ}
    (hw : w ∈ (Icc 1 N).finsuppAntidiag N) (hd : ∀ i ∈ Icc 1 N, i ∣ w i) :
    ∃ p : N.Partition, p.toFinsuppAntidiag = w := by
  obtain ⟨hsum, hsupport⟩ := mem_finsuppAntidiag.mp hw
  let c : ℕ →₀ ℕ := Finsupp.onFinset (Icc 1 N) (fun i => w i / i) (by
    intro i hi
    apply hsupport
    exact Finsupp.mem_support_iff.mpr (fun h => hi (by simp [h])))
  have hc (i : ℕ) : c i * i = w i := by
    change w i / i * i = w i
    by_cases hi : i ∈ Icc 1 N
    · exact Nat.div_mul_cancel (hd i hi)
    · rw [Finsupp.notMem_support_iff.mp (fun h => hi (hsupport h)), Nat.zero_div, zero_mul]
  have hc_support : c.support ⊆ Icc 1 N := Finsupp.support_onFinset_subset
  have hsum_c : c.toMultiset.sum = N := by
    rw [Finsupp.sum_toMultiset, Finsupp.sum, ← hsum]
    refine (sum_subset hc_support (fun i _ hi => ?_)).trans ?_
    · rw [Finsupp.notMem_support_iff.mp hi, zero_smul]
    · exact sum_congr rfl (fun i _ => by simpa only [nsmul_eq_mul, Nat.cast_id] using hc i)
  let p : N.Partition := ⟨c.toMultiset, fun {i} hi =>
    (mem_Icc.mp (hc_support ((Finsupp.mem_toMultiset c i).mp hi))).1, hsum_c⟩
  refine ⟨p, Finsupp.ext fun i => ?_⟩
  change c.toMultiset.count i * i = w i
  rw [Finsupp.count_toMultiset, hc]

private lemma coeff_prod_one_add_geom (N : ℕ) :
    coeff N (∏ m ∈ Icc 1 N, (1 + geom m)) = (Fintype.card N.Partition : ℚ) := by
  classical
  have hcard : (∑ _p : N.Partition, (1 : ℚ)) = (Fintype.card N.Partition : ℚ) := by simp
  rw [coeff_prod, ← hcard]
  refine (sum_of_injOn Nat.Partition.toFinsuppAntidiag
    (Nat.Partition.toFinsuppAntidiag_injective N).injOn ?_ ?_ ?_).symm
  · exact fun p _ => p.toFinsuppAntidiag_mem_finsuppAntidiag
  · intro w hw hnot
    have h : ¬ ∀ m ∈ Icc 1 N, m ∣ w m := by
      intro hd
      obtain ⟨p, hp⟩ := exists_partition_of_weights hw hd
      exact hnot ⟨p, mem_univ _, hp⟩
    push Not at h
    obtain ⟨m, hm, hd⟩ := h
    exact prod_eq_zero hm (by rw [coeff_one_add_geom (mem_Icc.mp hm).1, ite_eq_right hd])
  · intro p _
    symm
    apply prod_eq_one
    intro m hm
    rw [coeff_one_add_geom (mem_Icc.mp hm).1, ite_eq_left]
    exact ⟨p.parts.count m, Nat.mul_comm _ _⟩

/-- **Partitions from Schlesinger–Zudilin qMZVs.** Let $\zeta_q^{SZ}$ denote the
Schlesinger–Zudilin qMZV, $\{1\}^r$ the index of $r$ ones and $p(N)$ the number of
partitions of $N$. For all natural numbers $N \ge 1$ and $R \ge N$, the coefficient of $q^N$ in
$\sum_{r=1}^{R} \zeta_q^{SZ}(\{1\}^r)$ equals $p(N)$.

Since the summands with $r > N$ have no $q^N$ term, this is the coefficientwise form of
$\sum_{r \ge 1} \zeta_q^{SZ}(\{1\}^r) = \sum_{N \ge 1} p(N) q^N$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Lemma 3 (`integers-2024-A6-lem-3`). -/
public theorem sum_coeff_szQMZV_replicate_one_eq_card_partition (N R : ℕ)
    (hN : 1 ≤ N) (hR : N ≤ R) :
    ∑ r ∈ Finset.Icc 1 R, coeff N (szQMZV (List.replicate r 1)) =
      Fintype.card N.Partition := by
  simp only [szQMZV, coeff_mk]
  calc
    _ = ∑ r ∈ Icc 1 N, coeff N (szQMZVPartial (List.replicate r 1) (N + 1)) := by
      symm
      refine sum_subset (fun r hr => mem_Icc.mpr ⟨(mem_Icc.mp hr).1, (mem_Icc.mp hr).2.trans hR⟩) ?_
      intro r hr hrN
      have hNr : N < r := by
        simp only [mem_Icc] at hr hrN
        omega
      rw [partial_replicate_one_eq_zero hNr, map_zero]
    _ = ∑ r ∈ range (N + 1), coeff N (szQMZVPartial (List.replicate r 1) (N + 1)) := by
      have hI : Icc 1 N = (range (N + 1)).erase 0 := by
        ext r
        simp only [mem_Icc, mem_erase, mem_range]
        omega
      rw [hI]
      apply sum_erase
      simp [szQMZVPartial, coeff_one, show N ≠ 0 by omega]
    _ = _ := by rw [← map_sum, sum_partial_replicate_one, coeff_prod_one_add_geom]

end Partitions

section BlockCoefficients

open Finset

-- Shift the open gap to an initial interval and use the hockey-stick identity.
private lemma sum_gap_choose (l M t : ℕ) :
    ∑ a ∈ Ioo l M, (a - l - 1).choose t = (M - l - 1).choose (t + 1) := by
  rw [← Ico_add_one_left_eq_Ioo, sum_Ico_eq_sum_range]
  simp only [show ∀ i : ℕ, l + 1 + i - l - 1 = i by omega,
    show M - (l + 1) = M - l - 1 by omega]
  generalize M - l - 1 = b
  cases b with
  | zero => simp
  | succ b =>
    rw [← Nat.sum_Icc_choose b t]
    symm
    refine sum_subset (fun a ha => mem_range.mpr (by have := (mem_Icc.mp ha).2; omega)) ?_
    intro a ha hat
    exact Nat.choose_eq_zero_of_lt (by
      simp only [mem_range, mem_Icc, not_and_or] at ha hat
      omega)

private lemma partial_zero_prefix_nil (t M : ℕ) :
    szQMZVPartial (List.replicate t 0) M = C ((M - 1).choose t : ℚ) := by
  induction t generalizing M with
  | zero => simp [szQMZVPartial]
  | succ t ih =>
    simp only [List.replicate_succ, szQMZVPartial_cons, pow_zero, one_mul, ih, ← map_sum,
      ← Nat.cast_sum]
    simpa using congrArg (fun n : ℕ => C (n : ℚ)) (sum_gap_choose 0 M t)

-- At a fixed first retained size, the deleted zero slots can be filled independently.
private lemma partial_zero_prefix_cons (t k : ℕ) (ks : List ℕ) (M : ℕ) :
    szQMZVPartial (List.replicate t 0 ++ k :: ks) M =
      ∑ m ∈ Ioo 0 M, C ((M - m - 1).choose t : ℚ) * (geom m ^ k * szQMZVPartial ks m) := by
  induction t generalizing M with
  | zero => simp [szQMZVPartial_cons]
  | succ t ih =>
    simp only [List.replicate_succ, List.cons_append, szQMZVPartial_cons, pow_zero, one_mul, ih]
    simp only [← Ico_add_one_left_eq_Ioo, zero_add]
    rw [← sum_Ico_Ico_comm']
    apply sum_congr rfl
    intro m _
    rw [← sum_mul, ← map_sum, ← Nat.cast_sum, Ico_add_one_left_eq_Ioo, sum_gap_choose]

private def descendingTuples (r M : ℕ) : Finset (Fin r → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin r => Ioo 0 M).filter StrictAnti

private lemma mem_descendingTuples {r M : ℕ} {m : Fin r → ℕ} :
    m ∈ descendingTuples r M ↔ StrictAnti m ∧ ∀ j, 0 < m j ∧ m j < M := by
  simp only [descendingTuples, mem_filter, Fintype.mem_piFinset, mem_Ioo, and_comm]

private def firstSize {r : ℕ} (m : Fin r → ℕ) : ℕ :=
  if h : 0 < r then m ⟨0, h⟩ else 0

private def nextSize {r : ℕ} (m : Fin r → ℕ) (j : Fin r) : ℕ :=
  if h : j.val + 1 < r then m ⟨j.val + 1, h⟩ else 0

private lemma nextSize_cons_zero {r : ℕ} (a : ℕ) (m : Fin r → ℕ) :
    nextSize (Fin.cons a m) 0 = firstSize m := by
  by_cases h : 0 < r
  · simp only [nextSize, firstSize, Fin.val_zero, zero_add, dite_eq_left h,
      dite_eq_left (show 1 < r + 1 by omega)]
    exact @Fin.cons_succ r (fun _ => ℕ) a m (⟨0, h⟩ : Fin r)
  · simp only [nextSize, firstSize, Fin.val_zero, zero_add, dite_eq_right h,
      dite_eq_right (show ¬ 1 < r + 1 by omega)]

private lemma nextSize_cons_succ {r : ℕ} (a : ℕ) (m : Fin r → ℕ) (j : Fin r) :
    nextSize (Fin.cons a m) j.succ = nextSize m j := by
  have hs : j.succ.val + 1 < r + 1 ↔ j.val + 1 < r := by
    simp only [Fin.val_succ]
    omega
  by_cases h : j.val + 1 < r
  · simp only [nextSize, dite_eq_left h, dite_eq_left (hs.mpr h)]
    exact @Fin.cons_succ r (fun _ => ℕ) a m (⟨j.val + 1, h⟩ : Fin r)
  · simp only [nextSize, dite_eq_right h, dite_eq_right (h ∘ hs.mp)]

private lemma mem_descendingTuples_cons {r M a : ℕ} {m : Fin r → ℕ} :
    Fin.cons a m ∈ descendingTuples (r + 1) M ↔
      a ∈ Ioo 0 M ∧ m ∈ descendingTuples r a := by
  rw [mem_descendingTuples, mem_descendingTuples, mem_Ioo]
  constructor
  · rintro ⟨hs, hb⟩
    refine ⟨by simpa only [Fin.cons_zero] using hb 0, ?_, ?_⟩
    · intro i j hij
      simpa only [Fin.cons_succ] using hs (Fin.succ_lt_succ_iff.mpr hij)
    · intro j
      simpa only [Fin.cons_zero, Fin.cons_succ] using ⟨(hb j.succ).1, hs (Fin.succ_pos j)⟩
  · rintro ⟨ha, hs, hb⟩
    refine ⟨?_, Fin.cases ?_ (fun j => ?_)⟩
    · intro i j
      refine Fin.cases ?_ (fun j' => ?_) j
      · exact fun h => (Nat.not_lt_zero i.val h).elim
      · refine Fin.cases ?_ (fun i' h => ?_) i
        · intro _
          simpa only [Fin.cons_zero, Fin.cons_succ] using (hb j').2
        · simpa only [Fin.cons_succ] using hs (Fin.succ_lt_succ_iff.mp h)
    · simpa only [Fin.cons_zero] using ha
    · simpa only [Fin.cons_succ] using ⟨(hb j).1, (hb j).2.trans ha.2⟩

private lemma sum_descendingTuples_succ {A : Type*} [AddCommMonoid A] (r M : ℕ)
    (f : (Fin (r + 1) → ℕ) → A) :
    ∑ m ∈ descendingTuples (r + 1) M, f m =
      ∑ a ∈ Ioo 0 M, ∑ m ∈ descendingTuples r a, f (Fin.cons a m) := by
  classical
  rw [sum_sigma' (Ioo 0 M) (descendingTuples r) (fun a m => f (Fin.cons a m))]
  symm
  refine sum_nbij' (fun p : Σ _ : ℕ, Fin r → ℕ => Fin.cons p.1 p.2)
    (fun m : Fin (r + 1) → ℕ => ⟨m 0, Fin.tail m⟩) ?_ ?_ ?_ ?_ (fun _ _ => rfl)
  · intro p hp
    exact mem_descendingTuples_cons.mpr (mem_sigma.mp hp)
  · intro m hm
    have he := mem_descendingTuples_cons.mp (Fin.cons_self_tail m ▸ hm)
    exact mem_sigma.mpr he
  · intro p _
    simp
  · intro m _
    exact Fin.cons_self_tail m

-- The prefixed zero slots contribute one more open-gap binomial.
private lemma partial_blocks (r : ℕ) (k d : Fin r → ℕ) (t M : ℕ) :
    szQMZVPartial (List.replicate t 0 ++ szBlockIndex (List.ofFn fun j => (k j, d j + 1))) M =
      ∑ m ∈ descendingTuples r M, C ((M - firstSize m - 1).choose t : ℚ) *
        ∏ j : Fin r, C ((m j - nextSize m j - 1).choose (d j) : ℚ) * geom (m j) ^ k j := by
  classical
  induction r generalizing t M with
  | zero =>
    simpa [firstSize, descendingTuples, szBlockIndex, Fintype.piFinset_of_isEmpty,
      show ∀ m : Fin 0 → ℕ, StrictAnti m from fun m i => Fin.elim0 i] using
      partial_zero_prefix_nil t M
  | succ r ih =>
    rw [List.ofFn_succ]
    have hb : szBlockIndex ((k 0, d 0 + 1) ::
        List.ofFn (fun j : Fin r => (k j.succ, d j.succ + 1))) =
        k 0 :: (List.replicate (d 0) 0 ++ szBlockIndex
          (List.ofFn fun j : Fin r => (k j.succ, d j.succ + 1))) := by simp [szBlockIndex]
    rw [hb, partial_zero_prefix_cons, sum_descendingTuples_succ]
    apply sum_congr rfl
    intro a _
    rw [ih (fun j => k j.succ) (fun j => d j.succ), mul_sum, mul_sum]
    apply sum_congr rfl
    intro m _
    rw [Fin.prod_univ_succ]
    simp only [firstSize, Nat.zero_lt_succ, dite_true, Fin.cons_zero, Fin.cons_succ,
      nextSize_cons_zero, nextSize_cons_succ]
    ac_rfl

-- Substitution by X^m stretches the degrees of the binomial series by a factor of m.
private lemma coeff_geom_pow {m : ℕ} (hm : 0 < m) (k a : ℕ) :
    coeff a (geom m ^ (k + 1)) =
      if 0 < a ∧ m ∣ a then ((a / m - 1).choose k : ℚ) else 0 := by
  have hInv : expand m hm.ne' ((1 - X : ℚ⟦X⟧)⁻¹) = (1 - X ^ m)⁻¹ := by
    symm
    rw [PowerSeries.inv_eq_iff_mul_eq_one (by simp [hm.ne'])]
    simpa only [map_mul, map_sub, map_one, expand_X, pow_one, mul_comm] using
      congrArg (expand m hm.ne') (unit_factor (m := 1) (by decide))
  have hBase : ((1 - X : ℚ⟦X⟧)⁻¹) ^ (k + 1) = (invOneSubPow ℚ (k + 1)).val := by
    rw [invOneSubPow_eq_inv_one_sub_pow, Units.val_pow_eq_pow_val]
    congr 1
    change ((1 - X : ℚ⟦X⟧)⁻¹) = PowerSeries.mk 1
    exact (PowerSeries.inv_eq_iff_mul_eq_one (by simp)).2 (mk_one_mul_one_sub_eq_one ℚ)
  have hGeom : geom m ^ (k + 1) =
      expand m hm.ne' ((X : ℚ⟦X⟧) ^ (k + 1) * (invOneSubPow ℚ (k + 1)).val) := by
    rw [← hBase, map_mul, map_pow, map_pow, expand_X, hInv, geom, mul_pow]
  rw [hGeom, coeff_expand]
  by_cases hd : m ∣ a
  · obtain ⟨n, rfl⟩ := hd
    rw [ite_eq_left (dvd_mul_right m n), Nat.mul_div_cancel_left _ hm,
      coeff_X_pow_mul', invOneSubPow_val_succ_eq_mk_add_choose]
    by_cases hn : k + 1 ≤ n
    · rw [ite_eq_left hn, ite_eq_left ⟨Nat.mul_pos hm (by omega), dvd_mul_right _ _⟩, coeff_mk]
      congr 2
      omega
    · rw [ite_eq_right hn]
      cases n with
      | zero => simp
      | succ n =>
        rw [ite_eq_left ⟨Nat.mul_pos hm (Nat.succ_pos _), dvd_mul_right _ _⟩]
        exact_mod_cast (Nat.choose_eq_zero_of_lt (by omega) : (n + 1 - 1).choose k = 0).symm
  · rw [ite_eq_right hd, ite_eq_right (fun h => hd h.2)]

-- Working in the existing quotient by X^(N+1) makes each multiplicity sum finite.
private lemma residue_eq_iff_coeff (N : ℕ) (p q : ℚ⟦X⟧) :
    residue N p = residue N q ↔ ∀ a ≤ N, coeff a p = coeff a q := by
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton,
    X_pow_dvd_iff]
  simp only [map_sub, sub_eq_zero, Nat.lt_succ_iff]

private lemma residue_geom_pow (N m k : ℕ) (hm : 0 < m) (hk : 0 < k) :
    residue N (geom m ^ k) =
      ∑ n ∈ Icc 1 N, residue N (monomial (m * n) ((n - 1).choose (k - 1) : ℚ)) := by
  rw [← map_sum, residue_eq_iff_coeff]
  intro a ha
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  simp only [coeff_geom_pow hm, map_sum, coeff_monomial, Nat.succ_sub_one]
  split_ifs with hd
  · obtain ⟨n, rfl⟩ := hd.2
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simpa [h] using hd.1
    rw [sum_eq_single n, ite_eq_left rfl, Nat.mul_div_cancel_left _ hm]
    · intro j _ hj
      exact ite_eq_right (fun h => hj ((Nat.eq_of_mul_eq_mul_left hm h).symm))
    · exact fun h => (h (mem_Icc.mpr ⟨hn, (Nat.le_mul_of_pos_left n hm).trans ha⟩)).elim
  · symm
    apply sum_eq_zero
    intro n hn
    refine ite_eq_right (fun h : a = m * n => hd ⟨?_, ⟨n, h⟩⟩)
    rw [h]
    exact Nat.mul_pos hm (mem_Icc.mp hn).1

private lemma coeff_partial_blocks (r : ℕ) (k d : Fin r → ℕ) (hk : ∀ j, 0 < k j) (N : ℕ) :
    coeff N (szQMZVPartial (szBlockIndex (List.ofFn fun j => (k j, d j + 1))) (N + 1)) =
      ∑ m ∈ descendingTuples r (N + 1),
        ∑ n ∈ (Fintype.piFinset fun _ : Fin r => Icc 1 N) with ∑ j, m j * n j = N,
          ∏ j : Fin r,
            (((m j - nextSize m j - 1).choose (d j) : ℚ) *
              ((n j - 1).choose (k j - 1) : ℚ)) := by
  classical
  have h := partial_blocks r k d 0 (N + 1)
  simp only [List.replicate_zero, List.nil_append, Nat.choose_zero_right, Nat.cast_one, map_one,
    one_mul] at h
  rw [h, map_sum]
  apply sum_congr rfl
  intro m hm
  let g (j : Fin r) := ((m j - nextSize m j - 1).choose (d j) : ℚ)
  let c (j : Fin r) (n : ℕ) := ((n - 1).choose (k j - 1) : ℚ)
  let T := Fintype.piFinset fun _ : Fin r => Icc 1 N
  have hr : residue N (∏ j : Fin r, C (g j) * geom (m j) ^ k j) =
      residue N (∑ n ∈ T, ∏ j : Fin r, monomial (m j * n j) (g j * c j (n j))) := by
    simp only [map_prod, map_sum, map_mul]
    trans ∏ j : Fin r, ∑ n ∈ Icc 1 N, residue N (monomial (m j * n) (g j * c j n))
    · apply prod_congr rfl
      intro j _
      rw [residue_geom_pow N (m j) (k j) ((mem_descendingTuples.mp hm).2 j).1 (hk j), mul_sum]
      apply sum_congr rfl
      intro n _
      rw [← map_mul, ← monomial_zero_eq_C_apply, monomial_mul_monomial, zero_add]
    · exact Finset.prod_univ_sum _ _
  have hc := (residue_eq_iff_coeff _ _ _).mp hr N le_rfl
  change coeff N (∏ j : Fin r, C (g j) * geom (m j) ^ k j) = _
  rw [hc, map_sum, sum_filter]
  apply sum_congr rfl
  intro n _
  rw [prod_monomial, coeff_monomial]
  by_cases hn : ∑ j, m j * n j = N
  · rw [ite_eq_left hn.symm, ite_eq_left hn]
  · rw [ite_eq_right (Ne.symm hn), ite_eq_right hn]

/-- **Coefficients of Schlesinger–Zudilin qMZVs as sums of binomial products.** Let $r \ge 0$,
and let $k_1, \dots, k_r$ and $d_1, \dots, d_r$ be positive integers. For every natural number
$N$, the coefficient of $q^N$ in the Schlesinger–Zudilin qMZV
$\zeta_q^{\mathrm{SZ}}(k_1, \{0\}^{d_1 - 1}, \dots, k_r, \{0\}^{d_r - 1})$, whose index lists each
$k_j$ followed by $d_j - 1$ zeros, equals
$$\sum \prod_{j=1}^{r} \binom{n_j - 1}{k_j - 1} \binom{m_j - m_{j+1} - 1}{d_j - 1},$$
where the sum runs over all integers $m_1 > \dots > m_r > 0$ and $n_1, \dots, n_r \ge 1$ with
$m_1 n_1 + \dots + m_r n_r = N$, and where $m_{r+1} = 0$.

These are the coefficients of $X_1^{k_1 - 1} \cdots X_r^{k_r - 1} Y_1^{d_1 - 1} \cdots
Y_r^{d_r - 1} q^N$ on both sides of the paper's identity expressing the generating series
$s(X; Y)$ of these qMZVs as
$\sum \prod_j (1 + X_j)^{n_j - 1} (1 + Y_j)^{m_j - m_{j+1} - 1} q^{m_j n_j}$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Theorem 4 (`integers-2024-A6-thm-4`). -/
public theorem coeff_szQMZV_szBlockIndex_eq_sum_choose (r : ℕ) (k d : Fin r → ℕ)
    (hk : ∀ j, 1 ≤ k j) (hd : ∀ j, 1 ≤ d j) (N : ℕ) :
    coeff N (szQMZV (szBlockIndex (List.ofFn fun j => (k j, d j)))) =
      ∑ mn ∈ (Fintype.piFinset fun _ : Fin r => Finset.range (N + 1)) ×ˢ
          (Fintype.piFinset fun _ : Fin r => Finset.range (N + 1)) with
          StrictAnti mn.1 ∧ (∀ j, 0 < mn.1 j) ∧ (∀ j, 0 < mn.2 j) ∧
            ∑ j, mn.1 j * mn.2 j = N,
        ∏ j : Fin r, ((((mn.2 j - 1).choose (k j - 1)) *
          ((mn.1 j - (if h : j.val + 1 < r then mn.1 ⟨j.val + 1, h⟩ else 0) - 1).choose
            (d j - 1)) : ℕ) : ℚ) := by
  classical
  have hpos (j : Fin r) : d j - 1 + 1 = d j := Nat.sub_add_cancel (hd j)
  have h := coeff_partial_blocks r k (fun j => d j - 1) hk N
  simp only [hpos] at h
  rw [coeff_szQMZV_eq_coeff_partial, h]
  let T := Fintype.piFinset fun _ : Fin r => Icc 1 N
  have h₁ : (∑ m ∈ descendingTuples r (N + 1),
      ∑ n ∈ T with ∑ j, m j * n j = N,
        ∏ j, ((m j - nextSize m j - 1).choose (d j - 1) : ℚ) *
          ((n j - 1).choose (k j - 1) : ℚ)) =
      ∑ mn ∈ descendingTuples r (N + 1) ×ˢ T with ∑ j, mn.1 j * mn.2 j = N,
        ∏ j, ((mn.1 j - nextSize mn.1 j - 1).choose (d j - 1) : ℚ) *
          ((mn.2 j - 1).choose (k j - 1) : ℚ) := by
    rw [sum_filter, sum_product]
    simp only [sum_filter]
  rw [h₁]
  refine sum_congr ?_ (fun mn _ => ?_)
  · ext mn
    simp only [mem_filter, mem_product, mem_descendingTuples, T, Fintype.mem_piFinset,
      mem_Icc, mem_range]
    constructor
    · rintro ⟨⟨⟨ha, hm⟩, hn⟩, hs⟩
      exact ⟨⟨fun j => (hm j).2, fun j => Nat.lt_succ_of_le (hn j).2⟩, ha,
        fun j => (hm j).1, fun j => (hn j).1, hs⟩
    · rintro ⟨⟨hm, hn⟩, ha, hm₀, hn₀, hs⟩
      exact ⟨⟨⟨ha, fun j => ⟨hm₀ j, hm j⟩⟩,
        fun j => ⟨hn₀ j, Nat.le_of_lt_succ (hn j)⟩⟩, hs⟩
  · apply prod_congr rfl
    intro j _
    rw [Nat.cast_mul, mul_comm]
    rfl

end BlockCoefficients

end MetaMathlibExt
