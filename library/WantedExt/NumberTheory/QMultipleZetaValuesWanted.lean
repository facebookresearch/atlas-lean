/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Data.Fin.Tuple.NatAntidiagonal
public import Mathlib.Data.Fintype.Pi
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Derivative
public import Mathlib.RingTheory.PowerSeries.Exp
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import MathlibExt.GroupTheory.Perm.ConjClassesPartition
public import MathlibExt.NumberTheory.MultipleZeta.BradleyZhaoDuality
public import MathlibExt.NumberTheory.QMultipleZetaValuesSumBzQMZVAddEqSumBzQMZVDualAdd
public import MathlibExt.NumberTheory.MultipleZeta.BiBracketPartition
public import MathlibExt.NumberTheory.MultipleZeta.BiBracketTranslation
public import MathlibExt.NumberTheory.MultipleZeta.BradleyZhaoQuasiShuffle
public import MathlibExt.NumberTheory.MultipleZeta.CyclicSumFormula
public import MathlibExt.NumberTheory.MultipleZeta.OOZDuality
public import MathlibExt.NumberTheory.QMultipleZetaValuesBzChainSumDual
public import MathlibExt.NumberTheory.QMultipleZetaValuesCardConjClassesPermEqCardPartition
public import MathlibExt.NumberTheory.MultipleZeta.StanleyPartitions
public import MathlibExt.NumberTheory.MultipleZeta.TBZToSZ
public import MathlibExt.NumberTheory.MultipleZeta.OkounkovSpan
public import MathlibExt.NumberTheory.QMultipleZetaValuesCoeffOozQMZVSzBlockIndexEqSumChoose
public import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceZeroEqSpanTbzQMZV
public import MathlibExt.NumberTheory.QMultipleZetaValuesOozQMZVEqSzStarQMZVSzDualIndex
public import MathlibExt.NumberTheory.QMultipleZetaValuesSzQMZVMulEqSumSzShuffle
public import MathlibExt.NumberTheory.QMultipleZetaValuesOozQMZVMulEqOfOozTEqStuffleComb
public import MathlibExt.NumberTheory.QMultipleZetaValuesTbzQMZVEqSumTbzQMZVSzToTBZSzDual
public import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceZeroEqSpanSzQMZV
public import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceEqSpanOozQMZV
public import MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceCircOneEqSpanBracketOkounkovBz
public import MathlibExt.NumberTheory.QMultipleZetaValuesBiBracketMulEqSumWeightedQuasiShuffle

/-!
# q-analogues of multiple zeta values: Schlesinger–Zudilin and OOZ models

Statements from Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24
(2024), Article A6 (arXiv:2111.00051), about Schlesinger–Zudilin (SZ) qMZVs,
their generating series and duality, the partition function, and the
Ohno–Okuda–Zudilin (OOZ) model, the general qMZVs of Bachmann–Kühn with the
spaces `𝒵_q` and `𝒵_{q,1}` they span, the Bradley–Zhao (BZ) model, and the
description of `𝒵_q` by polynomial functions on partitions in Stanley coordinates,
and the quasi-shuffle and shuffle products the evaluation maps respect. The
theorem `card_conjClasses_perm_eq_card_partition` on the partition function is
proved in `MathlibExt.NumberTheory.QMultipleZetaValuesCardConjClassesPermEqCardPartition`.
The theorem `bzQMZV_bzBlockIndex_dual` is proved in
`MathlibExt.NumberTheory.MultipleZeta.BradleyZhaoDuality`, which also defines `bzBlockIndex`.
The q-Ohno relation `sum_bzQMZV_add_eq_sum_bzQMZV_dual_add` is proved in
`MathlibExt.NumberTheory.QMultipleZetaValuesSumBzQMZVAddEqSumBzQMZVDualAdd`.
The theorem `coeff_oozQMZV_szBlockIndex_eq_sum_choose` on the OOZ model is proved in
`MathlibExt.NumberTheory.QMultipleZetaValuesCoeffOozQMZVSzBlockIndexEqSumChoose`.
The theorem `qMZVSpace_zero_eq_span_tbzQMZV` is proved in
`MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceZeroEqSpanTbzQMZV`.
The theorem `qMZVSpace_zero_eq_span_szQMZV` is proved in
`MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceZeroEqSpanSzQMZV`.
The theorem `oozQMZV_eq_szStarQMZV_szDualIndex` is proved in
`MathlibExt.NumberTheory.QMultipleZetaValuesOozQMZVEqSzStarQMZVSzDualIndex`.
The theorem `szQMZV_mul_eq_sum_szShuffle` is proved in
`MathlibExt.NumberTheory.QMultipleZetaValuesSzQMZVMulEqSumSzShuffle`.
The theorem `oozQMZV_mul_eq_of_oozT_eq_stuffleComb` is proved in
`MathlibExt.NumberTheory.QMultipleZetaValuesOozQMZVMulEqOfOozTEqStuffleComb`, and the
definitions `oozT` and `stuffleComb` are defined there.
The theorem `tbzQMZV_eq_sum_tbzQMZV_szToTBZ_szDual` is proved in
`MathlibExt.NumberTheory.QMultipleZetaValuesTbzQMZVEqSumTbzQMZVSzToTBZSzDual`.
The theorem `qMZVSpace_eq_span_oozQMZV` is proved in
`MathlibExt.NumberTheory.QMultipleZetaValuesQMZVSpaceEqSpanOozQMZV`.
The module `MathlibExt.NumberTheory.QMultipleZetaValuesBzChainSumDual` defines
`bzChainSum` and `bzChainWord` and proves `bzChainSum_dual`.

All q-series are formal power series in `q = PowerSeries.X` over `ℚ`; the factor
`1/(1 - q^m)` is the inverse `(1 - X ^ m)⁻¹` in `ℚ⟦X⟧`. Indices are lists of
natural numbers.
-/

open PowerSeries

namespace MetaMathlibExt

@[expose] public section

/-- **Block index of the empty list.** The block index of the empty list of pairs is the empty
index.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Theorem 5, index notation. -/
public theorem szBlockIndex_nil : szBlockIndex [] = [] := rfl

/-- **Recursion for block indices.** For natural numbers $k$, $d$ and a list $L$ of pairs of
natural numbers, the block index of the list with first pair $(k, d)$ followed by $L$ is $k$,
followed by $d - 1$ zeros (none when $d = 0$), followed by the block index of $L$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Theorem 5, index notation. -/
public theorem szBlockIndex_cons (k d : ℕ) (kd : List (ℕ × ℕ)) :
    szBlockIndex ((k, d) :: kd) = k :: (List.replicate (d - 1) 0 ++ szBlockIndex kd) :=
  rfl

/-- **Nonempty general qMZVs have no constant term.** For every nonempty list
$(k_1, Q_1), \dots, (k_r, Q_r)$ of natural numbers $k_j$ and polynomials $Q_j \in \mathbb{Q}[X]$,
the constant coefficient of the general q-multiple zeta value
$\zeta_q(k_1, \dots, k_r; Q_1, \dots, Q_r)$ is $0$. No condition on $Q_1(0)$ is assumed.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of qMZVs. -/
public theorem coeff_zero_qMZV_cons (k : ℕ) (Q : Polynomial ℚ) (kQ : List (ℕ × Polynomial ℚ)) :
    coeff 0 (qMZV ((k, Q) :: kQ)) = 0 := by
  have h : Finset.Ioo 0 1 = ∅ := by decide
  simp [qMZV, h]

/-- **Bradley–Zhao qMZV of the empty index.** The Bradley–Zhao q-multiple zeta value of the
empty index is $\zeta_q^{BZ}(\varnothing) = 1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of Bradley–Zhao qMZVs. -/
public theorem bzQMZV_nil : bzQMZV [] = 1 := rfl

/-- **Nonempty Bradley–Zhao qMZVs have no constant term.** For every nonempty index
$(k_1, \dots, k_r)$ of natural numbers, the constant coefficient of the Bradley–Zhao
q-multiple zeta value $\zeta_q^{BZ}(k_1, \dots, k_r)$ is $0$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of Bradley–Zhao qMZVs. -/
public theorem coeff_zero_bzQMZV_cons (k : ℕ) (ks : List ℕ) :
    coeff 0 (bzQMZV (k :: ks)) = 0 :=
  coeff_zero_qMZV_cons _ _ _

/-- **Block index of a prepended pair.** For natural numbers $a, b$ and a list $L$ of pairs of
natural numbers, the block index of the list obtained by prepending $(a, b)$ to $L$ consists of
the entry $a + 1$, followed by $b - 1$ entries equal to $1$ (none when $b = 0$), followed by the
block index of $L$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Theorem 7, index notation. -/
public theorem bzBlockIndex_cons (a b : ℕ) (ab : List (ℕ × ℕ)) :
    bzBlockIndex ((a, b) :: ab) = (a + 1) :: (List.replicate (b - 1) 1 ++ bzBlockIndex ab) :=
  rfl

/-- **The empty word is a left unit for the quasi-shuffle product.** For every alphabet, every
product of letters and every word $w$, the quasi-shuffle product of the empty word $\mathbf{1}$
with $w$ is $\mathbf{1} \ast w = w$, the formal sum consisting of the single word $w$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, quasi-shuffle products of Section 2. -/
public theorem quasiShuffle_nil_left {α : Type*} (d : α → α → List α) (v : List α) :
    quasiShuffle d [] v = [v] := by
  simp [quasiShuffle]

/-- **The stuffle product of two letters.** For natural numbers $a$ and $b$, viewed as one-letter
words, the quasi-shuffle product with letter product $a \diamond b = a + b$ (the stuffle product)
is $a \ast b = ab + ba + (a + b)$: the two-letter words $ab$ and $ba$ and the one-letter word
$(a + b)$, listed in this order.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of the SZ-stuffle product. -/
public theorem quasiShuffle_singleton_singleton (a b : ℕ) :
    quasiShuffle (fun a b => [a + b]) [a] [b] = [[a, b], [b, a], [a + b]] := by
  simp [quasiShuffle]

/-- **SZ-qshuffle of $y$ with itself.** The SZ-qshuffle product of the one-letter word $y$ with
itself is the single word $yy$: $y \mathbin{\text{ш}} y = yy$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of the SZ-qshuffle product. -/
public theorem szShuffle_y_y : szShuffle [false] [false] = [[false, false]] := by
  simp [szShuffle]

/-- **SZ-qMZV of the word of a one-entry index.** Write $\zeta_q^{SZ}$ for the Schlesinger–Zudilin
qMZV, extended to words in the letters $p$ and $y$ by sending a word to $\zeta_q^{SZ}$ of the
index read off it: the number of letters $p$ before each letter $y$ since the previous $y$, with
letters $p$ after the last $y$ dropped. For every natural number $k$, the value of
$\zeta_q^{SZ}$ on the word $p^k y$ of the one-entry index $(k)$ is $\zeta_q^{SZ}(k)$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024),
Article A6, Definition of the SZ-qshuffle product (ii). -/
public theorem szQMZVWord_szWord_singleton (k : ℕ) :
    szQMZVWord (szWord [k]) = szQMZV [k] := by
  simp only [szQMZVWord, szWord, List.map_cons, List.map_nil, List.flatten_cons,
    List.flatten_nil, List.append_nil]
  rw [szIndexOfWordAux_replicate_append]
  simp [szIndexOfWordAux]

/-- **Coefficients of the Eulerian q-series.** For natural numbers $k$, $m$ and $n$ with $m > 0$
and $n > 0$, the coefficient of $q^{mn}$ in the Eulerian $q$-series
$\sum_{\ell \ge 1} \frac{\ell^{k-1}}{(k-1)!} q^{m\ell}$ is $\frac{n^{k-1}}{(k-1)!}$, where $k - 1$
is read as $0$ when $k = 0$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Definition-Proposition of bi-brackets. -/
public theorem coeff_mul_eulerianQSeries (k m n : ℕ) (hm : 0 < m) (hn : 0 < n) :
    coeff (m * n) (eulerianQSeries k m) = (n : ℚ) ^ (k - 1) / (k - 1).factorial := by
  simp [eulerianQSeries, Nat.mul_pos hm hn, Nat.mul_div_cancel_left n hm]

/-- **Empty bi-bracket.** The bi-bracket of the empty index is $1$:
$g(\varnothing; \varnothing) = 1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Definition-Proposition of bi-brackets. -/
public theorem biBracket_nil : biBracket [] = 1 := by
  ext N
  simp [biBracket, biBracketPartial]

/-- **Bi-bracket generating series as a sum of exponentials.** Let $r$ and $N$ be natural numbers
and let $g(X_1, \dots, X_r; Y_1, \dots, Y_r)$ be the generating series of bi-brackets of depth $r$,
a power series in the $2r$ variables over $\mathbb{Q}[[q]]$. The power series over $\mathbb{Q}$
obtained by taking the coefficient of $q^N$ in every coefficient of $g$ equals the finite sum
$$\sum \prod_{j=1}^r e^{m_j Y_j} e^{n_j X_j}$$
over all integers $m_1 > m_2 > \dots > m_r > 0$ and $n_1, \dots, n_r \ge 1$ with
$m_1 n_1 + \dots + m_r n_r = N$, where $e^Z$ is the exponential series evaluated at $Z$.

This is the $q^N$-part of the identity
$g(X; Y) = \sum \prod_j e^{m_j Y_j} e^{n_j X_j} q^{m_j n_j}$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 11 (after Bachmann) (`integers-2024-A6-thm-11`). -/
public theorem_wanted coeff_biBracketGen_eq_sum_exp (r N : ℕ) :
    (fun e => coeff N (MvPowerSeries.coeff e (biBracketGen r)) :
        MvPowerSeries (Fin r ⊕ Fin r) ℚ) =
      ∑ mn ∈ (Fintype.piFinset fun _ : Fin r => Finset.range (N + 1)) ×ˢ
          (Fintype.piFinset fun _ : Fin r => Finset.range (N + 1)) with
          StrictAnti mn.1 ∧ (∀ j, 0 < mn.1 j) ∧ (∀ j, 0 < mn.2 j) ∧
            ∑ j, mn.1 j * mn.2 j = N,
        ∏ j : Fin r,
          PowerSeries.subst ((mn.1 j : ℚ) • MvPowerSeries.X (Sum.inr j)) (exp ℚ) *
            PowerSeries.subst ((mn.2 j : ℚ) • MvPowerSeries.X (Sum.inl j)) (exp ℚ)

/-- **The empty word is a left unit for the weighted quasi-shuffle.** For every alphabet $A$,
every weighted letter product $d$ on $A$ (assigning to two letters a finite formal
$\mathbb{Q}$-linear combination of letters) and every word $v$ over $A$, the weighted
quasi-shuffle product of the empty word $\mathbf{1}$ with $v$ is $v$: $\mathbf{1} \ast v = v$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
quasi-shuffle products of Section 2. -/
public theorem weightedQuasiShuffle_nil_left {α : Type*} (d : α → α → (α →₀ ℚ)) (v : List α) :
    weightedQuasiShuffle d [] v = Finsupp.single v 1 := by
  simp [weightedQuasiShuffle]

/-- **Bachmann's coefficient $\lambda_{1,1}^1$.** Bachmann's coefficient $\lambda_{1,1}^1$ equals
$-1/2$, the Bernoulli number $B_1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Definition of the bi-bracket product `⊠`. -/
public theorem biBracketLambda_one_one_one : biBracketLambda 1 1 1 = -1 / 2 := by
  simp [biBracketLambda, bernoulli_one]

/-- **The OOZ map fixes the empty word.** Let $T$ be the map of the OOZ quasi-shuffle product,
which sends words in letters $z_k$ ($k$ a natural number) to finite formal $\mathbb{Q}$-linear
combinations of words. Then $T$ sends the empty word $\mathbf{1}$ to itself:
$T(\mathbf{1}) = \mathbf{1}$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Definition of the OOZ quasi-shuffle product. -/
public theorem oozT_nil : oozT [] = Finsupp.single [] 1 := rfl

/-- **The OOZ map on a one-letter word.** Let $T$ be the map of the OOZ quasi-shuffle product,
which sends words in letters $z_k$ ($k$ a natural number) to finite formal $\mathbb{Q}$-linear
combinations of words. Then $T$ sends the one-letter word $z_2$ to $z_2 - z_1$:
$T(z_2) = z_2 - z_1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Definition of the OOZ quasi-shuffle product. -/
public theorem oozT_singleton_two : oozT [2] = Finsupp.single [2] 1 - Finsupp.single [1] 1 := rfl

/-- **The empty word is a left unit for the stuffle product.** For every word $b$ in letters
$z_k$ ($k$ a natural number), the stuffle product of the empty word $\mathbf{1}$ with $b$ is
$b$: $\mathbf{1} \ast b = b$, as formal $\mathbb{Q}$-linear combinations of words.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Definition of the stuffle product `∗` on `𝔥¹`. -/
public theorem stuffleComb_single_nil (b : List ℕ) :
    stuffleComb (Finsupp.single [] 1) (Finsupp.single b 1) = Finsupp.single b 1 := by
  simp [stuffleComb, quasiShuffle_nil_left]

/-- **Chain sum of the single block $(1, 1)$.** The marker word of the single block $(1, 1)$ is
one position weighted by $1$, and its chain sum with bound $M = 3$ and target $R = 2$ equals $3$:
it is the sum of $\binom{j}{1} = j$ over $0 < m < 3$ and $j \ge 0$ with $m j = 2$, which is
$2 + 1 = 3$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 1 (case `r = 1`, `k₁ = d₁ = 1`, `N = 2`). -/
public theorem bzChainSum_bzChainWord_one_one :
    bzChainSum (bzChainWord [(1, 1)]) 3 2 = 3 := by
  decide

/-- **The empty SZ-star qMZV.** The SZ-star qMZV of the empty index is $1$:
$\zeta_q^{SZ,\star}(\varnothing) = 1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 17 (iii). -/
public theorem szStarQMZV_nil : szStarQMZV [] = 1 := by
  ext N
  simp [szStarQMZV, szStarQMZVPartial]

/-- **The coefficient of $q$ in $\zeta_q^{SZ,\star}(1)$.** The coefficient of $q$ in the SZ-star
qMZV $\zeta_q^{SZ,\star}(1) = \sum_{m > 0} q^m / (1 - q^m)$ is $1$.

Source: Benjamin Brindle, *A Unified Approach to qMZVs*, INTEGERS 24 (2024), Article A6,
Theorem 17 (iii). -/
public theorem coeff_one_szStarQMZV_singleton_one : coeff 1 (szStarQMZV [1]) = 1 := by
  simp [szStarQMZV, szStarQMZVPartial, coeff_succ_X_mul, constantCoeff_inv]

end

end MetaMathlibExt
