/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.PNat.Defs
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Order.Interval.Set.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Look-ahead gamete distribution under recurrent paired mating

Conventions: $P \ge 1$ mated pairs give $S = 2P$ founders of generation $t$; founders, haplotypes
and loci are numbered from $0$ (the page numbers them from $1$), and founders $2j$ and $2j + 1$ are
mated; $k = T - t - 2$ counts the meioses after the first two; the recombination frequency
$r_l \in [0, 1/2]$ sits between loci $l$ and $l + 1$.

For every $r \in [0, 1/2]$ the transition probabilities of the look-ahead chain (`Origin`,
`transitionProb`, `breakProb`) are nonnegative and each row sums to one (`transitionProb_row`), so
the chain (`chainProb`) is a probability law on founder-origin sequences (`chainProb_sum`). A
sequence with $R^{(2)} = 0$ that follows the appendix recursion is
$R^{(i)} = \frac{S-2}{S}[1 - (1 - r)^{i-2}]$ for every $i \ge 2$ (`appendix_recursion`), and the
exponent $T - t$ would make that probability positive at $T - t = 2$ when there are at least two
pairs and $r > 0$ (`breakProb_two_pos`).

When $T - t = 2$, the exact law of the founder origins (`Meiosis`, `meiosisProb`, `exactProb`) gives
every founder origin the probability $1/(2S)$ at every locus (`exactProb_origin`), and its two-locus
conditional probabilities are the transition probabilities of the chain with $R_l = 0$
(`exactProb_transition`). The founder-origin sequence need not be Markov: with three loci and
$r_1 = r_2 = 1/5$, the conditional probabilities of the page's counterexample are $17/125$ and
$1/10$ (`exactProb_not_markov`).

The look-ahead objective is the expected maximum GEBV in generation $T$ (`gebv`,
`lookAheadObjective`); when every founder carries the same allele at each locus, it is the GEBV of
the individual homozygous for those alleles (`lookAheadObjective_of_const`).
-/

public section

open Finset

namespace Domains.Biology.StatisticalGenetics.LookAheadGamete

variable {n : ℕ}

/-! ### The look-ahead chain -/

/-- **Founder origin.** For $P \ge 1$ mated pairs there are $S = 2P$ founders in generation $t$,
numbered $0, \dots, S - 1$, each carrying two haplotypes, numbered $0$ and $1$, and founders $2j$
and $2j + 1$ form the $j$-th mated pair (the page numbers founders $1, \dots, S$, haplotypes $1, 2$
and pairs $(2j - 1, 2j)$). A founder origin is a pair $(i, m)$ of a founder $i$ and one of its
haplotypes $m$: the allele at a locus of a later gamete traces back to haplotype $m$ of founder $i$.

Source: as defined on the repository page
[Look-ahead gamete distribution under recurrent paired mating](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/quantitative-genetics/look-ahead-selection-in-genomic-breeding/look-ahead-gamete-distribution-under-recurrent-paired-mating.md),
which credits [S. Moeinizade, G. Hu, L. Wang and P. S. Schnable, *Optimizing selection and mating in
genomic selection with a look-ahead approach: an operations research framework* (Methods
("Look-ahead selection"), Eqs. (7)–(13), Theorem 1 and its appendix
proof)][moeinizade2019optimizing] (not read; unverified). -/
abbrev Origin (P : ℕ+) := Fin (2 * (P : ℕ)) × Fin 2

/-- **Transition probabilities of the look-ahead chain.** Let $S = 2P$ founders be mated in
$P \ge 1$ pairs, let $r$ be the recombination frequency between loci $l$ and $l + 1$, and let $R$ be
the probability that the founder pair changes between them. The look-ahead chain moves from the
founder origin $(i_0, m_0)$ at locus $l$ to the founder origin $(i_1, m_1)$ at locus $l + 1$ with
probability

$$P\big((i_0, m_0), (i_1, m_1)\big) = \begin{cases} (1-r)^2 (1-R), & i_0 = i_1,\ m_0 = m_1,\\
r(1-r)(1-R), & i_0 = i_1,\ m_0 \ne m_1,\\ \tfrac12\, r (1 - R), & i_0 \ne i_1
\text{ in the same pair},\\ \dfrac{R}{2(S-2)}, & i_0, i_1 \text{ in different pairs}.
\end{cases}$$

The last case needs at least two pairs; with one pair it does not occur. The definition takes every
real $r$ and $R$; the page takes $r \in [0, 1/2]$ and $R = R_l$.

Source: as defined on the repository page
[Look-ahead gamete distribution under recurrent paired mating](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/quantitative-genetics/look-ahead-selection-in-genomic-breeding/look-ahead-gamete-distribution-under-recurrent-paired-mating.md),
which credits [S. Moeinizade, G. Hu, L. Wang and P. S. Schnable, *Optimizing selection and mating in
genomic selection with a look-ahead approach: an operations research framework* (Methods
("Look-ahead selection"), Eqs. (7)–(13), Theorem 1 and its appendix
proof)][moeinizade2019optimizing] (not read; unverified). -/
noncomputable def transitionProb (P : ℕ+) (r R : ℝ) (a b : Origin P) : ℝ :=
  if a.1 = b.1 then
    (if a.2 = b.2 then (1 - r) ^ 2 * (1 - R) else r * (1 - r) * (1 - R))
  else if a.1.val / 2 = b.1.val / 2 then r / 2 * (1 - R)
  else R / (2 * (2 * ((P : ℕ) : ℝ) - 2))

/-- **Probability that the founder pair changes.** For $S = 2P$ founders in $P \ge 1$ mated pairs
and a recombination frequency $r$ between loci $l$ and $l + 1$, the probability that the founder
pair changes between the two loci over the $k = T - t - 2$ meioses after the first two is

$$R = \frac{S-2}{S}\,\big[1 - (1 - r)^{k}\big].$$

The definition takes every real $r$; the page takes $r \in [0, 1/2]$.

Source: as defined on the repository page
[Look-ahead gamete distribution under recurrent paired mating](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/quantitative-genetics/look-ahead-selection-in-genomic-breeding/look-ahead-gamete-distribution-under-recurrent-paired-mating.md),
which corrects the exponent $T - t$ of the source to $T - t - 2$, and credits [S. Moeinizade, G. Hu,
L. Wang and P. S. Schnable, *Optimizing selection and mating in genomic selection with a look-ahead
approach: an operations research framework* (Methods ("Look-ahead selection"), Eqs. (7)–(13),
Theorem 1 and its appendix proof)][moeinizade2019optimizing] (not read; unverified). -/
noncomputable def breakProb (P : ℕ+) (k : ℕ) (r : ℝ) : ℝ :=
  (2 * ((P : ℕ) : ℝ) - 2) / (2 * ((P : ℕ) : ℝ)) * (1 - (1 - r) ^ k)

/-- **Law of the look-ahead chain.** Let $L = n + 1$ ordered loci have recombination frequencies
$r_l \in [0, 1/2]$ between loci $l$ and $l + 1$, let $S = 2P$ founders be mated in $P \ge 1$ pairs,
and let $k = T - t - 2 \ge 0$. The look-ahead chain gives the sequence $(o_0, \dots, o_n)$ of
founder origins along the loci the probability

$$\frac{1}{2S} \prod_{l=0}^{n-1} P_l(o_l, o_{l+1}),$$

where the founder origin at the first locus is uniform and $P_l$ are the transition probabilities of
the chain with $r = r_l$ and with the probability $R = R_l$ that the founder pair changes. This
chain is a modelling approximation, not the exact law of the founder origin. The definition also
covers a single pair, where $R_l = 0$ and the founder pair never changes.

Source: as defined on the repository page
[Look-ahead gamete distribution under recurrent paired mating](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/quantitative-genetics/look-ahead-selection-in-genomic-breeding/look-ahead-gamete-distribution-under-recurrent-paired-mating.md),
which labels as an approximation the chain that the source states as the exact distribution of the
gamete, corrects the exponent $T - t$ of the source to $T - t - 2$, and credits [S. Moeinizade, G.
Hu, L. Wang and P. S. Schnable, *Optimizing selection and mating in genomic selection with a
look-ahead approach: an operations research framework* (Methods ("Look-ahead selection"), Eqs.
(7)–(13), Theorem 1 and its appendix proof)][moeinizade2019optimizing] (not read; unverified). -/
noncomputable def chainProb (P : ℕ+) (k : ℕ) (r : Fin n → Set.Icc (0 : ℝ) (1 / 2))
    (o : Fin (n + 1) → Origin P) : ℝ :=
  1 / (2 * (2 * ((P : ℕ) : ℝ))) *
    ∏ l : Fin n, transitionProb P (r l) (breakProb P k (r l)) (o l.castSucc) (o l.succ)

private lemma breakProb_mem (P : ℕ+) (k : ℕ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) (1 / 2)) :
    0 ≤ breakProb P k r ∧ breakProb P k r ≤ 1 := by
  obtain ⟨hr0, hr1⟩ := hr
  have hP : (1 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.pos
  have hq0 : 0 ≤ 1 - r := by linarith
  have hq1 : 1 - r ≤ 1 := by linarith
  have hp0 : 0 ≤ (1 - r) ^ k := pow_nonneg hq0 k
  have hp1 : (1 - r) ^ k ≤ 1 := pow_le_one₀ hq0 hq1
  have hf0 : 0 ≤ (2 * ((P : ℕ) : ℝ) - 2) / (2 * ((P : ℕ) : ℝ)) :=
    div_nonneg (by linarith) (by linarith)
  have hf1 : (2 * ((P : ℕ) : ℝ) - 2) / (2 * ((P : ℕ) : ℝ)) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  unfold breakProb
  constructor
  · exact mul_nonneg hf0 (by linarith)
  · calc (2 * ((P : ℕ) : ℝ) - 2) / (2 * ((P : ℕ) : ℝ)) * (1 - (1 - r) ^ k) ≤ 1 * 1 :=
          mul_le_mul hf1 (by linarith) (by linarith) zero_le_one
      _ = 1 := one_mul 1

/-- **The rows of the look-ahead chain sum to one.** Let $P \ge 1$ be the number of mated pairs, let
$r \in [0, 1/2]$ be the recombination frequency between two adjacent loci, let
$k = T - t - 2 \ge 0$, and let $R$ be the probability that the founder pair changes. The transition
probabilities of the look-ahead chain out of every founder origin are nonnegative and sum to one:

$$(1 - R)\big[(1 - r)^2 + r(1 - r) + r\big] + R = 1.$$

Source: as stated on the repository page
[Look-ahead gamete distribution under recurrent paired mating](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/quantitative-genetics/look-ahead-selection-in-genomic-breeding/look-ahead-gamete-distribution-under-recurrent-paired-mating.md),
which credits [S. Moeinizade, G. Hu, L. Wang and P. S. Schnable, *Optimizing selection and mating in
genomic selection with a look-ahead approach: an operations research framework* (Methods
("Look-ahead selection"), Eqs. (7)–(13), Theorem 1 and its appendix
proof)][moeinizade2019optimizing] (not read; unverified). -/
theorem transitionProb_row (P : ℕ+) (k : ℕ) (r : Set.Icc (0 : ℝ) (1 / 2)) (a : Origin P) :
    (∀ b, 0 ≤ transitionProb P r (breakProb P k r) a b) ∧
      ∑ b, transitionProb P r (breakProb P k r) a b = 1 := by
  obtain ⟨i, h⟩ := a
  have hP : (1 : ℝ) ≤ (P : ℕ) := by exact_mod_cast P.pos
  obtain ⟨hR0, hR1⟩ := breakProb_mem P k r.2
  set R := breakProb P k r with hRdef
  obtain ⟨hr0, hr1⟩ := r.2
  refine ⟨fun b => ?_, ?_⟩
  · unfold transitionProb
    split_ifs
    · exact mul_nonneg (sq_nonneg _) (by linarith)
    · exact mul_nonneg (mul_nonneg hr0 (by linarith)) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
    · exact div_nonneg hR0 (by linarith)
  · have hSR : (2 * ((P : ℕ) : ℝ) - 2) * (R / (2 * ((P : ℕ) : ℝ) - 2)) = R := by
      rcases eq_or_lt_of_le hP with h2 | h2
      · have hR : R = 0 := by simp [hRdef, breakProb, ← h2]
        rw [hR]
        simp
      · have : 2 * ((P : ℕ) : ℝ) - 2 ≠ 0 := by linarith
        field_simp
    set m : Fin (2 * (P : ℕ)) := ⟨(i : ℕ) + 1 - 2 * ((i : ℕ) % 2), by have := i.isLt; omega⟩
      with hm
    have hinner : ∀ i' : Fin (2 * (P : ℕ)), ∑ h' : Fin 2, transitionProb P r R (i, h) (i', h') =
        R / (2 * ((P : ℕ) : ℝ) - 2) +
          ((if i' = i then (1 - r) * (1 - R) - R / (2 * ((P : ℕ) : ℝ) - 2) else 0) +
            (if i' = m then r * (1 - R) - R / (2 * ((P : ℕ) : ℝ) - 2) else 0)) := by
      intro i'
      unfold transitionProb
      by_cases h1 : i' = i
      · subst h1
        have hne : i' ≠ m := by
          intro hc
          have := congrArg Fin.val hc
          simp only [hm] at this
          omega
        simp only [ite_true, hne, ite_false, add_zero, Fin.sum_univ_two]
        fin_cases h <;> simp <;> ring
      · have hne : i ≠ i' := fun hc => h1 hc.symm
        by_cases h2 : i' = m
        · have hpair : (i : ℕ) / 2 = (i' : ℕ) / 2 := by
            rw [h2, hm]
            simp only
            omega
          have h2' : (i' = m) ↔ True := iff_true_intro h2
          simp only [hne, h1, h2', hpair, ite_true, ite_false, zero_add, Fin.sum_univ_two]
          ring
        · have hpair : ¬(i : ℕ) / 2 = (i' : ℕ) / 2 := by
            intro hc
            apply h2
            apply Fin.ext
            have h1' : (i' : ℕ) ≠ i := fun hc' => h1 (Fin.ext hc')
            simp only [hm]
            omega
          simp only [hne, h1, h2, hpair, ite_false, add_zero, Fin.sum_univ_two]
          rw [← add_div, ← two_mul, mul_div_mul_left _ _ two_ne_zero]
    rw [Fintype.sum_prod_type]
    rw [sum_congr rfl fun i' _ => hinner i', sum_add_distrib, sum_add_distrib, sum_const,
      card_univ, Fintype.card_fin, sum_ite_eq', sum_ite_eq']
    simp only [mem_univ, ite_true, nsmul_eq_mul]
    push_cast
    linear_combination hSR

-- Summing a product of row-stochastic kernels along a sequence of length $n + 1$.
private lemma sum_prod_kernel {α : Type*} [Fintype α] :
    ∀ (n : ℕ) (K : Fin n → α → α → ℝ), (∀ l a, ∑ b, K l a b = 1) → ∀ f : α → ℝ,
      ∑ o : Fin (n + 1) → α, f (o 0) * ∏ l : Fin n, K l (o l.castSucc) (o l.succ) = ∑ a, f a
  | 0, K, _, f => by
    rw [← (Equiv.funUnique (Fin 1) α).symm.sum_comp]
    simp
  | n + 1, K, hK, f => by
    rw [← (Fin.consEquiv fun _ => α).sum_comp, Fintype.sum_prod_type]
    refine sum_congr rfl fun a _ => ?_
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ, Fin.castSucc_zero,
      Fin.cons_succ, ← Fin.succ_castSucc]
    have h := sum_prod_kernel n (fun l => K l.succ) (fun l => hK l.succ) (fun b => K 0 a b)
    calc ∑ o : Fin (n + 1) → α,
          f a * (K 0 a (o 0) * ∏ l : Fin n, K l.succ (o l.castSucc) (o l.succ))
        = f a * ∑ o : Fin (n + 1) → α,
            K 0 a (o 0) * ∏ l : Fin n, K l.succ (o l.castSucc) (o l.succ) := by
          rw [mul_sum]
      _ = f a := by rw [h, hK 0 a, mul_one]

theorem chainProb_sum (P : ℕ+) (k : ℕ) (r : Fin n → Set.Icc (0 : ℝ) (1 / 2)) :
    ∑ o, chainProb P k r o = 1 := by
  have h := sum_prod_kernel n (fun l => transitionProb P (r l) (breakProb P k (r l)))
    (fun l a => (transitionProb_row P k (r l) a).2) (fun _ => 1 / (2 * (2 * ((P : ℕ) : ℝ))))
  unfold chainProb
  rw [h, sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul]
  have hP : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.pos
  push_cast
  field_simp

/-- **The appendix recursion gives the exponent $T - t - 2$.** Let $S = 2P$ founders be mated in
$P \ge 1$ pairs and let $r$ be the recombination frequency between two adjacent loci. If
$R^{(2)} = 0$ after the first two meioses and

$$1 - R^{(i+1)} = \big(1 - R^{(i)}\big)(1 - r) + \frac{2r}{S}, \qquad i \ge 2,$$

then $R^{(i)} = \frac{S-2}{S}\big[1 - (1 - r)^{i-2}\big]$ for every $i \ge 2$, so at $i = T - t$ the
exponent is $T - t - 2$.

Source: as stated on the repository page
[Look-ahead gamete distribution under recurrent paired mating](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/quantitative-genetics/look-ahead-selection-in-genomic-breeding/look-ahead-gamete-distribution-under-recurrent-paired-mating.md),
which corrects the exponent $T - t$ of the source to $T - t - 2$, and credits [S. Moeinizade, G. Hu,
L. Wang and P. S. Schnable, *Optimizing selection and mating in genomic selection with a look-ahead
approach: an operations research framework* (Methods ("Look-ahead selection"), Eqs. (7)–(13),
Theorem 1 and its appendix proof)][moeinizade2019optimizing] (not read; unverified). -/
theorem appendix_recursion (P : ℕ+) (r : ℝ) (R : ℕ → ℝ) (h2 : R 2 = 0)
    (hrec : ∀ i, 2 ≤ i → 1 - R (i + 1) = (1 - R i) * (1 - r) + 2 * r / (2 * ((P : ℕ) : ℝ))) :
    ∀ i, 2 ≤ i → R i = breakProb P (i - 2) r := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => simp [h2, breakProb]
  | succ i hi ih =>
    have hP : ((P : ℕ) : ℝ) ≠ 0 := by exact_mod_cast P.pos.ne'
    have hR : R (i + 1) = 1 - (1 - R i) * (1 - r) - 2 * r / (2 * ((P : ℕ) : ℝ)) := by
      linarith [hrec i hi]
    rw [hR, ih, show i + 1 - 2 = i - 2 + 1 by omega]
    unfold breakProb
    field_simp
    ring

/-- **Exponent $T - t$ at $T - t = 2$.** For at least two mated pairs, so $S = 2P \ge 4$ founders,
and a recombination frequency $r \in (0, 1/2]$, the exponent $T - t$ in place of $T - t - 2$ would
give, at $T - t = 2$, the positive probability

$$\frac{S-2}{S}\big[1 - (1 - r)^2\big] > 0$$

that the founder pair changes, although the gamete then comes straight from a progeny of the mated
pair. The hypotheses of at least two pairs and $r > 0$ are ours.

Source: as stated on the repository page
[Look-ahead gamete distribution under recurrent paired mating](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/quantitative-genetics/look-ahead-selection-in-genomic-breeding/look-ahead-gamete-distribution-under-recurrent-paired-mating.md),
which corrects the exponent $T - t$ of the source to $T - t - 2$, and credits [S. Moeinizade, G. Hu,
L. Wang and P. S. Schnable, *Optimizing selection and mating in genomic selection with a look-ahead
approach: an operations research framework* (Methods ("Look-ahead selection"), Eqs. (7)–(13),
Theorem 1 and its appendix proof)][moeinizade2019optimizing] (not read; unverified). -/
theorem breakProb_two_pos (P : ℕ+) (hP : 2 ≤ (P : ℕ)) (r : Set.Icc (0 : ℝ) (1 / 2))
    (hr0 : 0 < (r : ℝ)) : 0 < breakProb P 2 r := by
  have hr1 := r.2.2
  have hP' : (2 : ℝ) ≤ (P : ℕ) := by exact_mod_cast hP
  unfold breakProb
  apply mul_pos (div_pos (by linarith) (by linarith))
  nlinarith

/-! ### The exact law when $T - t = 2$ -/

-- When $T - t = 2$ the gamete is produced by three meioses: the meioses of founders $2j$ and
-- $2j + 1$ that form the progeny of pair $j$, and the progeny's own meiosis. Each is recorded by
-- its first haplotype and its switches between adjacent loci.

/-- **A meiosis along the loci.** A meiosis over $L = n + 1$ ordered loci is recorded by the
parental haplotype $x \in \{0, 1\}$ it reads at the first locus and its switches
$s_0, \dots, s_{n-1} \in \{0, 1\}$, where $s_l = 1$ when it changes parental haplotype between loci
$l$ and $l + 1$; at locus $l$ it reads the parental haplotype $x + s_0 + \dots + s_{l-1}$ modulo
$2$. This encoding of a meiosis is introduced here.

Source: as defined on the repository page
[Look-ahead gamete distribution under recurrent paired mating](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/quantitative-genetics/look-ahead-selection-in-genomic-breeding/look-ahead-gamete-distribution-under-recurrent-paired-mating.md),
which credits [S. Moeinizade, G. Hu, L. Wang and P. S. Schnable, *Optimizing selection and mating in
genomic selection with a look-ahead approach: an operations research framework* (Methods
("Look-ahead selection"), Eqs. (7)–(13), Theorem 1 and its appendix
proof)][moeinizade2019optimizing] (not read; unverified). -/
abbrev Meiosis (n : ℕ) := Fin 2 × (Fin n → Fin 2)

-- The parental haplotype read at locus $l$: the first haplotype plus the earlier switches,
-- modulo $2$.
private def Meiosis.haplotype (μ : Meiosis n) (l : Fin (n + 1)) : Fin 2 :=
  μ.1 + ∑ k ∈ univ.filter (fun k : Fin n => k.castSucc < l), μ.2 k

/-- **Law of a meiosis under Haldane-type recombination.** Under Haldane-type independent
recombination between adjacent loci with recombination frequencies $r_l \in [0, 1/2]$, a meiosis
starts on either parental haplotype with probability $1/2$ and switches between loci $l$ and $l + 1$
independently with probability $r_l$, so the meiosis with first haplotype $x$ and switches $s$ has
probability

$$\frac12 \prod_{l=0}^{n-1} r_l^{s_l} (1 - r_l)^{1 - s_l}.$$

Source: as defined on the repository page
[Look-ahead gamete distribution under recurrent paired mating](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/quantitative-genetics/look-ahead-selection-in-genomic-breeding/look-ahead-gamete-distribution-under-recurrent-paired-mating.md),
which credits [S. Moeinizade, G. Hu, L. Wang and P. S. Schnable, *Optimizing selection and mating in
genomic selection with a look-ahead approach: an operations research framework* (Methods
("Look-ahead selection"), Eqs. (7)–(13), Theorem 1 and its appendix
proof)][moeinizade2019optimizing] (not read; unverified). -/
noncomputable def meiosisProb (r : Fin n → Set.Icc (0 : ℝ) (1 / 2)) (μ : Meiosis n) : ℝ :=
  1 / 2 * ∏ k, if μ.2 k = 1 then (r k : ℝ) else 1 - r k

-- The meiosis of founder $2j + c$ among the two parental meioses.
private def parent (c : Fin 2) (μ₀ μ₁ : Meiosis n) : Meiosis n := if c = 0 then μ₀ else μ₁

private lemma parent_zero (μ₀ μ₁ : Meiosis n) : parent 0 μ₀ μ₁ = μ₀ := rfl

private lemma parent_one (μ₀ μ₁ : Meiosis n) : parent 1 μ₀ μ₁ = μ₁ := rfl

-- The founder origin at locus $l$ of the gamete of pair $j$, from the progeny's meiosis and the
-- meioses of founders $2j$ and $2j + 1$.
private def exactOrigin (P : ℕ+) (j : Fin (P : ℕ)) (μ μ₀ μ₁ : Meiosis n) (l : Fin (n + 1)) :
    Origin P :=
  (⟨2 * (j : ℕ) + (μ.haplotype l : ℕ), by have := j.isLt; have := (μ.haplotype l).isLt; omega⟩,
    (parent (μ.haplotype l) μ₀ μ₁).haplotype l)

/-- **Exact law of the founder origins when $T - t = 2$.** Let $S = 2P$ founders be mated in
$P \ge 1$ pairs. When $T - t = 2$, the gamete comes from the meiosis of the progeny of a mated pair
$j$, whose two haplotypes come from meioses of founders $2j$ and $2j + 1$. If at locus $l$ the
progeny's meiosis reads the haplotype that came from founder $2j + c_l$, $c_l \in \{0, 1\}$, and the
meiosis of founder $2j + c_l$ reads its haplotype $h_l$ there, then the allele at locus $l$ traces
back to the founder origin $(2j + c_l, h_l)$. The probability of an event $E$ for the sequence of
founder origins averages over a uniformly random pair $j$ among the $P$ pairs and over the three
meioses, independent and each with the law of a meiosis. The definition covers every number
$P \ge 1$ of pairs, a single pair included. The uniform choice of the pair is introduced here.

Source: as defined on the repository page
[Look-ahead gamete distribution under recurrent paired mating](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/quantitative-genetics/look-ahead-selection-in-genomic-breeding/look-ahead-gamete-distribution-under-recurrent-paired-mating.md),
which credits [S. Moeinizade, G. Hu, L. Wang and P. S. Schnable, *Optimizing selection and mating in
genomic selection with a look-ahead approach: an operations research framework* (Methods
("Look-ahead selection"), Eqs. (7)–(13), Theorem 1 and its appendix
proof)][moeinizade2019optimizing] (not read; unverified). -/
noncomputable def exactProb (P : ℕ+) (r : Fin n → Set.Icc (0 : ℝ) (1 / 2))
    (E : (Fin (n + 1) → Origin P) → Prop) [DecidablePred E] : ℝ :=
  ∑ j : Fin (P : ℕ), ∑ μ : Meiosis n, ∑ μ₀ : Meiosis n, ∑ μ₁ : Meiosis n,
    (((P : ℕ) : ℝ))⁻¹ * meiosisProb r μ * meiosisProb r μ₀ * meiosisProb r μ₁ *
      if E (exactOrigin P j μ μ₀ μ₁) then 1 else 0

private lemma haplotype_zero (μ : Meiosis n) : μ.haplotype 0 = μ.1 := by
  simp [Meiosis.haplotype]

private lemma haplotype_succ (μ : Meiosis n) (l : Fin n) :
    μ.haplotype l.succ = μ.haplotype l.castSucc + μ.2 l := by
  unfold Meiosis.haplotype
  have hset : univ.filter (fun k : Fin n => k.castSucc < l.succ) =
      insert l (univ.filter (fun k : Fin n => k.castSucc < l.castSucc)) := by
    ext k
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.lt_def,
      Fin.val_castSucc, Fin.val_succ, Fin.ext_iff]
    omega
  have hl : l ∉ univ.filter (fun k : Fin n => k.castSucc < l.castSucc) := by simp
  rw [hset, sum_insert hl]
  abel

private lemma sum_weight_mul (r : Fin n → Set.Icc (0 : ℝ) (1 / 2)) (l : Fin n) (F : Fin 2 → ℝ) :
    ∑ s : Fin n → Fin 2, (∏ k, if s k = 1 then (r k : ℝ) else 1 - r k) * F (s l) =
      (1 - r l) * F 0 + r l * F 1 := by
  set w : Fin n → Fin 2 → ℝ := fun k x => if x = 1 then (r k : ℝ) else 1 - r k with hw
  have hrow : ∀ k, ∑ x, w k x = 1 := fun k => by simp [hw, Fin.sum_univ_two]
  set g : Fin n → Fin 2 → ℝ := fun k x => w k x * if k = l then F x else 1 with hg
  have hprod : ∀ s : Fin n → Fin 2, (∏ k, w k (s k)) * F (s l) = ∏ k, g k (s k) := by
    intro s
    simp only [hg, prod_mul_distrib, prod_ite_eq', mem_univ, ite_true]
  calc ∑ s : Fin n → Fin 2, (∏ k, if s k = 1 then (r k : ℝ) else 1 - r k) * F (s l)
      = ∑ s : Fin n → Fin 2, ∏ k, g k (s k) := sum_congr rfl fun s _ => hprod s
    _ = ∏ k, ∑ x, g k x := (Fintype.prod_sum g).symm
    _ = ∏ k, if k = l then (1 - r l) * F 0 + r l * F 1 else 1 := by
        refine prod_congr rfl fun k _ => ?_
        by_cases hk : k = l
        · subst hk; simp [hg, hw, Fin.sum_univ_two]
        · simp only [hg, hk, ite_false, mul_one]; exact hrow k
    _ = (1 - r l) * F 0 + r l * F 1 := by simp

private lemma sum_weight (r : Fin n → Set.Icc (0 : ℝ) (1 / 2)) :
    ∑ s : Fin n → Fin 2, (∏ k, if s k = 1 then (r k : ℝ) else 1 - r k) = 1 := by
  set w : Fin n → Fin 2 → ℝ := fun k x => if x = 1 then (r k : ℝ) else 1 - r k with hw
  calc ∑ s : Fin n → Fin 2, (∏ k, if s k = 1 then (r k : ℝ) else 1 - r k)
      = ∑ s : Fin n → Fin 2, ∏ k, w k (s k) := rfl
    _ = ∏ k, ∑ x, w k x := (Fintype.prod_sum w).symm
    _ = 1 := prod_eq_one fun k _ => by simp [hw, Fin.sum_univ_two]

-- The parental haplotype read at one locus is uniform.
private lemma sum_meiosis_one (r : Fin n → Set.Icc (0 : ℝ) (1 / 2)) (l : Fin (n + 1))
    (F : Fin 2 → ℝ) : ∑ μ : Meiosis n, meiosisProb r μ * F (μ.haplotype l) = (F 0 + F 1) / 2 := by
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [meiosisProb, Meiosis.haplotype]
  calc ∑ s : Fin n → Fin 2, ∑ x : Fin 2, 1 / 2 * (∏ k, if s k = 1 then (r k : ℝ) else 1 - r k) *
        F (x + ∑ k ∈ univ.filter (fun k : Fin n => k.castSucc < l), s k)
      = ∑ s : Fin n → Fin 2, 1 / 2 * (∏ k, if s k = 1 then (r k : ℝ) else 1 - r k) *
          (F 0 + F 1) := by
        refine sum_congr rfl fun s _ => ?_
        have h := Equiv.sum_comp
          (Equiv.addRight (∑ k ∈ univ.filter (fun k : Fin n => k.castSucc < l), s k)) F
        simp only [Equiv.coe_addRight] at h
        rw [← mul_sum, h, Fin.sum_univ_two]
    _ = (F 0 + F 1) / 2 := by
        rw [← sum_mul, ← mul_sum, sum_weight]; ring

-- At two adjacent loci the meiosis stays with probability $1 - r_l$ and switches with
-- probability $r_l$.
private lemma sum_meiosis_two (r : Fin n → Set.Icc (0 : ℝ) (1 / 2)) (l : Fin n)
    (F : Fin 2 → Fin 2 → ℝ) :
    ∑ μ : Meiosis n, meiosisProb r μ * F (μ.haplotype l.castSucc) (μ.haplotype l.succ) =
      ((1 - r l) * (F 0 0 + F 1 1) + r l * (F 0 1 + F 1 0)) / 2 := by
  simp only [haplotype_succ]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  simp only [meiosisProb, Meiosis.haplotype]
  calc ∑ s : Fin n → Fin 2, ∑ x : Fin 2, 1 / 2 * (∏ k, if s k = 1 then (r k : ℝ) else 1 - r k) *
        F (x + ∑ k ∈ univ.filter (fun k : Fin n => k.castSucc < l.castSucc), s k)
          (x + ∑ k ∈ univ.filter (fun k : Fin n => k.castSucc < l.castSucc), s k + s l)
      = ∑ s : Fin n → Fin 2, 1 / 2 * ((∏ k, if s k = 1 then (r k : ℝ) else 1 - r k) *
          (fun e : Fin 2 => F 0 (0 + e) + F 1 (1 + e)) (s l)) := by
        refine sum_congr rfl fun s _ => ?_
        rw [← mul_sum]
        have h := Equiv.sum_comp
          (Equiv.addRight (∑ k ∈ univ.filter (fun k : Fin n => k.castSucc < l.castSucc), s k))
          (fun y => F y (y + s l))
        simp only [Equiv.coe_addRight] at h
        rw [h, Fin.sum_univ_two]
        ring
    _ = ((1 - r l) * (F 0 0 + F 1 1) + r l * (F 0 1 + F 1 0)) / 2 := by
        rw [← mul_sum, sum_weight_mul r l (fun e : Fin 2 => F 0 (0 + e) + F 1 (1 + e))]
        have h11 : (1 : Fin 2) + 1 = 0 := rfl
        simp only [zero_add, add_zero, h11]
        ring

private lemma sum_meiosis (r : Fin n → Set.Icc (0 : ℝ) (1 / 2)) :
    ∑ μ : Meiosis n, meiosisProb r μ = 1 := by
  have := sum_meiosis_one r 0 (fun _ => 1)
  simp only [mul_one] at this
  rw [this]; norm_num

private lemma meiosis_one_ind (r : Fin n → Set.Icc (0 : ℝ) (1 / 2)) (l : Fin (n + 1)) (h : Fin 2) :
    ∑ μ : Meiosis n, meiosisProb r μ * (if μ.haplotype l = h then 1 else 0) = 1 / 2 := by
  rw [sum_meiosis_one r l (fun y => if y = h then 1 else 0)]
  fin_cases h <;> simp

private lemma meiosis_two_ind (r : Fin n → Set.Icc (0 : ℝ) (1 / 2)) (l : Fin n) (h h' : Fin 2) :
    ∑ μ : Meiosis n, meiosisProb r μ *
        (if μ.haplotype l.castSucc = h ∧ μ.haplotype l.succ = h' then 1 else 0) =
      (if h = h' then 1 - (r l : ℝ) else r l) / 2 := by
  rw [sum_meiosis_two r l (fun y z => if y = h ∧ z = h' then 1 else 0)]
  fin_cases h <;> fin_cases h' <;> simp

private lemma sum_parents (r : Fin n → Set.Icc (0 : ℝ) (1 / 2)) (e : Fin 2) (F : Meiosis n → ℝ) :
    ∑ μ₀ : Meiosis n, ∑ μ₁ : Meiosis n, meiosisProb r μ₀ * meiosisProb r μ₁ * F (parent e μ₀ μ₁) =
      ∑ μ : Meiosis n, meiosisProb r μ * F μ := by
  fin_cases e
  · simp only [Fin.zero_eta, parent_zero]
    refine sum_congr rfl fun μ₀ _ => ?_
    rw [← sum_mul, ← mul_sum, sum_meiosis, mul_one]
  · simp only [Fin.mk_one, parent_one]
    rw [Finset.sum_comm]
    refine sum_congr rfl fun μ₁ _ => ?_
    rw [← sum_mul, ← sum_mul, sum_meiosis, one_mul]

private lemma sum_two_indep (r : Fin n → Set.Icc (0 : ℝ) (1 / 2)) (F G : Meiosis n → ℝ) :
    ∑ μ₀ : Meiosis n, ∑ μ₁ : Meiosis n, meiosisProb r μ₀ * meiosisProb r μ₁ * (F μ₀ * G μ₁) =
      (∑ μ, meiosisProb r μ * F μ) * (∑ μ, meiosisProb r μ * G μ) := by
  rw [sum_mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

private lemma sum_parents_pair (r : Fin n → Set.Icc (0 : ℝ) (1 / 2)) (l : Fin n)
    (e e' h h' : Fin 2) :
    ∑ μ₀ : Meiosis n, ∑ μ₁ : Meiosis n, meiosisProb r μ₀ * meiosisProb r μ₁ *
        (if (parent e μ₀ μ₁).haplotype l.castSucc = h ∧
          (parent e' μ₀ μ₁).haplotype l.succ = h' then 1 else 0) =
      if e = e' then (if h = h' then 1 - (r l : ℝ) else r l) / 2 else 1 / 4 := by
  by_cases hee : e = e'
  · subst hee
    rw [ite_eq_left rfl, sum_parents r e
      (fun μ => if μ.haplotype l.castSucc = h ∧ μ.haplotype l.succ = h' then 1 else 0)]
    exact meiosis_two_ind r l h h'
  · rw [ite_eq_right hee]
    fin_cases e <;> fin_cases e'
    · exact absurd rfl hee
    · change ∑ μ₀ : Meiosis n, ∑ μ₁ : Meiosis n, meiosisProb r μ₀ * meiosisProb r μ₁ *
          (if μ₀.haplotype l.castSucc = h ∧ μ₁.haplotype l.succ = h' then 1 else 0) = 1 / 4
      calc _ = ∑ μ₀ : Meiosis n, ∑ μ₁ : Meiosis n, meiosisProb r μ₀ * meiosisProb r μ₁ *
            ((if μ₀.haplotype l.castSucc = h then 1 else 0) *
              (if μ₁.haplotype l.succ = h' then 1 else 0)) := by
            simp_rw [ite_zero_mul_ite_zero, mul_one]
        _ = (∑ μ, meiosisProb r μ * (if μ.haplotype l.castSucc = h then 1 else 0)) *
              (∑ μ, meiosisProb r μ * (if μ.haplotype l.succ = h' then 1 else 0)) :=
            sum_two_indep r (fun μ => if μ.haplotype l.castSucc = h then 1 else 0)
              (fun μ => if μ.haplotype l.succ = h' then 1 else 0)
        _ = 1 / 4 := by rw [meiosis_one_ind, meiosis_one_ind]; norm_num
    · change ∑ μ₀ : Meiosis n, ∑ μ₁ : Meiosis n, meiosisProb r μ₀ * meiosisProb r μ₁ *
          (if μ₁.haplotype l.castSucc = h ∧ μ₀.haplotype l.succ = h' then 1 else 0) = 1 / 4
      calc _ = ∑ μ₀ : Meiosis n, ∑ μ₁ : Meiosis n, meiosisProb r μ₀ * meiosisProb r μ₁ *
            ((if μ₀.haplotype l.succ = h' then 1 else 0) *
              (if μ₁.haplotype l.castSucc = h then 1 else 0)) := by
            refine sum_congr rfl fun μ₀ _ => sum_congr rfl fun μ₁ _ => ?_
            rw [ite_zero_mul_ite_zero, mul_one]
            simp only [and_comm]
        _ = (∑ μ, meiosisProb r μ * (if μ.haplotype l.succ = h' then 1 else 0)) *
              (∑ μ, meiosisProb r μ * (if μ.haplotype l.castSucc = h then 1 else 0)) :=
            sum_two_indep r (fun μ => if μ.haplotype l.succ = h' then 1 else 0)
              (fun μ => if μ.haplotype l.castSucc = h then 1 else 0)
        _ = 1 / 4 := by rw [meiosis_one_ind, meiosis_one_ind]; norm_num
    · exact absurd rfl hee

private lemma half_lt {P : ℕ+} (i : Fin (2 * (P : ℕ))) : (i : ℕ) / 2 < P := by
  have := i.isLt
  omega

private lemma exactOrigin_eq_iff {P : ℕ+} (j : Fin (P : ℕ)) (μ μ₀ μ₁ : Meiosis n)
    (l : Fin (n + 1)) (a : Origin P) :
    exactOrigin P j μ μ₀ μ₁ l = a ↔
      2 * (j : ℕ) + (μ.haplotype l : ℕ) = a.1 ∧
        (parent (μ.haplotype l) μ₀ μ₁).haplotype l = a.2 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h1, h2⟩
    exact Prod.ext (Fin.ext h1) h2

private lemma founder_eq_iff {P : ℕ+} (i : Fin (2 * (P : ℕ))) (c : Fin 2) :
    2 * ((i : ℕ) / 2) + (c : ℕ) = i ↔ c = ⟨(i : ℕ) % 2, Nat.mod_lt _ two_pos⟩ := by
  rw [Fin.ext_iff]
  have := c.isLt
  simp only
  omega

-- An event that fixes the founder at one locus fixes the pair.
private lemma exactProb_eq_single {P : ℕ+} (r : Fin n → Set.Icc (0 : ℝ) (1 / 2))
    (E : (Fin (n + 1) → Origin P) → Prop) [DecidablePred E] (l : Fin (n + 1))
    (i : Fin (2 * (P : ℕ))) (hE : ∀ o, E o → (o l).1 = i) :
    exactProb P r E = (((P : ℕ) : ℝ))⁻¹ * ∑ μ : Meiosis n, ∑ μ₀ : Meiosis n, ∑ μ₁ : Meiosis n,
      meiosisProb r μ * meiosisProb r μ₀ * meiosisProb r μ₁ *
        if E (exactOrigin P ⟨(i : ℕ) / 2, half_lt i⟩ μ μ₀ μ₁) then 1 else 0 := by
  unfold exactProb
  rw [sum_eq_single ⟨(i : ℕ) / 2, half_lt i⟩]
  · simp only [mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  · intro j _ hj
    refine sum_eq_zero fun μ _ => sum_eq_zero fun μ₀ _ => sum_eq_zero fun μ₁ _ => ?_
    rw [ite_eq_right (fun hEo => ?_), mul_zero]
    have h1 := ((exactOrigin_eq_iff j μ μ₀ μ₁ l _).1 rfl).1
    rw [hE _ hEo] at h1
    have := (μ.haplotype l).isLt
    exact hj (Fin.ext (by simp only; omega))
  · intro h
    exact absurd (mem_univ _) h

private lemma sum_three (r : Fin n → Set.Icc (0 : ℝ) (1 / 2)) (F : Meiosis n → ℝ)
    (G : Meiosis n → Meiosis n → ℝ) :
    ∑ μ : Meiosis n, ∑ μ₀ : Meiosis n, ∑ μ₁ : Meiosis n,
        meiosisProb r μ * meiosisProb r μ₀ * meiosisProb r μ₁ * (F μ * G μ₀ μ₁) =
      (∑ μ, meiosisProb r μ * F μ) *
        ∑ μ₀ : Meiosis n, ∑ μ₁ : Meiosis n, meiosisProb r μ₀ * meiosisProb r μ₁ * G μ₀ μ₁ := by
  rw [sum_mul]
  refine sum_congr rfl fun μ _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun μ₀ _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun μ₁ _ => by ring

/-- **Uniform founder origin when $T - t = 2$.** Let $S = 2P$ founders be mated in $P \ge 1$ pairs.
When $T - t = 2$, the allele at each locus of the gamete traces back to each of the $2S$ founder
origins with probability $1/(2S)$, the initial law of the look-ahead chain.

Source: derived here from the repository page
[Look-ahead gamete distribution under recurrent paired mating](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/quantitative-genetics/look-ahead-selection-in-genomic-breeding/look-ahead-gamete-distribution-under-recurrent-paired-mating.md),
which credits [S. Moeinizade, G. Hu, L. Wang and P. S. Schnable, *Optimizing selection and mating in
genomic selection with a look-ahead approach: an operations research framework* (Methods
("Look-ahead selection"), Eqs. (7)–(13), Theorem 1 and its appendix
proof)][moeinizade2019optimizing] (not read; unverified). -/
theorem exactProb_origin (P : ℕ+) (r : Fin n → Set.Icc (0 : ℝ) (1 / 2))
    (l : Fin (n + 1)) (a : Origin P) :
    exactProb P r (fun o => o l = a) = 1 / (2 * (2 * ((P : ℕ) : ℝ))) := by
  rw [exactProb_eq_single r _ l a.1 (fun o ho => by rw [ho])]
  set e : Fin 2 := ⟨(a.1 : ℕ) % 2, Nat.mod_lt _ two_pos⟩ with he
  have hind : ∀ μ μ₀ μ₁ : Meiosis n,
      (if exactOrigin P ⟨(a.1 : ℕ) / 2, half_lt a.1⟩ μ μ₀ μ₁ l = a then (1 : ℝ) else 0) =
        (if μ.haplotype l = e then 1 else 0) *
          (if (parent e μ₀ μ₁).haplotype l = a.2 then 1 else 0) := by
    intro μ μ₀ μ₁
    rw [ite_zero_mul_ite_zero, mul_one]
    refine if_congr ?_ rfl rfl
    rw [exactOrigin_eq_iff]
    simp only [founder_eq_iff]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [he, ← h1]; exact h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by rw [h1]; exact h2⟩
  simp_rw [hind]
  rw [sum_three, meiosis_one_ind,
    sum_parents r e (fun μ => if μ.haplotype l = a.2 then 1 else 0), meiosis_one_ind]
  have hP : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.pos
  field_simp

/-- **Exact two-locus conditionals when $T - t = 2$.** Let $S = 2P$ founders be mated in $P \ge 1$
pairs. When $T - t = 2$ (so $R_l = 0$), the conditional probability that the allele at locus $l + 1$
of the gamete traces back to the founder origin $b$, given that the allele at locus $l$ traces back
to $a$, is the transition probability of the look-ahead chain from $a$ to $b$.

Source: as stated on the repository page
[Look-ahead gamete distribution under recurrent paired mating](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/quantitative-genetics/look-ahead-selection-in-genomic-breeding/look-ahead-gamete-distribution-under-recurrent-paired-mating.md),
which credits [S. Moeinizade, G. Hu, L. Wang and P. S. Schnable, *Optimizing selection and mating in
genomic selection with a look-ahead approach: an operations research framework* (Methods
("Look-ahead selection"), Eqs. (7)–(13), Theorem 1 and its appendix
proof)][moeinizade2019optimizing] (not read; unverified). -/
theorem exactProb_transition (P : ℕ+) (r : Fin n → Set.Icc (0 : ℝ) (1 / 2))
    (l : Fin n) (a b : Origin P) :
    exactProb P r (fun o => o l.castSucc = a ∧ o l.succ = b) /
        exactProb P r (fun o => o l.castSucc = a) =
      transitionProb P (r l) (breakProb P 0 (r l)) a b := by
  have hP : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.pos
  rw [exactProb_origin P r l.castSucc a,
    exactProb_eq_single r _ l.castSucc a.1 (fun o ho => by rw [ho.1])]
  have hR : breakProb P 0 (r l) = 0 := by simp [breakProb]
  rw [hR]
  set e : Fin 2 := ⟨(a.1 : ℕ) % 2, Nat.mod_lt _ two_pos⟩ with he
  set e' : Fin 2 := ⟨(b.1 : ℕ) % 2, Nat.mod_lt _ two_pos⟩ with he'
  by_cases hp : (b.1 : ℕ) / 2 = (a.1 : ℕ) / 2
  · have hind : ∀ μ μ₀ μ₁ : Meiosis n,
        (if exactOrigin P ⟨(a.1 : ℕ) / 2, half_lt a.1⟩ μ μ₀ μ₁ l.castSucc = a ∧
            exactOrigin P ⟨(a.1 : ℕ) / 2, half_lt a.1⟩ μ μ₀ μ₁ l.succ = b
          then (1 : ℝ) else 0) =
          (if μ.haplotype l.castSucc = e ∧ μ.haplotype l.succ = e' then 1 else 0) *
            (if (parent e μ₀ μ₁).haplotype l.castSucc = a.2 ∧
              (parent e' μ₀ μ₁).haplotype l.succ = b.2 then 1 else 0) := by
      intro μ μ₀ μ₁
      rw [ite_zero_mul_ite_zero, mul_one]
      refine if_congr ?_ rfl rfl
      rw [exactOrigin_eq_iff, exactOrigin_eq_iff]
      simp only
      rw [founder_eq_iff, ← hp, founder_eq_iff]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨h1, h3⟩, by rw [he, ← h1]; exact h2, by rw [he', ← h3]; exact h4⟩
      · rintro ⟨⟨h1, h3⟩, h2, h4⟩
        exact ⟨⟨h1, by rw [h1]; exact h2⟩, h3, by rw [h3]; exact h4⟩
    simp_rw [hind]
    rw [sum_three, meiosis_two_ind, sum_parents_pair]
    unfold transitionProb
    by_cases hee : e = e'
    · have hab : a.1 = b.1 := by
        apply Fin.ext
        have := congrArg Fin.val hee
        simp only [he, he'] at this
        omega
      rw [ite_eq_left hee, ite_eq_left hee, ite_eq_left hab]
      split_ifs <;> field_simp <;> ring
    · have hab : a.1 ≠ b.1 := by
        intro hab
        apply hee
        rw [he, he', hab]
      rw [ite_eq_right hee, ite_eq_right hee, ite_eq_right hab, ite_eq_left hp.symm]
      field_simp
      ring
  · have hind : ∀ μ μ₀ μ₁ : Meiosis n,
        (if exactOrigin P ⟨(a.1 : ℕ) / 2, half_lt a.1⟩ μ μ₀ μ₁ l.castSucc = a ∧
            exactOrigin P ⟨(a.1 : ℕ) / 2, half_lt a.1⟩ μ μ₀ μ₁ l.succ = b
          then (1 : ℝ) else 0) = 0 := by
      intro μ μ₀ μ₁
      refine ite_eq_right fun ⟨_, h2⟩ => hp ?_
      have h3 := ((exactOrigin_eq_iff _ μ μ₀ μ₁ l.succ b).1 h2).1
      simp only at h3
      have := (μ.haplotype l.succ).isLt
      omega
    simp_rw [hind, mul_zero, sum_const_zero, mul_zero, zero_div]
    unfold transitionProb
    have hab : a.1 ≠ b.1 := fun h => hp (by rw [h])
    rw [ite_eq_right hab, ite_eq_right (fun h => hp h.symm)]
    simp

private lemma haplotype_one (μ : Meiosis 2) : μ.haplotype 1 = μ.1 + μ.2 0 := by
  have h := haplotype_succ μ 0
  rw [show (0 : Fin 2).succ = (1 : Fin 3) from rfl,
    show (0 : Fin 2).castSucc = (0 : Fin 3) from rfl, haplotype_zero] at h
  exact h

private lemma haplotype_two (μ : Meiosis 2) : μ.haplotype 2 = μ.1 + μ.2 0 + μ.2 1 := by
  have h := haplotype_succ μ 1
  rw [show (1 : Fin 2).succ = (2 : Fin 3) from rfl,
    show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl, haplotype_one] at h
  exact h

private lemma sum_meiosis_three (r : Fin 2 → Set.Icc (0 : ℝ) (1 / 2))
    (F : Fin 2 → Fin 2 → Fin 2 → ℝ) :
    ∑ μ : Meiosis 2, meiosisProb r μ * F (μ.haplotype 0) (μ.haplotype 1) (μ.haplotype 2) =
      ∑ x : Fin 2, ∑ u : Fin 2, ∑ v : Fin 2,
        1 / 2 * ((if u = 1 then (r 0 : ℝ) else 1 - r 0) * (if v = 1 then (r 1 : ℝ) else 1 - r 1)) *
          F x (x + u) (x + u + v) := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [← (finTwoArrowEquiv (Fin 2)).symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun u _ => sum_congr rfl fun v _ => ?_
  simp only [meiosisProb, haplotype_zero, haplotype_one, haplotype_two, Fin.prod_univ_two,
    finTwoArrowEquiv_symm_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  by_cases hu : u = 1 <;> by_cases hv : v = 1 <;> simp only [hu, hv, ite_true, ite_false]

-- The founders $f_0, f_1$ numbered $0, 1$, haplotype $0$ and loci $0, 1, 2$ here are founders
-- $1, 2$, haplotype $1$ and loci $1, 2, 3$ on the page.
/-- **The founder-origin sequence need not be Markov.** Let $S = 2P$ founders be mated in $P \ge 1$
pairs, take three loci with $r_1 = r_2 = 1/5$, and write $g_l = G_{l,m,i}$ when the allele at locus
$l$ of the gamete traces back to haplotype $m$ of founder $i$, all numbered from $1$ as on the page.
When $T - t = 2$,

$$P\big(g_3 = G_{3,1,2} \,\big|\, g_2 = G_{2,1,1},\ g_1 = G_{1,1,2}\big) = \frac{17}{125}, \qquad
P\big(g_3 = G_{3,1,2} \,\big|\, g_2 = G_{2,1,1}\big) = \frac{1}{10},$$

because returning to founder $2$ remembers which haplotype of founder $2$ the gamete left at locus
$1$.

Source: as stated on the repository page
[Look-ahead gamete distribution under recurrent paired mating](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/quantitative-genetics/look-ahead-selection-in-genomic-breeding/look-ahead-gamete-distribution-under-recurrent-paired-mating.md),
which credits [S. Moeinizade, G. Hu, L. Wang and P. S. Schnable, *Optimizing selection and mating in
genomic selection with a look-ahead approach: an operations research framework* (Methods
("Look-ahead selection"), Eqs. (7)–(13), Theorem 1 and its appendix
proof)][moeinizade2019optimizing] (not read; unverified). -/
theorem exactProb_not_markov (P : ℕ+) (r : Fin 2 → Set.Icc (0 : ℝ) (1 / 2))
    (hr : ∀ l, (r l : ℝ) = 1 / 5) (f₀ f₁ : Fin (2 * (P : ℕ))) (h₀ : (f₀ : ℕ) = 0)
    (h₁ : (f₁ : ℕ) = 1) :
    exactProb P r (fun o => o 0 = (f₁, 0) ∧ o 1 = (f₀, 0) ∧ o 2 = (f₁, 0)) /
        exactProb P r (fun o => o 0 = (f₁, 0) ∧ o 1 = (f₀, 0)) = 17 / 125 ∧
      exactProb P r (fun o => o 1 = (f₀, 0) ∧ o 2 = (f₁, 0)) /
        exactProb P r (fun o => o 1 = (f₀, 0)) = 1 / 10 := by
  have hP : (0 : ℝ) < (P : ℕ) := by exact_mod_cast P.pos
  have hne : f₁ ≠ f₀ := fun h => by rw [h, h₀] at h₁; exact absurd h₁ (by decide)
  refine ⟨?_, ?_⟩
  · have hT := exactProb_transition P r 0 (f₁, 0) (f₀, 0)
    change exactProb P r (fun o => o 0 = (f₁, 0) ∧ o 1 = (f₀, 0)) /
        exactProb P r (fun o => o 0 = (f₁, 0)) = _ at hT
    have hK : transitionProb P (r 0) (breakProb P 0 (r 0)) (f₁, 0) (f₀, 0) = 1 / 10 := by
      simp [transitionProb, breakProb, hr, hne, h₀, h₁]
      norm_num
    rw [hK, exactProb_origin P r 0, div_eq_iff (by positivity)] at hT
    rw [hT, exactProb_eq_single r _ 0 f₁ (fun o ho => by rw [ho.1])]
    have hind : ∀ μ μ₀ μ₁ : Meiosis 2,
        (if exactOrigin P ⟨(f₁ : ℕ) / 2, half_lt f₁⟩ μ μ₀ μ₁ 0 = (f₁, 0) ∧
            exactOrigin P ⟨(f₁ : ℕ) / 2, half_lt f₁⟩ μ μ₀ μ₁ 1 = (f₀, 0) ∧
            exactOrigin P ⟨(f₁ : ℕ) / 2, half_lt f₁⟩ μ μ₀ μ₁ 2 = (f₁, 0)
          then (1 : ℝ) else 0) =
          (if (μ.haplotype 0 : ℕ) = 1 ∧ (μ.haplotype 1 : ℕ) = 0 ∧ (μ.haplotype 2 : ℕ) = 1
            then 1 else 0) *
            ((if μ₀.haplotype 1 = 0 then 1 else 0) *
              (if μ₁.haplotype 0 = 0 ∧ μ₁.haplotype 2 = 0 then 1 else 0)) := by
      intro μ μ₀ μ₁
      rw [ite_zero_mul_ite_zero, ite_zero_mul_ite_zero, mul_one, mul_one]
      refine if_congr ?_ rfl rfl
      simp only [exactOrigin_eq_iff, h₀, h₁, show (1 : ℕ) / 2 = 0 from rfl, mul_zero, zero_add]
      constructor
      · rintro ⟨⟨h0, p0⟩, ⟨h1, p1⟩, h2, p2⟩
        rw [show μ.haplotype 0 = 1 from Fin.ext h0] at p0
        rw [show μ.haplotype 1 = 0 from Fin.ext h1] at p1
        rw [show μ.haplotype 2 = 1 from Fin.ext h2] at p2
        exact ⟨⟨h0, h1, h2⟩, p1, p0, p2⟩
      · rintro ⟨⟨h0, h1, h2⟩, p1, p0, p2⟩
        refine ⟨⟨h0, ?_⟩, ⟨h1, ?_⟩, h2, ?_⟩
        · rw [show μ.haplotype 0 = 1 from Fin.ext h0]; exact p0
        · rw [show μ.haplotype 1 = 0 from Fin.ext h1]; exact p1
        · rw [show μ.haplotype 2 = 1 from Fin.ext h2]; exact p2
    simp_rw [hind]
    rw [sum_three, sum_two_indep, meiosis_one_ind]
    have hA := sum_meiosis_three r
      (fun x y z => if (x : ℕ) = 1 ∧ (y : ℕ) = 0 ∧ (z : ℕ) = 1 then 1 else 0)
    have hC := sum_meiosis_three r (fun x _ z => if x = 0 ∧ z = 0 then 1 else 0)
    rw [hA, hC]
    simp [Fin.sum_univ_two, hr]
    field_simp
    norm_num
  · have hT := exactProb_transition P r 1 (f₀, 0) (f₁, 0)
    change exactProb P r (fun o => o 1 = (f₀, 0) ∧ o 2 = (f₁, 0)) /
        exactProb P r (fun o => o 1 = (f₀, 0)) = _ at hT
    rw [hT]
    simp [transitionProb, breakProb, hr, Ne.symm hne, h₀, h₁]
    norm_num

/-! ### The look-ahead objective -/

/-- **Genomic estimated breeding value.** For additive marker effects $\beta_l$, an individual whose
two gametes carry the alleles $g_l, g'_l \in \{0, 1\}$ at locus $l$ has the GEBV
$\sum_l \beta_l (g_l + g'_l)$.

Source: as defined on the repository page
[Look-ahead gamete distribution under recurrent paired mating](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/quantitative-genetics/look-ahead-selection-in-genomic-breeding/look-ahead-gamete-distribution-under-recurrent-paired-mating.md),
which credits [S. Moeinizade, G. Hu, L. Wang and P. S. Schnable, *Optimizing selection and mating in
genomic selection with a look-ahead approach: an operations research framework* (Methods
("Look-ahead selection"), Eqs. (7)–(13), Theorem 1 and its appendix
proof)][moeinizade2019optimizing] (not read; unverified). -/
def gebv (β : Fin (n + 1) → ℝ) (g g' : Fin (n + 1) → Fin 2) : ℝ :=
  ∑ l, β l * (((g l : ℕ) : ℝ) + ((g' l : ℕ) : ℝ))

theorem gebv_eq (β : Fin (n + 1) → ℝ) (g g' : Fin (n + 1) → Fin 2) :
    gebv β g g' = ∑ l, β l * (((g l : ℕ) : ℝ) + ((g' l : ℕ) : ℝ)) := by
  unfold gebv
  rfl

-- The gamete of a founder-origin sequence: its allele at locus $l$ is the founder allele there.
private def gamete {P : ℕ+} (G : Fin (n + 1) → Fin 2 → Fin (2 * (P : ℕ)) → Fin 2)
    (o : Fin (n + 1) → Origin P) : Fin (n + 1) → Fin 2 :=
  fun l => G l (o l).2 (o l).1

/-- **The look-ahead objective.** Let $G$ be the genotype array of the $S = 2P$ founders of
generation $t$ chosen by the selection $x$, ordered so that the mating $y$ pairs founders $2j$ and
$2j + 1$, with $G_{l,m,i} \in \{0, 1\}$ the allele at locus $l$ on haplotype $m$ of founder $i$; let
$r_l \in [0, 1/2]$ be the recombination frequencies, $k = T - t - 2 \ge 0$, and $\beta_l$ additive
marker effects. A sequence of founder origins gives the gamete with the allele $G_{l,m,i}$ at locus
$l$ when its founder origin at locus $l$ is $(i, m)$. The look-ahead objective
$f_{\mathrm{LAS}}(x, y, r, T - t)$ is the expected maximum GEBV in generation $T$, here the
expectation of the largest GEBV among $N \ge 1$ individuals of generation $T$, each made of two
gametes whose founder-origin sequences are independent and follow the look-ahead chain. The
definition covers every number $P \ge 1$ of pairs, a single pair included. This description of
generation $T$, with its number $N$ of individuals and the independence of their gametes, is
introduced here.

Source: as defined on the repository page
[Look-ahead gamete distribution under recurrent paired mating](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/quantitative-genetics/look-ahead-selection-in-genomic-breeding/look-ahead-gamete-distribution-under-recurrent-paired-mating.md),
which credits [S. Moeinizade, G. Hu, L. Wang and P. S. Schnable, *Optimizing selection and mating in
genomic selection with a look-ahead approach: an operations research framework* (Methods
("Look-ahead selection"), Eqs. (7)–(13), Theorem 1 and its appendix
proof)][moeinizade2019optimizing] (not read; unverified). -/
noncomputable def lookAheadObjective (P : ℕ+) (k N : ℕ) [NeZero N]
    (r : Fin n → Set.Icc (0 : ℝ) (1 / 2)) (G : Fin (n + 1) → Fin 2 → Fin (2 * (P : ℕ)) → Fin 2)
    (β : Fin (n + 1) → ℝ) : ℝ :=
  ∑ O : Fin N → Fin 2 → Fin (n + 1) → Origin P,
    (∏ p, ∏ e, chainProb P k r (O p e)) *
      univ.sup' univ_nonempty fun p => gebv β (gamete G (O p 0)) (gamete G (O p 1))

theorem lookAheadObjective_of_const (P : ℕ+) (k N : ℕ) [NeZero N]
    (r : Fin n → Set.Icc (0 : ℝ) (1 / 2)) (G : Fin (n + 1) → Fin 2 → Fin (2 * (P : ℕ)) → Fin 2)
    (β : Fin (n + 1) → ℝ) (c : Fin (n + 1) → Fin 2) (hG : ∀ l m i, G l m i = c l) :
    lookAheadObjective P k N r G β = gebv β c c := by
  have hg : ∀ o : Fin (n + 1) → Origin P, gamete G o = c := fun o => funext fun l => hG _ _ _
  unfold lookAheadObjective
  simp only [hg, sup'_const]
  rw [← sum_mul]
  have hmass : ∑ O : Fin N → Fin 2 → Fin (n + 1) → Origin P, ∏ p, ∏ e, chainProb P k r (O p e) =
      1 := by
    rw [← Fintype.prod_sum (fun _ (Op : Fin 2 → Fin (n + 1) → Origin P) =>
      ∏ e, chainProb P k r (Op e))]
    refine prod_eq_one fun p _ => ?_
    rw [← Fintype.prod_sum (fun _ (o : Fin (n + 1) → Origin P) => chainProb P k r o)]
    exact prod_eq_one fun e _ => chainProb_sum P k r
  rw [hmass, one_mul]

end Domains.Biology.StatisticalGenetics.LookAheadGamete
