/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.PopulationStructure.LiStephens
public import CSLibExt.MachineLearning.Sequence.ForwardBackward
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.PNat.Basic
public import Mathlib.Topology.UnitInterval
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# The HAPMIX local-ancestry hidden Markov model

The HAPMIX model infers the local ancestry along the genome of a haplotype from a population formed
by a single admixture event between two populations, using phased reference panels of both
populations. Its hidden state at a site is an ancestry, a panel and a haplotype of that panel that
is copied, and it has nine parameters. This module defines the transition probabilities between
sites at a given genetic distance, the haploid hidden Markov model and its diploid extension for
unphased genotypes.

## Main results

* There are $2(n_1 + n_2)$ hidden states for panels of sizes $n_1$ and $n_2$, and
  $(2(n_1 + n_2))^2$ diploid ones.
* The transition probabilities and the law $\pi$ of the state at a site are nonnegative and sum
  to $1$; the transitions are reversible with respect to $\pi$ (detailed balance), so $\pi$ is
  stationary; at distance $0$ they are the identity, and over consecutive distances they compose
  (the Chapman–Kolmogorov equation). The emissions are nonnegative and sum to $1$ over the
  offspring allele, and over the genotype in the diploid model.
* The posterior probabilities of each ancestry at a site, computed by the forward–backward
  algorithm, are the joint weight of that ancestry at the site and the observations divided by the
  likelihood, and they sum to $1$ when the likelihood of the observations is nonzero. In the
  diploid model, the posterior probabilities that $0$, $1$ or $2$ of the two haploid states have a
  given ancestry are likewise such ratios, and they sum to $1$ when the likelihood of the
  observations is nonzero.
* With $T = 0$ and $p_1 = 0$, the transitions within the first ancestry and panel are those of the
  Li–Stephens copying model with switch probability $1 - e^{-\rho_1 r}$, and the emissions of these
  states are its emissions with mismatch probability $\theta_1$.
-/

public section

open scoped NNReal unitInterval

namespace Cslib.Bioinformatics.PopulationStructure.Hapmix

open Cslib.MachineLearning.Sequence.HiddenMarkov

/-- **Parameters of the HAPMIX model.** The HAPMIX model of an offspring haplotype from a
population formed by a single admixture event between two populations has nine parameters: the
rate $T \ge 0$ per Morgan of ancestry switch points (the number of generations since the
admixture), the ancestry proportion $\mu_1 \in [0, 1]$ of the first population (the second one
being $\mu_2 = 1 - \mu_1$), the miscopying probabilities $p_1, p_2 \in [0, 1]$, the rates
$\rho_1, \rho_2 \ge 0$ per Morgan of copy-switch points within segments of ancestry $1$ and $2$,
the emission error probabilities $\theta_1, \theta_2 \in [0, 1]$ for copying the panel of the
segment's own ancestry, and the emission error probability $\theta_3 \in [0, 1]$, shared by both
ancestries, for copying the other panel. It does not require $T$ to be an integer.

The indexing of the two populations, and so of the ancestries and panels, by $0$ and $1$
(population $1$ as $0$ and population $2$ as $1$) is introduced here.

Source: as defined on the repository page
[HAPMIX local-ancestry hidden Markov model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-structure/li-stephens-haplotype-copying-model/hapmix-local-ancestry-hidden-markov-model.md),
which credits [A. L. Price, A. Tandon, N. Patterson, K. C. Barnes, N. Rafaels, I. Ruczinski,
T. H. Beaty, R. Mathias, D. Reich and S. Myers, *Sensitive detection of chromosomal segments of
distinct ancestry in admixed populations* (Methods (Eqs (0.1)–(0.3) and "Diploid genotype data
from the admixed population"))][price2009sensitive] (not read; unverified). -/
structure Params where
  /-- The rate `T` per Morgan of ancestry switch points. -/
  T : ℝ≥0
  /-- The ancestry proportion `μ₁` of the first population. -/
  μ₁ : I
  /-- The miscopying probabilities `p₁` and `p₂`. -/
  p : Fin 2 → I
  /-- The copy-switch rates `ρ₁` and `ρ₂` per Morgan. -/
  ρ : Fin 2 → ℝ≥0
  /-- The emission error probabilities `θ₁` and `θ₂` for copying the panel of the own ancestry. -/
  θ : Fin 2 → I
  /-- The emission error probability `θ₃` for copying the other panel. -/
  θ₃ : I

variable (P : Params) (n : Fin 2 → ℕ+)

-- A hidden state: an ancestry, then a panel with one of its haplotypes.
@[nolint docBlame]
abbrev State (n : Fin 2 → ℕ+) := Fin 2 × Σ j : Fin 2, Fin (n j)

-- The observation at a site: the alleles of the reference haplotypes and the offspring allele.
-- `LiStephens.Obs` and `LiStephens.obs` index the reference haplotypes by `Fin K`, while the two
-- panels here are indexed by `Σ j, Fin (n j)`, so they are not reused.
@[nolint docBlame]
abbrev Obs (n : Fin 2 → ℕ+) := ((Σ j : Fin 2, Fin (n j)) → Bool) × Bool

-- The observation sequence of the panels `t` and the offspring haplotype `x`.
@[nolint docBlame]
def obs (t : (Σ j : Fin 2, Fin (n j)) → ℕ → Bool) (x : ℕ → Bool) (s : ℕ) : Obs n :=
  (fun c => t c s, x s)

-- The ancestry proportions `μ₁` and `μ₂ = 1 - μ₁`.
@[nolint docBlame]
noncomputable def mu (i : Fin 2) : ℝ := if i = 0 then (P.μ₁ : ℝ) else 1 - P.μ₁

-- The probability `q_i(j)` that a copy-switch point in ancestry `i` picks the panel `j`.
@[nolint docBlame]
noncomputable def panelProb (i j : Fin 2) : ℝ := if j = i then 1 - (P.p i : ℝ) else P.p i

-- The probability that a copy-switch point in ancestry `i` picks the haplotype `c`.
@[nolint docBlame]
noncomputable def copyProb (i : Fin 2) (c : Σ j : Fin 2, Fin (n j)) : ℝ :=
  panelProb P i c.1 / (n c.1 : ℝ)

-- The law `π` of the state at a site: ancestry, then a copy-switch draw.
@[nolint docBlame]
noncomputable def stationary (z : State n) : ℝ := mu P z.1 * copyProb P n z.1 z.2

-- The copying kernel within ancestry `i` over the genetic distance `r`. `LiStephens.trans` redraws
-- uniformly over `K` haplotypes, while HAPMIX redraws panel-weighted, with probability
-- `q_i(j) / n_j`, so it is not reused.
@[nolint docBlame]
noncomputable def copyTrans (r : ℝ≥0) (i : Fin 2) (c c' : Σ j : Fin 2, Fin (n j)) : ℝ :=
  Real.exp (-((P.ρ i : ℝ) * r)) * (if c' = c then 1 else 0) +
    (1 - Real.exp (-((P.ρ i : ℝ) * r))) * copyProb P n i c'

/-- **HAPMIX transition probability.** Let $P_1$ and $P_2$ be reference haplotype panels of sizes
$n_1, n_2 \ge 1$ and let a state be a triple $(i, j, k)$ of an ancestry $i \in \{1, 2\}$, a panel
$j \in \{1, 2\}$ and a haplotype $k$ of panel $j$. For parameters $T, \rho_1, \rho_2 \ge 0$ and
$\mu_1, p_1, p_2 \in [0, 1]$, with $\mu_2 = 1 - \mu_1$, write $q_i(j) = 1 - p_i$ if $j = i$ and
$q_i(j) = p_i$ otherwise, and $\pi(l, m, k') = \mu_l\, q_l(m) / n_m$. The HAPMIX transition
probability from the state $(i, j, k)$ at a site to the state $(l, m, k')$ at genetic distance
$r \ge 0$ Morgans is

$$e^{-T r}\, [l = i] \bigl(e^{-\rho_i r}\, [(m, k') = (j, k)] +
(1 - e^{-\rho_i r})\, q_i(m) / n_m\bigr) + (1 - e^{-T r})\, \pi(l, m, k'),$$

where $[\cdot]$ is $1$ if the condition holds and $0$ otherwise. It does not require $T$ to be
an integer.

This closed form, which reads the page's generative model with each ancestry switch point starting
the copying anew as a copy-switch point of the new segment, is introduced here.

Source: derived here from the generative model on the repository page
[HAPMIX local-ancestry hidden Markov model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-structure/li-stephens-haplotype-copying-model/hapmix-local-ancestry-hidden-markov-model.md),
which credits [A. L. Price, A. Tandon, N. Patterson, K. C. Barnes, N. Rafaels, I. Ruczinski,
T. H. Beaty, R. Mathias, D. Reich and S. Myers, *Sensitive detection of chromosomal segments of
distinct ancestry in admixed populations* (Methods (Eqs (0.1)–(0.3) and "Diploid genotype data
from the admixed population"))][price2009sensitive] (not read; unverified). -/
noncomputable def trans (r : ℝ≥0) (z z' : State n) : ℝ :=
  -- The closed form reads the page's generative model: `exp (-T r)` is the probability that no
  -- ancestry switch point, of rate `T`, falls in an interval of length `r`, and `exp (-ρ_i r)` that
  -- no copy-switch point of rate `ρ_i` does; otherwise the last switch point sets the state, which
  -- then has the law `π` after an ancestry switch point, and the panel `m` with probability
  -- `q_i(m)` followed by a uniformly chosen haplotype of that panel after a copy-switch point.
  Real.exp (-((P.T : ℝ) * r)) * (if z'.1 = z.1 then copyTrans P n r z.1 z.2 z'.2 else 0) +
    (1 - Real.exp (-((P.T : ℝ) * r))) * stationary P n z'

-- The emission probability of the offspring allele from a state, given the panel column.
@[nolint docBlame]
noncomputable def emitProb (z : State n) (o : Obs n) : ℝ :=
  if o.1 z.2 = o.2 then 1 - (if z.2.1 = z.1 then (P.θ z.1 : ℝ) else P.θ₃)
  else (if z.2.1 = z.1 then (P.θ z.1 : ℝ) else P.θ₃)

/-- **The HAPMIX local-ancestry hidden Markov model.** Let $P_1$ and $P_2$ be phased reference
haplotype panels of sizes $n_1, n_2 \ge 1$ from two populations, where haplotype $k$ of panel $j$
carries the allele $t_{jk}(s) \in \{0, 1\}$ at each biallelic site $s$, and let $r_s \ge 0$ be the
genetic distance in Morgans between the sites $s$ and $s + 1$ of the $S$ sites
$0, \dots, S - 1$. For the nine parameters $T, \rho_1, \rho_2 \ge 0$ and
$\mu_1, p_1, p_2, \theta_1, \theta_2, \theta_3 \in [0, 1]$, with $\mu_2 = 1 - \mu_1$, write
$q_i(j) = 1 - p_i$ if $j = i$ and $q_i(j) = p_i$ otherwise. The hidden state at a site is a
triple $(i, j, k)$ of an ancestry $i \in \{1, 2\}$, a panel $j \in \{1, 2\}$ and a haplotype $k$
of panel $j$. The state at the first site is $(i, j, k)$ with probability
$\pi(i, j, k) = \mu_i\, q_i(j) / n_j$; from the state $(i, j, k)$ at site $s$ the state at site
$s + 1$ is $(l, m, k')$ with probability

$$e^{-T r_s}\, [l = i] \bigl(e^{-\rho_i r_s}\, [(m, k') = (j, k)] +
(1 - e^{-\rho_i r_s})\, q_i(m) / n_m\bigr) + (1 - e^{-T r_s})\, \pi(l, m, k'),$$

where $[\cdot]$ is $1$ if the condition holds and $0$ otherwise, the HAPMIX transition
probability over the distance $r_s$. Given the state $(i, j, k)$ at site $s$, the offspring
carries the allele $t_{jk}(s)$ with probability $1 - \theta$ and the other allele with
probability $\theta$, where $\theta = \theta_i$ if $j = i$ and $\theta = \theta_3$ otherwise.
It does not require $T$ to be an integer.

The law $\pi(i, j, k) = \mu_i\, q_i(j) / n_j$ and the closed form of the transition probability,
read from the page's generative model, are introduced here. The numbering of the sites from $0$,
the observation at a site as the column of the panels' alleles together with the offspring allele,
and the hidden state carrying the index of its site are introduced here.

Source: derived here from the generative model on the repository page
[HAPMIX local-ancestry hidden Markov model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-structure/li-stephens-haplotype-copying-model/hapmix-local-ancestry-hidden-markov-model.md),
which credits [A. L. Price, A. Tandon, N. Patterson, K. C. Barnes, N. Rafaels, I. Ruczinski,
T. H. Beaty, R. Mathias, D. Reich and S. Myers, *Sensitive detection of chromosomal segments of
distinct ancestry in admixed populations* (Methods (Eqs (0.1)–(0.3) and "Diploid genotype data
from the admixed population"))][price2009sensitive] (not read; unverified). -/
noncomputable def hmm (r : ℕ → ℝ≥0) (S : ℕ) : HMM (Fin S × State n) (Obs n) ℝ where
  init z := if (z.1 : ℕ) = 0 then stationary P n z.2 else 0
  trans z z' := if (z'.1 : ℕ) = z.1 + 1 then trans P n (r z.1) z.2 z'.2 else 0
  emit z o := emitProb P n z.2 o

-- The observation at a site for genotype data: the panel column and the genotype `0`, `1` or `2`.
@[nolint docBlame]
abbrev GenotypeObs (n : Fin 2 → ℕ+) := ((Σ j : Fin 2, Fin (n j)) → Bool) × Fin 3

-- The genotype emission: the sum of two independent haploid emissions.
@[nolint docBlame]
noncomputable def genotypeEmit (z₁ z₂ : State n) (o : GenotypeObs n) : ℝ :=
  ∑ a₁ : Bool, ∑ a₂ : Bool,
    if a₁.toNat + a₂.toNat = (o.2 : ℕ) then emitProb P n z₁ (o.1, a₁) * emitProb P n z₂ (o.1, a₂)
    else 0

/-- **The diploid HAPMIX hidden Markov model.** Let $P_1$ and $P_2$ be phased reference haplotype
panels of sizes $n_1, n_2 \ge 1$ from two populations, where haplotype $k$ of panel $j$ carries
the allele $t_{jk}(s) \in \{0, 1\}$ at each biallelic site $s$, and let $r_s \ge 0$ be the
genetic distance in Morgans between the sites $s$ and $s + 1$ of the $S$ sites
$0, \dots, S - 1$. For the nine parameters $T, \rho_1, \rho_2 \ge 0$ and
$\mu_1, p_1, p_2, \theta_1, \theta_2, \theta_3 \in [0, 1]$, with $\mu_2 = 1 - \mu_1$, write
$q_i(j) = 1 - p_i$ if $j = i$ and $q_i(j) = p_i$ otherwise, and call a triple $(i, j, k)$ of an
ancestry $i \in \{1, 2\}$, a panel $j \in \{1, 2\}$ and a haplotype $k$ of panel $j$ a haploid
state. The hidden state at a site is a pair $(i_1, j_1, k_1, i_2, j_2, k_2)$ of haploid states,
which evolve independently: the pair at the first site has probability
$\pi(i_1, j_1, k_1)\, \pi(i_2, j_2, k_2)$, where $\pi(i, j, k) = \mu_i\, q_i(j) / n_j$, and the
transition probability from site $s$ to site $s + 1$ is the product of the two haploid HAPMIX
transition probabilities over the distance $r_s$, the haploid one from $(i, j, k)$ to
$(l, m, k')$ being

$$e^{-T r_s}\, [l = i] \bigl(e^{-\rho_i r_s}\, [(m, k') = (j, k)] +
(1 - e^{-\rho_i r_s})\, q_i(m) / n_m\bigr) + (1 - e^{-T r_s})\, \pi(l, m, k'),$$

with $[\cdot]$ equal to $1$ if the condition holds and $0$ otherwise. The observed unphased
genotype $g \in \{0, 1, 2\}$ at site $s$ is emitted as the sum of the two haploid emissions: from
the haploid state $(i, j, k)$ an allele equal to $t_{jk}(s)$ with probability $1 - \theta$ and to
the other allele with probability $\theta$, independently for the two haploid states, where
$\theta = \theta_i$ if $j = i$ and $\theta = \theta_3$ otherwise, so $g$ has probability the sum
of the products of the two haploid emission probabilities over the pairs of alleles summing to
$g$. It does not require $T$ to be an integer.

The law $\pi(i, j, k) = \mu_i\, q_i(j) / n_j$ and the closed form of the transition probability,
read from the page's generative model, are introduced here. The numbering of the sites from $0$,
the observation at a site as the column of the panels' alleles together with the genotype, and the
hidden state carrying the index of its site are introduced here.

Source: derived here from the generative model on the repository page
[HAPMIX local-ancestry hidden Markov model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-structure/li-stephens-haplotype-copying-model/hapmix-local-ancestry-hidden-markov-model.md),
which credits [A. L. Price, A. Tandon, N. Patterson, K. C. Barnes, N. Rafaels, I. Ruczinski,
T. H. Beaty, R. Mathias, D. Reich and S. Myers, *Sensitive detection of chromosomal segments of
distinct ancestry in admixed populations* (Methods (Eqs (0.1)–(0.3) and "Diploid genotype data
from the admixed population"))][price2009sensitive] (not read; unverified). -/
noncomputable def diploidHMM (r : ℕ → ℝ≥0) (S : ℕ) :
    HMM (Fin S × (State n × State n)) (GenotypeObs n) ℝ where
  init z := if (z.1 : ℕ) = 0 then stationary P n z.2.1 * stationary P n z.2.2 else 0
  trans z z' := if (z'.1 : ℕ) = z.1 + 1 then
    trans P n (r z.1) z.2.1 z'.2.1 * trans P n (r z.1) z.2.2 z'.2.2 else 0
  emit z o := genotypeEmit P n z.2.1 z.2.2 o

/-! ### The state space -/

theorem card_state : Fintype.card (State n) = 2 * ((n 0 : ℕ) + n 1) := by
  simp [Fintype.card_prod, Fintype.card_sigma, Fin.sum_univ_two]

theorem card_diploid_state :
    Fintype.card (State n × State n) = (2 * ((n 0 : ℕ) + n 1)) ^ 2 := by
  rw [Fintype.card_prod, card_state, sq]

/-! ### The laws of the model -/

variable {P n}

theorem mu_apply (i : Fin 2) : mu P i = if i = 0 then (P.μ₁ : ℝ) else 1 - P.μ₁ := by
  rw [mu]

theorem panelProb_apply (i j : Fin 2) :
    panelProb P i j = if j = i then 1 - (P.p i : ℝ) else P.p i := by
  rw [panelProb]

theorem copyProb_apply (i : Fin 2) (c : Σ j : Fin 2, Fin (n j)) :
    copyProb P n i c = panelProb P i c.1 / (n c.1 : ℝ) := by
  rw [copyProb]

theorem stationary_apply (z : State n) : stationary P n z = mu P z.1 * copyProb P n z.1 z.2 := by
  rw [stationary]

theorem copyTrans_apply (r : ℝ≥0) (i : Fin 2) (c c' : Σ j : Fin 2, Fin (n j)) :
    copyTrans P n r i c c' = Real.exp (-((P.ρ i : ℝ) * r)) * (if c' = c then 1 else 0) +
      (1 - Real.exp (-((P.ρ i : ℝ) * r))) * copyProb P n i c' := by
  rw [copyTrans]

theorem trans_apply (r : ℝ≥0) (z z' : State n) :
    trans P n r z z' =
      Real.exp (-((P.T : ℝ) * r)) * (if z'.1 = z.1 then copyTrans P n r z.1 z.2 z'.2 else 0) +
        (1 - Real.exp (-((P.T : ℝ) * r))) * stationary P n z' := by
  rw [trans]

theorem emitProb_apply (z : State n) (o : Obs n) :
    emitProb P n z o =
      if o.1 z.2 = o.2 then 1 - (if z.2.1 = z.1 then (P.θ z.1 : ℝ) else P.θ₃)
      else (if z.2.1 = z.1 then (P.θ z.1 : ℝ) else P.θ₃) := by
  rw [emitProb]

theorem genotypeEmit_apply (z₁ z₂ : State n) (o : GenotypeObs n) :
    genotypeEmit P n z₁ z₂ o = ∑ a₁ : Bool, ∑ a₂ : Bool,
      if a₁.toNat + a₂.toNat = (o.2 : ℕ) then emitProb P n z₁ (o.1, a₁) * emitProb P n z₂ (o.1, a₂)
      else 0 := by
  rw [genotypeEmit]

theorem mu_nonneg (i : Fin 2) : 0 ≤ mu P i := by
  unfold mu
  split_ifs
  · exact unitInterval.nonneg _
  · linarith [unitInterval.le_one P.μ₁]

theorem sum_mu : ∑ i, mu P i = 1 := by
  simp [mu, Fin.sum_univ_two]

theorem panelProb_nonneg (i j : Fin 2) : 0 ≤ panelProb P i j := by
  unfold panelProb
  split_ifs
  · linarith [unitInterval.le_one (P.p i)]
  · exact unitInterval.nonneg _

theorem sum_panelProb (i : Fin 2) : ∑ j, panelProb P i j = 1 := by
  fin_cases i <;> simp [panelProb, Fin.sum_univ_two]

theorem copyProb_nonneg (i : Fin 2) (c : Σ j : Fin 2, Fin (n j)) : 0 ≤ copyProb P n i c :=
  div_nonneg (panelProb_nonneg i c.1) (Nat.cast_nonneg _)

theorem sum_copyProb (i : Fin 2) : ∑ c, copyProb P n i c = 1 := by
  rw [Fintype.sum_sigma, ← sum_panelProb (P := P) i]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hj : ((n j : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (n j).ne_zero
  simp only [copyProb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem stationary_nonneg (z : State n) : 0 ≤ stationary P n z :=
  mul_nonneg (mu_nonneg _) (copyProb_nonneg _ _)

theorem sum_stationary : ∑ z : State n, stationary P n z = 1 := by
  simp only [stationary, Fintype.sum_prod_type, ← Finset.mul_sum, sum_copyProb, mul_one, sum_mu]

theorem exp_neg_mul_le_one (a b : ℝ≥0) : Real.exp (-((a : ℝ) * b)) ≤ 1 :=
  Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg a.2 b.2))

theorem copyTrans_nonneg (r : ℝ≥0) (i : Fin 2) (c c' : Σ j : Fin 2, Fin (n j)) :
    0 ≤ copyTrans P n r i c c' := by
  have h := exp_neg_mul_le_one (P.ρ i) r
  refine add_nonneg (mul_nonneg (Real.exp_nonneg _) ?_)
    (mul_nonneg (by linarith) (copyProb_nonneg _ _))
  split_ifs <;> norm_num

theorem sum_copyTrans (r : ℝ≥0) (i : Fin 2) (c : Σ j : Fin 2, Fin (n j)) :
    ∑ c', copyTrans P n r i c c' = 1 := by
  simp only [copyTrans, Finset.sum_add_distrib, ← Finset.mul_sum, sum_copyProb,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

theorem trans_nonneg (r : ℝ≥0) (z z' : State n) : 0 ≤ trans P n r z z' := by
  have h := exp_neg_mul_le_one P.T r
  refine add_nonneg (mul_nonneg (Real.exp_nonneg _) ?_)
    (mul_nonneg (by linarith) (stationary_nonneg _))
  split_ifs
  · exact copyTrans_nonneg _ _ _ _
  · exact le_rfl

theorem sum_ite_copyTrans (r : ℝ≥0) (z : State n) :
    ∑ z' : State n, (if z'.1 = z.1 then copyTrans P n r z.1 z.2 z'.2 else 0) = 1 := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single z.1]
  · simp only [↓reduceIte, sum_copyTrans]
  · intro i _ hi
    simp [hi]
  · simp

theorem sum_trans (r : ℝ≥0) (z : State n) : ∑ z', trans P n r z z' = 1 := by
  simp only [trans, Finset.sum_add_distrib, ← Finset.mul_sum, sum_stationary, sum_ite_copyTrans]
  ring

theorem trans_zero (z z' : State n) : trans P n 0 z z' = if z' = z then 1 else 0 := by
  obtain ⟨i, c⟩ := z
  obtain ⟨i', c'⟩ := z'
  by_cases hi : i' = i <;> by_cases hc : c' = c <;>
    simp [trans, copyTrans, hi, hc]

-- The detailed balance of the transitions with respect to the law `π`.
theorem stationary_mul_trans (r : ℝ≥0) (z z' : State n) :
    stationary P n z * trans P n r z z' = stationary P n z' * trans P n r z' z := by
  obtain ⟨i, c⟩ := z
  obtain ⟨i', c'⟩ := z'
  by_cases hi : i' = i
  · subst hi
    by_cases hc : c' = c
    · subst hc
      rfl
    · simp only [trans, copyTrans, stationary, hc, Ne.symm hc, ↓reduceIte]
      ring
  · simp only [trans, stationary, hi, Ne.symm hi, ↓reduceIte]
    ring

theorem sum_stationary_mul_trans (r : ℝ≥0) (z' : State n) :
    ∑ z, stationary P n z * trans P n r z z' = stationary P n z' := by
  rw [Finset.sum_congr rfl fun z _ => stationary_mul_trans r z z', ← Finset.mul_sum, sum_trans,
    mul_one]

theorem emitProb_nonneg (z : State n) (o : Obs n) : 0 ≤ emitProb P n z o := by
  unfold emitProb
  split_ifs <;> linarith [unitInterval.nonneg (P.θ z.1), unitInterval.le_one (P.θ z.1),
    unitInterval.nonneg P.θ₃, unitInterval.le_one P.θ₃]

theorem sum_emitProb (z : State n) (col : (Σ j : Fin 2, Fin (n j)) → Bool) :
    ∑ a : Bool, emitProb P n z (col, a) = 1 := by
  simp only [emitProb, Fintype.sum_bool]
  by_cases h : col z.2 = true
  · simp [h]
  · simp [Bool.eq_false_iff.mpr h]

/-! ### Transitions along the genome -/

theorem sum_copyProb_mul_copyTrans (r : ℝ≥0) (i : Fin 2) (c'' : Σ j : Fin 2, Fin (n j)) :
    ∑ c', copyProb P n i c' * copyTrans P n r i c' c'' = copyProb P n i c'' := by
  have h1 : ∑ c', copyProb P n i c' *
      (Real.exp (-((P.ρ i : ℝ) * r)) * (if c'' = c' then 1 else 0)) =
      copyProb P n i c'' * Real.exp (-((P.ρ i : ℝ) * r)) := by
    simp only [mul_ite, mul_one, mul_zero]
    simp [Finset.sum_ite_eq]
  have h2 : ∑ c', copyProb P n i c' *
      ((1 - Real.exp (-((P.ρ i : ℝ) * r))) * copyProb P n i c'') =
      (1 - Real.exp (-((P.ρ i : ℝ) * r))) * copyProb P n i c'' := by
    rw [← Finset.sum_mul, sum_copyProb, one_mul]
  simp only [copyTrans, mul_add, Finset.sum_add_distrib, h1, h2]
  ring

theorem sum_copyTrans_mul_copyTrans (r r' : ℝ≥0) (i : Fin 2) (c c'' : Σ j : Fin 2, Fin (n j)) :
    ∑ c', copyTrans P n r i c c' * copyTrans P n r' i c' c'' =
      copyTrans P n (r + r') i c c'' := by
  have hb : Real.exp (-((P.ρ i : ℝ) * ↑(r + r'))) =
      Real.exp (-((P.ρ i : ℝ) * r)) * Real.exp (-((P.ρ i : ℝ) * r')) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have hq := sum_copyProb (P := P) (n := n) i
  simp only [copyTrans, hb]
  generalize Real.exp (-((P.ρ i : ℝ) * r)) = b
  generalize Real.exp (-((P.ρ i : ℝ) * r')) = b'
  have key : ∀ c', (b * (if c' = c then 1 else 0) + (1 - b) * copyProb P n i c') *
      (b' * (if c'' = c' then 1 else 0) + (1 - b') * copyProb P n i c'') =
      b * b' * (if c' = c then (if c'' = c' then 1 else 0) else 0) +
      b * (1 - b') * copyProb P n i c'' * (if c' = c then 1 else 0) +
      (1 - b) * b' * (if c'' = c' then copyProb P n i c' else 0) +
      (1 - b) * (1 - b') * copyProb P n i c'' * copyProb P n i c' := by
    intro c'
    split_ifs <;> ring
  rw [Finset.sum_congr rfl fun c' _ => key c']
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hq, Finset.sum_ite_eq', Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]
  ring

-- The transitions over consecutive distances compose (the Chapman–Kolmogorov equation).
theorem sum_trans_mul_trans (r r' : ℝ≥0) (z z'' : State n) :
    ∑ z', trans P n r z z' * trans P n r' z' z'' = trans P n (r + r') z z'' := by
  have ha : Real.exp (-((P.T : ℝ) * ↑(r + r'))) =
      Real.exp (-((P.T : ℝ) * r)) * Real.exp (-((P.T : ℝ) * r')) := by
    rw [← Real.exp_add]
    congr 1
    push_cast
    ring
  have s1 : ∑ z' : State n, (if z'.1 = z.1 then copyTrans P n r z.1 z.2 z'.2 else 0) *
      (if z''.1 = z'.1 then copyTrans P n r' z'.1 z'.2 z''.2 else 0) =
      if z''.1 = z.1 then copyTrans P n (r + r') z.1 z.2 z''.2 else 0 := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single z.1]
    · by_cases h : z''.1 = z.1
      · simp only [h, ↓reduceIte]
        exact sum_copyTrans_mul_copyTrans r r' z.1 z.2 z''.2
      · simp [h]
    · intro i _ hi
      simp [hi]
    · simp
  have s3 : ∑ z' : State n, stationary P n z' *
      (if z''.1 = z'.1 then copyTrans P n r' z'.1 z'.2 z''.2 else 0) = stationary P n z'' := by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single z''.1]
    · simp only [↓reduceIte, stationary, mul_assoc, ← Finset.mul_sum, sum_copyProb_mul_copyTrans]
    · intro i _ hi
      simp [Ne.symm hi]
    · simp
  have s2 := sum_ite_copyTrans (P := P) r z
  have s4 := sum_stationary (P := P) (n := n)
  simp only [trans, ha]
  generalize Real.exp (-((P.T : ℝ) * r)) = a
  generalize Real.exp (-((P.T : ℝ) * r')) = a'
  have key : ∀ z' : State n,
      (a * (if z'.1 = z.1 then copyTrans P n r z.1 z.2 z'.2 else 0) +
        (1 - a) * stationary P n z') *
      (a' * (if z''.1 = z'.1 then copyTrans P n r' z'.1 z'.2 z''.2 else 0) +
        (1 - a') * stationary P n z'') =
      a * a' * ((if z'.1 = z.1 then copyTrans P n r z.1 z.2 z'.2 else 0) *
        (if z''.1 = z'.1 then copyTrans P n r' z'.1 z'.2 z''.2 else 0)) +
      a * (1 - a') * stationary P n z'' *
        (if z'.1 = z.1 then copyTrans P n r z.1 z.2 z'.2 else 0) +
      (1 - a) * a' * (stationary P n z' *
        (if z''.1 = z'.1 then copyTrans P n r' z'.1 z'.2 z''.2 else 0)) +
      (1 - a) * (1 - a') * stationary P n z'' * stationary P n z' := by
    intro z'
    ring
  rw [Finset.sum_congr rfl fun z' _ => key z']
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, s1, s2, s3, s4]
  ring

/-! ### The hidden Markov models and their posterior laws -/

theorem hmm_nonneg (r : ℕ → ℝ≥0) (S : ℕ) : (hmm P n r S).Nonneg where
  init z := by
    simp only [hmm]
    split_ifs
    exacts [stationary_nonneg _, le_rfl]
  trans z z' := by
    simp only [hmm]
    split_ifs
    exacts [trans_nonneg _ _ _, le_rfl]
  emit z o := emitProb_nonneg _ _

-- In a hidden Markov model whose hidden state carries the index of its site, starting at site `0`
-- and moving to the next site at each step, the forward variables vanish off the current site.
private theorem forward_eq_zero {X O : Type*} [Fintype X] {S : ℕ} (h : HMM (Fin S × X) O ℝ)
    (hinit : ∀ z : Fin S × X, (z.1 : ℕ) ≠ 0 → h.init z = 0)
    (htrans : ∀ z z' : Fin S × X, (z'.1 : ℕ) ≠ z.1 + 1 → h.trans z z' = 0) (x : ℕ → O) :
    ∀ (t : ℕ) (z : Fin S × X), (z.1 : ℕ) ≠ t → forward h x t z = 0
  | 0, z, hz => by rw [forward, hinit z hz, zero_mul]
  | t + 1, z, hz => by
    rw [forward]
    refine mul_eq_zero_of_left (Finset.sum_eq_zero fun z' _ => ?_) _
    by_cases h' : (z'.1 : ℕ) = t
    · rw [htrans z' z (by omega), mul_zero]
    · rw [forward_eq_zero h hinit htrans x t z' h', zero_mul]

-- In such a model the smoothed weights at time `t` sum to `1` over the states of site `t`.
private theorem sum_smoothed_site {X O : Type*} [Fintype X] {S : ℕ}
    (h : HMM (Fin S × X) O ℝ) (hinit : ∀ z : Fin S × X, (z.1 : ℕ) ≠ 0 → h.init z = 0)
    (htrans : ∀ z z' : Fin S × X, (z'.1 : ℕ) ≠ z.1 + 1 → h.trans z z' = 0) (x : ℕ → O)
    {t : ℕ} (ht : t < S) (k : ℕ) (hL : likelihood h x (t + k) ≠ 0) :
    ∑ z : X, smoothed x h t k (⟨t, ht⟩, z) = 1 := by
  have h1 := sum_smoothed x h t k hL
  rw [Fintype.sum_prod_type, Finset.sum_eq_single ⟨t, ht⟩] at h1
  · exact h1
  · intro s _ hs
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [smoothed, forward_eq_zero h hinit htrans x t (s, z) fun hst => hs (Fin.ext hst),
      zero_mul, zero_div]
  · simp

theorem sum_smoothed_ancestry_eq (r : ℕ → ℝ≥0) {S : ℕ} (x : ℕ → Obs n) {t : ℕ} (ht : t < S)
    (k : ℕ) (i : Fin 2) :
    ∑ c, smoothed x (hmm P n r S) t k (⟨t, ht⟩, (i, c)) =
      (∑ c, stateMarg (hmm P n r S) x t k (⟨t, ht⟩, (i, c))) /
        likelihood (hmm P n r S) x (t + k) := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun c _ => smoothed_eq x _ t k _

theorem sum_smoothed_ancestry (r : ℕ → ℝ≥0) {S : ℕ} (x : ℕ → Obs n) {t : ℕ} (ht : t < S)
    (k : ℕ) (hL : likelihood (hmm P n r S) x (t + k) ≠ 0) :
    ∑ i, ∑ c, smoothed x (hmm P n r S) t k (⟨t, ht⟩, (i, c)) = 1 := by
  rw [← Fintype.sum_prod_type']
  refine sum_smoothed_site (hmm P n r S) (fun z hz => ?_) (fun z z' hz => ?_) x ht k hL
  · simp [hmm, hz]
  · simp [hmm, hz]

theorem genotypeEmit_nonneg (z₁ z₂ : State n) (o : GenotypeObs n) :
    0 ≤ genotypeEmit P n z₁ z₂ o :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by
    split_ifs
    · exact mul_nonneg (emitProb_nonneg _ _) (emitProb_nonneg _ _)
    · exact le_rfl

theorem sum_genotypeEmit (z₁ z₂ : State n) (col : (Σ j : Fin 2, Fin (n j)) → Bool) :
    ∑ g : Fin 3, genotypeEmit P n z₁ z₂ (col, g) = 1 := by
  have h₁ := sum_emitProb (P := P) z₁ col
  have h₂ := sum_emitProb (P := P) z₂ col
  simp only [Fintype.sum_bool] at h₁ h₂
  simp only [genotypeEmit, Fin.sum_univ_three, Fintype.sum_bool]
  simp only [Bool.toNat_true, Bool.toNat_false, Fin.val_zero, Fin.val_one, Fin.val_two]
  norm_num
  linear_combination (emitProb P n z₁ (col, true) + emitProb P n z₁ (col, false)) * h₂ + h₁

theorem diploidHMM_nonneg (r : ℕ → ℝ≥0) (S : ℕ) : (diploidHMM P n r S).Nonneg where
  init z := by
    simp only [diploidHMM]
    split_ifs
    exacts [mul_nonneg (stationary_nonneg _) (stationary_nonneg _), le_rfl]
  trans z z' := by
    simp only [diploidHMM]
    split_ifs
    exacts [mul_nonneg (trans_nonneg _ _ _) (trans_nonneg _ _ _), le_rfl]
  emit z o := genotypeEmit_nonneg _ _ _

-- The number of the two haploid states of a diploid state with ancestry `i`.
@[nolint docBlame]
def ancestryCount (i : Fin 2) (z : State n × State n) : ℕ :=
  (if z.1.1 = i then 1 else 0) + (if z.2.1 = i then 1 else 0)

theorem ancestryCount_le_two (i : Fin 2) (z : State n × State n) : ancestryCount i z ≤ 2 := by
  unfold ancestryCount
  split_ifs <;> norm_num

theorem sum_smoothed_ancestryCount_eq (r : ℕ → ℝ≥0) {S : ℕ} (x : ℕ → GenotypeObs n) {t : ℕ}
    (ht : t < S) (k : ℕ) (i : Fin 2) (m : ℕ) :
    ∑ z ∈ Finset.univ.filter (fun z => ancestryCount i z = m),
        smoothed x (diploidHMM P n r S) t k (⟨t, ht⟩, z) =
      (∑ z ∈ Finset.univ.filter (fun z => ancestryCount i z = m),
        stateMarg (diploidHMM P n r S) x t k (⟨t, ht⟩, z)) /
        likelihood (diploidHMM P n r S) x (t + k) := by
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun z _ => smoothed_eq x _ t k _

theorem sum_smoothed_ancestryCount (r : ℕ → ℝ≥0) {S : ℕ} (x : ℕ → GenotypeObs n) {t : ℕ}
    (ht : t < S) (k : ℕ) (i : Fin 2) (hL : likelihood (diploidHMM P n r S) x (t + k) ≠ 0) :
    ∑ m : Fin 3, ∑ z ∈ Finset.univ.filter (fun z => ancestryCount i z = m),
        smoothed x (diploidHMM P n r S) t k (⟨t, ht⟩, z) = 1 := by
  rw [← sum_smoothed_site (diploidHMM P n r S) (fun z hz => by simp [diploidHMM, hz])
    (fun z z' hz => by simp [diploidHMM, hz]) x ht k hL]
  rw [← Finset.sum_fiberwise Finset.univ (fun z => (⟨ancestryCount i z,
    Nat.lt_succ_of_le (ancestryCount_le_two i z)⟩ : Fin 3))]
  refine Finset.sum_congr rfl fun m _ =>
    Finset.sum_congr (Finset.filter_congr fun z _ => ?_) fun _ _ => rfl
  simp [Fin.ext_iff]

/-! ### The Li–Stephens model as a special case -/

theorem trans_eq_liStephens_trans (r : ℝ≥0) (hT : P.T = 0) (hp : P.p 0 = 0) (k k' : Fin (n 0)) :
    trans P n r (0, ⟨0, k⟩) (0, ⟨0, k'⟩) =
      LiStephens.trans (K := n 0) (1 - Real.exp (-((P.ρ 0 : ℝ) * r))) k k' := by
  simp only [trans, copyTrans, copyProb, panelProb, hT, hp, LiStephens.trans]
  by_cases hk : k = k'
  · subst hk
    simp [div_eq_mul_inv]
  · simp [hk, Ne.symm hk, div_eq_mul_inv]

theorem emitProb_eq_liStephens_emit (k : Fin (n 0)) (o : Obs n) :
    emitProb P n (0, ⟨0, k⟩) o = LiStephens.emit (P.θ 0 : ℝ) k (fun k' => o.1 ⟨0, k'⟩, o.2) := by
  simp [emitProb, LiStephens.emit]

end Cslib.Bioinformatics.PopulationStructure.Hapmix
