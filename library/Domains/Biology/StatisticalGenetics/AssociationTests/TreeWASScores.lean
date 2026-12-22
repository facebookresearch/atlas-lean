/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The treeWAS terminal, simultaneous and subsequent association scores

treeWAS (Collins and Didelot) tests each biallelic locus of a sample of microbial genomes for
association with a phenotype, using a phylogeny of the sample and three association scores. On the
leaves, with phenotype state `p i` and genotype state `g i` observed at leaf `i`, the terminal
score is the absolute value of the mean of `p g + (1 - p) (1 - g) - (1 - p) g - p (1 - g)`. On the
branches, with states `pAnc i`, `gAnc i` at the ancestral (upper) node of branch `i` and
`pDes i`, `gDes i` at its descendant (lower) node, the simultaneous score is the absolute value of
the sum of the products `(pAnc i - pDes i) (gAnc i - gDes i)`, and the subsequent score the
absolute value of the sum of a quadratic expression in the four states of each branch.

The source applies the scores to binary genetic data and to binary, discrete or continuous
phenotypes, with the states at the inner nodes of the tree obtained by ancestral state
reconstruction. The scores use the states and nothing else of the tree, so here the leaves are
indexed by a finite type `ι`, the branches by a finite type `β`, and the states are any real
numbers.

## Main definitions

* `terminalScore p g`: the terminal score (Score 1).
* `simultaneousScore pAnc pDes gAnc gDes`: the simultaneous score (Score 2).
* `subsequentScore pAnc pDes gAnc gDes`: the subsequent score (Score 3).

## Main results

* `terminal_summand_eq`: the summand of the terminal score is `(2 p - 1) (2 g - 1)`, and
  `terminalScore_eq` writes the terminal score with it.
* `terminalScore_of_binary`: for states in `{0, 1}`, the terminal score is
  `|n₁₁ + n₀₀ - n₁₀ - n₀₁| / n`, where `n_ab` is the number of leaves with `p i = a` and
  `g i = b`.
* `simultaneous_summand_of_binary`: for states in `{0, 1}`, the contribution of a branch to the
  simultaneous score is `±1` when both phenotype and genotype change along it, `+1` exactly when
  they change in the same direction, and `0` when at most one of them changes.
* `simultaneousScore_of_binary`: for states in `{0, 1}`, the simultaneous score is `|N₊ - N₋|`,
  where `N₊` and `N₋` count the branches along which both change, in the same direction and
  otherwise; `simultaneousScore_eq_card_iff_of_binary`: the score is the number of branches along
  which both change exactly when `N₊ = 0` or `N₋ = 0`.
* `subsequent_summand_eq_integral`: the summand of the subsequent score is the integral over
  `s ∈ [0, 1]` of `(2 P(s) - 1) (2 G(s) - 1)`, for the linear interpolations `P` and `G` of the
  states along the branch, and `subsequentScore_eq_abs_sum_integral` writes the subsequent score
  as the absolute value of the sum of these integrals.

## Implementation notes

The four state families of the branches are arbitrary: nothing requires two branches that meet at a
node to give it the same state, a consistency that states reconstructed on a tree have and that
none of the results needs.

For a binary phenotype on a parsimonious reconstruction, the source describes the simultaneous
score as the number of branches on which genotype and phenotype change together. The case analysis
of `simultaneous_summand_of_binary` needs only states in `{0, 1}`, whatever reconstruction gave
them. A branch on which the two change in opposite directions contributes `-1`, so for binary
states the score is `|N₊ - N₋|` (`simultaneousScore_of_binary`), and it is the number of branches
on which both change only when `N₊ = 0` or `N₋ = 0` (`simultaneousScore_eq_card_iff_of_binary`).

The integral form of the subsequent score is the source's own (S3 Appendix, Eqs. (1)–(7)): there
the summand of the terminal score is taken at the states interpolated linearly along a branch of
length `l` and integrated over the branch, and the final score drops the factor `l` (S3 Appendix,
after Eq. (7)). `subsequent_summand_eq_integral` and `subsequentScore_eq_abs_sum_integral` state
that integral with unit branch length. The source's qualitative assessments, such as the
robustness of the terminal score to errors in the tree and the patterns of association each score
rewards, are not formalized.

## References

* [C. Collins and X. Didelot, *A phylogenetic method to perform genome-wide association studies in
  microbes that accounts for population structure and recombination* (Materials and methods,
  Tests of association: the notation, Eqs. (1)–(3) and the paragraphs around them; S3 Appendix,
  Derivation of Score 3: Eqs. (1)–(7) and the paragraph after them)][collins2018phylogenetic].
-/

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.TreeWASScores

open Finset

variable {ι β : Type*} [Fintype ι] [Fintype β]

/-- **treeWAS terminal score of a locus.** Let the leaves of a phylogeny be indexed by a finite
set $L$, with $n = |L|$ leaves, and let $p_i$ and $g_i$ be real numbers, the phenotype and
genotype states observed at leaf $i$. The terminal score is

$$\mathrm{Score}_1 = \left|\frac1n \sum_{i \in L} \Big[p_i g_i + (1 - p_i)(1 - g_i) - (1 - p_i)
g_i - p_i (1 - g_i)\Big]\right|,$$

with $\frac1n$ read as $0$ when there is no leaf.

Source: introduced here, for the terminal score of [C. Collins and X. Didelot, *A phylogenetic
method to perform genome-wide association studies in microbes that accounts for population
structure and recombination* (Materials and methods, Eq. (1))][collins2018phylogenetic], which
sums over the $n$ leaves the states at the descendant node of the branch ending at each and is
stated there for binary genetic data and binary, discrete or continuous phenotypes (Materials and
methods, Tests of association). -/
noncomputable def terminalScore (p g : ι → ℝ) : ℝ :=
  |(Fintype.card ι : ℝ)⁻¹ *
    ∑ i, (p i * g i + (1 - p i) * (1 - g i) - (1 - p i) * g i - p i * (1 - g i))|

/-- **treeWAS simultaneous score of a locus.** Let the branches of a phylogeny be indexed by a
finite set $B$, and for each branch $i$ let $p_i^{\mathrm{anc}}$ and $g_i^{\mathrm{anc}}$ be real
phenotype and genotype states at its ancestral (upper) node and $p_i^{\mathrm{des}}$ and
$g_i^{\mathrm{des}}$ those at its descendant (lower) node; the values that two branches give a node
they share need not agree. The simultaneous score is

$$\mathrm{Score}_2 = \left|\sum_{i \in B} \big(p_i^{\mathrm{anc}} -
p_i^{\mathrm{des}}\big)\big(g_i^{\mathrm{anc}} - g_i^{\mathrm{des}}\big)\right|.$$

Source: introduced here, for the simultaneous score of [C. Collins and X. Didelot, *A
phylogenetic method to perform genome-wide association studies in microbes that accounts for
population structure and recombination* (Materials and methods, Eq. (2))][collins2018phylogenetic],
which sums over the $n_b$ branches of the tree and is stated there for binary genetic data and
binary, discrete or continuous phenotypes, with the states at the inner nodes from ancestral state
reconstruction (Materials and methods, Implementation and Tests of association). -/
def simultaneousScore (pAnc pDes gAnc gDes : β → ℝ) : ℝ :=
  |∑ i, (pAnc i - pDes i) * (gAnc i - gDes i)|

/-- **treeWAS subsequent score of a locus.** Let the branches of a phylogeny be indexed by a
finite set $B$, and for each branch $i$ let $p_i^{\mathrm{anc}}$ and $g_i^{\mathrm{anc}}$ be real
phenotype and genotype states at its ancestral (upper) node and $p_i^{\mathrm{des}}$ and
$g_i^{\mathrm{des}}$ those at its descendant (lower) node; the values that two branches give a node
they share need not agree. The subsequent score is

$$\mathrm{Score}_3 = \left|\sum_{i \in B} \Big[\tfrac43 p_i^{\mathrm{anc}} g_i^{\mathrm{anc}} +
\tfrac23 p_i^{\mathrm{anc}} g_i^{\mathrm{des}} + \tfrac23 p_i^{\mathrm{des}} g_i^{\mathrm{anc}} +
\tfrac43 p_i^{\mathrm{des}} g_i^{\mathrm{des}} - p_i^{\mathrm{anc}} - p_i^{\mathrm{des}} -
g_i^{\mathrm{anc}} - g_i^{\mathrm{des}} + 1\Big]\right|.$$

Source: introduced here, for the subsequent score of [C. Collins and X. Didelot, *A
phylogenetic method to perform genome-wide association studies in microbes that accounts for
population structure and recombination* (Materials and methods, Eq. (3))][collins2018phylogenetic],
which sums over the $n_b$ branches of the tree and is stated there for binary genetic data and
binary, discrete or continuous phenotypes, with the states at the inner nodes from ancestral state
reconstruction (Materials and methods, Implementation and Tests of association). -/
noncomputable def subsequentScore (pAnc pDes gAnc gDes : β → ℝ) : ℝ :=
  |∑ i, (4 / 3 * pAnc i * gAnc i + 2 / 3 * pAnc i * gDes i + 2 / 3 * pDes i * gAnc i +
    4 / 3 * pDes i * gDes i - pAnc i - pDes i - gAnc i - gDes i + 1)|

/-! ### The terminal score -/

/-- **Summand of the treeWAS terminal score as a product.** For real numbers $p$ and $g$,

$$p g + (1 - p)(1 - g) - (1 - p) g - p (1 - g) = (2p - 1)(2g - 1).$$

Source: derived here, for the summand of the terminal score of [C. Collins and X. Didelot, *A
phylogenetic method to perform genome-wide association studies in microbes that accounts for
population structure and recombination* (Materials and methods, Eq. (1))][collins2018phylogenetic].
-/
theorem terminal_summand_eq (p g : ℝ) :
    p * g + (1 - p) * (1 - g) - (1 - p) * g - p * (1 - g) = (2 * p - 1) * (2 * g - 1) := by
  ring

/-- **treeWAS terminal score as a mean of products.** Let the leaves of a phylogeny be indexed by
a finite set $L$, with $n = |L|$ leaves, and let $p_i$ and $g_i$ be real phenotype and genotype
states at leaf $i$. The terminal score
$\mathrm{Score}_1 = \left|\frac1n \sum_{i \in L} [p_i g_i + (1 - p_i)(1 - g_i) - (1 - p_i) g_i -
p_i (1 - g_i)]\right|$ equals

$$\left|\frac1n \sum_{i \in L} (2p_i - 1)(2g_i - 1)\right|,$$

with $\frac1n$ read as $0$ on both sides when there is no leaf.

Source: derived here, for the terminal score of [C. Collins and X. Didelot, *A phylogenetic
method to perform genome-wide association studies in microbes that accounts for population
structure and recombination* (Materials and methods, Eq. (1))][collins2018phylogenetic]. -/
theorem terminalScore_eq (p g : ι → ℝ) :
    terminalScore p g = |(Fintype.card ι : ℝ)⁻¹ * ∑ i, (2 * p i - 1) * (2 * g i - 1)| := by
  simp only [terminalScore, terminal_summand_eq]

/-- **treeWAS terminal score of binary data.** Let the leaves of a phylogeny be indexed by a
finite set $L$, with $n = |L|$ leaves, and let $p_i, g_i \in \{0, 1\}$ be the phenotype and
genotype states at leaf $i$. For $a, b \in \{0, 1\}$ let $n_{ab}$ be the number of leaves $i$ with
$p_i = a$ and $g_i = b$. Then the terminal score
$\mathrm{Score}_1 = \left|\frac1n \sum_{i \in L} [p_i g_i + (1 - p_i)(1 - g_i) - (1 - p_i) g_i -
p_i (1 - g_i)]\right|$ satisfies

$$\mathrm{Score}_1 = \frac{|n_{11} + n_{00} - n_{10} - n_{01}|}{n},$$

with $\frac1n$ in the score and the quotient read as $0$ when there is no leaf.

Source: derived here; [C. Collins and X. Didelot, *A phylogenetic method to perform genome-wide
association studies in microbes that accounts for population structure and recombination*
(Materials and methods, before Eq. (1))][collins2018phylogenetic] describe the terminal score of
a binary phenotype as a tally of the leaves in each of the four combinations of phenotype and
genotype states, a description they credit to S. K. Sheppard, X. Didelot et al., *Genome-wide
association study identifies vitamin B5 biosynthesis as a host specificity factor in
Campylobacter*, Proc. Natl. Acad. Sci. USA 110 (2013) 11923–11927 (not read; unverified). -/
theorem terminalScore_of_binary {p g : ι → ℝ} (hp : ∀ i, p i = 0 ∨ p i = 1)
    (hg : ∀ i, g i = 0 ∨ g i = 1) :
    terminalScore p g =
      |(#{i | p i = 1 ∧ g i = 1} + #{i | p i = 0 ∧ g i = 0} - #{i | p i = 1 ∧ g i = 0} -
        #{i | p i = 0 ∧ g i = 1} : ℝ)| / Fintype.card ι := by
  have key : ∀ i, (2 * p i - 1) * (2 * g i - 1) =
      ((if p i = 1 ∧ g i = 1 then 1 else 0) + (if p i = 0 ∧ g i = 0 then 1 else 0) -
        (if p i = 1 ∧ g i = 0 then 1 else 0) - (if p i = 0 ∧ g i = 1 then 1 else 0) : ℝ) := by
    intro i
    rcases hp i with h | h <;> rcases hg i with h' | h' <;> norm_num [h, h']
  rw [terminalScore_eq]
  simp only [key, sum_sub_distrib, sum_add_distrib, sum_boole]
  rw [abs_mul, abs_inv, Nat.abs_cast, div_eq_inv_mul]

/-! ### The simultaneous score -/

/-- **Branch contribution to the treeWAS simultaneous score, binary states.** Let
$p^{\mathrm{anc}}, p^{\mathrm{des}} \in \{0, 1\}$ be the phenotype states and
$g^{\mathrm{anc}}, g^{\mathrm{des}} \in \{0, 1\}$ the genotype states at the ancestral and
descendant nodes of a branch. Its contribution
$(p^{\mathrm{anc}} - p^{\mathrm{des}})(g^{\mathrm{anc}} - g^{\mathrm{des}})$ to the simultaneous
score is $0$ when $p^{\mathrm{anc}} = p^{\mathrm{des}}$ or $g^{\mathrm{anc}} = g^{\mathrm{des}}$,
that is, when at most one of phenotype and genotype changes along the branch. When both change, it
is $1$ if they change in the same direction,
$p^{\mathrm{des}} - p^{\mathrm{anc}} = g^{\mathrm{des}} - g^{\mathrm{anc}}$, and $-1$ otherwise.

Source: derived here; [C. Collins and X. Didelot, *A phylogenetic method to perform genome-wide
association studies in microbes that accounts for population structure and recombination*
(Materials and methods, before Eq. (2))][collins2018phylogenetic] describe the simultaneous score
of a binary phenotype on a parsimonious reconstruction as the number of branches on which genotype
and phenotype change together, a description they credit to M. R. Farhat, B. J. Shapiro et al.,
*Genomic analysis identifies targets of convergent positive selection in drug-resistant
Mycobacterium tuberculosis*, Nat. Genet. 45 (2013) 1183–1189 (not read; unverified). -/
theorem simultaneous_summand_of_binary {pAnc pDes gAnc gDes : ℝ}
    (hpAnc : pAnc = 0 ∨ pAnc = 1) (hpDes : pDes = 0 ∨ pDes = 1)
    (hgAnc : gAnc = 0 ∨ gAnc = 1) (hgDes : gDes = 0 ∨ gDes = 1) :
    (pAnc - pDes) * (gAnc - gDes) =
      if pAnc ≠ pDes ∧ gAnc ≠ gDes then
        (if pDes - pAnc = gDes - gAnc then 1 else -1)
      else 0 := by
  rcases hpAnc with rfl | rfl <;> rcases hpDes with rfl | rfl <;>
    rcases hgAnc with rfl | rfl <;> rcases hgDes with rfl | rfl <;> norm_num

/-- **treeWAS simultaneous score of binary states.** Let the branches of a phylogeny be indexed by
a finite set $B$, and for each branch $i$ let $p_i^{\mathrm{anc}}, p_i^{\mathrm{des}} \in \{0, 1\}$
be the phenotype states and $g_i^{\mathrm{anc}}, g_i^{\mathrm{des}} \in \{0, 1\}$ the genotype
states at its ancestral and descendant nodes; the values that two branches give a node they share
need not agree. Let $N_+$ be the number of branches $i$ along which both change in the same
direction ($p_i^{\mathrm{anc}} \ne p_i^{\mathrm{des}}$, $g_i^{\mathrm{anc}} \ne g_i^{\mathrm{des}}$
and $p_i^{\mathrm{des}} - p_i^{\mathrm{anc}} = g_i^{\mathrm{des}} - g_i^{\mathrm{anc}}$), and $N_-$
the number along which both change but not in the same direction. Then the simultaneous score
$\mathrm{Score}_2 = \left|\sum_{i \in B} (p_i^{\mathrm{anc}} - p_i^{\mathrm{des}})
(g_i^{\mathrm{anc}} - g_i^{\mathrm{des}})\right|$ equals $|N_+ - N_-|$.

Source: derived here, for the simultaneous score of [C. Collins and X. Didelot, *A phylogenetic
method to perform genome-wide association studies in microbes that accounts for population
structure and recombination* (Materials and methods, Eq. (2))][collins2018phylogenetic]. -/
theorem simultaneousScore_of_binary {pAnc pDes gAnc gDes : β → ℝ}
    (hpAnc : ∀ i, pAnc i = 0 ∨ pAnc i = 1) (hpDes : ∀ i, pDes i = 0 ∨ pDes i = 1)
    (hgAnc : ∀ i, gAnc i = 0 ∨ gAnc i = 1) (hgDes : ∀ i, gDes i = 0 ∨ gDes i = 1) :
    simultaneousScore pAnc pDes gAnc gDes =
      |(#{i | pAnc i ≠ pDes i ∧ gAnc i ≠ gDes i ∧ pDes i - pAnc i = gDes i - gAnc i} -
        #{i | pAnc i ≠ pDes i ∧ gAnc i ≠ gDes i ∧ pDes i - pAnc i ≠ gDes i - gAnc i} : ℝ)| := by
  have key : ∀ i, (pAnc i - pDes i) * (gAnc i - gDes i) =
      ((if pAnc i ≠ pDes i ∧ gAnc i ≠ gDes i ∧ pDes i - pAnc i = gDes i - gAnc i then 1 else 0) -
        (if pAnc i ≠ pDes i ∧ gAnc i ≠ gDes i ∧ pDes i - pAnc i ≠ gDes i - gAnc i then 1 else 0) :
        ℝ) := by
    intro i
    rw [simultaneous_summand_of_binary (hpAnc i) (hpDes i) (hgAnc i) (hgDes i)]
    split_ifs <;> norm_num <;> tauto
  simp only [simultaneousScore, key, sum_sub_distrib, sum_boole]

/-- **When the treeWAS simultaneous score counts simultaneous changes.** Let the branches of a
phylogeny be indexed by a finite set $B$, and for each branch $i$ let
$p_i^{\mathrm{anc}}, p_i^{\mathrm{des}} \in \{0, 1\}$ be the phenotype states and
$g_i^{\mathrm{anc}}, g_i^{\mathrm{des}} \in \{0, 1\}$ the genotype states at its ancestral and
descendant nodes; the values that two branches give a node they share need not agree. Let $N_+$ be
the number of branches $i$ along which both change in the same direction
($p_i^{\mathrm{anc}} \ne p_i^{\mathrm{des}}$, $g_i^{\mathrm{anc}} \ne g_i^{\mathrm{des}}$ and
$p_i^{\mathrm{des}} - p_i^{\mathrm{anc}} = g_i^{\mathrm{des}} - g_i^{\mathrm{anc}}$), and $N_-$ the
number along which both change but not in the same direction. Then the simultaneous score
$\mathrm{Score}_2 = \left|\sum_{i \in B} (p_i^{\mathrm{anc}} - p_i^{\mathrm{des}})
(g_i^{\mathrm{anc}} - g_i^{\mathrm{des}})\right|$ equals the number of branches along which both
phenotype and genotype change if and only if $N_+ = 0$ or $N_- = 0$.

Source: derived here; [C. Collins and X. Didelot, *A phylogenetic method to perform genome-wide
association studies in microbes that accounts for population structure and recombination*
(Materials and methods, before Eq. (2))][collins2018phylogenetic] describe the simultaneous score
of a binary phenotype on a parsimonious reconstruction as the number of branches on which genotype
and phenotype change together, a description they credit to M. R. Farhat, B. J. Shapiro et al.,
*Genomic analysis identifies targets of convergent positive selection in drug-resistant
Mycobacterium tuberculosis*, Nat. Genet. 45 (2013) 1183–1189 (not read; unverified). -/
theorem simultaneousScore_eq_card_iff_of_binary {pAnc pDes gAnc gDes : β → ℝ}
    (hpAnc : ∀ i, pAnc i = 0 ∨ pAnc i = 1) (hpDes : ∀ i, pDes i = 0 ∨ pDes i = 1)
    (hgAnc : ∀ i, gAnc i = 0 ∨ gAnc i = 1) (hgDes : ∀ i, gDes i = 0 ∨ gDes i = 1) :
    simultaneousScore pAnc pDes gAnc gDes = #{i | pAnc i ≠ pDes i ∧ gAnc i ≠ gDes i} ↔
      #{i | pAnc i ≠ pDes i ∧ gAnc i ≠ gDes i ∧ pDes i - pAnc i = gDes i - gAnc i} = 0 ∨
        #{i | pAnc i ≠ pDes i ∧ gAnc i ≠ gDes i ∧ pDes i - pAnc i ≠ gDes i - gAnc i} = 0 := by
  rw [simultaneousScore_of_binary hpAnc hpDes hgAnc hgDes]
  set A := #{i | pAnc i ≠ pDes i ∧ gAnc i ≠ gDes i ∧ pDes i - pAnc i = gDes i - gAnc i}
  set C := #{i | pAnc i ≠ pDes i ∧ gAnc i ≠ gDes i ∧ pDes i - pAnc i ≠ gDes i - gAnc i}
  have hsplit : #{i | pAnc i ≠ pDes i ∧ gAnc i ≠ gDes i} = A + C := by
    rw [← card_filter_add_card_filter_not (s := {i | pAnc i ≠ pDes i ∧ gAnc i ≠ gDes i})
      (fun i => pDes i - pAnc i = gDes i - gAnc i), filter_filter, filter_filter]
    simp only [A, C, and_assoc]
  rw [hsplit]
  push_cast
  constructor
  · intro h
    rcases le_total (C : ℝ) A with hle | hle
    · rw [abs_of_nonneg (sub_nonneg.mpr hle)] at h
      right
      exact_mod_cast (by linarith : (C : ℝ) = 0)
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)] at h
      left
      exact_mod_cast (by linarith : (A : ℝ) = 0)
  · rintro (h | h) <;> simp [h]

/-! ### The subsequent score -/

/-- **Summand of the treeWAS subsequent score as an integral along a branch.** Let
$p^{\mathrm{anc}}, g^{\mathrm{anc}}$ and $p^{\mathrm{des}}, g^{\mathrm{des}}$ be real phenotype and
genotype states at the ancestral and descendant nodes of a branch, and interpolate them linearly
along it: $P(s) = p^{\mathrm{anc}} + s(p^{\mathrm{des}} - p^{\mathrm{anc}})$ and
$G(s) = g^{\mathrm{anc}} + s(g^{\mathrm{des}} - g^{\mathrm{anc}})$ for $s \in [0, 1]$. Then

$$\int_0^1 \big(2P(s) - 1\big)\big(2G(s) - 1\big)\,ds = \tfrac43 p^{\mathrm{anc}} g^{\mathrm{anc}} +
\tfrac23 p^{\mathrm{anc}} g^{\mathrm{des}} + \tfrac23 p^{\mathrm{des}} g^{\mathrm{anc}} +
\tfrac43 p^{\mathrm{des}} g^{\mathrm{des}} - p^{\mathrm{anc}} - p^{\mathrm{des}} -
g^{\mathrm{anc}} - g^{\mathrm{des}} + 1.$$

Source: [C. Collins and X. Didelot, *A phylogenetic method to perform genome-wide association
studies in microbes that accounts for population structure and recombination* (S3 Appendix,
Eqs. (1)–(5) and (7))][collins2018phylogenetic], with the branch length set to $1$, as in the
source's final subsequent score (S3 Appendix, after Eq. (7); Materials and methods, Eq. (3)); the
source writes the integrand as $P(s)G(s) + (1 - P(s))(1 - G(s)) - P(s)(1 - G(s)) - (1 - P(s))G(s)$,
the summand of its terminal score at the interpolated states (S3 Appendix, Eq. (3)). -/
theorem subsequent_summand_eq_integral (pAnc pDes gAnc gDes : ℝ) :
    ∫ s in (0 : ℝ)..1,
        (2 * (pAnc + s * (pDes - pAnc)) - 1) * (2 * (gAnc + s * (gDes - gAnc)) - 1) =
      4 / 3 * pAnc * gAnc + 2 / 3 * pAnc * gDes + 2 / 3 * pDes * gAnc + 4 / 3 * pDes * gDes -
        pAnc - pDes - gAnc - gDes + 1 := by
  have h : ∀ s : ℝ,
      (2 * (pAnc + s * (pDes - pAnc)) - 1) * (2 * (gAnc + s * (gDes - gAnc)) - 1) =
        (2 * pAnc - 1) * (2 * gAnc - 1) +
          (2 * (pDes - pAnc) * (2 * gAnc - 1) + 2 * (gDes - gAnc) * (2 * pAnc - 1)) * s +
          4 * (pDes - pAnc) * (gDes - gAnc) * s ^ 2 := by
    intro s
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_id, integral_pow]
  norm_num
  ring

/-- **treeWAS subsequent score as an integral over the tree.** Let the branches of a phylogeny be
indexed by a finite set $B$, for each branch $i$ let $p_i^{\mathrm{anc}}, g_i^{\mathrm{anc}}$ and
$p_i^{\mathrm{des}}, g_i^{\mathrm{des}}$ be real phenotype and genotype states at its ancestral
and descendant nodes (the values that two branches give a node they share need not agree), and let
$P_i(s) = p_i^{\mathrm{anc}} + s(p_i^{\mathrm{des}} - p_i^{\mathrm{anc}})$ and
$G_i(s) = g_i^{\mathrm{anc}} + s(g_i^{\mathrm{des}} - g_i^{\mathrm{anc}})$, for $s \in [0, 1]$, be
their linear interpolations along branch $i$. Then the subsequent score

$$\mathrm{Score}_3 = \left|\sum_{i \in B} \Big[\tfrac43 p_i^{\mathrm{anc}} g_i^{\mathrm{anc}} +
\tfrac23 p_i^{\mathrm{anc}} g_i^{\mathrm{des}} + \tfrac23 p_i^{\mathrm{des}} g_i^{\mathrm{anc}} +
\tfrac43 p_i^{\mathrm{des}} g_i^{\mathrm{des}} - p_i^{\mathrm{anc}} - p_i^{\mathrm{des}} -
g_i^{\mathrm{anc}} - g_i^{\mathrm{des}} + 1\Big]\right|$$

equals

$$\left|\sum_{i \in B} \int_0^1 \big(2P_i(s) - 1\big)\big(2G_i(s) - 1\big)\,ds\right|.$$

Source: [C. Collins and X. Didelot, *A phylogenetic method to perform genome-wide association
studies in microbes that accounts for population structure and recombination* (S3 Appendix,
Eqs. (1)–(5) and (7))][collins2018phylogenetic], with the length of every branch set to $1$, as in
the source's final subsequent score (S3 Appendix, after Eq. (7); Materials and methods, Eq. (3));
the source writes the integrand as
$P_i(s)G_i(s) + (1 - P_i(s))(1 - G_i(s)) - P_i(s)(1 - G_i(s)) - (1 - P_i(s))G_i(s)$, the summand of
its terminal score at the interpolated states (S3 Appendix, Eq. (3)). -/
theorem subsequentScore_eq_abs_sum_integral (pAnc pDes gAnc gDes : β → ℝ) :
    subsequentScore pAnc pDes gAnc gDes =
      |∑ i, ∫ s in (0 : ℝ)..1, (2 * (pAnc i + s * (pDes i - pAnc i)) - 1) *
        (2 * (gAnc i + s * (gDes i - gAnc i)) - 1)| := by
  simp only [subsequentScore, subsequent_summand_eq_integral]

end Domains.Biology.StatisticalGenetics.TreeWASScores
