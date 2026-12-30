/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationGenetics.TwoLocusCoalescent
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Probability.ProductMeasure
public import MathlibExt.Probability.Moments.CorrelationCauchySchwarz

/-!
# Correlation of two-locus coalescence times under partial selfing (wanted statement)

The diploid Wright–Fisher model with partial self-fertilization and recombination is built here
from its reproduction rule. Going back one generation, each individual draws its parents and,
for each of its two chromosomes, the parental chromosome it copies, independently across
individuals and generations. The ancestral lineage of a gene copy follows these choices, and the
coalescence time of two copies at a locus is the first generation in which their ancestral copies
are the same. The target statement gives the single-locus means and limit laws, and the
large-population limits of the correlation of the coalescence times at two loci, for three ways
of sampling the copies and four scalings of the selfing and recombination probabilities.

## Conventions

The population has `N` individuals `Fin N`, each with two chromosomes `Fin 2`, and a gene copy
is located by an individual and a chromosome. Locus `0` is the page's locus `i` and locus `1`
its locus `j`. The statement takes `N = n + 2`, so that individuals `0` and `1` are distinct.
The correlation is `CDIS.correlation`, and the classical covariance of the coalescence times at
two linked loci is `twoLocusCov`.

## References

* [David Kogan, Dimitrios Diamantidis, John Wakeley and Wai-Tong Louis Fan, *Correlation of
  coalescence times in a diploid Wright–Fisher model with recombination and
  selfing*][kogan2023correlation] (Numbering as in the preprint arXiv:2310.12435v1: Section 2
  (model), Lemmas 1–2, Theorems 1–2, Corollaries 1–2, Section 4.3 (equation (19))) (not read;
  unverified)
-/

@[expose] public section

set_option autoImplicit false

namespace WantedExt.Biology.SelfingTwoLocusCoalescenceWanted

open MeasureTheory ProbabilityTheory Filter Asymptotics Topology
open MathlibExt.Biology.PopulationGenetics.TwoLocusCoalescent
open scoped ENNReal

/-- **Reproduction choice of an individual.** In the diploid Wright–Fisher model of a population
of $N$ individuals with partial self-fertilization and recombination, going back one generation,
the choice of an individual records, for each of its two chromosomes, the parent the chromosome
comes from, the chromosome of that parent that it copies at the first locus, and whether it is a
recombinant, which copies the second locus from the other chromosome of the same parent.

In the Lean form, a selfed individual is one whose two chromosomes come from the same parent;
this Lean form is introduced here.

Source: as defined on the repository page
`correlation-of-two-locus-coalescence-times-under-selfing-and-recombination.md` in the folder
`linked-coalescence-times-under-partial-selfing/` of
`graph/roadmap/Biology/coalescent-theory/two-locus-coalescent/`, which credits [David Kogan,
Dimitrios Diamantidis, John Wakeley and Wai-Tong Louis Fan, *Correlation of coalescence times in
a diploid Wright–Fisher model with recombination and selfing*][kogan2023correlation] (Numbering as
in the preprint arXiv:2310.12435v1, <https://arxiv.org/abs/2310.12435v1>: Section 2 (model),
Lemmas 1–2, Theorems 1–2, Corollaries 1–2, Section 4.3 (equation (19))) (not read; unverified). -/
structure Choice (N : ℕ) where
  /-- The parent that each chromosome comes from. -/
  parent : Fin 2 → Fin N
  /-- The chromosome of that parent that each chromosome copies at the first locus. -/
  chrom : Fin 2 → Fin 2
  /-- Whether each chromosome is a recombinant. -/
  recomb : Fin 2 → Bool
deriving Fintype

-- The choices are finitely many, with every set measurable.
instance instMeasurableSpaceChoice (N : ℕ) : MeasurableSpace (Choice N) := ⊤

/-- **Pedigree of the diploid Wright–Fisher model with partial selfing and recombination.** For a
population of $N \ge 2$ individuals, a selfing probability $s$ and a recombination probability
$r$ in $[0, 1]$, the law of the reproduction choices of all individuals in all generations, going
back in time from the sample. The choices are independent. An individual has a single parent,
uniformly chosen, with probability $s$, and otherwise two distinct parents, uniformly chosen.
Each of its two chromosomes copies, at the first locus, a uniformly chosen chromosome of its
parent, and is independently a recombinant with probability $r$, in which case it copies the
second locus from the other chromosome of that parent and otherwise from the same one.

In the Lean form, the choice of individual $k$ in generation $g$, counted back from the sample,
is the coordinate $(g, k)$; the two parents of an outcrossed individual form an ordered pair, the
first giving its chromosome $0$ and the second its chromosome $1$, which the page leaves
implicit; this Lean form is introduced here. The hypotheses $N \ge 2$ and $s, r \in [0, 1]$ are
the page's domain of the parameters; the formula does not use them.

Source: as defined on the repository page
`correlation-of-two-locus-coalescence-times-under-selfing-and-recombination.md` in the folder
`linked-coalescence-times-under-partial-selfing/` of
`graph/roadmap/Biology/coalescent-theory/two-locus-coalescent/`, which credits [David Kogan,
Dimitrios Diamantidis, John Wakeley and Wai-Tong Louis Fan, *Correlation of coalescence times in
a diploid Wright–Fisher model with recombination and selfing*][kogan2023correlation] (Numbering as
in the preprint arXiv:2310.12435v1, <https://arxiv.org/abs/2310.12435v1>: Section 2 (model),
Lemmas 1–2, Theorems 1–2, Corollaries 1–2, Section 4.3 (equation (19))) (not read; unverified). -/
noncomputable def pedigree (N : ℕ) (_hN : 2 ≤ N) (s r : ℝ) (_hs : s ∈ Set.Icc (0 : ℝ) 1)
    (_hr : r ∈ Set.Icc (0 : ℝ) 1) : Measure (ℕ × Fin N → Choice N) :=
  Measure.infinitePi fun _ =>
    ∑ c : Choice N,
      ENNReal.ofReal ((if c.parent 0 = c.parent 1 then s / N else (1 - s) / (N * (N - 1))) / 4 *
        ∏ k, if c.recomb k then r else 1 - r) • Measure.dirac c

/-- **Ancestral lineage of a gene copy.** In a pedigree of a population of $N$ individuals, the
location, an individual and one of its two chromosomes, of the ancestor $g$ generations back of
the gene copy at a locus found at a location $x$. Going back one generation, a copy moves to the
parent that its chromosome comes from, onto the chromosome of that parent that its chromosome
copies at this locus: a recombinant chromosome copies, at the second locus, the parental
chromosome other than the one it copies at the first.

In the Lean form, the loci are $0$ and $1$, and a pedigree gives the reproduction choice of each
individual in each generation; this Lean form is introduced here.

Source: as defined on the repository page
`correlation-of-two-locus-coalescence-times-under-selfing-and-recombination.md` in the folder
`linked-coalescence-times-under-partial-selfing/` of
`graph/roadmap/Biology/coalescent-theory/two-locus-coalescent/`, which credits [David Kogan,
Dimitrios Diamantidis, John Wakeley and Wai-Tong Louis Fan, *Correlation of coalescence times in
a diploid Wright–Fisher model with recombination and selfing*][kogan2023correlation] (Numbering as
in the preprint arXiv:2310.12435v1, <https://arxiv.org/abs/2310.12435v1>: Section 2 (model),
Lemmas 1–2, Theorems 1–2, Corollaries 1–2, Section 4.3 (equation (19))) (not read; unverified). -/
def ancestor {N : ℕ} (ω : ℕ × Fin N → Choice N) (ℓ : Fin 2) (x : Fin N × Fin 2) :
    ℕ → Fin N × Fin 2
  | 0 => x
  | g + 1 =>
    let y := ancestor ω ℓ x g
    let c := ω (g, y.1)
    (c.parent y.2, if ℓ = 1 ∧ c.recomb y.2 = true then Fin.rev (c.chrom y.2) else c.chrom y.2)

/-- **Pairwise coalescence time.** In a pedigree of a population of $N$ individuals, which gives
the reproduction choice of each individual in each generation, the coalescence time of two gene
copies at a locus, found at locations $x$ and $y$, a location being an individual and one of its
two chromosomes: the least number of generations back at which their ancestral copies are the
same, and $\infty$ if there is none. Going back one generation, a copy moves to the parent that
its chromosome comes from, onto the parental chromosome that its chromosome copies at the locus.

Source: as defined on the repository page
`correlation-of-two-locus-coalescence-times-under-selfing-and-recombination.md` in the folder
`linked-coalescence-times-under-partial-selfing/` of
`graph/roadmap/Biology/coalescent-theory/two-locus-coalescent/`, which credits [David Kogan,
Dimitrios Diamantidis, John Wakeley and Wai-Tong Louis Fan, *Correlation of coalescence times in
a diploid Wright–Fisher model with recombination and selfing*][kogan2023correlation] (Numbering as
in the preprint arXiv:2310.12435v1, <https://arxiv.org/abs/2310.12435v1>: Section 2 (model),
Lemmas 1–2, Theorems 1–2, Corollaries 1–2, Section 4.3 (equation (19))) (not read; unverified). -/
noncomputable def coalescenceTime {N : ℕ} (ω : ℕ × Fin N → Choice N) (ℓ : Fin 2)
    (x y : Fin N × Fin 2) : ℕ∞ :=
  ⨅ (g : ℕ) (_ : ancestor ω ℓ x g = ancestor ω ℓ y g), (g : ℕ∞)

/-- **Correlation of two-locus coalescence times.** In the diploid Wright–Fisher model of a
population of $N \ge 2$ individuals with selfing probability $s$ and recombination probability
$r$, in which, going back one generation, each individual has a single uniformly chosen parent
with probability $s$ and otherwise two distinct uniformly chosen parents, and each of its
chromosomes copies a uniformly chosen chromosome of its parent, the second locus coming from the
other chromosome when the chromosome is a recombinant, which it is with probability $r$: the
correlation
$\operatorname{Corr}[T_i, T_j]$ of the coalescence time $T_i$ of two copies at the first locus,
found at locations $x_i$ and $y_i$, and the coalescence time $T_j$ of two copies at the second
locus, found at locations $x_j$ and $y_j$, a location being an individual and one of its two
chromosomes: their covariance divided by the product of their standard deviations.

In the Lean form, the coalescence times are taken as real numbers, with $\infty$ read as $0$,
and the correlation is $0$ when a standard deviation is zero, as when $x_i = y_i$; this Lean form
is introduced here. The hypotheses $N \ge 2$ and $s, r \in [0, 1]$ are the page's domain of the
parameters; the formula uses them only to form the pedigree.

Source: as defined on the repository page
`correlation-of-two-locus-coalescence-times-under-selfing-and-recombination.md` in the folder
`linked-coalescence-times-under-partial-selfing/` of
`graph/roadmap/Biology/coalescent-theory/two-locus-coalescent/`, which credits [David Kogan,
Dimitrios Diamantidis, John Wakeley and Wai-Tong Louis Fan, *Correlation of coalescence times in
a diploid Wright–Fisher model with recombination and selfing*][kogan2023correlation] (Numbering as
in the preprint arXiv:2310.12435v1, <https://arxiv.org/abs/2310.12435v1>: Section 2 (model),
Lemmas 1–2, Theorems 1–2, Corollaries 1–2, Section 4.3 (equation (19))) (not read; unverified). -/
noncomputable def timeCorrelation (N : ℕ) (hN : 2 ≤ N) (s r : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) (xi yi xj yj : Fin N × Fin 2) : ℝ :=
  CDIS.correlation (fun ω => ((coalescenceTime ω 0 xi yi : ℕ∞) : ℝ≥0∞).toReal)
    (fun ω => ((coalescenceTime ω 1 xj yj : ℕ∞) : ℝ≥0∞).toReal) (pedigree N hN s r hs hr)

-- The page's sequences `σ̃ / N` and `ρ̃ / N`, capped at `1`, are probabilities.
theorem min_div_mem_Icc {a : ℝ} (ha : 0 < a) (n : ℕ) :
    min (a / ((n : ℝ) + 2)) 1 ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (div_nonneg ha.le (by positivity)) zero_le_one, min_le_right _ _⟩

/-- **Correlation of two-locus coalescence times under partial selfing and recombination.**
Consider the diploid Wright–Fisher model of $N \ge 2$ individuals with selfing probability $s_N$
and recombination probability $r_N$. For two gene copies at one locus let $T$ be their
coalescence time in generations, and for two loci $i$ and $j$, with two copies at each, let $T_i$
and $T_j$ be the two coalescence times. The copies are sampled in one of three configurations:
$q_{12}$ takes both chromosomes of one individual at both loci, $q_{11}$ one chromosome from each
of two individuals at both loci, and $q_5$ both chromosomes of one individual at locus $i$ and
both chromosomes of another at locus $j$. Write $R = (1-r)^2 + r^2$. The repository page states
that:

1. two copies in the same individual and two copies in different individuals have
   $\mathbb{E}_{\rm same}[T] = 2(1-s_N)N + 2$ and $\mathbb{E}_{\rm diff}[T] = (2-s_N)N + 1$, and
   for fixed $s_N = s \in [0, 1)$, as $N \to \infty$,
   $\Pr_{\rm diff}(T > Nt) \to e^{-t/(2-s)}$ and
   $\Pr_{\rm same}(T > Nt) \to \frac{2(1-s)}{2-s} e^{-t/(2-s)}$;
2. for $\tilde\sigma, \tilde\rho > 0$, $s_N = \tilde\sigma/N$ and $r_N = \tilde\rho/N$, as
   $N \to \infty$, $\operatorname{Corr}_{q_{11}}$ and $\operatorname{Corr}_{q_{12}}$ tend to
   $\frac{2\tilde\rho + 9}{8\tilde\rho^2 + 26\tilde\rho + 9}$, which with $\rho = 4Nr_N$ is the
   classical $\frac{\rho + 18}{\rho^2 + 13\rho + 18}$, and $\operatorname{Corr}_{q_5}$ tends to
   $\frac{2}{8\tilde\rho^2 + 26\tilde\rho + 9}$;
3. for $s \in [0, 1)$, $\tilde\rho > 0$, $s_N = s$ and $r_N = \tilde\rho/N$, with
   $D_s = 8\tilde\rho^2(1-s)^2 + 26\tilde\rho(1-s) + 9$, as $N \to \infty$,
   $\operatorname{Corr}_{q_5} \to \frac{2(1-s)}{D_s}$,
   $\operatorname{Corr}_{q_{11}} \to \frac{2\tilde\rho(1-s) + 9}{D_s}$ and
   $\operatorname{Corr}_{q_{12}} \to
   \frac{4\tilde\rho^2 s(1-s)^2 + 12\tilde\rho s(1-s) + 2\tilde\rho(1-s) + 9}{D_s}$;
4. for $\tilde\sigma > 0$, $r \in (0, 1]$, $s_N = \tilde\sigma/N$ and $r_N = r$, as
   $N \to \infty$, $\operatorname{Corr}_{q_{11}} \sim \frac{R}{2r(2-r)}\frac{1}{N}$,
   $\operatorname{Corr}_{q_{12}} \sim
   \frac{R(2r\tilde\sigma - 2r - r^2\tilde\sigma + r^2 + 1)}{2r(2-r)}\frac{1}{N}$ and
   $\operatorname{Corr}_{q_5} = O(N^{-2})$;
5. for $s \in [0, 1)$, $r \in (0, 1]$, $s_N = s$ and $r_N = r$, as $N \to \infty$,
   $\operatorname{Corr}_{q_5}$ and $\operatorname{Corr}_{q_{11}}$ are $O(1/N)$, and
   $\operatorname{Corr}_{q_{12}} \to \frac{(2-s)^2}{2(2-sR)} + s - 1$;
6. for every $N \ge 2$, with no recombination ($r_N = 0$),
   $\operatorname{Corr}_{q_{11}} = \operatorname{Corr}_{q_{12}} = 1$, and with total selfing
   ($s_N = 1$), $\operatorname{Corr}_{q_{12}} = \frac{3}{1 + 2r_N - 2r_N^2} - 2$.

The value of $\operatorname{Corr}_{q_5}$ in item 3 is the page's: the page notes that the
preprint prints $\frac{2}{D_s}$, which does not follow from the preprint's own Theorem 1(ii) and
Lemma 1.

In the Lean statement, the population size is $N = n + 2$, the copies are located in individuals
$0$ and $1$, locus $i$ is $0$ and locus $j$ is $1$, and the sequences $\tilde\sigma/N$ and
$\tilde\rho/N$ are capped at $1$, which changes them for finitely many $N$ only. The single-locus
results are stated at both loci and, for the limit laws, for every sequence of recombination
probabilities, since the page's single-locus results involve none. The limit for two copies in
the same individual is taken for $t > 0$: at $t = 0$ the probability is $1$, while the limit is
below $1$ when $s > 0$; and the limit for two copies in different individuals is taken for
$t \ge 0$, since for $t < 0$ the probability is $1$ while $e^{-t/(2-s)} > 1$. The page reads the
limit for the same individual as instant coalescence, on the scale of $N$ generations, with
probability $\frac{s}{2-s}$. Here $a_N \sim b_N$ means that $a_N / b_N \to 1$,
and $O$ is the usual bound up to a constant for all large $N$.

Source: as stated on the repository page
`correlation-of-two-locus-coalescence-times-under-selfing-and-recombination.md` in the folder
`linked-coalescence-times-under-partial-selfing/` of
`graph/roadmap/Biology/coalescent-theory/two-locus-coalescent/`, which credits [David Kogan,
Dimitrios Diamantidis, John Wakeley and Wai-Tong Louis Fan, *Correlation of coalescence times in
a diploid Wright–Fisher model with recombination and selfing*][kogan2023correlation] (Numbering as
in the preprint arXiv:2310.12435v1, <https://arxiv.org/abs/2310.12435v1>: Section 2 (model),
Lemmas 1–2, Theorems 1–2, Corollaries 1–2, Section 4.3 (equation (19))) (not read; unverified). -/
theorem_wanted twoLocus_coalescenceTime_correlation_selfing :
    -- 1. single-locus means
    (∀ (n : ℕ) (s r : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) (ℓ : Fin 2),
      ∫⁻ ω, ((coalescenceTime ω ℓ (0, 0) (0, 1) : ℕ∞) : ℝ≥0∞)
          ∂pedigree (n + 2) (Nat.le_add_left 2 n) s r hs hr =
          ENNReal.ofReal (2 * (1 - s) * ((n : ℝ) + 2) + 2) ∧
        ∀ c c' : Fin 2,
          ∫⁻ ω, ((coalescenceTime ω ℓ (0, c) (1, c') : ℕ∞) : ℝ≥0∞)
              ∂pedigree (n + 2) (Nat.le_add_left 2 n) s r hs hr =
            ENNReal.ofReal ((2 - s) * ((n : ℝ) + 2) + 1)) ∧
    -- 1. single-locus limit laws
    (∀ (s : ℝ) (r : ℕ → ℝ) (t : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1)
        (hr : ∀ n, r n ∈ Set.Icc (0 : ℝ) 1) (ℓ : Fin 2),
      (0 ≤ t → Tendsto (fun n : ℕ =>
          (pedigree (n + 2) (Nat.le_add_left 2 n) s (r n) ⟨hs0, hs1.le⟩ (hr n)).real
            {ω | ENNReal.ofReal (((n : ℝ) + 2) * t) <
              ((coalescenceTime ω ℓ (0, 0) (1, 0) : ℕ∞) : ℝ≥0∞)})
        atTop (𝓝 (Real.exp (-t / (2 - s))))) ∧
      (0 < t → Tendsto (fun n : ℕ =>
          (pedigree (n + 2) (Nat.le_add_left 2 n) s (r n) ⟨hs0, hs1.le⟩ (hr n)).real
            {ω | ENNReal.ofReal (((n : ℝ) + 2) * t) <
              ((coalescenceTime ω ℓ (0, 0) (0, 1) : ℕ∞) : ℝ≥0∞)})
        atTop (𝓝 (2 * (1 - s) / (2 - s) * Real.exp (-t / (2 - s)))))) ∧
    -- 2. selfing and recombination of order 1/N
    (∀ (σ ρ : ℝ) (hσ : 0 < σ) (hρ : 0 < ρ),
      Tendsto (fun n : ℕ => timeCorrelation (n + 2) (Nat.le_add_left 2 n)
          (min (σ / ((n : ℝ) + 2)) 1) (min (ρ / ((n : ℝ) + 2)) 1) (min_div_mem_Icc hσ n)
          (min_div_mem_Icc hρ n) (0, 0) (1, 0) (0, 0) (1, 0))
        atTop (𝓝 ((2 * ρ + 9) / (8 * ρ ^ 2 + 26 * ρ + 9))) ∧
      Tendsto (fun n : ℕ => timeCorrelation (n + 2) (Nat.le_add_left 2 n)
          (min (σ / ((n : ℝ) + 2)) 1) (min (ρ / ((n : ℝ) + 2)) 1) (min_div_mem_Icc hσ n)
          (min_div_mem_Icc hρ n) (0, 0) (0, 1) (0, 0) (0, 1))
        atTop (𝓝 ((2 * ρ + 9) / (8 * ρ ^ 2 + 26 * ρ + 9))) ∧
      (2 * ρ + 9) / (8 * ρ ^ 2 + 26 * ρ + 9) = twoLocusCov (4 * ρ) ∧
      Tendsto (fun n : ℕ => timeCorrelation (n + 2) (Nat.le_add_left 2 n)
          (min (σ / ((n : ℝ) + 2)) 1) (min (ρ / ((n : ℝ) + 2)) 1) (min_div_mem_Icc hσ n)
          (min_div_mem_Icc hρ n) (0, 0) (0, 1) (1, 0) (1, 1))
        atTop (𝓝 (2 / (8 * ρ ^ 2 + 26 * ρ + 9)))) ∧
    -- 3. constant selfing, recombination of order 1/N
    (∀ (s ρ : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (hρ : 0 < ρ),
      Tendsto (fun n : ℕ => timeCorrelation (n + 2) (Nat.le_add_left 2 n) s
          (min (ρ / ((n : ℝ) + 2)) 1) ⟨hs0, hs1.le⟩ (min_div_mem_Icc hρ n)
          (0, 0) (0, 1) (1, 0) (1, 1))
        atTop (𝓝 (2 * (1 - s) / (8 * ρ ^ 2 * (1 - s) ^ 2 + 26 * ρ * (1 - s) + 9))) ∧
      Tendsto (fun n : ℕ => timeCorrelation (n + 2) (Nat.le_add_left 2 n) s
          (min (ρ / ((n : ℝ) + 2)) 1) ⟨hs0, hs1.le⟩ (min_div_mem_Icc hρ n)
          (0, 0) (1, 0) (0, 0) (1, 0))
        atTop (𝓝 ((2 * ρ * (1 - s) + 9) / (8 * ρ ^ 2 * (1 - s) ^ 2 + 26 * ρ * (1 - s) + 9))) ∧
      Tendsto (fun n : ℕ => timeCorrelation (n + 2) (Nat.le_add_left 2 n) s
          (min (ρ / ((n : ℝ) + 2)) 1) ⟨hs0, hs1.le⟩ (min_div_mem_Icc hρ n)
          (0, 0) (0, 1) (0, 0) (0, 1))
        atTop (𝓝 ((4 * ρ ^ 2 * s * (1 - s) ^ 2 + 12 * ρ * s * (1 - s) + 2 * ρ * (1 - s) + 9) /
          (8 * ρ ^ 2 * (1 - s) ^ 2 + 26 * ρ * (1 - s) + 9)))) ∧
    -- 4. selfing of order 1/N, constant recombination
    (∀ (σ r : ℝ) (hσ : 0 < σ) (hr0 : 0 < r) (hr1 : r ≤ 1),
      (fun n : ℕ => timeCorrelation (n + 2) (Nat.le_add_left 2 n) (min (σ / ((n : ℝ) + 2)) 1) r
          (min_div_mem_Icc hσ n) ⟨hr0.le, hr1⟩ (0, 0) (1, 0) (0, 0) (1, 0)) ~[atTop]
        (fun n : ℕ => ((1 - r) ^ 2 + r ^ 2) / (2 * r * (2 - r)) / ((n : ℝ) + 2)) ∧
      (fun n : ℕ => timeCorrelation (n + 2) (Nat.le_add_left 2 n) (min (σ / ((n : ℝ) + 2)) 1) r
          (min_div_mem_Icc hσ n) ⟨hr0.le, hr1⟩ (0, 0) (0, 1) (0, 0) (0, 1)) ~[atTop]
        (fun n : ℕ => ((1 - r) ^ 2 + r ^ 2) * (2 * r * σ - 2 * r - r ^ 2 * σ + r ^ 2 + 1) /
          (2 * r * (2 - r)) / ((n : ℝ) + 2)) ∧
      (fun n : ℕ => timeCorrelation (n + 2) (Nat.le_add_left 2 n) (min (σ / ((n : ℝ) + 2)) 1) r
          (min_div_mem_Icc hσ n) ⟨hr0.le, hr1⟩ (0, 0) (0, 1) (1, 0) (1, 1)) =O[atTop]
        (fun n : ℕ => 1 / ((n : ℝ) + 2) ^ 2)) ∧
    -- 5. constant selfing and recombination
    (∀ (s r : ℝ) (hs0 : 0 ≤ s) (hs1 : s < 1) (hr0 : 0 < r) (hr1 : r ≤ 1),
      (fun n : ℕ => timeCorrelation (n + 2) (Nat.le_add_left 2 n) s r ⟨hs0, hs1.le⟩ ⟨hr0.le, hr1⟩
          (0, 0) (0, 1) (1, 0) (1, 1)) =O[atTop] (fun n : ℕ => 1 / ((n : ℝ) + 2)) ∧
      (fun n : ℕ => timeCorrelation (n + 2) (Nat.le_add_left 2 n) s r ⟨hs0, hs1.le⟩ ⟨hr0.le, hr1⟩
          (0, 0) (1, 0) (0, 0) (1, 0)) =O[atTop] (fun n : ℕ => 1 / ((n : ℝ) + 2)) ∧
      Tendsto (fun n : ℕ => timeCorrelation (n + 2) (Nat.le_add_left 2 n) s r ⟨hs0, hs1.le⟩
          ⟨hr0.le, hr1⟩ (0, 0) (0, 1) (0, 0) (0, 1))
        atTop (𝓝 ((2 - s) ^ 2 / (2 * (2 - s * ((1 - r) ^ 2 + r ^ 2))) + s - 1))) ∧
    -- 6. no recombination, and total selfing
    (∀ (n : ℕ) (s : ℝ) (hs : s ∈ Set.Icc (0 : ℝ) 1),
      timeCorrelation (n + 2) (Nat.le_add_left 2 n) s 0 hs ⟨le_rfl, zero_le_one⟩
          (0, 0) (1, 0) (0, 0) (1, 0) = 1 ∧
        timeCorrelation (n + 2) (Nat.le_add_left 2 n) s 0 hs ⟨le_rfl, zero_le_one⟩
          (0, 0) (0, 1) (0, 0) (0, 1) = 1) ∧
    ∀ (n : ℕ) (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) 1),
      timeCorrelation (n + 2) (Nat.le_add_left 2 n) 1 r ⟨zero_le_one, le_rfl⟩ hr
          (0, 0) (0, 1) (0, 0) (0, 1) = 3 / (1 + 2 * r - 2 * r ^ 2) - 2

end WantedExt.Biology.SelfingTwoLocusCoalescenceWanted
