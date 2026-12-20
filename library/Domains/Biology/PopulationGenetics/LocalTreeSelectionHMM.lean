/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Coalescent.BlockCounting
public import MathlibExt.Probability.MarkovChain.InhomogeneousForwardBackward

/-!
# Structured-coalescent HMM for a local tree under selection

Stern, Wilton and Nielsen (CLUES) compute the likelihood of a selection coefficient $s$ from the
local genealogy at a biallelic site, labeled by which branches carry the derived allele. Time is
cut at epoch boundaries $0 = t_0 < t_1 < \dots$ (in generations before the present; the
definitions below do not need the order); on epoch $i$, the interval $(t_i, t_{i+1}]$, the
derived-allele frequency $X_i$ and the diploid population size $N_i$ are constant. Going back in
time, the lineages of each allelic class coalesce only among themselves, as in a population whose
size is that of the class (`classSize`):

$$z^{\mathrm{der}}_i = N_i X_i, \qquad z^{\mathrm{anc}}_i = N_i (1 - X_i),
  \qquad z^{\mathrm{mix}}_i = N_i,$$

the mixed class being the whole population older than the mutation. The factor for $a$ lineages
leaving $b$ ancestors over epoch $i$ is Tavaré's formula (`lineageProb`) at the coalescent time
$\Delta\tau_i = (t_{i+1} - t_i) / (2 z_i)$ (`coalescentTime`). Given the lineage counts
$C^{\mathrm{der}}_i, C^{\mathrm{anc}}_i, C^{\mathrm{mix}}_i$ at the boundaries (`LineageData`) and
the trajectory $X$, the probability of the counts over $K$ epochs (`treeLikelihood`) is

$$P(C \mid X, N) = \prod_{i < i^*} P(C^{\mathrm{der}}_{i+1} \mid C^{\mathrm{der}}_i,
  z^{\mathrm{der}}_i)\, P(C^{\mathrm{anc}}_{i+1} \mid C^{\mathrm{anc}}_i, z^{\mathrm{anc}}_i)
  \prod_{i^* \le i < K} P(C^{\mathrm{mix}}_{i+1} \mid C^{\mathrm{mix}}_i, z^{\mathrm{mix}}_i),$$

where $i^* = \max\{i < K : X_i > 0\}$ (`mutationEpoch`; $0$ when no $X_i$ is positive).

Over $K = n + 1$ epochs, the trajectory takes values in a finite set $\sigma$ of frequency states,
with initial weights `init` for $X_0$ and transition weights `trans i` from epoch $i$ to epoch
$i + 1$ (`TrajectoryChain`), which in the source depend on $s$. A state path $x$ has the weight
$P(X = x \mid s)$ (`trajectoryProb`), a probability when `init` and each `trans i y` are
probability vectors, and the likelihood of $s$ is the weighted sum
$P(C \mid s) = \sum_x P(C \mid X = x)\, P(X = x \mid s)$ (`likelihood`). Along a
trajectory on which the allele, once absent going back in time, stays absent, the factor of
epoch $i < n$ depends only on $X_i$ and on whether $X_{i+1} > 0$ (`treeLikelihood_freqPath_eq`).
When the chain gives weight $0$ to every other move (`AbsenceAbsorbing`: the allele arises once),
each term $P(C \mid X = x)\, P(X = x \mid s)$ is a path weight for the step weights `stepWeight`
times the mixed factor of epoch $n$, so the likelihood is computed by recursions that marginalize
one epoch at a time, and the posterior marginal of the frequency in epoch $i$ is
$P(X_i = y \mid C, s) = b_i(y) f_i(y) / \sum_{y'} b_i(y') f_i(y')$.

## Main definitions

* `classSize`, `coalescentTime`, `lineageProb`: the class sizes, coalescent times and Tavaré
  factors.
* `LineageData.classFactor`, `mutationEpoch`, `treeLikelihood`: the factor of a class on an
  epoch, $i^*$ and $P(C \mid X, N)$.
* `TrajectoryChain`, `trajectoryProb`, `likelihood`, `posterior`: the initial and transition
  weights, the path weight $P(X = x \mid s)$, the weighted sum $P(C \mid s)$ and the ratio
  $P(X_i = y \mid C, s)$.
* `stepWeight`, `backwardMsg`, `forwardMsg`: the step weights and the messages $b_i$ (computed
  from the present back to epoch $i$) and $f_i$ (from the oldest epoch forward to epoch $i$).

## Main results

* `lineageProb_eq_tavareProb`: for $b \ge 1$ the factor is `tavareProb a b Δτ`;
  `lineageProb_eq_exp_blockCountingGenerator`: for $1 \le b \le a \le n$ it is the entry
  $(a, b)$ of $\exp(\Delta\tau\, G_n)$, with $G_n$ the rate matrix of Kingman's block-counting
  process on $\{0, \dots, n\}$.
* `treeLikelihood_freqPath_eq`: the epoch factors of $P(C \mid X, N)$ along a trajectory on
  which the allele stays absent once absent.
* `backwardMsg_succ`, `forwardMsg_of_lt`: one epoch of each recursion;
  `likelihood_eq_sum_backwardMsg`, `likelihood_eq_sum_forwardMsg`: **the two recursions compute
  $P(C \mid s)$**; `likelihood_eq_sum_backwardMsg_mul_forwardMsg`: at every epoch,
  $P(C \mid s) = \sum_y b_i(y) f_i(y)$.
* `posterior_eq`: **the posterior marginal of the frequency in epoch $i$**.

The normal approximation of the source for large class sizes or short epochs, and the operation
count of the recursions, are not formalized.

## References

* A. J. Stern, P. R. Wilton and R. Nielsen, "An approximate full-likelihood method for inferring
  selection and allele frequency trajectories from DNA sequence data", PLoS Genet. 15 (2019)
  e1008384, Materials and methods, Eqs. (1)–(4), (8)–(10), and S1 Text, Section 1.3.
  https://doi.org/10.1371/journal.pgen.1008384
* S. Tavaré, "Line-of-descent and genealogical processes, and their applications in population
  genetics models", Theor. Popul. Biol. 26 (1984) 119–164.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.PopulationGenetics.LocalTreeSelectionHMM

open Finset MathlibExt.Probability.InhomogeneousPathSums
open MathlibExt.Biology.PopulationGenetics.Coalescent.KingmanBlockCounting
  (tavareProb blockCountingGenerator exp_blockCountingGenerator_apply)

/-! ## The structured coalescent given the trajectory -/

/-- **Allelic classes.** The lineages of the local tree are derived (`der`) or ancestral (`anc`)
while the derived allele exists, and form one mixed class (`mix`) older than the mutation.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, "Coalescent model for a site under selection" (the derived, ancestral and mixed
processes). -/
inductive AlleleClass where
  /-- The lineages carrying the derived allele. -/
  | der
  /-- The lineages carrying the ancestral allele. -/
  | anc
  /-- All lineages older than the mutation. -/
  | mix
  deriving DecidableEq

/-- **Size of an allelic class.** In an epoch with diploid population size $N$ and derived-allele
frequency $x$, the derived, ancestral and mixed classes have sizes $N x$, $N (1 - x)$ and $N$.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, Eq. (4). -/
def classSize (N x : ℝ) : AlleleClass → ℝ
  | .der => N * x
  | .anc => N * (1 - x)
  | .mix => N

/-- **Coalescent time of an epoch.** An epoch of $\Delta t$ generations in a class of size $z$
lasts $\Delta\tau = \Delta t / (2 z)$ coalescent time units.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, Eqs. (3) and (8). -/
noncomputable def coalescentTime (Δt z : ℝ) : ℝ := Δt / (2 * z)

/-- **Tavaré's factor for the lineages of a class.** Tavaré's formula for the probability that
$a$ lineages leave $b \ge 1$ ancestors after coalescent time $\Delta\tau$, written as in the
source (at $b = 0$ it is $1$, not a probability):

$$P(b \mid a) = \sum_{k=b}^{a} e^{-\binom k2 \Delta\tau}\,
  \frac{(2k-1)(-1)^{k-b}}{b!\,(k-b)!\,(k+b-1)} \prod_{l=0}^{k-1} \frac{(b+l)(a-l)}{a+l}.$$

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, Eq. (3). -/
noncomputable def lineageProb (a b : ℕ) (Δτ : ℝ) : ℝ :=
  ∑ k ∈ Icc b a, Real.exp (-((k.choose 2 : ℝ) * Δτ)) *
    ((2 * k - 1) * (-1) ^ (k - b) / ((b.factorial : ℝ) * (k - b).factorial * (k + b - 1))) *
    ∏ l ∈ range k, ((b : ℝ) + l) * ((a : ℝ) - l) / ((a : ℝ) + l)

/-- **The factor is Tavaré's formula.** For $b \ge 1$, `lineageProb a b Δτ` equals the base
`tavareProb a b Δτ`, the rising and falling factorials being the products of the source.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, Eq. (3) (the factor is a variation of Tavaré's formula for the number of lines of
descent). -/
theorem lineageProb_eq_tavareProb (a : ℕ) {b : ℕ} (hb : 1 ≤ b) (Δτ : ℝ) :
    lineageProb a b Δτ = tavareProb a b Δτ := by
  unfold lineageProb tavareProb
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [Finset.mem_Icc] at hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  have hA : ((b.ascFactorial (j + 1) : ℕ) : ℝ) = ∏ l ∈ range (j + 1), ((b : ℝ) + l) := by
    rw [Nat.ascFactorial_eq_prod_range]
    push_cast
    rfl
  have hD : (((a' + 1).descFactorial (j + 1) : ℕ) : ℝ) =
      ∏ l ∈ range (j + 1), (((a' + 1 : ℕ) : ℝ) - l) := by
    rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    refine Finset.prod_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [Nat.cast_sub (by omega)]
  have hA' : (((a' + 1).ascFactorial (j + 1) : ℕ) : ℝ) =
      ∏ l ∈ range (j + 1), (((a' + 1 : ℕ) : ℝ) + l) := by
    rw [Nat.ascFactorial_eq_prod_range]
    push_cast
    rfl
  have hS : ((b.ascFactorial (j + 1) : ℕ) : ℝ) = ((b : ℝ) + j) * (b.ascFactorial j : ℝ) := by
    rw [Nat.ascFactorial_succ]
    push_cast
    ring
  have hprod : ∏ l ∈ range (j + 1), ((b : ℝ) + l) * (((a' + 1 : ℕ) : ℝ) - l) /
        (((a' + 1 : ℕ) : ℝ) + l) =
      ((b : ℝ) + j) * (b.ascFactorial j : ℝ) * ((a' + 1).descFactorial (j + 1) : ℝ) /
        ((a' + 1).ascFactorial (j + 1) : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_mul_distrib, ← hA, ← hD, ← hA', hS]
  have hpos : (0 : ℝ) < ((a' + 1).ascFactorial (j + 1) : ℝ) := by
    exact_mod_cast Nat.ascFactorial_pos a' (j + 1)
  have hbj : ((j + 1 : ℕ) : ℝ) + b - 1 = (b : ℝ) + j := by push_cast; ring
  rw [hprod, Nat.cast_choose_two, hbj, show j + 1 - 1 = j by omega]
  have h1 : (b : ℝ) + j ≠ 0 := by positivity
  field_simp

/-- **The factor is the block-counting transition probability.** For $n \in \mathbb{N}$, lineage
counts $1 \le b \le a \le n$ and $\Delta\tau \in \mathbb{R}$, `lineageProb a b Δτ` is the entry
$(a, b)$ of $\exp(\Delta\tau\, G_n)$, where $G_n$ is the rate matrix of Kingman's
block-counting process on $\{0, \dots, n\}$ (`blockCountingGenerator`).

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, Eq. (3) (Tavaré's transition probabilities of the number of lines of descent). -/
theorem lineageProb_eq_exp_blockCountingGenerator {n : ℕ} (Δτ : ℝ) (a b : Fin (n + 1))
    (hb : 1 ≤ (b : ℕ)) (hba : b ≤ a) :
    lineageProb a b Δτ = NormedSpace.exp (Δτ • blockCountingGenerator n) a b := by
  rw [exp_blockCountingGenerator_apply n Δτ a b hb hba, lineageProb_eq_tavareProb _ hb]

/-- **Lineage counts of a local tree on an epoch grid.** The epoch boundaries $t_i$ (in
generations before the present), the diploid population size $N_i$ on epoch
$i = (t_i, t_{i+1}]$, and, for each allelic class, the number of lineages of the class at each
boundary $t_i$.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, "Coalescent model for a site under selection" (the processes
$C = (C^{\mathrm{der}}, C^{\mathrm{anc}}, C^{\mathrm{mix}})$). -/
structure LineageData where
  /-- The epoch boundaries $t_i$, in generations before the present. -/
  t : ℕ → ℝ
  /-- The diploid population size $N_i$ on epoch $i$. -/
  N : ℕ → ℝ
  /-- The number of lineages of each allelic class at the boundary $t_i$. -/
  count : AlleleClass → ℕ → ℕ

namespace LineageData

variable (D : LineageData)

/-- **Factor of an allelic class on an epoch.** For lineage data $D$, a class $c$, an epoch $i$
and a derived-allele frequency $x$, the factor $P(C^c_{i+1} \mid C^c_i, z^c_i)$ for the $C^c_i$
lineages of the class at $t_i$ to leave $C^c_{i+1}$ ancestors at $t_{i+1}$: `lineageProb` at the
coalescent time $(t_{i+1} - t_i) / (2 z^c_i)$ with $z^c_i$ = `classSize (N i) x c`.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, Eqs. (3) and (4). -/
noncomputable def classFactor (c : AlleleClass) (i : ℕ) (x : ℝ) : ℝ :=
  lineageProb (D.count c i) (D.count c (i + 1))
    (coalescentTime (D.t (i + 1) - D.t i) (classSize (D.N i) x c))

end LineageData

/-- **Epoch of the mutation.** For $K$ epochs and a frequency trajectory $X$, the last epoch
$i^* = \max\{i < K : X_i > 0\}$ in which the derived allele has positive frequency, read as
$0$ when no $X_i$ with $i < K$ is positive.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, Eq. (2) ($i^* := \max\{i : X_i > 0\}$). -/
noncomputable def mutationEpoch (K : ℕ) (X : ℕ → ℝ) : ℕ :=
  Nat.findGreatest (fun i => 0 < X i) (K - 1)

/-- **Probability of the lineage counts given the trajectory.** For lineage data $D$, $K$ epochs
and a frequency trajectory $X$, with $i^*$ = `mutationEpoch K X`,

$$P(C \mid X, N) = \prod_{i < i^*} P(C^{\mathrm{der}}_{i+1} \mid C^{\mathrm{der}}_i,
  z^{\mathrm{der}}_i)\, P(C^{\mathrm{anc}}_{i+1} \mid C^{\mathrm{anc}}_i, z^{\mathrm{anc}}_i)
  \prod_{i = i^*}^{K-1} P(C^{\mathrm{mix}}_{i+1} \mid C^{\mathrm{mix}}_i, z^{\mathrm{mix}}_i).$$

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, Eq. (2). -/
noncomputable def treeLikelihood (D : LineageData) (K : ℕ) (X : ℕ → ℝ) : ℝ :=
  (∏ i ∈ range (mutationEpoch K X),
      D.classFactor .der i (X i) * D.classFactor .anc i (X i)) *
    ∏ i ∈ Ico (mutationEpoch K X) K, D.classFactor .mix i (X i)

/-! ## The hidden Markov model over the trajectory -/

/-- **Weights of the frequency trajectory.** On a set $\sigma$ of frequency states, the initial
weight `init y` of each state $y$ in epoch $0$ (the present) and the transition weight
`trans i y z` from state $y$ in epoch $i$ to state $z$ in the older epoch $i + 1$, arbitrary real
numbers. When `init` and each `trans i y` are probability vectors, they define a Markov chain:
`init` is the law of $X_0$ and `trans i y z` is the probability of $X_{i+1} = z$ given
$X_i = y$. The source writes the law of the trajectory from $X_K = 0$ forward in time, with the
transition probabilities $P(X_i \mid X_{i+1}, s)$ of a discretized Wright–Fisher model; written
from the present, the same law has probability vectors `init` and `trans i y`.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, "Marginalizing the hidden allele frequency states" ($P(X \mid s)$), and S1 Text,
Sections 1.2 and 1.3. -/
structure TrajectoryChain (σ : Type*) where
  /-- The initial weight of a state in epoch $0$. -/
  init : σ → ℝ
  /-- The transition weight from a state in epoch $i$ to a state in epoch $i + 1$. -/
  trans : ℕ → σ → σ → ℝ

variable {σ : Type*}

/-- **Weight of a trajectory.** For a trajectory chain $c$ and states $x = (x_0, \dots, x_n)$ in
the $n + 1$ epochs, the weight
$P(X = x \mid s) = \mathrm{init}(x_0) \prod_{i < n} \mathrm{trans}_i(x_i, x_{i+1})$
(`pathWeight` of the chain), a probability when `init` and each `trans i y` are probability
vectors.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, Eq. (9) ($P(X = x \mid s)$). -/
def trajectoryProb (c : TrajectoryChain σ) (n : ℕ) (x : Fin (n + 1) → σ) : ℝ :=
  pathWeight c.init c.trans n x

/-- **Frequency trajectory of a state path.** For the frequency `freq y` of each state $y$ and
states $x = (x_0, \dots, x_n)$, the frequency $X_i$ = `freq (x i)` for $i \le n$, and $0$ for
$i > n$.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, "Marginalizing the hidden allele frequency states" (the trajectory takes $d$ frequency
values). -/
noncomputable def freqPath (freq : σ → ℝ) {n : ℕ} (x : Fin (n + 1) → σ) (i : ℕ) : ℝ :=
  if h : i < n + 1 then freq (x ⟨i, h⟩) else 0

variable [Fintype σ]

/-- **Likelihood of the selection coefficient given the local tree.** For lineage data $D$,
state frequencies `freq`, a trajectory chain $c$ and $n + 1$ epochs, the weighted sum

$$P(C \mid s) = \sum_{x} P(C \mid X = x)\, P(X = x \mid s)$$

over all $|\sigma|^{n+1}$ state paths $x = (x_0, \dots, x_n)$, with
$P(C \mid X = x)$ = `treeLikelihood D (n + 1) (freqPath freq x)` and the trajectory weight
$P(X = x \mid s)$ = `trajectoryProb c n x`, a probability when `init` and each `trans i y` are
probability vectors.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, Eq. (9). -/
noncomputable def likelihood (D : LineageData) (freq : σ → ℝ) (c : TrajectoryChain σ) (n : ℕ) :
    ℝ :=
  ∑ x : Fin (n + 1) → σ, treeLikelihood D (n + 1) (freqPath freq x) * trajectoryProb c n x

/-- **Posterior marginal of the frequency state in an epoch.** For lineage data $D$, state
frequencies `freq`, a trajectory chain $c$, $n + 1$ epochs, an epoch $i$ and a state $y$, the
weight of the state paths with $x_i = y$ divided by the likelihood:

$$P(X_i = y \mid C, s) = \frac{\sum_{x : x_i = y} P(C \mid X = x)\, P(X = x \mid s)}
  {P(C \mid s)},$$

with the trajectory weights $P(X = x \mid s)$ (probabilities when `init` and each `trans i y`
are probability vectors). The value is $0$ when the likelihood is $0$.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, Eq. (10) (left side). -/
noncomputable def posterior [DecidableEq σ] (D : LineageData) (freq : σ → ℝ)
    (c : TrajectoryChain σ) (n : ℕ) (i : Fin (n + 1)) (y : σ) : ℝ :=
  (∑ x : Fin (n + 1) → σ,
      if x i = y then treeLikelihood D (n + 1) (freqPath freq x) * trajectoryProb c n x else 0) /
    likelihood D freq c n

/-- **The allele, once absent, stays absent going back in time.** The trajectory chain $c$ gives
weight $0$ to every move from a state with frequency $\le 0$ in epoch $i$ to a state with
positive frequency in the older epoch $i + 1$ (one mutation, infinite sites).

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, "Coalescent model for a site under selection" (at most one mutation at the focal site;
$i^*$ is the epoch in which the allele arose). -/
def AbsenceAbsorbing (freq : σ → ℝ) (c : TrajectoryChain σ) : Prop :=
  ∀ i y z, ¬ 0 < freq y → 0 < freq z → c.trans i y z = 0

/-- **Step weights of the hidden Markov model.** For lineage data $D$, state frequencies `freq`,
a trajectory chain $c$, an epoch $i$ and states $y$ in epoch $i$ and $z$ in epoch $i + 1$, the
transition weight times the factor of epoch $i$: the derived and ancestral factors at frequency
`freq y` if `freq z > 0`, and the mixed factor otherwise.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, S1 Text,
Section 1.3, Eqs. (2) and (5) (one transition probability and one coalescence factor per
epoch). -/
noncomputable def stepWeight (D : LineageData) (freq : σ → ℝ) (c : TrajectoryChain σ) (i : ℕ)
    (y z : σ) : ℝ :=
  c.trans i y z *
    if 0 < freq z then D.classFactor .der i (freq y) * D.classFactor .anc i (freq y)
    else D.classFactor .mix i (freq y)

/-- **Backward message.** For lineage data $D$, state frequencies `freq`, a trajectory chain $c$
and an epoch $i$, $b_i$ = `forwardVec` of the initial weights and the step weights at step $i$:
the recursion runs backward in time, from the present (epoch $0$) to epoch $i$. The source's
$b_i$ runs the same recursion from $1$ instead of `init`, with $P(X_j = z \mid X_{j+1} = y, s)$
in place of `trans j z y`.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, S1 Text,
Section 1.3, Eqs. (1)–(2) (the backward recursion for $b_i$). -/
noncomputable def backwardMsg (D : LineageData) (freq : σ → ℝ) (c : TrajectoryChain σ) (i : ℕ) :
    σ → ℝ :=
  forwardVec c.init (stepWeight D freq c) i

/-- **Forward message.** For lineage data $D$, state frequencies `freq`, a trajectory chain $c$,
$n + 1$ epochs and an epoch $i \le n$, $f_i$ = `backwardVec` of the step weights for the
$n - i$ steps from epoch $i$, ending with the mixed factor of epoch $n$: the recursion runs
forward in time, from the oldest epoch $n$ to epoch $i$. The source's $f_i$ runs the same
recursion with $P(X_j = y \mid X_{j+1} = z, s)$ in place of `trans j y z`, from
$f_{K-1}(y) = P(X_{K-1} = y \mid X_K = 0, s)$ instead of the mixed factor.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, S1 Text,
Section 1.3, Eqs. (4)–(5) (the forward recursion for $f_i$). -/
noncomputable def forwardMsg (D : LineageData) (freq : σ → ℝ) (c : TrajectoryChain σ)
    (n i : ℕ) : σ → ℝ :=
  backwardVec (stepWeight D freq c) (fun y => D.classFactor .mix n (freq y)) (n - i) i

/-! ### The recursions -/

/-- **Start of the backward recursion.** $b_0$ is `init`, the initial weights of the states in
epoch $0$.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, S1 Text,
Section 1.3, Eq. (1) (whose recursion starts from $1$ instead; see `backwardMsg`). -/
theorem backwardMsg_zero (D : LineageData) (freq : σ → ℝ) (c : TrajectoryChain σ) :
    backwardMsg D freq c 0 = c.init := rfl

/-- **One step of the backward recursion.** For every epoch $i$ and state $y$,
$b_{i+1}(y) = \sum_z b_i(z)\, w_i(z, y)$ with the step weights $w_i$ = `stepWeight`.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, S1 Text,
Section 1.3, Eq. (2). -/
theorem backwardMsg_succ (D : LineageData) (freq : σ → ℝ) (c : TrajectoryChain σ) (i : ℕ)
    (y : σ) :
    backwardMsg D freq c (i + 1) y = ∑ z, backwardMsg D freq c i z * stepWeight D freq c i z y :=
  rfl

/-- **Start of the forward recursion.** $f_n(y)$ is the mixed factor of the oldest epoch $n$ at
`freq y`.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, S1 Text,
Section 1.3, Eq. (4) (whose recursion starts instead from $P(X_{K-1} \mid X_K = 0, s)$; see
`forwardMsg`). -/
theorem forwardMsg_self (D : LineageData) (freq : σ → ℝ) (c : TrajectoryChain σ) (n : ℕ)
    (y : σ) : forwardMsg D freq c n n y = D.classFactor .mix n (freq y) := by
  simp [forwardMsg, backwardVec]

/-- **One step of the forward recursion.** For epochs $i < n$ and every state $y$,
$f_i(y) = \sum_z w_i(y, z)\, f_{i+1}(z)$ with the step weights $w_i$ = `stepWeight`.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, S1 Text,
Section 1.3, Eq. (5). -/
theorem forwardMsg_of_lt (D : LineageData) (freq : σ → ℝ) (c : TrajectoryChain σ) {n i : ℕ}
    (hi : i < n) (y : σ) :
    forwardMsg D freq c n i y =
      ∑ z, stepWeight D freq c i y z * forwardMsg D freq c n (i + 1) z := by
  rw [forwardMsg, show n - i = n - (i + 1) + 1 by omega]
  rfl

/-! ### The likelihood as a hidden Markov model -/

private theorem pos_of_le {X : ℕ → ℝ} {n : ℕ} (hX : ∀ j < n, 0 < X (j + 1) → 0 < X j) :
    ∀ k ≤ n, 0 < X k → ∀ j ≤ k, 0 < X j := by
  intro k hk hpos j hj
  induction k with
  | zero => obtain rfl : j = 0 := by omega
            exact hpos
  | succ k ih =>
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact ih (by omega) (hX k (by omega) hpos) (by omega)
    · obtain rfl : j = k + 1 := by omega
      exact hpos

private theorem prod_split (X : ℕ → ℝ) (n : ℕ) (hX : ∀ j < n, 0 < X (j + 1) → 0 < X j)
    (sel mix : ℕ → ℝ) :
    (∏ i ∈ range (Nat.findGreatest (fun i => 0 < X i) n), sel i) *
        ∏ i ∈ Ico (Nat.findGreatest (fun i => 0 < X i) n) (n + 1), mix i =
      (∏ i ∈ range n, if 0 < X (i + 1) then sel i else mix i) * mix n := by
  set m := Nat.findGreatest (fun i => 0 < X i) n with hm
  have hmn : m ≤ n := Nat.findGreatest_le n
  have key : ∀ j < n, (0 < X (j + 1) ↔ j < m) := by
    intro j hj
    constructor
    · intro h
      exact Nat.lt_of_succ_le (Nat.le_findGreatest (by omega) h)
    · intro h
      have hm0 : m ≠ 0 := by omega
      have hPm : 0 < X m := Nat.findGreatest_of_ne_zero hm.symm hm0
      exact pos_of_le hX m hmn hPm (j + 1) (by omega)
  rw [← Finset.prod_range_mul_prod_Ico _ hmn, Finset.prod_Ico_succ_top hmn, ← mul_assoc]
  congr 2
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    simp [(key j (by omega)).2 hj]
  · refine Finset.prod_congr rfl fun j hj => ?_
    rw [Finset.mem_Ico] at hj
    have hn : ¬ 0 < X (j + 1) := fun h => absurd ((key j (by omega)).1 h) (by omega)
    simp [hn]

omit [Fintype σ] in
/-- **Epoch factors along a trajectory on which the allele stays absent once absent.** For
lineage data $D$, state frequencies `freq` and states $x = (x_0, \dots, x_n)$ such that
`freq (x (j + 1)) > 0` implies `freq (x j) > 0` for every $j < n$,

$$P(C \mid X = x) = \prod_{j < n} \phi_j(x_j, x_{j+1}) \cdot
  P(C^{\mathrm{mix}}_{n+1} \mid C^{\mathrm{mix}}_n, z^{\mathrm{mix}}_n),$$

where $\phi_j(y, z)$ is the product of the derived and ancestral factors of epoch $j$ at
frequency `freq y` if `freq z > 0`, and the mixed factor of epoch $j$ otherwise.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, Eqs. (1)–(2) (one factor per epoch, the derived and ancestral classes before $i^*$). -/
theorem treeLikelihood_freqPath_eq (D : LineageData) (freq : σ → ℝ) {n : ℕ}
    (x : Fin (n + 1) → σ) (hx : ∀ j : Fin n, 0 < freq (x j.succ) → 0 < freq (x j.castSucc)) :
    treeLikelihood D (n + 1) (freqPath freq x) =
      (∏ j : Fin n,
          if 0 < freq (x j.succ) then
            D.classFactor .der j (freq (x j.castSucc)) * D.classFactor .anc j (freq (x j.castSucc))
          else D.classFactor .mix j (freq (x j.castSucc))) *
        D.classFactor .mix n (freq (x (Fin.last n))) := by
  set X := freqPath freq x with hXdef
  have hXj : ∀ j : ℕ, (h : j < n + 1) → X j = freq (x ⟨j, h⟩) := fun j h => by
    simp [hXdef, freqPath, h]
  have hX : ∀ j < n, 0 < X (j + 1) → 0 < X j := by
    intro j hj h
    rw [hXj j (by omega)]
    rw [hXj (j + 1) (by omega)] at h
    exact hx ⟨j, hj⟩ h
  have hsplit := prod_split X n hX
    (fun i => D.classFactor .der i (X i) * D.classFactor .anc i (X i))
    (fun i => D.classFactor .mix i (X i))
  rw [treeLikelihood, mutationEpoch, Nat.add_sub_cancel, hsplit,
    ← Fin.prod_univ_eq_prod_range]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    rw [hXj j (by omega), hXj (j + 1) (by omega)]
    rfl

omit [Fintype σ] in
private theorem weight_eq (D : LineageData) {freq : σ → ℝ} {c : TrajectoryChain σ}
    (hc : AbsenceAbsorbing freq c) {n : ℕ} (x : Fin (n + 1) → σ) :
    treeLikelihood D (n + 1) (freqPath freq x) * trajectoryProb c n x =
      pathWeight c.init (stepWeight D freq c) n x *
        D.classFactor .mix n (freq (x (Fin.last n))) := by
  by_cases hx : ∀ j : Fin n, 0 < freq (x j.succ) → 0 < freq (x j.castSucc)
  · rw [treeLikelihood_freqPath_eq D freq x hx, trajectoryProb, pathWeight, pathWeight]
    simp only [stepWeight, Finset.prod_mul_distrib]
    ring
  · obtain ⟨j, hj⟩ := not_forall.mp hx
    obtain ⟨hj1, hj2⟩ := Classical.not_imp.mp hj
    have h0 : c.trans j (x j.castSucc) (x j.succ) = 0 := hc j _ _ hj2 hj1
    have hT : trajectoryProb c n x = 0 := by
      rw [trajectoryProb, pathWeight]
      exact mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    have hW : pathWeight c.init (stepWeight D freq c) n x = 0 := by
      rw [pathWeight]
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_univ j) ?_)
      rw [stepWeight, h0, zero_mul]
    rw [hT, hW, mul_zero, zero_mul]

private theorem likelihood_eq_sum_pathWeight (D : LineageData) {freq : σ → ℝ}
    {c : TrajectoryChain σ} (hc : AbsenceAbsorbing freq c) (n : ℕ) :
    likelihood D freq c n =
      ∑ x : Fin (n + 1) → σ,
        pathWeight c.init (stepWeight D freq c) n x *
          D.classFactor .mix n (freq (x (Fin.last n))) :=
  Finset.sum_congr rfl fun x _ => weight_eq D hc x

/-- **The backward recursion computes the likelihood.** For lineage data $D$, state frequencies
`freq` and a trajectory chain $c$ along which the allele stays absent once absent,
$P(C \mid s) = \sum_y b_n(y)\, P(C^{\mathrm{mix}}_{n+1} \mid C^{\mathrm{mix}}_n,
z^{\mathrm{mix}}_n)$ over the $n + 1$ epochs.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, Eq. (9) and "Marginalizing the hidden allele frequency states", and S1 Text,
Section 1.3, Eqs. (1)–(3). -/
theorem likelihood_eq_sum_backwardMsg (D : LineageData) {freq : σ → ℝ} {c : TrajectoryChain σ}
    (hc : AbsenceAbsorbing freq c) (n : ℕ) :
    likelihood D freq c n =
      ∑ y, backwardMsg D freq c n y * D.classFactor .mix n (freq y) := by
  rw [likelihood_eq_sum_pathWeight D hc n]
  exact sum_pathWeight_mul c.init (stepWeight D freq c) n fun y => D.classFactor .mix n (freq y)

/-- **The forward recursion computes the likelihood.** For lineage data $D$, state frequencies
`freq` and a trajectory chain $c$ along which the allele stays absent once absent,
$P(C \mid s) = \sum_y \mathrm{init}(y)\, f_0(y)$ over the $n + 1$ epochs (the source's Eq. (6)
has no factor $\mathrm{init}(y)$, as its $f_0$ starts from the oldest epoch).

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, Eq. (9) and "Marginalizing the hidden allele frequency states", and S1 Text,
Section 1.3, Eqs. (4)–(6). -/
theorem likelihood_eq_sum_forwardMsg (D : LineageData) {freq : σ → ℝ} {c : TrajectoryChain σ}
    (hc : AbsenceAbsorbing freq c) (n : ℕ) :
    likelihood D freq c n = ∑ y, c.init y * forwardMsg D freq c n 0 y := by
  rw [likelihood_eq_sum_pathWeight D hc n]
  exact sum_pathWeight_mul_eq_sum_mul_backwardVec c.init (stepWeight D freq c)
    (fun y => D.classFactor .mix n (freq y)) n

/-- **The likelihood at every epoch.** For lineage data $D$, state frequencies `freq`, a
trajectory chain $c$ along which the allele stays absent once absent, and an epoch $i$ of the
$n + 1$ epochs, $P(C \mid s) = \sum_y b_i(y)\, f_i(y)$.

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, Eqs. (9)–(10). -/
theorem likelihood_eq_sum_backwardMsg_mul_forwardMsg (D : LineageData) {freq : σ → ℝ}
    {c : TrajectoryChain σ} (hc : AbsenceAbsorbing freq c) {n : ℕ} (i : Fin (n + 1)) :
    likelihood D freq c n = ∑ y, backwardMsg D freq c i y * forwardMsg D freq c n i y := by
  rw [likelihood_eq_sum_pathWeight D hc n]
  exact sum_pathWeight_mul_eq_sum_forwardVec_mul_backwardVec c.init (stepWeight D freq c)
    (fun y => D.classFactor .mix n (freq y)) (Fin.is_le i)

/-- **The posterior marginal from the messages.** For lineage data $D$, state frequencies
`freq`, a trajectory chain $c$ along which the allele stays absent once absent, an epoch $i$ of
the $n + 1$ epochs and a state $y$,

$$P(X_i = y \mid C, s) = \frac{b_i(y)\, f_i(y)}{\sum_{y'} b_i(y')\, f_i(y')}.$$

Source: A. J. Stern, P. R. Wilton and R. Nielsen, PLoS Genet. 15 (2019) e1008384, Materials and
methods, Eq. (10). -/
theorem posterior_eq [DecidableEq σ] (D : LineageData) {freq : σ → ℝ} {c : TrajectoryChain σ}
    (hc : AbsenceAbsorbing freq c) {n : ℕ} (i : Fin (n + 1)) (y : σ) :
    posterior D freq c n i y =
      backwardMsg D freq c i y * forwardMsg D freq c n i y /
        ∑ y', backwardMsg D freq c i y' * forwardMsg D freq c n i y' := by
  have h := sum_ite_pathWeight_mul_div c.init (stepWeight D freq c)
    (fun y => D.classFactor .mix n (freq y)) (Fin.is_le i) y
  simp only [Fin.eta] at h
  rw [posterior, likelihood_eq_sum_pathWeight D hc n]
  unfold backwardMsg forwardMsg
  rw [← h]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · exact weight_eq D hc x
  · rfl

end Domains.Biology.PopulationGenetics.LocalTreeSelectionHMM
