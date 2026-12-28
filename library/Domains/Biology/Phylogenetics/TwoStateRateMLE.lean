/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.BranchLengthTree
public import CSLibExt.Bioinformatics.Phylogenetics.FelsensteinZone
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.StickyKernel
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Order.Compact

/-!
# The two-state symmetric model on a phylogenetic tree and the MLE of its transition rate

A binary trait evolves along a rooted binary tree with branch lengths by the continuous-time
Markov chain on the states $\{0, 1\}$ that jumps from each state to the other at rate $\mu$,
started at the root from the uniform distribution. Only the states at the leaves are observed,
and the transition rate is estimated by maximum likelihood over a known interval
$[\underline\mu, \overline\mu]$ of positive reals (Ho, Dinh, Matsen and Suchard, §2, pp. 4–5,
and §3, p. 7). Branch lengths are durations in the time unit of the rate
$\mu$, as in the source, whose likelihood applies the transition matrix over a time $t$ to an
edge of length $t$ (§2, pp. 4–5).

This file sets up the model on the column likelihood of a tree with branch lengths
(`Cslib.Bioinformatics.Phylogenetics.BranchLengthTree.columnLik`), the quantities in which the
source states its large-tree assumptions (§3, p. 7), and the elementary
properties of the model. The convergence theorems themselves are stated in
`WantedExt.Biology.TwoStateRateMLEWanted`.

## Main definitions

* `rateMatrix μ`: the matrix with off-diagonal entries `μ` and diagonal entries `-μ`, a rate
  matrix for `μ ≥ 0`.
* `leafProb T μ Y`: the likelihood `P_{T,μ}(Y)` of the leaf states `Y`, and `logLik T μ Y` its
  logarithm `ℓ_{T,μ}(Y)`.
* `leafLabels`, `IsPhylogeny`: the leaf labels of a tree, and trees on which every taxon labels
  exactly one leaf.
* `branches`, `leaves`, `OnPath`, `pathLength`: the branches and leaves of a tree, named by
  addresses, and the nodes and the length of the path between two nodes.
* `shortEdgeTerm`, `shortEdgeSum`: the source's `f` and `S_{T,μ}`
  (§3, p. 7).
* `HasDisjointLeafPairs`: the source's Assumption 2 (§3, p. 7).

## Main results

* `ctmcTransition_rateMatrix`: for all real `μ` and `t`, `exp (t • rateMatrix μ)` has diagonal
  entries `1/2 + e^{-2μt}/2` and off-diagonal entries `1/2 - e^{-2μt}/2`.
* `sum_leafProb`, `leafProb_pos`: on a phylogenetic tree the likelihoods of the leaf states sum
  to `1`, for every real `μ`; for `μ > 0` and positive branch lengths they are positive.
* `continuous_leafProb`, `continuousOn_logLik`: the likelihood is continuous in `μ`, and for
  positive branch lengths so is the log-likelihood on `μ > 0`.
* `exists_isMaxOn_logLik`: for positive branch lengths and `0 < μlo ≤ μhi`, a maximum-likelihood
  estimate over `[μlo, μhi]` exists.
* `abs_logLik_div_sub_le`: on a tree with positive branch lengths, for rates `μ₁, μ₂ ≥ μlo > 0`,
  the log-likelihoods divided by the number `n` of leaves differ by at most
  `(2 / μlo) |μ₁ - μ₂|`; the source's Lemma 4 (p. 6) states such a bound
  with some constant.
* `abs_logLik_node_sub_le`: for `μ > 0` and positive branch lengths, the log-likelihood of a tree
  differs from the sum of those of the two subtrees of its root by at most `f(μ d)`, where `d`
  is the distance between their roots, as in the source's Lemma 3
  (p. 6).
* `shortEdgeTerm_antitoneOn`, `shortEdgeSum_le_of_le`: `f` is non-increasing on `(0, ∞)`, and for
  positive branch lengths `S_{T,μ}` is non-increasing in `μ > 0`.

## Implementation notes

The nodes of a tree are named by binary words (`List Bool`): the root by the empty word, and the
two children of the node named `u` by `u ++ [false]` (left) and `u ++ [true]` (right). The
ancestors of a node, itself included, are named by the prefixes of its name. The nodes of the
path between two nodes are named by the prefixes of either name that are at least as long as
every common prefix (`OnPath`), and its branches are those whose lower ends are named by
prefixes of exactly one of the two names (`pathLength`).

For every real `μ`, the likelihoods of all leaf-state maps sum to `1` when every label marks
exactly one leaf (`IsPhylogeny`, `sum_leafProb`). For `μ > 0` and positive branch lengths they are
also positive (`leafProb_pos`), and they then form a probability distribution on the leaf-state
maps. `leafProb T μ` is `BranchLengthTree.columnLik` for the matrix `rateMatrix μ` and the uniform
root distribution.

`HasDisjointLeafPairs` asks that no node lie on the paths of two different pairs. The source's
Assumption 2 asks the paths of different pairs to be disjoint (§3, p. 7),
and its Lemma 5 takes paths of which no two have a node in common (p. 9).

`shortEdgeTerm` is the source's formula with the real logarithm; for `x ≤ 0` its value follows
the conventions `1 / 0 = 0`, `log 0 = 0` and `log y = log |y|`, which never apply for a positive
rate and positive branch lengths.

## References

* L. S. T. Ho, V. Dinh, F. A. Matsen IV and M. A. Suchard, *On the convergence of the maximum
  likelihood estimator for the transition rate under a 2-state symmetric model*, arXiv:1903.03919v3,
  2019.
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.Phylogenetics.TwoStateRateMLE

open Finset ProbabilityTheory Cslib.Bioinformatics.Phylogenetics FelsensteinPruning

variable {X : Type*}

/-! ## The transition matrix -/

/-- **The matrix $Q_\mu$ of the symmetric two-state model.** For a real $\mu$, the matrix $Q_\mu$ on
the states $\{0, 1\}$ with off-diagonal entries $\mu$ and diagonal entries $-\mu$; for $\mu \ge 0$
it is the generator of the continuous-time Markov chain that jumps from each state to the other at
rate $\mu$.

Source: introduced here, for the symmetric two-state process with transition rate $\mu$ of
L. S. T. Ho, V. Dinh, F. A. Matsen IV and M. A. Suchard, *On the convergence of the maximum
likelihood estimator for the transition rate under a 2-state symmetric model*, arXiv:1903.03919v3,
2019, §2, p. 4, where the rates considered are positive (§2, p. 5). -/
def rateMatrix (μ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-μ, μ; μ, -μ]

-- The symmetric two-state rate matrix is the equal-input rate matrix with total rate `2 μ` and
-- the uniform distribution on the two states.
theorem rateMatrix_eq_equalInputRate (μ : ℝ) :
    rateMatrix μ = equalInputRate (fun _ => (1 / 2 : ℝ)) (2 * μ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rateMatrix, equalInputRate, equalInput, Matrix.sub_apply] <;> ring

/-- **The matrix $e^{t Q_\mu}$ of the symmetric two-state model in closed form.** For reals $\mu$
and $t$, the matrix $P_\mu(t) = e^{t Q_\mu}$, where $Q_\mu$ has off-diagonal entries $\mu$ and
diagonal entries $-\mu$, has diagonal entries $\frac12 + \frac12 e^{-2\mu t}$ and off-diagonal
entries $\frac12 - \frac12 e^{-2\mu t}$.

Source: L. S. T. Ho, V. Dinh, F. A. Matsen IV and M. A. Suchard, *On the convergence of the maximum
likelihood estimator for the transition rate under a 2-state symmetric model*, arXiv:1903.03919v3,
2019, §2, equation (1), p. 4, which gives this form for the transition matrix
of the process with transition rate $\mu$ over a time $t$; for all real $\mu$
and $t$ it is derived here. -/
theorem ctmcTransition_rateMatrix (μ t : ℝ) (i j : Fin 2) :
    ctmcTransition (rateMatrix μ) t i j =
      if i = j then 1 / 2 + 1 / 2 * Real.exp (-2 * μ * t)
      else 1 / 2 - 1 / 2 * Real.exp (-2 * μ * t) := by
  have hπ : ∑ _i : Fin 2, (1 / 2 : ℝ) = 1 := by norm_num
  have he : -(2 * μ * t) = -2 * μ * t := by ring
  rw [rateMatrix_eq_equalInputRate, ctmcTransition_equalInputRate hπ, stickyKernel_apply, he]
  split_ifs <;> ring

-- For `μ ≥ 0`, the symmetric two-state matrix is a rate matrix.
theorem isRateMatrix_rateMatrix {μ : ℝ} (hμ : 0 ≤ μ) : IsRateMatrix (rateMatrix μ) := by
  rw [rateMatrix_eq_equalInputRate]
  exact isRateMatrix_equalInputRate (fun _ => by norm_num) (by norm_num) (by linarith)

-- The rows of the transition matrix of the symmetric two-state chain sum to `1`, for all real
-- `μ` and `t`.
theorem sum_ctmcTransition_rateMatrix (μ t : ℝ) (i : Fin 2) :
    ∑ j, ctmcTransition (rateMatrix μ) t i j = 1 := by
  have h : (rateMatrix μ).mulVec 1 = 0 := by
    ext k
    fin_cases k <;> simp [rateMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have := congrFun (ctmcTransition_mulVec_one h t) i
  simpa [Matrix.mulVec, dotProduct] using this

/-- **The uniform row vector is invariant under $e^{t Q_\mu}$.** For reals $\mu$ and $t$ and a
state $j$, $\sum_i \frac12 [P_\mu(t)]_{ij} = \frac12$, where
$P_\mu(t) = e^{t Q_\mu}$ and $Q_\mu$ has off-diagonal entries $\mu$ and diagonal entries $-\mu$.

Source: L. S. T. Ho, V. Dinh, F. A. Matsen IV and M. A. Suchard, *On the convergence of the maximum
likelihood estimator for the transition rate under a 2-state symmetric model*, arXiv:1903.03919v3,
2019, §2, p. 4, where the root state is drawn from the stationary law of the
process with transition rate $\mu$, which is Bernoulli with parameter $1/2$;
for all real $\mu$ and $t$ the identity is derived here. -/
theorem sum_half_mul_ctmcTransition_rateMatrix (μ t : ℝ) (j : Fin 2) :
    ∑ i, 1 / 2 * ctmcTransition (rateMatrix μ) t i j = 1 / 2 := by
  fin_cases j <;> simp [ctmcTransition_rateMatrix, Fin.sum_univ_two] <;> ring

/-! ## Trees, leaves and paths -/

/-- **Leaf labels.** The labels of the leaves of a rooted binary tree $T$ with branch lengths,
from left to right, with repetitions.

Source: introduced here. -/
def leafLabels : BranchLengthTree X → List X
  | .leaf x => [x]
  | .node _ l _ r => leafLabels l ++ leafLabels r

/-- **Phylogenetic trees on a set of taxa.** A rooted binary tree $T$ with branch lengths and leaf
labels in $X$ is a phylogenetic tree on $X$ when every element of $X$ labels exactly one leaf of
$T$.

Source: introduced here, for the phylogenetic trees of L. S. T. Ho, V. Dinh, F. A. Matsen IV and
M. A. Suchard, *On the convergence of the maximum likelihood estimator for the transition rate under
a 2-state symmetric model*, arXiv:1903.03919v3, 2019, §2, p. 4, rooted binary
trees there with taxa as the labels of their leaves. -/
def IsPhylogeny (T : BranchLengthTree X) : Prop :=
  (leafLabels T).Nodup ∧ ∀ x, x ∈ leafLabels T

-- On a phylogenetic tree on a finite set of taxa, the number of leaves is the number of taxa.
theorem length_leafLabels [Fintype X] {T : BranchLengthTree X}
    (hT : IsPhylogeny T) : (leafLabels T).length = Fintype.card X := by
  classical
  rw [← List.toFinset_card_of_nodup hT.1, ← Finset.card_univ]
  congr 1
  ext x
  simp [hT.2 x]

/-- **Branches.** The nodes of a rooted binary tree $T$ with branch lengths are named by binary
words: the root by the empty word, and the left and right children of the node named $u$ by $u0$
and $u1$. Each branch of $T$ is listed as the pair of the name of its lower end and its length.

Source: introduced here. -/
def branches : BranchLengthTree X → List (List Bool × ℝ)
  | .leaf _ => []
  | .node a l b r =>
    ([false], a) :: ([true], b) ::
      ((branches l).map fun e => (false :: e.1, e.2)) ++
        (branches r).map fun e => (true :: e.1, e.2)

/-- **Leaves.** The nodes of a rooted binary tree $T$ with branch lengths are named by binary words:
the root by the empty word, and the left and right children of the node named $u$ by $u0$ and
$u1$. Each leaf of $T$ is listed, from left to right, as the pair of its name and its label.

Source: introduced here. -/
def leaves : BranchLengthTree X → List (List Bool × X)
  | .leaf x => [([], x)]
  | .node _ l _ r =>
    ((leaves l).map fun e => (false :: e.1, e.2)) ++ (leaves r).map fun e => (true :: e.1, e.2)

/-- **Nodes on the path between two nodes.** The nodes of a rooted binary tree are named by binary
words: the root by the empty word, and the left and right children of the node named $u$ by $u0$
and $u1$, so the ancestors of a node, itself included, are named by the prefixes of its name. The
path between the nodes named $p$ and $q$ climbs from $p$ to their last common ancestor and
descends from there to $q$; the word $u$ names a node on it when $u$ is a prefix of $p$ or of
$q$ and no common prefix of $p$ and $q$ is longer than $u$.

Source: introduced here. -/
def OnPath (p q u : List Bool) : Prop :=
  (u <+: p ∨ u <+: q) ∧ ∀ v, v <+: p → v <+: q → v.length ≤ u.length

/-- **Path length.** The nodes of a rooted binary tree $T$ with branch lengths are named by binary
words: the root by the empty word, and the left and right children of the node named $u$ by $u0$
and $u1$. The length of the path between the nodes named $p$ and $q$ is the sum of the lengths of
the branches of $T$ whose lower end is named by a prefix of exactly one of $p$ and $q$.

Source: introduced here. -/
noncomputable def pathLength (T : BranchLengthTree X) (p q : List Bool) : ℝ :=
  (((branches T).filter fun e => e.1.isPrefixOf p != e.1.isPrefixOf q).map Prod.snd).sum

/-! ## The likelihood -/

/-- **The likelihood $P_{T,\mu}(Y)$ of the leaf states.** Let $T$ be a rooted binary tree with
leaf labels in $X$ and branch lengths, $\mu$ a real, and $Y$ a map from $X$ to the states
$\{0, 1\}$. With $P_\mu(t) = e^{t Q_\mu}$, where $Q_\mu$ has off-diagonal entries $\mu$ and diagonal
entries $-\mu$,

$$P_{T,\mu}(Y) = \frac12 \sum_y \prod_{(u, v)} [P_\mu(t_{uv})]_{y_u y_v},$$

where $y$ ranges over the assignments of states to the nodes of $T$ that give every leaf the state
that $Y$ gives its label, and the product is over the branches $(u, v)$ of $T$, from a node $u$ to
a child $v$, of lengths $t_{uv}$.

Source: introduced here, for the probability $P_{T,\mu}(Y)$ of L. S. T. Ho, V. Dinh, F. A. Matsen IV
and M. A. Suchard, *On the convergence of the maximum likelihood estimator for the transition rate
under a 2-state symmetric model*, arXiv:1903.03919v3, 2019, §2, p. 5, which
is defined there for a phylogenetic tree and a positive transition rate $\mu$ (§2, pp. 4–5). -/
noncomputable def leafProb (T : BranchLengthTree X) (μ : ℝ) (Y : X → Fin 2) : ℝ :=
  T.columnLik (rateMatrix μ) (fun _ => 1 / 2) Y

/-- **The log-likelihood $\ell_{T,\mu}(Y) = \log P_{T,\mu}(Y)$.** For a rooted binary tree $T$ with
leaf labels in $X$ and branch lengths, a real $\mu$ and a map $Y$ from $X$ to the states
$\{0, 1\}$, the real logarithm of
$P_{T,\mu}(Y) = \frac12 \sum_y \prod_{(u, v)} [e^{t_{uv} Q_\mu}]_{y_u y_v}$, where $y$ ranges over
the assignments of states to the nodes of $T$ that give every leaf the state that $Y$ gives its
label, the product is over the branches $(u, v)$ of $T$ of lengths $t_{uv}$, and $Q_\mu$ has
off-diagonal entries $\mu$ and diagonal entries $-\mu$ (with $\log 0 = 0$ and $\log y = \log |y|$
for $y < 0$).

Source: introduced here, for the log-likelihood $\ell_{T,\mu}(Y) = \log P_{T,\mu}(Y)$ of
L. S. T. Ho, V. Dinh, F. A. Matsen IV and M. A. Suchard, *On the convergence of the maximum
likelihood estimator for the transition rate under a 2-state symmetric model*, arXiv:1903.03919v3,
2019, §2, p. 5, which is defined there for a phylogenetic tree and a positive
transition rate $\mu$ (§2, pp. 4–5). -/
noncomputable def logLik (T : BranchLengthTree X) (μ : ℝ) (Y : X → Fin 2) : ℝ :=
  Real.log (leafProb T μ Y)

/-- The partial likelihoods of a subtree depend on the leaf states only through the states of
its own labels. -/
private theorem prune_congr (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    ∀ (T : BranchLengthTree X) (Y Y' : X → Fin 2), (∀ x ∈ leafLabels T, Y x = Y' x) →
      prune (fun z => Pi.single (Y z) (1 : ℝ)) (T.toTree Q) =
        prune (fun z => Pi.single (Y' z) (1 : ℝ)) (T.toTree Q)
  | .leaf x, Y, Y', h => by
    funext s
    simp [BranchLengthTree.toTree, prune, h x (by simp [leafLabels])]
  | .node a l b r, Y, Y', h => by
    funext s
    simp only [BranchLengthTree.toTree, prune]
    rw [prune_congr Q l Y Y' fun x hx => h x (by simp [leafLabels, hx]),
      prune_congr Q r Y Y' fun x hx => h x (by simp [leafLabels, hx])]

/-- The maps from the labels to the states that agree with `Y₀` outside the labels in `L`. -/
private def agreeSet [Fintype X] [DecidableEq X] (L : List X) (Y₀ : X → Fin 2) :
    Finset (X → Fin 2) :=
  univ.filter fun Y => ∀ x ∉ L, Y x = Y₀ x

/-- Summing the partial likelihoods of a tree with distinct leaf labels over the states of its
labels, the states of the other labels fixed by `Y₀`, gives `1` when the rows of every branch's
transition matrix sum to `1`. -/
private theorem sum_prune_agree [Fintype X] [DecidableEq X] (Q : Matrix (Fin 2) (Fin 2) ℝ)
    (hQ : ∀ t i, ∑ j, ctmcTransition Q t i j = 1) :
    ∀ (T : BranchLengthTree X), (leafLabels T).Nodup → ∀ (Y₀ : X → Fin 2) (s : Fin 2),
      ∑ Y ∈ agreeSet (leafLabels T) Y₀,
        prune (fun z => Pi.single (Y z) (1 : ℝ)) (T.toTree Q) s = 1
  | .leaf x, _, Y₀, s => by
    simp only [BranchLengthTree.toTree, prune]
    rw [Finset.sum_eq_single (Function.update Y₀ x s)]
    · simp
    · intro Y hY hne
      rw [agreeSet, Finset.mem_filter_univ] at hY
      simp only [leafLabels, List.mem_singleton] at hY
      have hYx : Y x ≠ s := by
        intro hYs
        apply hne
        funext z
        by_cases hz : z = x
        · subst hz
          simp [hYs]
        · simp [Function.update_of_ne hz, hY z hz]
      simp [Ne.symm hYx]
    · intro h
      exfalso
      apply h
      rw [agreeSet, Finset.mem_filter_univ]
      intro z hz
      simp only [leafLabels, List.mem_singleton] at hz
      exact Function.update_of_ne hz _ _
  | .node a l b r, hT, Y₀, s => by
    have hT' : (leafLabels l ++ leafLabels r).Nodup := hT
    obtain ⟨hl, hr, hdisj⟩ := List.nodup_append.mp hT'
    have hsplit : agreeSet (leafLabels l ++ leafLabels r) Y₀ =
        (agreeSet (leafLabels l) Y₀).biUnion fun Y₁ => agreeSet (leafLabels r) Y₁ := by
      ext Y
      simp only [agreeSet, Finset.mem_filter_univ, mem_biUnion, List.mem_append, not_or]
      constructor
      · intro hY
        refine ⟨fun x => if x ∈ leafLabels l then Y x else Y₀ x, fun x hx => by simp [hx],
          fun x hx => ?_⟩
        by_cases hxl : x ∈ leafLabels l
        · simp [hxl]
        · simp [hxl, hY x ⟨hxl, hx⟩]
      · rintro ⟨Y₁, hY₁, hY⟩ x ⟨hxl, hxr⟩
        rw [hY x hxr, hY₁ x hxl]
    have hdisjoint : (↑(agreeSet (leafLabels l) Y₀) : Set (X → Fin 2)).PairwiseDisjoint
        fun Y₁ => agreeSet (leafLabels r) Y₁ := by
      intro Y₁ hY₁ Y₂ hY₂ hne
      rw [Finset.mem_coe, agreeSet, Finset.mem_filter_univ] at hY₁ hY₂
      rw [Function.onFun, Finset.disjoint_left]
      intro Y hY hY'
      rw [agreeSet, Finset.mem_filter_univ] at hY hY'
      apply hne
      funext x
      by_cases hxl : x ∈ leafLabels l
      · have hxr : x ∉ leafLabels r := fun hxr => hdisj x hxl x hxr rfl
        rw [← hY x hxr, ← hY' x hxr]
      · rw [hY₁ x hxl, hY₂ x hxl]
    set F : (X → Fin 2) → ℝ := fun Y =>
      ∑ u, ctmcTransition Q a s u * prune (fun z => Pi.single (Y z) (1 : ℝ)) (l.toTree Q) u
      with hF
    set G : (X → Fin 2) → ℝ := fun Y =>
      ∑ v, ctmcTransition Q b s v * prune (fun z => Pi.single (Y z) (1 : ℝ)) (r.toTree Q) v
      with hG
    have hFagree : ∀ Y₁ ∈ agreeSet (leafLabels l) Y₀, ∀ Y ∈ agreeSet (leafLabels r) Y₁,
        F Y = F Y₁ := by
      intro Y₁ _ Y hY
      rw [agreeSet, Finset.mem_filter_univ] at hY
      simp only [hF, prune_congr Q l Y Y₁ fun x hxl => hY x fun hxr => hdisj x hxl x hxr rfl]
    have hGsum : ∀ Y₁, ∑ Y ∈ agreeSet (leafLabels r) Y₁, G Y = 1 := by
      intro Y₁
      simp only [hG]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sum_prune_agree Q hQ r hr Y₁, mul_one, hQ]
    have hFsum : ∑ Y₁ ∈ agreeSet (leafLabels l) Y₀, F Y₁ = 1 := by
      simp only [hF]
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, sum_prune_agree Q hQ l hl Y₀, mul_one, hQ]
    change ∑ Y ∈ agreeSet (leafLabels l ++ leafLabels r) Y₀, F Y * G Y = 1
    rw [hsplit, Finset.sum_biUnion hdisjoint]
    calc ∑ Y₁ ∈ agreeSet (leafLabels l) Y₀, ∑ Y ∈ agreeSet (leafLabels r) Y₁, F Y * G Y
        = ∑ Y₁ ∈ agreeSet (leafLabels l) Y₀, F Y₁ * ∑ Y ∈ agreeSet (leafLabels r) Y₁, G Y := by
          refine Finset.sum_congr rfl fun Y₁ hY₁ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun Y hY => by rw [hFagree Y₁ hY₁ Y hY]
      _ = 1 := by simp only [hGsum, mul_one, hFsum]

/-- **The leaf-state likelihoods sum to one.** For a phylogenetic tree $T$ on a finite set $X$
(every element of $X$ labels exactly one leaf) and every real $\mu$,
$\sum_Y P_{T,\mu}(Y) = 1$, over all maps $Y$ from $X$ to $\{0, 1\}$, where
$P_{T,\mu}(Y) = \frac12 \sum_y \prod_{(u, v)} [e^{t_{uv} Q_\mu}]_{y_u y_v}$, $y$ ranges over the
assignments of states to the nodes of $T$ that give every leaf the state that $Y$ gives its label,
the product is over the branches $(u, v)$ of $T$ of lengths $t_{uv}$, and $Q_\mu$ has off-diagonal
entries $\mu$ and diagonal entries $-\mu$.

Source: derived here. -/
theorem sum_leafProb [Fintype X] [DecidableEq X] {T : BranchLengthTree X} (hT : IsPhylogeny T)
    (μ : ℝ) : ∑ Y : X → Fin 2, leafProb T μ Y = 1 := by
  have hall : agreeSet (leafLabels T) 0 = univ := by
    ext Y
    simp [agreeSet, hT.2]
  have key := sum_prune_agree (rateMatrix μ) (sum_ctmcTransition_rateMatrix μ) T hT.1 0
  rw [hall] at key
  simp only [leafProb, BranchLengthTree.columnLik, likelihood_eq_sum_prune]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, key, Fin.sum_univ_two]
  norm_num

/-- **The leaf-state likelihoods are positive.** For $\mu > 0$, a rooted binary tree $T$ with
leaf labels in $X$ and positive branch lengths, and every map $Y$ from $X$ to $\{0, 1\}$,
$P_{T,\mu}(Y) > 0$, where
$P_{T,\mu}(Y) = \frac12 \sum_y \prod_{(u, v)} [e^{t_{uv} Q_\mu}]_{y_u y_v}$, $y$ ranges over the
assignments of states to the nodes of $T$ that give every leaf the state that $Y$ gives its label,
the product is over the branches $(u, v)$ of $T$ of lengths $t_{uv}$, and $Q_\mu$ has off-diagonal
entries $\mu$ and diagonal entries $-\mu$.

Source: derived here. -/
theorem leafProb_pos {μ : ℝ} (hμ : 0 < μ) {T : BranchLengthTree X} (hT : T.LengthsPos)
    (Y : X → Fin 2) : 0 < leafProb T μ Y :=
  BranchLengthTree.columnLik_pos (isRateMatrix_rateMatrix hμ.le)
    (fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [rateMatrix]) hT
    (fun _ => by norm_num) Y

/-- **The likelihood is continuous in the rate.** For a rooted binary tree $T$ with leaf labels in
$X$ and branch lengths, and a map $Y$ from $X$ to $\{0, 1\}$, the map $\mu \mapsto P_{T,\mu}(Y)$ is
continuous on $\mathbb R$, where
$P_{T,\mu}(Y) = \frac12 \sum_y \prod_{(u, v)} [e^{t_{uv} Q_\mu}]_{y_u y_v}$, $y$ ranges over the
assignments of states to the nodes of $T$ that give every leaf the state that $Y$ gives its label,
the product is over the branches $(u, v)$ of $T$ of lengths $t_{uv}$, and $Q_\mu$ has off-diagonal
entries $\mu$ and diagonal entries $-\mu$.

Source: derived here. -/
theorem continuous_leafProb (T : BranchLengthTree X) (Y : X → Fin 2) :
    Continuous fun μ => leafProb T μ Y := by
  have hP : ∀ t i j, Continuous fun μ : ℝ => ctmcTransition (rateMatrix μ) t i j := by
    intro t i j
    simp only [ctmcTransition_rateMatrix]
    split_ifs <;> fun_prop
  have key : ∀ (T : BranchLengthTree X) (s : Fin 2), Continuous fun μ =>
      prune (fun z => Pi.single (Y z) (1 : ℝ)) (T.toTree (rateMatrix μ)) s := by
    intro T
    induction T with
    | leaf x =>
      intro s
      simp only [BranchLengthTree.toTree, prune]
      exact continuous_const
    | node a l b r ihl ihr =>
      intro s
      simp only [BranchLengthTree.toTree, prune]
      exact (continuous_finsetSum _ fun u _ => (hP a s u).mul (ihl u)).mul
        (continuous_finsetSum _ fun v _ => (hP b s v).mul (ihr v))
  simp only [leafProb, BranchLengthTree.columnLik, likelihood_eq_sum_prune]
  exact continuous_finsetSum _ fun s _ => continuous_const.mul (key T s)

/-- **The log-likelihood is continuous in the rate.** For a rooted binary tree $T$ with leaf
labels in $X$ and positive branch lengths, and a map $Y$ from $X$ to $\{0, 1\}$, the map
$\mu \mapsto \ell_{T,\mu}(Y) = \log P_{T,\mu}(Y)$ is continuous on $\mu > 0$, where
$P_{T,\mu}(Y) = \frac12 \sum_y \prod_{(u, v)} [e^{t_{uv} Q_\mu}]_{y_u y_v}$, $y$ ranges over the
assignments of states to the nodes of $T$ that give every leaf the state that $Y$ gives its label,
the product is over the branches $(u, v)$ of $T$ of lengths $t_{uv}$, and $Q_\mu$ has off-diagonal
entries $\mu$ and diagonal entries $-\mu$.

Source: derived here. -/
theorem continuousOn_logLik {T : BranchLengthTree X} (hT : T.LengthsPos) (Y : X → Fin 2) :
    ContinuousOn (fun μ => logLik T μ Y) (Set.Ioi 0) :=
  (continuous_leafProb T Y).continuousOn.log fun _ hμ => (leafProb_pos hμ hT Y).ne'

/-- **Existence of the maximum-likelihood estimate of the rate.** For reals
$0 < \underline\mu \le \overline\mu$, a rooted binary tree $T$ with leaf labels in $X$ and positive
branch lengths, and a map $Y$ from $X$ to $\{0, 1\}$, the log-likelihood
$\mu \mapsto \ell_{T,\mu}(Y) = \log P_{T,\mu}(Y)$ attains its maximum over
$[\underline\mu, \overline\mu]$ at some $\hat\mu \in [\underline\mu, \overline\mu]$, where
$P_{T,\mu}(Y) = \frac12 \sum_y \prod_{(u, v)} [e^{t_{uv} Q_\mu}]_{y_u y_v}$, $y$ ranges over the
assignments of states to the nodes of $T$ that give every leaf the state that $Y$ gives its label,
the product is over the branches $(u, v)$ of $T$ of lengths $t_{uv}$, and $Q_\mu$ has off-diagonal
entries $\mu$ and diagonal entries $-\mu$.

Source: derived here. -/
theorem exists_isMaxOn_logLik {μlo μhi : ℝ} (hlo : 0 < μlo) (hle : μlo ≤ μhi)
    {T : BranchLengthTree X} (hT : T.LengthsPos) (Y : X → Fin 2) :
    ∃ μhat ∈ Set.Icc μlo μhi, IsMaxOn (fun μ => logLik T μ Y) (Set.Icc μlo μhi) μhat :=
  isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hle)
    ((continuousOn_logLik hT Y).mono fun _ hμ => lt_of_lt_of_le hlo hμ.1)

/-! ## A Lipschitz bound in the rate -/

-- The Lipschitz bound compares the transition matrices entry by entry: for rates
-- `μ₁, μ₂ ≥ μlo > 0` and `t ≥ 0`, each entry at `μ₁` is at most `exp (|μ₁ - μ₂| / μlo)` times
-- the entry at `μ₂` (from `1 + x ≤ eˣ`), so over the `2 n - 2` branches the likelihoods differ by
-- at most the factor `exp ((2 n - 2) |μ₁ - μ₂| / μlo)`. The source proves its Lemma 4 with the
-- mean value theorem instead (Appendix A.3, p. 23).

/-- The partial likelihoods are nonnegative for a nonnegative rate and positive branch lengths. -/
private theorem prune_nonneg {μ : ℝ} (hμ : 0 ≤ μ) (Y : X → Fin 2) :
    ∀ T : BranchLengthTree X, T.LengthsPos →
      ∀ s, 0 ≤ prune (fun z => Pi.single (Y z) (1 : ℝ)) (T.toTree (rateMatrix μ)) s
  | .leaf x, _, s => by
    by_cases h : s = Y x <;> simp [BranchLengthTree.toTree, prune, h]
  | .node a l b r, ⟨ha, hl, hb, hr⟩, s => by
    have hQ := isRateMatrix_rateMatrix hμ
    exact mul_nonneg
      (sum_nonneg fun u _ => mul_nonneg (hQ.ctmcTransition_nonneg ha.le s u)
        (prune_nonneg hμ Y l hl u))
      (sum_nonneg fun v _ => mul_nonneg (hQ.ctmcTransition_nonneg hb.le s v)
        (prune_nonneg hμ Y r hr v))

/-- Entrywise comparison of the transition matrices at two rates that are at least `μlo`. -/
private theorem ctmcTransition_rateMatrix_le {μlo μ₁ μ₂ t : ℝ} (hlo : 0 < μlo)
    (h₁ : μlo ≤ μ₁) (h₂ : μlo ≤ μ₂) (ht : 0 ≤ t) (i j : Fin 2) :
    ctmcTransition (rateMatrix μ₁) t i j ≤
      Real.exp (|μ₁ - μ₂| / μlo) * ctmcTransition (rateMatrix μ₂) t i j := by
  set D := |μ₁ - μ₂| / μlo with hD
  have hK : 1 + D ≤ Real.exp D := by linarith [Real.add_one_le_exp D]
  have hD0 : 0 ≤ D := div_nonneg (abs_nonneg _) hlo.le
  have hμ₁ : 0 < μ₁ := hlo.trans_le h₁
  have hμ₂ : 0 < μ₂ := hlo.trans_le h₂
  -- `x e^{-x} ≤ 1 - e^{-x}` for `x = 2 μ t`
  have hxe : ∀ μ, 2 * μ * t * Real.exp (-2 * μ * t) ≤ 1 - Real.exp (-2 * μ * t) := by
    intro μ
    have h1 := Real.add_one_le_exp (2 * μ * t)
    have h2 : Real.exp (2 * μ * t) * Real.exp (-2 * μ * t) = 1 := by
      rw [← Real.exp_add]
      simp
    nlinarith [Real.exp_pos (-2 * μ * t)]
  -- `e^{-2 μ' t} = e^{-2 μ t} e^{-2 (μ' - μ) t}` and `1 - e^{-2 d t} ≤ 2 d t`
  have hsplit : ∀ μ μ', Real.exp (-2 * μ' * t) =
      Real.exp (-2 * μ * t) * Real.exp (-2 * (μ' - μ) * t) := by
    intro μ μ'
    rw [← Real.exp_add]
    ring_nf
  have hgap : ∀ d, 1 - Real.exp (-2 * d * t) ≤ 2 * d * t := by
    intro d
    linarith [Real.add_one_le_exp (-2 * d * t)]
  have he₁ := Real.exp_pos (-2 * μ₁ * t)
  have he₂ := Real.exp_pos (-2 * μ₂ * t)
  rw [ctmcTransition_rateMatrix, ctmcTransition_rateMatrix]
  split_ifs
  · rcases le_or_gt μ₂ μ₁ with h | h
    · have : Real.exp (-2 * μ₁ * t) ≤ Real.exp (-2 * μ₂ * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      nlinarith [Real.one_le_exp hD0]
    · -- the diagonal entry decreases by at most `D / 2`
      have hd : |μ₁ - μ₂| = μ₂ - μ₁ := by rw [abs_sub_comm, abs_of_pos (by linarith)]
      have hr := hsplit μ₁ μ₂
      have hg := hgap (μ₂ - μ₁)
      have hx := hxe μ₁
      have hdiff : Real.exp (-2 * μ₁ * t) - Real.exp (-2 * μ₂ * t) ≤ D := by
        have h3 : Real.exp (-2 * μ₁ * t) - Real.exp (-2 * μ₂ * t) ≤
            Real.exp (-2 * μ₁ * t) * (2 * (μ₂ - μ₁) * t) := by
          rw [hr]
          nlinarith
        have h4 : Real.exp (-2 * μ₁ * t) * (2 * (μ₂ - μ₁) * t) * μlo ≤ μ₂ - μ₁ := by
          have h5 : 2 * μ₁ * t * Real.exp (-2 * μ₁ * t) ≤ 1 := by
            linarith [Real.exp_pos (-2 * μ₁ * t)]
          have h6 : 0 ≤ (μ₂ - μ₁) * (2 * t * Real.exp (-2 * μ₁ * t)) := by positivity
          nlinarith
        rw [hD, hd, le_div_iff₀ hlo]
        nlinarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hK) (by positivity :
        (0 : ℝ) ≤ 1 / 2 + 1 / 2 * Real.exp (-2 * μ₂ * t))]
  · rcases le_or_gt μ₁ μ₂ with h | h
    · have : Real.exp (-2 * μ₂ * t) ≤ Real.exp (-2 * μ₁ * t) :=
        Real.exp_le_exp.mpr (by nlinarith)
      have h1 : Real.exp (-2 * μ₂ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith [Real.one_le_exp hD0]
    · -- the off-diagonal entry grows by at most the factor `1 + D`
      have hd : |μ₁ - μ₂| = μ₁ - μ₂ := abs_of_pos (by linarith)
      have hr := hsplit μ₂ μ₁
      have hg := hgap (μ₁ - μ₂)
      have hx := hxe μ₂
      have h1 : Real.exp (-2 * μ₂ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hgrow : 1 - Real.exp (-2 * μ₁ * t) ≤ (1 + D) * (1 - Real.exp (-2 * μ₂ * t)) := by
        have h3 : 1 - Real.exp (-2 * μ₁ * t) ≤
            1 - Real.exp (-2 * μ₂ * t) + Real.exp (-2 * μ₂ * t) * (2 * (μ₁ - μ₂) * t) := by
          rw [hr]
          nlinarith
        have h4 : Real.exp (-2 * μ₂ * t) * (2 * (μ₁ - μ₂) * t) ≤
            D * (1 - Real.exp (-2 * μ₂ * t)) := by
          rw [hD, hd, div_mul_eq_mul_div, le_div_iff₀ hlo]
          have h6 : 0 ≤ (μ₁ - μ₂) * (2 * t * Real.exp (-2 * μ₂ * t)) := by positivity
          nlinarith
        linarith
      nlinarith [mul_nonneg (sub_nonneg.mpr hK) (by linarith :
        (0 : ℝ) ≤ 1 - Real.exp (-2 * μ₂ * t))]

-- The number of branches of a rooted binary tree with `n` leaves is `2 n - 2`.
theorem length_branches_add_two (T : BranchLengthTree X) :
    (branches T).length + 2 = 2 * (leafLabels T).length := by
  induction T with
  | leaf x => simp [branches, leafLabels]
  | node a l b r ihl ihr =>
    simp only [branches, leafLabels, List.length_append, List.length_cons, List.length_map]
    omega

/-- Partial likelihoods at two rates that are at least `μlo` differ by at most the factor
`exp (|μ₁ - μ₂| / μlo)` per branch. -/
private theorem prune_le_exp_mul {μlo μ₁ μ₂ : ℝ} (hlo : 0 < μlo) (h₁ : μlo ≤ μ₁)
    (h₂ : μlo ≤ μ₂) (Y : X → Fin 2) :
    ∀ T : BranchLengthTree X, T.LengthsPos → ∀ s,
      prune (fun z => Pi.single (Y z) (1 : ℝ)) (T.toTree (rateMatrix μ₁)) s ≤
        Real.exp ((branches T).length * (|μ₁ - μ₂| / μlo)) *
          prune (fun z => Pi.single (Y z) (1 : ℝ)) (T.toTree (rateMatrix μ₂)) s
  | .leaf x, _, s => by
    simp [BranchLengthTree.toTree, prune, branches]
  | .node a l b r, ⟨ha, hl, hb, hr⟩, s => by
    set c := |μ₁ - μ₂| / μlo
    have hQ₁ := isRateMatrix_rateMatrix (hlo.trans_le h₁).le
    have hQ₂ := isRateMatrix_rateMatrix (hlo.trans_le h₂).le
    have hside : ∀ (t : ℝ) (T' : BranchLengthTree X), 0 < t → T'.LengthsPos →
        (∀ u, prune (fun z => Pi.single (Y z) (1 : ℝ)) (T'.toTree (rateMatrix μ₁)) u ≤
          Real.exp ((branches T').length * c) *
            prune (fun z => Pi.single (Y z) (1 : ℝ)) (T'.toTree (rateMatrix μ₂)) u) →
        ∑ u, ctmcTransition (rateMatrix μ₁) t s u *
            prune (fun z => Pi.single (Y z) (1 : ℝ)) (T'.toTree (rateMatrix μ₁)) u ≤
          Real.exp c * Real.exp ((branches T').length * c) *
            ∑ u, ctmcTransition (rateMatrix μ₂) t s u *
              prune (fun z => Pi.single (Y z) (1 : ℝ)) (T'.toTree (rateMatrix μ₂)) u := by
      intro t T' ht hT' hrec
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun u _ => ?_
      calc ctmcTransition (rateMatrix μ₁) t s u *
            prune (fun z => Pi.single (Y z) (1 : ℝ)) (T'.toTree (rateMatrix μ₁)) u
          ≤ (Real.exp c * ctmcTransition (rateMatrix μ₂) t s u) *
              (Real.exp ((branches T').length * c) *
                prune (fun z => Pi.single (Y z) (1 : ℝ)) (T'.toTree (rateMatrix μ₂)) u) :=
            mul_le_mul (ctmcTransition_rateMatrix_le hlo h₁ h₂ ht.le s u)
              (hrec u)
              (prune_nonneg (hlo.trans_le h₁).le Y T' hT' u)
              (mul_nonneg (Real.exp_pos c).le (hQ₂.ctmcTransition_nonneg ht.le s u))
        _ = _ := by ring
    have hlen : ((branches (BranchLengthTree.node a l b r)).length : ℝ) * c =
        c + (branches l).length * c + (c + (branches r).length * c) := by
      simp only [branches, List.length_append, List.length_cons, List.length_map]
      push_cast
      ring
    simp only [BranchLengthTree.toTree, prune]
    rw [hlen, Real.exp_add, Real.exp_add, Real.exp_add]
    calc (∑ u, ctmcTransition (rateMatrix μ₁) a s u *
            prune (fun z => Pi.single (Y z) (1 : ℝ)) (l.toTree (rateMatrix μ₁)) u) *
          ∑ v, ctmcTransition (rateMatrix μ₁) b s v *
            prune (fun z => Pi.single (Y z) (1 : ℝ)) (r.toTree (rateMatrix μ₁)) v
        ≤ (Real.exp c * Real.exp ((branches l).length * c) *
            ∑ u, ctmcTransition (rateMatrix μ₂) a s u *
              prune (fun z => Pi.single (Y z) (1 : ℝ)) (l.toTree (rateMatrix μ₂)) u) *
          (Real.exp c * Real.exp ((branches r).length * c) *
            ∑ v, ctmcTransition (rateMatrix μ₂) b s v *
              prune (fun z => Pi.single (Y z) (1 : ℝ)) (r.toTree (rateMatrix μ₂)) v) :=
          mul_le_mul (hside a l ha hl (prune_le_exp_mul hlo h₁ h₂ Y l hl))
            (hside b r hb hr (prune_le_exp_mul hlo h₁ h₂ Y r hr))
            (sum_nonneg fun v _ => mul_nonneg (hQ₁.ctmcTransition_nonneg hb.le s v)
              (prune_nonneg (hlo.trans_le h₁).le Y r hr v))
            (mul_nonneg (by positivity) (sum_nonneg fun u _ => mul_nonneg
              (hQ₂.ctmcTransition_nonneg ha.le s u) (prune_nonneg (hlo.trans_le h₂).le Y l hl u)))
      _ = _ := by ring

/-- **The log-likelihood is uniformly Lipschitz in the rate.** Let $\underline\mu > 0$, let $T$ be a
rooted binary tree with $n$ leaves, leaf labels in $X$ and positive branch lengths, and let $Y$ be
a map from $X$ to $\{0, 1\}$. For all rates $\mu_1, \mu_2 \ge \underline\mu$,

$$\Bigl|\frac1n \ell_{T,\mu_1}(Y) - \frac1n \ell_{T,\mu_2}(Y)\Bigr| \le
\frac{2}{\underline\mu} |\mu_1 - \mu_2|,$$

where $\ell_{T,\mu}(Y) = \log P_{T,\mu}(Y)$,
$P_{T,\mu}(Y) = \frac12 \sum_y \prod_{(u, v)} [e^{t_{uv} Q_\mu}]_{y_u y_v}$, $y$ ranges over the
assignments of states to the nodes of $T$ that give every leaf the state that $Y$ gives its label,
the product is over the branches $(u, v)$ of $T$ of lengths $t_{uv}$, and $Q_\mu$ has off-diagonal
entries $\mu$ and diagonal entries $-\mu$.

Source: L. S. T. Ho, V. Dinh, F. A. Matsen IV and M. A. Suchard, *On the convergence of the maximum
likelihood estimator for the transition rate under a 2-state symmetric model*, arXiv:1903.03919v3,
2019, §2, Lemma 4, p. 6, which states this bound with some constant $C > 0$
in place of $2/\underline\mu$, for all its phylogenetic trees and all
$\mu_1, \mu_2 \in [\underline\mu, \overline\mu]$; the constant
$2/\underline\mu$, the range $\mu_1, \mu_2 \ge \underline\mu$ and the case of repeated leaf labels
are derived here. -/
theorem abs_logLik_div_sub_le {μlo μ₁ μ₂ : ℝ} (hlo : 0 < μlo) (h₁ : μlo ≤ μ₁) (h₂ : μlo ≤ μ₂)
    {T : BranchLengthTree X} (hT : T.LengthsPos) (Y : X → Fin 2) :
    |logLik T μ₁ Y / (leafLabels T).length - logLik T μ₂ Y / (leafLabels T).length| ≤
      2 / μlo * |μ₁ - μ₂| := by
  have hle : ∀ {ν₁ ν₂ : ℝ}, μlo ≤ ν₁ → μlo ≤ ν₂ →
      leafProb T ν₁ Y ≤
        Real.exp ((branches T).length * (|ν₁ - ν₂| / μlo)) * leafProb T ν₂ Y := by
    intro ν₁ ν₂ hν₁ hν₂
    simp only [leafProb, BranchLengthTree.columnLik, likelihood_eq_sum_prune, Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have := prune_le_exp_mul hlo hν₁ hν₂ Y T hT s
    nlinarith [Real.exp_pos ((branches T).length * (|ν₁ - ν₂| / μlo))]
  have hlog : ∀ {ν₁ ν₂ : ℝ}, μlo ≤ ν₁ → μlo ≤ ν₂ →
      logLik T ν₁ Y - logLik T ν₂ Y ≤ (branches T).length * (|ν₁ - ν₂| / μlo) := by
    intro ν₁ ν₂ hν₁ hν₂
    have hp₁ := leafProb_pos (hlo.trans_le hν₁) hT Y
    have hp₂ := leafProb_pos (hlo.trans_le hν₂) hT Y
    have := Real.log_le_log hp₁ (hle hν₁ hν₂)
    rw [Real.log_mul (Real.exp_pos _).ne' hp₂.ne', Real.log_exp] at this
    simp only [logLik]
    linarith
  have hn : (0 : ℝ) < (leafLabels T).length := by
    have := length_branches_add_two T
    exact_mod_cast (show 0 < (leafLabels T).length by omega)
  have hb : ((branches T).length : ℝ) ≤ 2 * (leafLabels T).length := by
    have := length_branches_add_two T
    exact_mod_cast (show (branches T).length ≤ 2 * (leafLabels T).length by omega)
  have hc : 0 ≤ |μ₁ - μ₂| / μlo := div_nonneg (abs_nonneg _) hlo.le
  rw [← sub_div, abs_div, abs_of_pos hn, div_le_iff₀ hn, abs_le]
  have h12 := hlog h₁ h₂
  have h21 := hlog h₂ h₁
  rw [abs_sub_comm μ₂ μ₁] at h21
  have hbc := mul_le_mul_of_nonneg_right hb hc
  have heq : 2 / μlo * |μ₁ - μ₂| * (leafLabels T).length =
      2 * (leafLabels T).length * (|μ₁ - μ₂| / μlo) := by ring
  constructor <;> linarith

/-! ## The short-edge sum -/

/-- **The function $f$ of the short-edge sum.** For a real $x$,
$f(x) = \max\{\log 2, \log \frac{1}{1 - e^{-2x}}\}$, with the real logarithm; for $x \le 0$ the
value follows the conventions $1/0 = 0$, $\log 0 = 0$ and $\log y = \log |y|$ for $y < 0$.

Source: introduced here, for the function $f$ of L. S. T. Ho, V. Dinh, F. A. Matsen IV and
M. A. Suchard, *On the convergence of the maximum likelihood estimator for the transition rate under
a 2-state symmetric model*, arXiv:1903.03919v3, 2019, §3, p. 7, which is
applied there to $\mu t_e$ for a positive rate $\mu$ and the length $t_e$ of an edge (§2, p. 5;
§3, p. 7). -/
noncomputable def shortEdgeTerm (x : ℝ) : ℝ :=
  max (Real.log 2) (Real.log (1 / (1 - Real.exp (-2 * x))))

/-- **The short-edge sum $S_{T,\mu}$.** For a rooted binary tree $T$ with branch lengths and a real
$\mu$, $S_{T,\mu} = \sum_e f(\mu t_e)^2$, over the branches $e$ of $T$ with lengths $t_e$, where
$f(x) = \max\{\log 2, \log \frac{1}{1 - e^{-2x}}\}$ with the real logarithm (for $x \le 0$ with the
conventions $1/0 = 0$, $\log 0 = 0$ and $\log y = \log |y|$ for $y < 0$).

Source: introduced here, for the sum $S_{T,\mu}$ of L. S. T. Ho, V. Dinh, F. A. Matsen IV and
M. A. Suchard, *On the convergence of the maximum likelihood estimator for the transition rate under
a 2-state symmetric model*, arXiv:1903.03919v3, 2019, §3, p. 7, which is
defined there for a phylogenetic tree and a positive rate $\mu$ (§2, pp. 4–5). -/
noncomputable def shortEdgeSum (T : BranchLengthTree X) (μ : ℝ) : ℝ :=
  ((branches T).map fun e => shortEdgeTerm (μ * e.2) ^ 2).sum

/-- **$f$ is non-increasing.** The function $f(x) = \max\{\log 2, \log \frac{1}{1 - e^{-2x}}\}$ is
non-increasing on $x > 0$.

Source: L. S. T. Ho, V. Dinh, F. A. Matsen IV and M. A. Suchard, *On the convergence of the maximum
likelihood estimator for the transition rate under a 2-state symmetric model*, arXiv:1903.03919v3,
2019, proof of Lemma 8, p. 12. -/
theorem shortEdgeTerm_antitoneOn : AntitoneOn shortEdgeTerm (Set.Ioi 0) := by
  intro x hx y _ hxy
  have hx' : (0 : ℝ) < x := hx
  have h1 : 0 < 1 - Real.exp (-2 * x) := by
    have : Real.exp (-2 * x) < Real.exp 0 := Real.exp_lt_exp.mpr (by linarith)
    rw [Real.exp_zero] at this
    linarith
  have h2 : 1 - Real.exp (-2 * x) ≤ 1 - Real.exp (-2 * y) := by
    have : Real.exp (-2 * y) ≤ Real.exp (-2 * x) := Real.exp_le_exp.mpr (by linarith)
    linarith
  exact max_le_max le_rfl
    (Real.log_le_log (one_div_pos.mpr (h1.trans_le h2)) (one_div_le_one_div_of_le h1 h2))

-- Every value of `f` is at least `log 2`.
theorem log_two_le_shortEdgeTerm (x : ℝ) : Real.log 2 ≤ shortEdgeTerm x :=
  le_max_left _ _

-- The branches of a tree with positive branch lengths have positive lengths.
theorem pos_of_mem_branches : ∀ {T : BranchLengthTree X}, T.LengthsPos →
    ∀ e ∈ branches T, 0 < e.2
  | .leaf _, _, e, he => by simp [branches] at he
  | .node a l b r, ⟨ha, hl, hb, hr⟩, e, he => by
    simp only [branches, List.mem_cons, List.mem_append, List.mem_map] at he
    rcases he with (rfl | rfl | ⟨e', he', rfl⟩) | ⟨e', he', rfl⟩
    · exact ha
    · exact hb
    · exact pos_of_mem_branches hl e' he'
    · exact pos_of_mem_branches hr e' he'

/-- **The short-edge sum is non-increasing in the rate.** For a rooted binary tree $T$ with
positive branch lengths and reals $0 < \mu_1 \le \mu_2$, $S_{T,\mu_2} \le S_{T,\mu_1}$, where
$S_{T,\mu} = \sum_e f(\mu t_e)^2$ over the branches $e$ of $T$ with lengths $t_e$ and
$f(x) = \max\{\log 2, \log \frac{1}{1 - e^{-2x}}\}$.

Source: derived here. -/
theorem shortEdgeSum_le_of_le {T : BranchLengthTree X} (hT : T.LengthsPos) {μ₁ μ₂ : ℝ}
    (h₁ : 0 < μ₁) (h₁₂ : μ₁ ≤ μ₂) : shortEdgeSum T μ₂ ≤ shortEdgeSum T μ₁ := by
  unfold shortEdgeSum
  refine List.sum_le_sum fun e he => ?_
  have he0 := pos_of_mem_branches hT e he
  have hf := shortEdgeTerm_antitoneOn (show μ₁ * e.2 ∈ Set.Ioi 0 from mul_pos h₁ he0)
    (show μ₂ * e.2 ∈ Set.Ioi 0 from mul_pos (h₁.trans_le h₁₂) he0)
    (mul_le_mul_of_nonneg_right h₁₂ he0.le)
  have h0 : 0 ≤ shortEdgeTerm (μ₂ * e.2) :=
    (Real.log_nonneg (by norm_num)).trans (log_two_le_shortEdgeTerm _)
  exact pow_le_pow_left₀ h0 hf 2

/-! ## The likelihood of a tree and those of its two subtrees -/

-- The uniform distribution on the two states is in detailed balance with the symmetric
-- two-state rate matrix.
theorem isDetailedBalance_rateMatrix (μ : ℝ) :
    IsDetailedBalance (fun _ => (1 / 2 : ℝ)) (rateMatrix μ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [rateMatrix]

/-- **The log-likelihood of a tree against those of its two subtrees.** Let $\mu > 0$ and let $T$ be
a rooted binary tree with leaf labels in $X$ and positive branch lengths whose root has the
subtrees $T_1$ and $T_2$, on branches of lengths $a$ and $b$, so that the roots of $T_1$ and $T_2$
are at distance $d = a + b$. For every map $Y$ from $X$ to $\{0, 1\}$,

$$|\ell_{T,\mu}(Y) - \ell_{T_1,\mu}(Y) - \ell_{T_2,\mu}(Y)| \le f(\mu d)
= \max\Bigl\{\log 2, \log \frac{1}{1 - e^{-2\mu d}}\Bigr\},$$

where $\ell_{T,\mu}(Y) = \log P_{T,\mu}(Y)$,
$P_{T,\mu}(Y) = \frac12 \sum_y \prod_{(u, v)} [e^{t_{uv} Q_\mu}]_{y_u y_v}$, $y$ ranges over the
assignments of states to the nodes of $T$ that give every leaf the state that $Y$ gives its label,
the product is over the branches $(u, v)$ of $T$ of lengths $t_{uv}$, $Q_\mu$ has off-diagonal
entries $\mu$ and diagonal entries $-\mu$, and $T_1$ and $T_2$ carry the uniform distribution at
their own roots.

Source: L. S. T. Ho, V. Dinh, F. A. Matsen IV and M. A. Suchard, *On the convergence of the maximum
likelihood estimator for the transition rate under a 2-state symmetric model*, arXiv:1903.03919v3,
2019, §2, Lemma 3, p. 6, which states this for its phylogenetic trees and its
positive rates (§2, pp. 4–5); for trees whose leaf labels repeat it is
derived here. -/
theorem abs_logLik_node_sub_le {μ : ℝ} (hμ : 0 < μ) {a b : ℝ} {l r : BranchLengthTree X}
    (hT : (BranchLengthTree.node a l b r).LengthsPos) (Y : X → Fin 2) :
    |logLik (.node a l b r) μ Y - logLik l μ Y - logLik r μ Y| ≤ shortEdgeTerm (μ * (a + b)) := by
  -- The likelihood is written with the root moved to the root of one subtree, as in the pulley
  -- principle (`FelsensteinZone.likelihood_node_eq`), and the transition probabilities over the
  -- distance `d = a + b` lie between `(1 - e^{-2μd}) / 2` and `(1 + e^{-2μd}) / 2`. The source's
  -- proof writes the likelihood in the same form (Appendix A.2, p. 22).
  have hpT := leafProb_pos hμ hT Y
  obtain ⟨ha, hl, hb, hr⟩ := hT
  have hpl := leafProb_pos hμ hl Y
  have hpr := leafProb_pos hμ hr Y
  set obs : X → Fin 2 → ℝ := fun z => Pi.single (Y z) (1 : ℝ) with hobs
  set Ll := prune obs (l.toTree (rateMatrix μ)) with hLl
  set Lr := prune obs (r.toTree (rateMatrix μ)) with hLr
  have hLl0 : ∀ u, 0 ≤ Ll u := prune_nonneg hμ.le Y l hl
  have hLr0 : ∀ v, 0 ≤ Lr v := prune_nonneg hμ.le Y r hr
  have hrev := FelsensteinZone.isReversibleSemigroup_ctmcTransition (isDetailedBalance_rateMatrix μ)
  have hnode := FelsensteinZone.likelihood_node_eq hrev obs (l.toTree (rateMatrix μ))
    (r.toTree (rateMatrix μ)) a b
  have hTsum : leafProb (.node a l b r) μ Y =
      ∑ u, ∑ v, 1 / 2 * ctmcTransition (rateMatrix μ) (a + b) u v * (Ll u * Lr v) := by
    rw [leafProb, BranchLengthTree.columnLik, BranchLengthTree.toTree, hnode]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun v _ => by ring
  have hprod : leafProb l μ Y * leafProb r μ Y = ∑ u, ∑ v, 1 / 4 * (Ll u * Lr v) := by
    rw [leafProb, leafProb, BranchLengthTree.columnLik, BranchLengthTree.columnLik,
      likelihood_eq_sum_prune, likelihood_eq_sum_prune, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by ring
  set e := Real.exp (-2 * μ * (a + b)) with he
  have he1 : e < 1 := by
    have : Real.exp (-2 * μ * (a + b)) < Real.exp 0 :=
      Real.exp_lt_exp.mpr (by nlinarith)
    rwa [Real.exp_zero] at this
  have hP : ∀ u v, (1 - e) / 2 ≤ ctmcTransition (rateMatrix μ) (a + b) u v ∧
      ctmcTransition (rateMatrix μ) (a + b) u v ≤ (1 + e) / 2 := by
    intro u v
    have he0 : 0 < e := Real.exp_pos _
    rw [ctmcTransition_rateMatrix]
    split_ifs <;> constructor <;> linarith
  have hlow : (1 - e) * (leafProb l μ Y * leafProb r μ Y) ≤ leafProb (.node a l b r) μ Y := by
    rw [hprod, hTsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := mul_nonneg (hLl0 u) (hLr0 v)
    nlinarith [(hP u v).1]
  have hup : leafProb (.node a l b r) μ Y ≤ 2 * (leafProb l μ Y * leafProb r μ Y) := by
    rw [hprod, hTsum, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun v _ => ?_
    have := mul_nonneg (hLl0 u) (hLr0 v)
    nlinarith [(hP u v).2]
  have h1e : 0 < 1 - e := by linarith
  have hupper : logLik (.node a l b r) μ Y - logLik l μ Y - logLik r μ Y ≤ Real.log 2 := by
    have := Real.log_le_log hpT hup
    rw [Real.log_mul (by norm_num) (mul_pos hpl hpr).ne', Real.log_mul hpl.ne' hpr.ne'] at this
    simp only [logLik]
    linarith
  have hlower : Real.log (1 - e) ≤ logLik (.node a l b r) μ Y - logLik l μ Y - logLik r μ Y := by
    have := Real.log_le_log (mul_pos h1e (mul_pos hpl hpr)) hlow
    rw [Real.log_mul h1e.ne' (mul_pos hpl hpr).ne', Real.log_mul hpl.ne' hpr.ne'] at this
    simp only [logLik]
    linarith
  have hf : Real.log (1 / (1 - e)) ≤ shortEdgeTerm (μ * (a + b)) := by
    have : Real.exp (-2 * (μ * (a + b))) = e := by
      rw [he]
      ring_nf
    rw [shortEdgeTerm, this]
    exact le_max_right _ _
  have hinv : Real.log (1 / (1 - e)) = -Real.log (1 - e) := by
    rw [one_div, Real.log_inv]
  rw [abs_le]
  constructor
  · linarith
  · linarith [log_two_le_shortEdgeTerm (μ * (a + b))]

/-! ## The second assumption -/

/-- **Many leaf pairs joined by disjoint paths.** Name the nodes of a rooted binary tree $T$ with
branch lengths by binary words: the root by the empty word, and the left and right children of the
node named $u$ by $u0$ and $u1$. For reals $c$, $\underline d$ and $\overline d$, the tree $T$, with
$n$ leaves, has more than $c n$ pairs of leaves whose connecting paths are pairwise node-disjoint
and have lengths in $[\underline d, \overline d]$: there are $m > c n$ and names $p_k \ne q_k$ of
leaves ($k < m$) such that the path between $p_k$ and $q_k$ has length (the sum of the lengths of
its branches) between $\underline d$ and $\overline d$ for each $k$, and no node lies on the paths
of two different pairs. Here the path between the nodes named $p$ and $q$ consists of the nodes
named by the prefixes $u$ of $p$ or of $q$ that are at least as long as every common prefix of $p$
and $q$, and its branches are those whose lower end is named by a prefix of exactly one of $p$ and
$q$.

Source: introduced here, for Assumption 2 of L. S. T. Ho, V. Dinh, F. A. Matsen IV and
M. A. Suchard, *On the convergence of the maximum likelihood estimator for the transition rate under
a 2-state symmetric model*, arXiv:1903.03919v3, 2019, §3, p. 7, which asks
there of a phylogenetic tree with $n$ leaves for more than $c n$ pairs of leaves whose paths are
disjoint and have lengths in a fixed range, for a positive constant $c$ that does not depend on
$n$. -/
def HasDisjointLeafPairs (T : BranchLengthTree X) (c dlo dhi : ℝ) : Prop :=
  ∃ (m : ℕ) (p q : Fin m → List Bool), c * ((leafLabels T).length : ℝ) < m ∧
    (∀ k, p k ∈ (leaves T).map Prod.fst ∧ q k ∈ (leaves T).map Prod.fst ∧ p k ≠ q k ∧
      dlo ≤ pathLength T (p k) (q k) ∧ pathLength T (p k) (q k) ≤ dhi) ∧
    ∀ k l, k ≠ l → ∀ u, ¬(OnPath (p k) (q k) u ∧ OnPath (p l) (q l) u)

end Domains.Biology.Phylogenetics.TwoStateRateMLE
