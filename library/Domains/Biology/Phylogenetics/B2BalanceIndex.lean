/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.CollessLikeIndices
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import MathlibExt.Probability.BranchingProcess.Binary

/-!
# The Shao–Sokal $B_2$ balance index on rooted trees, and random rooted trees

The $B_2$ index of Shao and Sokal measures the balance of a finite rooted tree by the Shannon
entropy, in bits, of the leaf at which the simple forward random walk from the root stops. This file
defines the index on finite rooted trees and on rooted binary phylogenetic trees, together with the
random rooted trees on which Bienvenu, Cardona and Scornavacca study it: Markov branching trees,
Galton–Watson trees cut after $k$ generations, and the critical binary Galton–Watson tree. The index
of finite directed graphs, rooted networks included, is
`Domains.Biology.Phylogenetics.B2Index.b2Index`.

## Main definitions

* `exitProbs`, `leafDepths`, `b2Index`: for a finite rooted tree, the probability that the walk
  from the root ends at each leaf, the depths of the leaves, and the index.
* `binaryB2Index`: the index of a rooted binary phylogenetic tree, read on any of its drawings.
* `markovBranching q n`: the law built by the Markov branching recursion with root-split laws `q`
  and `n` leaves.
* `galtonWatson Y k`: the law of the generations $0, \dots, k$ of a Galton–Watson tree with
  offspring law $Y_t$ in generation $t$; `galtonWatsonProb Y T`: the product over the vertices of
  a finite tree `T` of the probabilities of their numbers of children.
* `criticalGaltonWatson ν h0 h2`: for $\nu(0) = \nu(2) = 1/2$, the law on finite trees given by
  these products.

## Implementation notes

* Finite rooted trees are the trees `RTree` of `Domains.Biology.Phylogenetics.CollessLikeIndices`:
  a node with the ordered list of its children, a leaf being a node with no children. The lists
  `exitProbs t` and `leafDepths t` have one entry for each leaf, from left to right.
* $-p \log_2 p$ is `Real.negMulLog p / Real.log 2`.
* A rooted binary phylogenetic tree on a finite label set (`RootedBinaryTree`) is a class of planar
  drawings (`PlaneTree`) under exchanges of children, and `ofPlaneTree` reads a drawing as a rooted
  tree. `binaryB2Index` reads the index on a drawing; the private `perm_exitProbs_of_swap` shows
  that exchanging children permutes the exit probabilities.
* `markovBranching q n` and `galtonWatson Y k` are defined by recursion, through the branching
  property at the root, with no path space. In `markovBranching`, a root split $k$ outside
  $\{1, \dots, n - 1\}$ gives the one-leaf tree. Both laws give ordered trees: they draw the
  children of a vertex one after the other.
* The definitions are not exposed: `exitProbs_node_nil`, `markovBranching_def`,
  `galtonWatson_succ` and the other unfolding lemmas below give their values.

## References

* [F. Bienvenu, G. Cardona and C. Scornavacca, *Revisiting Shao and Sokal's $B_2$ index of
  phylogenetic balance*][bienvenu2021revisiting]
-/

public section

namespace Domains.Biology.Phylogenetics.B2BalanceIndex

open MathlibExt.Biology.Phylogenetics.TreeCount
open Domains.Biology.Phylogenetics.CollessLikeIndices
open Filter
open scoped ENNReal Topology

/-! ### Rooted trees -/

/-- **Exit probabilities of the forward random walk on a rooted tree.** Let $t$ be a finite rooted
tree in which the children of each vertex are listed in order, a leaf being a vertex with no
children. These are the probabilities $p_\ell$ that the simple forward random walk started at the
root, which moves at each step to a child of its current vertex chosen uniformly at random and
stops at a leaf, stops at the leaf $\ell$, listed for the leaves from left to right: the list with
the single entry $1$ for the one-vertex tree, and, for a root with $c \ge 1$ children, the lists of
the subtrees rooted at the children one after the other, in order, with each entry divided by $c$.

Source: introduced here, for the probabilities $p_\ell$ of [F. Bienvenu, G. Cardona and
C. Scornavacca, *Revisiting Shao and Sokal's $B_2$ index of phylogenetic balance* (Definition 1.2,
p. 3)][bienvenu2021revisiting], which are defined there for finite rooted phylogenies. -/
noncomputable def exitProbs : RTree → List ℝ
  | .node [] => [1]
  | .node ts => (ts.flatMap exitProbs).map (· / ts.length)

/-- **Leaf depths of a rooted tree.** Let $t$ be a finite rooted tree in which the children of each
vertex are listed in order, a leaf being a vertex with no children. These are the depths of its
leaves, the depth of a leaf being the number of edges from the root to it, listed for the leaves
from left to right: the list with the single entry $0$ for the one-vertex tree, and, for a root with
at least one child, the lists of the subtrees rooted at the children one after the other, in order,
with each entry increased by $1$.

Source: introduced here, for the depths $\delta_\ell$ of the leaves of [F. Bienvenu, G. Cardona and
C. Scornavacca, *Revisiting Shao and Sokal's $B_2$ index of phylogenetic balance* (Proposition 1.8,
p. 4)][bienvenu2021revisiting], which are defined there for rooted binary trees. -/
def leafDepths : RTree → List ℕ
  | .node [] => [0]
  | .node ts => ts.flatMap fun t => (leafDepths t).map (· + 1)

/-- **The $B_2$ index of a rooted tree.** Let $t$ be a finite rooted tree in which the children of
each vertex are listed in order, a leaf being a vertex with no children, and for each leaf $\ell$ of
$t$ let $p_\ell$ be the probability that the simple forward random walk from the root, which moves
to a child of its current vertex chosen uniformly at random, stops at $\ell$. The index is the
Shannon entropy in bits of these probabilities, $B_2(t) = -\sum_\ell p_\ell \log_2 p_\ell$.

Source: introduced here, for the $B_2$ index of [F. Bienvenu, G. Cardona and C. Scornavacca,
*Revisiting Shao and Sokal's $B_2$ index of phylogenetic balance* (Definition 1.2,
p. 3)][bienvenu2021revisiting], which is defined there for finite rooted phylogenies. -/
noncomputable def b2Index (t : RTree) : ℝ :=
  ((exitProbs t).map Real.negMulLog).sum / Real.log 2

-- Unfolds `exitProbs` at the one-vertex tree.
theorem exitProbs_node_nil : exitProbs (.node []) = [1] := by
  rw [exitProbs]

-- Unfolds `exitProbs` at a root with at least one child.
theorem exitProbs_node_of_ne_nil {ts : List RTree} (h : ts ≠ []) :
    exitProbs (.node ts) = (ts.flatMap exitProbs).map (· / (ts.length : ℝ)) := by
  rw [exitProbs.eq_2 ts h]

-- Unfolds `leafDepths` at the one-vertex tree.
theorem leafDepths_node_nil : leafDepths (.node []) = [0] := by
  rw [leafDepths]

-- Unfolds `leafDepths` at a root with at least one child.
theorem leafDepths_node_of_ne_nil {ts : List RTree} (h : ts ≠ []) :
    leafDepths (.node ts) = ts.flatMap fun t => (leafDepths t).map (· + 1) := by
  rw [leafDepths.eq_2 ts h]

-- Unfolds `b2Index`.
theorem b2Index_def (t : RTree) :
    b2Index t = ((exitProbs t).map Real.negMulLog).sum / Real.log 2 := by
  rw [b2Index]

private theorem exitProbs_node_pair (a b : RTree) :
    exitProbs (.node [a, b]) = (exitProbs a ++ exitProbs b).map (· / 2) := by
  rw [exitProbs] <;> simp

-- Exchanging the children of a vertex of a drawing permutes the exit probabilities.
private theorem perm_exitProbs_of_swap {α : Type*} {s t : PlaneTree α} (h : PlaneTree.Swap s t) :
    (exitProbs (ofPlaneTree s)).Perm (exitProbs (ofPlaneTree t)) := by
  induction h <;> simp only [ofPlaneTree, exitProbs_node_pair]
  · exact List.perm_append_comm.map _
  · exact (‹List.Perm _ _›.append_right _).map _
  · exact (‹List.Perm _ _›.append_left _).map _

/-- **The $B_2$ index of a rooted binary phylogenetic tree.** For a rooted binary phylogenetic tree
$T$ on a finite label set, $B_2(T) = -\sum_\ell p_\ell \log_2 p_\ell$, the sum over the leaves
$\ell$ of a drawing of $T$ in the plane, where $p_\ell$ is the probability that the simple forward
random walk from the root, which moves to one of the two children of its current vertex chosen
uniformly at random, stops at $\ell$.

Source: introduced here, for the $B_2$ index of [F. Bienvenu, G. Cardona and C. Scornavacca,
*Revisiting Shao and Sokal's $B_2$ index of phylogenetic balance* (Definition 1.2,
p. 3)][bienvenu2021revisiting], which is defined there for finite rooted phylogenies. -/
noncomputable def binaryB2Index {α : Type*} {X : Finset α} : RootedBinaryTree X → ℝ :=
  RootedBinaryTree.lift (fun t => b2Index (ofPlaneTree t)) fun h => by
    simp only [b2Index, ((perm_exitProbs_of_swap h).map _).sum_eq]

-- Unfolds `binaryB2Index` at the class of a drawing.
theorem binaryB2Index_mk {α : Type*} {X : Finset α} (s : PlaneTree.On X) :
    binaryB2Index (X := X) ⟦s⟧ = b2Index (ofPlaneTree s.val) := by
  rw [binaryB2Index]
  rfl

/-! ### Random rooted trees -/

/-- **The Markov branching law.** Let $q = (q_n)_{n \ge 0}$ be laws on $\mathbb N$ and let
$n \in \mathbb N$. This is the law on planar rooted binary trees with unlabelled leaves defined by
recursion on $n$: for $n \le 1$, the point mass at the one-leaf tree; for $n \ge 2$, the law of the
tree obtained by drawing $K$ with law $q_n$ and, if $1 \le K \le n - 1$, joining at a new root two
independent trees with the laws defined for $K$ and for $n - K$, as its first and second subtrees,
and otherwise taking the one-leaf tree.

Source: introduced here, for the Markov branching trees of [F. Bienvenu, G. Cardona and
C. Scornavacca, *Revisiting Shao and Sokal's $B_2$ index of phylogenetic balance* (§3.2,
p. 17)][bienvenu2021revisiting], which are defined there by this recursion for root-split laws
$q_n$ on $\{1, \dots, n - 1\}$ with $q_n(k) = q_n(n - k)$. -/
noncomputable def markovBranching (q : ℕ → PMF ℕ) (n : ℕ) : PMF (PlaneTree Unit) :=
  if n ≤ 1 then PMF.pure (.leaf ()) else
    (q n).bind fun k =>
      if 0 < k ∧ k < n then
        (markovBranching q k).bind fun l => (markovBranching q (n - k)).map (.node l)
      else PMF.pure (.leaf ())
termination_by n
decreasing_by all_goals omega

/-- **Galton–Watson trees cut after $k$ generations.** Let $Y = (Y_t)_{t \ge 0}$ be laws on
$\mathbb N$. The law of the tree formed by the generations $0, \dots, k$ of a Galton–Watson tree in
which each individual of generation $t$ has, independently, a number of children of law $Y_t$,
drawn as a finite rooted tree whose children are listed in order: for $k = 0$, the one-vertex
tree; for $k \ge 1$, a root with $c$ children, where $c$ has law $Y_0$ and, given $c$, the subtrees
rooted at the children are independent with the law for the offspring laws $(Y_{t+1})_{t \ge 0}$
and $k - 1$.

Source: introduced here, for the trees $T_{[k]}$ of [F. Bienvenu, G. Cardona and C. Scornavacca,
*Revisiting Shao and Sokal's $B_2$ index of phylogenetic balance* (§3.1 and Theorem 3.1,
p. 16)][bienvenu2021revisiting]. -/
noncomputable def galtonWatson : (ℕ → PMF ℕ) → ℕ → PMF RTree
  | _, 0 => PMF.pure (.node [])
  | Y, k + 1 => (Y 0).bind fun c =>
      ((List.replicate c (galtonWatson (fun t => Y (t + 1)) k)).mapM id).map .node

/-- **Galton–Watson probability of a finite tree.** Let $Y = (Y_t)_{t \ge 0}$ be laws on
$\mathbb N$. For a finite rooted tree $T$ in which the children of each vertex are listed in order,
the product, over the vertices $v$ of $T$, of $\mathbb P(Y_{d(v)} = c(v))$, where $d(v)$ is the
number of edges from the root to $v$ and $c(v)$ is the number of children of $v$.

Source: introduced here, for the Galton–Watson trees of [F. Bienvenu, G. Cardona and
C. Scornavacca, *Revisiting Shao and Sokal's $B_2$ index of phylogenetic balance* (§3.1,
p. 16)][bienvenu2021revisiting]. -/
noncomputable def galtonWatsonProb : (ℕ → PMF ℕ) → RTree → ℝ≥0∞
  | Y, .node ts => Y 0 ts.length * (ts.map (galtonWatsonProb fun t => Y (t + 1))).prod

-- Unfolds `markovBranching`.
theorem markovBranching_def (q : ℕ → PMF ℕ) (n : ℕ) :
    markovBranching q n =
      if n ≤ 1 then PMF.pure (.leaf ()) else
        (q n).bind fun k =>
          if 0 < k ∧ k < n then
            (markovBranching q k).bind fun l => (markovBranching q (n - k)).map (.node l)
          else PMF.pure (.leaf ()) := by
  rw [markovBranching]

-- Unfolds `galtonWatson` after `0` generations.
theorem galtonWatson_zero (Y : ℕ → PMF ℕ) : galtonWatson Y 0 = PMF.pure (.node []) := by
  rw [galtonWatson]

-- Unfolds `galtonWatson` after `k + 1` generations.
theorem galtonWatson_succ (Y : ℕ → PMF ℕ) (k : ℕ) :
    galtonWatson Y (k + 1) = (Y 0).bind fun c =>
      ((List.replicate c (galtonWatson (fun t => Y (t + 1)) k)).mapM id).map .node := by
  rw [galtonWatson]

-- Unfolds `galtonWatsonProb`.
theorem galtonWatsonProb_node (Y : ℕ → PMF ℕ) (ts : List RTree) :
    galtonWatsonProb Y (.node ts) =
      Y 0 ts.length * (ts.map (galtonWatsonProb fun t => Y (t + 1))).prod := by
  rw [galtonWatsonProb]

/-! ### The critical binary Galton–Watson law -/

-- The products `∏ᵥ ν(c(v))` of the trees of height at most `k`, and zero for taller trees.
private noncomputable def gwTrunc (ν : PMF ℕ) : ℕ → RTree → ℝ≥0∞
  | 0, .node [] => ν 0
  | 0, .node (_ :: _) => 0
  | k + 1, .node ts => ν ts.length * (ts.map (gwTrunc ν k)).prod

private theorem gwTrunc_le_succ (ν : PMF ℕ) :
    ∀ (k : ℕ) (T : RTree), gwTrunc ν k T ≤ gwTrunc ν (k + 1) T
  | 0, .node [] => by simp [gwTrunc]
  | 0, .node (_ :: _) => by simp [gwTrunc]
  | k + 1, .node ts => by
    simp only [gwTrunc]
    gcongr ν ts.length * ?_
    exact List.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le) fun t _ => gwTrunc_le_succ ν k t

private theorem monotone_gwTrunc (ν : PMF ℕ) (T : RTree) : Monotone (gwTrunc ν · T) :=
  monotone_nat_of_le_succ fun k => gwTrunc_le_succ ν k T

-- The supremum over `k` of the products along a list is the product of the suprema.
private theorem iSup_prod_map_gwTrunc (ν : PMF ℕ) (ts : List RTree) :
    ⨆ k, (ts.map (gwTrunc ν k)).prod = (ts.map fun t => ⨆ k, gwTrunc ν k t).prod := by
  induction ts with
  | nil => simp
  | cons t ts ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [← ih, ENNReal.iSup_mul]
    simp only [ENNReal.mul_iSup]
    refine le_antisymm (iSup_le fun k => le_iSup₂_of_le k k le_rfl) (iSup₂_le fun i j => ?_)
    refine le_iSup_of_le (max i j) (mul_le_mul' (monotone_gwTrunc ν t (le_max_left i j)) ?_)
    exact List.prod_map_le_prod_map₀ _ _ (fun _ _ => zero_le)
      fun u _ => monotone_gwTrunc ν u (le_max_right i j)

private theorem iSup_gwTrunc (ν : PMF ℕ) :
    ∀ T : RTree, ⨆ k, gwTrunc ν k T = galtonWatsonProb (fun _ => ν) T
  | .node ts => by
    rw [← (monotone_gwTrunc ν (.node ts)).iSup_nat_add 1]
    simp only [gwTrunc]
    rw [← ENNReal.mul_iSup, iSup_prod_map_gwTrunc, galtonWatsonProb]
    congr 1
    refine congrArg List.prod (List.map_congr_left fun t ht => ?_)
    exact iSup_gwTrunc ν t
termination_by T => sizeOf T
decreasing_by
  have := List.sizeOf_lt_of_mem ht
  simp only [RTree.node.sizeOf_spec]
  omega

-- A sum over all trees of a nondecreasing supremum is the supremum of the sums.
private theorem tsum_iSup_gwTrunc (ν : PMF ℕ) :
    ∑' T, ⨆ k, gwTrunc ν k T = ⨆ k, ∑' T, gwTrunc ν k T := by
  simp only [tsum_eq_iSup_sum]
  rw [iSup_comm]
  exact iSup_congr fun s => ENNReal.finsetSum_iSup_of_monotone fun T => monotone_gwTrunc ν T

private theorem tsum_gwTrunc_zero (ν : PMF ℕ) : ∑' T, gwTrunc ν 0 T = ν 0 := by
  rw [tsum_eq_single (RTree.node [])]
  · simp [gwTrunc]
  · rintro ⟨_ | ⟨t, ts⟩⟩ h
    · exact absurd rfl h
    · simp [gwTrunc]

private theorem tsum_gwTrunc_succ (ν : PMF ℕ) (h0 : ν 0 = 2⁻¹) (h2 : ν 2 = 2⁻¹) (k : ℕ) :
    ∑' T, gwTrunc ν (k + 1) T = ν 0 + ν 2 * (∑' T, gwTrunc ν k T) ^ 2 := by
  classical
  have hrest : ∀ n, n ≠ 0 → n ≠ 2 → ν n = 0 := by
    intro n hn0 hn2
    have h := sum_le_tsum (f := ν) {0, 2, n}
    rw [PMF.tsum_coe, Finset.sum_insert (by simp [Ne.symm hn0]), Finset.sum_pair (Ne.symm hn2),
      h0, h2, ← add_assoc, ENNReal.inv_two_add_inv_two] at h
    exact le_antisymm ((ENNReal.add_le_add_iff_left ENNReal.one_ne_top).1 (by simpa using h))
      zero_le
  let e : List RTree ≃ RTree :=
    { toFun := RTree.node
      invFun := fun T => match T with | .node ts => ts
      left_inv := fun _ => rfl
      right_inv := fun T => by cases T; rfl }
  have hsplit : ∀ ts : List RTree, gwTrunc ν (k + 1) (e ts) =
      (if ts = [] then ν 0 else 0) +
        (if ts.length = 2 then ν 2 * (ts.map (gwTrunc ν k)).prod else 0) := by
    intro ts
    rcases ts with _ | ⟨a, _ | ⟨b, _ | ⟨c, l⟩⟩⟩
    · simp [e, gwTrunc]
    · simp [e, gwTrunc, hrest 1 one_ne_zero (by norm_num)]
    · simp [e, gwTrunc]
    · simp [e, gwTrunc, hrest (l.length + 3) (by omega) (by omega)]
  have hinj : Function.Injective fun p : RTree × RTree => [p.1, p.2] := by
    intro p q hpq
    simpa [Prod.ext_iff] using hpq
  have hsupp : Function.support (fun ts : List RTree =>
      if ts.length = 2 then ν 2 * (ts.map (gwTrunc ν k)).prod else 0) ⊆
      Set.range fun p : RTree × RTree => [p.1, p.2] := by
    intro ts hts
    by_cases hl : ts.length = 2
    · obtain ⟨a, b, rfl⟩ := List.length_eq_two.1 hl
      exact ⟨(a, b), rfl⟩
    · simp [hl] at hts
  rw [← e.tsum_eq, tsum_congr hsplit, tsum_add, tsum_ite_eq, ← hinj.tsum_eq hsupp]
  simp only [List.length_cons, List.length_nil, ↓reduceIte, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, mul_one]
  rw [ENNReal.tsum_mul_left, tsum_prod']
  simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, sq]

private theorem tsum_gwTrunc_eq (ν : PMF ℕ) (h0 : ν 0 = 2⁻¹) (h2 : ν 2 = 2⁻¹) (k : ℕ) :
    ∑' T, gwTrunc ν k T = ENNReal.ofReal ((fun s : ℝ => 1 - 1 / 2 + 1 / 2 * s ^ 2)^[k + 1] 0) := by
  have hhalf : ENNReal.ofReal (1 / 2) = 2⁻¹ := by
    rw [one_div, ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
  induction k with
  | zero =>
    rw [tsum_gwTrunc_zero, h0]
    norm_num [hhalf]
  | succ k ih =>
    rw [tsum_gwTrunc_succ ν h0 h2, ih, Function.iterate_succ_apply' _ (k + 1), h0, h2]
    set x := (fun s : ℝ => 1 - 1 / 2 + 1 / 2 * s ^ 2)^[k + 1] 0
    have hx : 0 ≤ x := by
      simp only [x, Function.iterate_succ_apply']
      positivity
    rw [show (1 : ℝ) - 1 / 2 + 1 / 2 * x ^ 2 = 1 / 2 + 1 / 2 * x ^ 2 by norm_num,
      ENNReal.ofReal_add (by norm_num) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_pow hx, hhalf]

private theorem iSup_tsum_gwTrunc (ν : PMF ℕ) (h0 : ν 0 = 2⁻¹) (h2 : ν 2 = 2⁻¹) :
    ⨆ k, ∑' T, gwTrunc ν k T = 1 := by
  open MathlibExt.Probability MathlibExt.Probability.GaltonWatson in
  have hlim : Tendsto (fun n => (fun s : ℝ => 1 - 1 / 2 + 1 / 2 * s ^ 2)^[n] 0) atTop (𝓝 1) := by
    have hp0 : (0 : ℝ) ≤ 1 / 2 := by norm_num
    have hp1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
    have := binaryOffspring_isProbabilityMeasure hp0 hp1
    have h := tendsto_law_real_zero (binaryOffspring (1 / 2))
    rw [extinctionProb_binaryOffspring_of_le hp0 hp1 le_rfl] at h
    have hf : pgf id (binaryOffspring (1 / 2)) = fun s : ℝ => 1 - 1 / 2 + 1 / 2 * s ^ 2 :=
      funext (pgf_binaryOffspring hp0 hp1)
    simpa only [law_real_zero, hf] using h
  have hmono : Monotone fun k => ∑' T, gwTrunc ν k T :=
    fun i j hij => tsum_le_tsum fun T => monotone_gwTrunc ν T hij
  have h1 : Tendsto (fun k => ∑' T, gwTrunc ν k T) atTop (𝓝 1) := by
    simp_rw [tsum_gwTrunc_eq ν h0 h2]
    simpa using ENNReal.tendsto_ofReal ((tendsto_add_atTop_iff_nat 1).2 hlim)
  exact tendsto_nhds_unique (tendsto_atTop_iSup hmono) h1

-- The probabilities `∏ᵥ ν(c(v))` of the finite trees sum to `1` for the critical binary law.
private theorem tsum_galtonWatsonProb_critical (ν : PMF ℕ) (h0 : ν 0 = 2⁻¹) (h2 : ν 2 = 2⁻¹) :
    ∑' T, galtonWatsonProb (fun _ => ν) T = 1 := by
  simp_rw [← iSup_gwTrunc ν]
  rw [tsum_iSup_gwTrunc, iSup_tsum_gwTrunc ν h0 h2]

/-- **The critical binary Galton–Watson law.** Let $\nu$ be a law on $\mathbb N$ with
$\nu(0) = \nu(2) = 1/2$. The law on finite rooted trees in which the children of each vertex are
listed in order that gives each such tree $T$ the probability $\prod_v \nu(c(v))$, the product over
the vertices $v$ of $T$, where $c(v)$ is the number of children of $v$.

Source: introduced here, for the law of the critical binary Galton–Watson tree of
[F. Bienvenu, G. Cardona and C. Scornavacca, *Revisiting Shao and Sokal's $B_2$ index of
phylogenetic balance* (§3.1, p. 16, and Proposition 3.3, p. 17)][bienvenu2021revisiting]; that
these probabilities sum to $1$ is derived here. -/
noncomputable def criticalGaltonWatson (ν : PMF ℕ) (h0 : ν 0 = 2⁻¹) (h2 : ν 2 = 2⁻¹) :
    PMF RTree :=
  ⟨galtonWatsonProb (fun _ => ν), by
    exact CompleteLattice.summable.hasSum_iff.2 (tsum_galtonWatsonProb_critical ν h0 h2)⟩

-- Unfolds `criticalGaltonWatson`.
theorem criticalGaltonWatson_apply (ν : PMF ℕ) (h0 : ν 0 = 2⁻¹) (h2 : ν 2 = 2⁻¹) (T : RTree) :
    criticalGaltonWatson ν h0 h2 T = galtonWatsonProb (fun _ => ν) T := by
  rw [criticalGaltonWatson]
  rfl

end Domains.Biology.Phylogenetics.B2BalanceIndex
