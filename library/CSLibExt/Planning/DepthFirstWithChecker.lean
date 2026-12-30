/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.CorrelatedEquilibrium
public import MathlibExt.Probability.FiniteProbability
public import MathlibExt.Probability.Percolation.TreePercolation
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Depth-first search over steps with an exact checker

A solver writes a solution of $H$ steps. At each step a generator proposes $m \ge 1$ candidate
steps, each right with probability $0 < p \le 1$ independently of every other candidate; an exact
checker tells right candidates from wrong ones, and only right candidates can be continued.
Depth-first search checks the candidates of a step in order, continues each right one, and goes
back when the steps below it lead to no full right chain. How likely is a right chain of $H$ steps
to exist, and how many candidates does the search check on average?

**Setting.** The candidates form a labelled tree: each node above the last level has $m$ candidates,
each with a label (right or wrong) and the tree of candidates below it. The labels are independent
and right with probability $p$. Write $q_H$ for the probability that a right chain of $H$ steps
exists and $C_H$ for the mean number of candidates that depth-first search checks. The cost is the
number of labels checked; other operations of the search are not counted. For every real $p$, also
outside $[0, 1]$, $q_H$ and $C_H$ are defined below as sums over the labelled trees with the product
of $p$ for each right label and $1 - p$ for each wrong one as weights; these are probabilities for
$0 \le p \le 1$.

* `LabelledTree`, `instFintypeLabelledTree`: the labelled trees of depth $H$ with $m$ candidates
  per step, a finite type.
* `IsRightChain`: a sequence of $H$ candidates, each a candidate below the previous one, all
  labelled right.
* `search`, `checks`: depth-first search and the number of candidates it checks.
* `expandAll`: the number of candidates checked when every right candidate is continued.
* `treeLaw`: the product weights, $p$ for a right label and $1 - p$ for a wrong one; for
  $0 \le p \le 1$, the law of independent labels, each right with probability $p$.
* `successProb`, `meanChecks`: $q_H$ and $C_H$, for every real $p$.
* `sum_treeLaw_and_nonneg`: these weights sum to $1$ for every real $p$, and they are nonnegative
  for $0 \le p \le 1$.
* `search_spec`: the search returns only right chains, and it returns one exactly when a right
  chain exists.
* `successProb_succ_and_tendsto`: for every real $p$ and every $m$, $q_0 = 1$ and
  $q_{H+1} = 1 - (1 - p q_H)^m$; for $0 \le p \le 1$, $q_H$ is nonincreasing in $H$ and tends to
  the survival probability of bond percolation with parameter $p$ on the tree in which every
  vertex has $m$ children, which is positive exactly when $mp > 1$, or $m = 1$ and $p = 1$.
* `meanChecks_succ_and_eq`: for every real $p$ and every $m$, $C_0 = 0$ and
  $C_{H+1} = (1 + p C_H) \sum_{k<m} (1 - p q_H)^k$; for $0 < p \le 1$ and $m \ge 1$,
  $C_H = (q_H / p) \sum_{h<H} 1/q_h$.
* `meanChecks_le`: for $0 < p \le 1$ and every $m$, $C_H \le H/p$; depth-first search checks no more
  candidates than full expansion, whose weighted sum of checks is $m \sum_{h<H} (mp)^h$ for every
  real $p$ and every $m$, the mean for $0 \le p \le 1$; so $C_H \le m \sum_{h<H} (mp)^h$ for
  $0 \le p \le 1$.
* `tendsto_meanChecks_div`: for $p \le 1$ and $mp > 1$, $C_H / H \to 1/p$ as $H \to \infty$.

**Reading.** With $m = 3$ candidates per step and independent labels, each right with probability
$p = 1/2$, a right chain of $20$ steps exists with probability above $3/4$, and depth-first search
checks at most $40$ candidates on average; with one candidate per step the chain of $20$ steps is
right with probability $2^{-20}$, and with three candidates full expansion checks more than $19945$
candidates on average. For $0 < p \le 1$ the bound $H/p$ on the mean number of checks does not
depend on $m$, and for $p \le 1$ and $mp > 1$ the mean number of checks per step tends to $1/p$.

## References

* G. Grimmett, *Percolation*, 2nd ed., Springer, 1999.
* K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972.
* H. S. Stone and P. Sipala, *The average complexity of depth-first search with backtracking and
  cutoff*, IBM Journal of Research and Development 30 (1986).
* S. W. Golomb and L. D. Baumert, *Backtrack programming*, Journal of the ACM 12 (1965).
* R. M. Karp and J. Pearl, *Searching for an optimal path in a tree with random costs*, Artificial
  Intelligence 21 (1983).
* S. Yao, D. Yu, J. Zhao, I. Shafran, T. L. Griffiths, Y. Cao and K. Narasimhan, *Tree of
  thoughts: deliberate problem solving with large language models*, Advances in Neural
  Information Processing Systems 36 (NeurIPS 2023).
-/

@[expose] public section

open Finset Filter Topology
open MathlibExt.Probability.FiniteProbability (expectation prob)
open MathlibExt.GameTheory.CorrelatedEquilibrium (productDist)
open StatMech.Percolation (survivalProb)

namespace Cslib.Planning.DepthFirstWithChecker

/-- **Labelled trees of depth $H$ with $m$ candidates per step.** For natural numbers $m$ and $H$,
a labelled tree of depth $0$ is a single point; a labelled tree of depth $H + 1$ gives each of the
$m$ candidates $1, \dots, m$ of the first step a label, right or wrong, and a labelled tree of
depth $H$, the candidates below it.

Source: the tree of bond percolation on the tree in which every vertex has $m$ children, cut at
depth $H$, of G. Grimmett, *Percolation*, 2nd ed., Springer, 1999; written here with the labels
grouped by candidate. -/
def LabelledTree (m : ℕ) : ℕ → Type
  | 0 => Unit
  | H + 1 => Fin m → Bool × LabelledTree m H

/-- **Labelled trees of each depth form a finite type.** For natural numbers $m$ and $H$, the
labelled trees of depth $H$ with $m$ candidates per step are finitely many, listed level by level.

Source: introduced here as notation. -/
instance instFintypeLabelledTree (m : ℕ) : (H : ℕ) → Fintype (LabelledTree m H)
  | 0 => inferInstanceAs (Fintype Unit)
  | H + 1 =>
    let _ := instFintypeLabelledTree m H
    inferInstanceAs (Fintype (Fin m → Bool × LabelledTree m H))

variable {m : ℕ}

/-- **Right chains.** For a labelled tree $t$ of depth $H$ with $m$ candidates per step, a list
$c = (c_1, \dots, c_H)$ of candidates is a right chain when it has length $H$, the candidate $c_1$
of the first step is labelled right, and $(c_2, \dots, c_H)$ is a right chain of the tree below
$c_1$; at depth $0$ only the empty list is a right chain.

Source: introduced here as notation. -/
def IsRightChain : (H : ℕ) → LabelledTree m H → List (Fin m) → Prop
  | 0, _, c => c = []
  | _ + 1, _, [] => False
  | H + 1, t, k :: c => (t k).1 = true ∧ IsRightChain H (t k).2 c

/-- **Depth-first search with an exact checker.** For a labelled tree $t$ of depth $H$ with $m$
candidates per step, the search at depth $0$ returns the empty chain. At depth $H + 1$ it runs
through the candidates $1, \dots, m$ of the first step in order, skips the wrong ones, searches the
tree below each right one, and returns that candidate followed by the chain found below it for the
first candidate whose search succeeds; it returns nothing when no candidate succeeds.

Source: depth-first search with backtracking, in substance that of S. W. Golomb and L. D. Baumert,
*Backtrack programming*, Journal of the ACM 12 (1965); written here for labelled trees. -/
def search : (H : ℕ) → LabelledTree m H → Option (List (Fin m))
  | 0, _ => some []
  | H + 1, t => (List.finRange m).findSome? fun k =>
      if (t k).1 then (search H (t k).2).map (k :: ·) else none

/-- **The number of candidates that depth-first search checks.** For a labelled tree $t$ of depth
$H$ with $m$ candidates per step, $0$ at depth $0$; at depth $H + 1$, the sum over the candidates
$k$ of the first step that the search reaches, those such that no earlier candidate $j < k$ is
right with a successful search below it, of $1$ for checking $k$ plus, when $k$ is right, the number
of candidates checked by the search in the tree below $k$.

Source: introduced here as notation. -/
def checks : (H : ℕ) → LabelledTree m H → ℕ
  | 0, _ => 0
  | H + 1, t => ∑ k : Fin m,
      if ∀ j < k, ¬((t j).1 = true ∧ (search H (t j).2).isSome = true) then
        1 + (if (t k).1 then checks H (t k).2 else 0)
      else 0

/-- **The number of candidates checked by full expansion.** For a labelled tree $t$ of depth $H$
with $m$ candidates per step, $0$ at depth $0$; at depth $H + 1$, the sum over all $m$ candidates
$k$ of the first step of $1$ plus, when $k$ is right, the number of candidates checked by full
expansion of the tree below $k$: every right candidate is continued.

Source: introduced here as notation. -/
def expandAll : (H : ℕ) → LabelledTree m H → ℕ
  | 0, _ => 0
  | H + 1, t => ∑ k : Fin m, (1 + if (t k).1 then expandAll H (t k).2 else 0)

/-- **The law of independent labels.** For a real number $p$ and a labelled tree $t$ of depth
$H$ with $m$ candidates per step, $1$ at depth $0$; at depth $H + 1$, the product over the
candidates of the first step of $p$ for a right label and $1 - p$ for a wrong one, times the weight
of the tree below the candidate. For $0 \le p \le 1$ it is the probability of $t$ when every label
is right with probability $p$, independently of the others; for other reals only the product.

Source: the law of bond percolation with parameter $p$ of G. Grimmett, *Percolation*, 2nd ed.,
Springer, 1999; written here as a product over the candidates of each step. -/
noncomputable def treeLaw (p : ℝ) : (H : ℕ) → LabelledTree m H → ℝ
  | 0, _ => 1
  | H + 1, t => productDist
      (fun (_ : Fin m) (x : Bool × LabelledTree m H) =>
        (if x.1 then p else 1 - p) * treeLaw p H x.2) t

/-- **The total weight of the labelled trees on which the search succeeds, which for
$0 \le p \le 1$ is the probability that a right chain exists.** For natural numbers $m$ and $H$ and
a real number $p$, the sum $q_H$, over the labelled trees of depth $H$ with $m$ candidates per step
on which depth-first search succeeds, of their weight, the product over the candidates of $p$ for a
right label and $1 - p$ for a wrong one. For $0 \le p \le 1$ it is the probability that the search
succeeds, so that a right chain exists, when every label is right with probability $p$,
independently of the others.

Source: introduced here as notation. -/
noncomputable def successProb (m : ℕ) (p : ℝ) (H : ℕ) : ℝ :=
  prob (treeLaw p H) (univ.filter fun t : LabelledTree m H => (search H t).isSome)

/-- **The weighted sum of the numbers of checks, which for $0 \le p \le 1$ is the mean number of
checks of depth-first search.** For natural numbers $m$ and $H$ and a real number $p$, the sum
$C_H$, over the labelled trees of depth $H$ with $m$ candidates per step, of their weight, the
product over the candidates of $p$ for a right label and $1 - p$ for a wrong one, times the number
of candidates that depth-first search checks on them. For $0 \le p \le 1$ it is the mean number of
checks when every label is right with probability $p$, independently of the others.

Source: introduced here as notation. -/
noncomputable def meanChecks (m : ℕ) (p : ℝ) (H : ℕ) : ℝ :=
  expectation (treeLaw p H) (fun t : LabelledTree m H => (checks H t : ℝ))

-- The weight of one candidate: its label and its subtree.
private noncomputable def weight (p : ℝ) (H : ℕ) (x : Bool × LabelledTree m H) : ℝ :=
  (if x.1 then p else 1 - p) * treeLaw p H x.2

-- One level of the product law.
private theorem treeLaw_succ (p : ℝ) (H : ℕ) (t : LabelledTree m (H + 1)) :
    treeLaw p (H + 1) t = ∏ k, weight p H (t k) := rfl

-- Means of products over the candidates of the first step factor.
private theorem sum_treeLaw_succ_mul_prod (p : ℝ) (H : ℕ)
    (G : Fin m → Bool × LabelledTree m H → ℝ) :
    ∑ t : LabelledTree m (H + 1), treeLaw p (H + 1) t * ∏ j, G j (t j) =
      ∏ j, ∑ x, weight p H x * G j x := by
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [treeLaw_succ, ← prod_mul_distrib]

-- Sum of the weights of one candidate.
private theorem sum_weight (p : ℝ) (H : ℕ) (g : LabelledTree m H → ℝ) :
    ∑ x : Bool × LabelledTree m H, weight p H x * (if x.1 then g x.2 else 0) =
      p * ∑ t, treeLaw p H t * g t := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [weight, ↓reduceIte, Bool.false_eq_true, mul_zero, sum_const_zero, add_zero,
    mul_sum, mul_assoc]

/-- **The product weights of the labelled trees, $p$ for a right label and $1 - p$ for a wrong one,
sum to $1$ for every real $p$, and they are nonnegative for $0 \le p \le 1$.** For natural numbers
$m$ and $H$ and every real number $p$, give each labelled tree of depth $H$ with $m$ candidates per
step the product over its candidates of $p$ for a right label and $1 - p$ for a wrong one. These
weights sum to $1$; for $0 \le p \le 1$ they are nonnegative.

Source: derived here. -/
theorem sum_treeLaw_and_nonneg (p : ℝ) (H : ℕ) :
    ∑ t : LabelledTree m H, treeLaw p H t = 1 ∧
      (0 ≤ p → p ≤ 1 → ∀ t : LabelledTree m H, 0 ≤ treeLaw p H t) := by
  induction H with
  | zero =>
    refine ⟨?_, fun _ _ _ => by simp [treeLaw]⟩
    change ∑ _t : Unit, (1 : ℝ) = 1
    simp
  | succ H ih =>
    refine ⟨?_, fun hp0 hp1 t => ?_⟩
    · have h := sum_treeLaw_succ_mul_prod (m := m) p H (fun _ _ => 1)
      simp only [prod_const_one, mul_one] at h
      rw [h]
      refine prod_eq_one fun j _ => ?_
      rw [Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [weight, ↓reduceIte, Bool.false_eq_true, ← mul_sum, ih.1]
      ring
    · rw [treeLaw_succ]
      refine prod_nonneg fun j _ => mul_nonneg ?_ (ih.2 hp0 hp1 _)
      split_ifs <;> linarith

-- Success at one more step.
private theorem isSome_search_succ (H : ℕ) (t : LabelledTree m (H + 1)) :
    (search (H + 1) t).isSome = true ↔
      ∃ k, (t k).1 = true ∧ (search H (t k).2).isSome = true := by
  simp only [search, List.findSome?_isSome_iff, List.mem_finRange, true_and]
  refine exists_congr fun k => ?_
  by_cases h : (t k).1 <;> simp [h]

/-- **Depth-first search finds a right chain exactly when one exists.** For natural numbers $m$
and $H$ and every labelled tree $t$ of depth $H$ with $m$ candidates per step:

1. every chain that depth-first search returns on $t$ is a right chain of $t$;
2. depth-first search returns a chain on $t$ exactly when $t$ has a right chain.

Source: derived here. -/
theorem search_spec (H : ℕ) (t : LabelledTree m H) :
    (∀ c, search H t = some c → IsRightChain H t c) ∧
      ((search H t).isSome ↔ ∃ c, IsRightChain H t c) := by
  induction H with
  | zero => exact ⟨fun c hc => by simp [search] at hc; simp [IsRightChain, hc],
      by simp [search, IsRightChain]⟩
  | succ H ih =>
    have h1 : ∀ c, search (H + 1) t = some c → IsRightChain (H + 1) t c := by
      intro c hc
      obtain ⟨k, -, hi⟩ := List.exists_of_findSome?_eq_some hc
      by_cases hl : (t k).1
      · simp only [hl, ↓reduceIte, Option.map_eq_some_iff] at hi
        obtain ⟨c', hc', rfl⟩ := hi
        exact ⟨hl, (ih (t k).2).1 c' hc'⟩
      · simp [hl] at hi
    refine ⟨h1, ?_, ?_⟩
    · intro h
      obtain ⟨c, hc⟩ := Option.isSome_iff_exists.1 h
      exact ⟨c, h1 c hc⟩
    · rintro ⟨c, hc⟩
      rcases c with _ | ⟨k, c⟩
      · exact hc.elim
      · exact (isSome_search_succ H t).2 ⟨k, hc.1, (ih (t k).2).2.2 ⟨c, hc.2⟩⟩

-- The weights of one candidate sum to one.
private theorem sum_weight_one (p : ℝ) (H : ℕ) :
    ∑ x : Bool × LabelledTree m H, weight p H x = 1 := by
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [weight, ↓reduceIte, Bool.false_eq_true, ← mul_sum,
    (sum_treeLaw_and_nonneg (m := m) p H).1]
  ring

-- The success probability as a sum.
private theorem successProb_eq_sum (p : ℝ) (H : ℕ) :
    successProb m p H =
      ∑ t : LabelledTree m H, treeLaw p H t * (if (search H t).isSome then 1 else 0) := by
  rw [successProb, prob, sum_filter]
  exact sum_congr rfl fun t _ => by split_ifs <;> simp

-- Failure at one more step is failure at every candidate.
private theorem fail_succ (H : ℕ) (t : LabelledTree m (H + 1)) :
    (if (search (H + 1) t).isSome then (0 : ℝ) else 1) =
      ∏ j, (if (t j).1 = true ∧ (search H (t j).2).isSome = true then 0 else 1) := by
  by_cases hs : (search (H + 1) t).isSome = true
  · obtain ⟨j, hj⟩ := (isSome_search_succ H t).1 hs
    simp only [hs, ↓reduceIte]
    exact (prod_eq_zero (mem_univ j) (by simp [hj])).symm
  · have hj : ∀ j, ¬((t j).1 = true ∧ (search H (t j).2).isSome = true) :=
      fun j hj => hs ((isSome_search_succ H t).2 ⟨j, hj⟩)
    simp only [hs, Bool.false_eq_true, ↓reduceIte]
    exact (prod_eq_one fun j _ => by simp only [hj j, ↓reduceIte]).symm

-- The recursion of the success probability.
private theorem successProb_succ (p : ℝ) (H : ℕ) :
    successProb m p (H + 1) = 1 - (1 - p * successProb m p H) ^ m := by
  have hsum := (sum_treeLaw_and_nonneg (m := m) p (H + 1)).1
  have hone : ∀ x : Bool × LabelledTree m H,
      (if x.1 = true ∧ (search H x.2).isSome = true then (0 : ℝ) else 1) =
        1 - (if x.1 then (if (search H x.2).isSome then 1 else 0) else 0) := by
    intro x
    by_cases h1 : x.1 <;> by_cases h2 : (search H x.2).isSome <;> simp [h1, h2]
  have hfail : ∑ t : LabelledTree m (H + 1), treeLaw p (H + 1) t *
      (if (search (H + 1) t).isSome then 0 else 1) = (1 - p * successProb m p H) ^ m := by
    simp only [fail_succ]
    refine (sum_treeLaw_succ_mul_prod p H
      (fun _ x => if x.1 = true ∧ (search H x.2).isSome = true then 0 else 1)).trans ?_
    rw [prod_const, card_univ, Fintype.card_fin]
    congr 1
    simp only [hone, mul_sub, mul_one, sum_sub_distrib, sum_weight_one]
    rw [sum_weight p H (fun t => if (search H t).isSome = true then (1 : ℝ) else 0),
      ← successProb_eq_sum]
  have hsplit : ∀ t : LabelledTree m (H + 1),
      treeLaw p (H + 1) t * (if (search (H + 1) t).isSome then 1 else 0) =
        treeLaw p (H + 1) t - treeLaw p (H + 1) t *
          (if (search (H + 1) t).isSome then 0 else 1) := by
    intro t
    split_ifs <;> ring
  rw [successProb_eq_sum, sum_congr rfl fun t _ => hsplit t, sum_sub_distrib, hsum, hfail]

-- The success probability is a probability.
private theorem successProb_mem (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (H : ℕ) :
    0 ≤ successProb m p H ∧ successProb m p H ≤ 1 := by
  have hw := (sum_treeLaw_and_nonneg (m := m) p H)
  rw [successProb_eq_sum]
  refine ⟨sum_nonneg fun t _ => mul_nonneg (hw.2 hp0 hp1 t) (by split_ifs <;> norm_num), ?_⟩
  calc _ ≤ ∑ t : LabelledTree m H, treeLaw p H t :=
        sum_le_sum fun t _ => by
          have := hw.2 hp0 hp1 t
          split_ifs <;> nlinarith
    _ = 1 := hw.1

-- The failure probability is the iterate of the generating function of the offspring law.
private theorem one_sub_successProb (p : ℝ) (H : ℕ) :
    1 - successProb m p H = (StatMech.Percolation.treeGF m p)^[H] 0 := by
  induction H with
  | zero =>
    have h0 : successProb m p 0 = 1 := by
      rw [successProb_eq_sum]
      change ∑ _t : Unit, (1 : ℝ) * (if (some ([] : List (Fin m))).isSome then 1 else 0) = 1
      simp
    simp [h0]
  | succ H ih =>
    rw [Function.iterate_succ_apply', ← ih, successProb_succ, StatMech.Percolation.treeGF]
    ring_nf

/-- **For every real $p$, the total weight $q_H$ of the labelled trees on which the search succeeds
satisfies $q_0 = 1$ and $q_{H+1} = 1 - (1 - p q_H)^m$; for $0 \le p \le 1$, when it is the
probability that a right chain of $H$ steps exists, it does not increase in $H$ and tends to the
survival probability of percolation on the tree.** For a natural number $m$ and a real number $p$,
give each labelled tree of depth $H$ with $m$ candidates per step the product over its candidates of
$p$ for a right label and $1 - p$ for a wrong one, and let $q_H$ be the total weight of the trees on
which depth-first search succeeds. Then:

1. $q_0 = 1$;
2. $q_{H+1} = 1 - (1 - p q_H)^m$ for every $H$;
3. for $0 \le p \le 1$, $q_H$ is nonincreasing in $H$ and tends, as $H \to \infty$, to the
   survival probability $\theta$ of bond percolation with parameter $p$ on the tree in which every
   vertex has $m$ children, one minus the least fixed point in $[0, 1]$ of
   $s \mapsto (1 - p + p s)^m$; and $\theta > 0$ exactly when $mp > 1$, or $m = 1$ and $p = 1$.

Source: in substance, the recursion of the extinction probabilities of Galton–Watson processes is in
K. B. Athreya and P. E. Ney, *Branching Processes*, Springer, 1972, Chapter I, and the survival
criterion of percolation on the tree in G. Grimmett, *Percolation*, 2nd ed., Springer, 1999, Section
10.1. Written here: the identification of the search's success weights with this recursion for every
real $p$, and of their limit with the survival probability for $0 \le p \le 1$, with their proofs.
-/
theorem successProb_succ_and_tendsto (p : ℝ) :
    successProb m p 0 = 1 ∧
      (∀ H, successProb m p (H + 1) = 1 - (1 - p * successProb m p H) ^ m) ∧
      (0 ≤ p → p ≤ 1 →
        Antitone (successProb m p) ∧
        Tendsto (successProb m p) atTop (𝓝 (survivalProb m p)) ∧
        (0 < survivalProb m p ↔ 1 < (m : ℝ) * p ∨ (m = 1 ∧ p = 1))) := by
  refine ⟨?_, successProb_succ p, fun hp0 hp1 => ⟨?_, ?_, ?_⟩⟩
  · have h := one_sub_successProb (m := m) p 0
    simp only [Function.iterate_zero, id_eq] at h
    linarith
  · refine antitone_nat_of_succ_le fun H => ?_
    induction H with
    | zero =>
      rw [successProb_succ]
      have h0 : successProb m p 0 = 1 := by
        have h := one_sub_successProb (m := m) p 0
        simp only [Function.iterate_zero, id_eq] at h
        linarith
      rw [h0]
      have := pow_nonneg (show 0 ≤ 1 - p * 1 by linarith) m
      linarith
    | succ H ih =>
      rw [successProb_succ p (H + 1)]
      conv_rhs => rw [successProb_succ p H]
      have hq := successProb_mem (m := m) p hp0 hp1
      have h1 : 0 ≤ 1 - p * successProb m p H := by nlinarith [hq H]
      have h2 : 1 - p * successProb m p H ≤ 1 - p * successProb m p (H + 1) := by nlinarith
      have := pow_le_pow_left₀ h1 h2 m
      linarith
  · let p' : unitInterval := ⟨p, hp0, hp1⟩
    have hgf : MathlibExt.Probability.pgf id (ProbabilityTheory.binomial m p') =
        StatMech.Percolation.treeGF m p :=
      funext (StatMech.Percolation.pgf_binomial_eq_treeGF m p')
    have hlim := MathlibExt.Probability.GaltonWatson.tendsto_law_real_zero
      (ProbabilityTheory.binomial m p')
    simp only [MathlibExt.Probability.GaltonWatson.law_real_zero, hgf,
      ← StatMech.Percolation.extinctionProb_eq_galtonWatson_extinctionProb] at hlim
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
    simp only [← one_sub_successProb, sub_sub_cancel] at h
    exact h
  · have hz := StatMech.Percolation.survivalProb_eq_zero_iff m ⟨p, hp0, hp1⟩
    have hn := StatMech.Percolation.survivalProb_nonneg m p
    change survivalProb m p = 0 ↔ (m : ℝ) * p ≤ 1 ∧ ¬(m = 1 ∧ p = 1) at hz
    constructor
    · intro hpos
      by_contra hc
      push Not at hc
      exact hpos.ne' (hz.2 ⟨hc.1, fun h => hc.2 h.1 h.2⟩)
    · intro hc
      refine lt_of_le_of_ne hn fun h => ?_
      obtain ⟨h1, h2⟩ := hz.1 h.symm
      rcases hc with hc | hc
      · linarith
      · exact h2 hc

-- A term that needs the earlier candidates to fail is a product over the candidates.
private theorem ite_forall_eq_prod {H : ℕ} (S : Bool × LabelledTree m H → Prop) [DecidablePred S]
    (a : Bool × LabelledTree m H → ℝ) (k : Fin m) (t : Fin m → Bool × LabelledTree m H) :
    (if ∀ j < k, ¬S (t j) then a (t k) else 0) =
      ∏ j, (if j < k then (if S (t j) then 0 else 1) else if j = k then a (t j) else 1) := by
  by_cases hall : ∀ j < k, ¬S (t j)
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hall)]
    rw [Fintype.prod_eq_single k fun j hj => ?_]
    · simp
    · by_cases hji : j < k
      · simp [hji, hall j hji]
      · simp [hji, hj]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hall)]
    push Not at hall
    obtain ⟨j, hji, hj⟩ := hall
    exact (prod_eq_zero (mem_univ j) (by simp [hji, hj])).symm

-- The product of the factors of one term.
private theorem prod_ite_lt (k : Fin m) (r a : ℝ) :
    ∏ j : Fin m, (if j < k then r else if j = k then a else 1) = r ^ (k : ℕ) * a := by
  rw [prod_ite, filter_gt_eq_Iio, prod_const, Fin.card_Iio]
  congr 1
  rw [prod_ite_eq']
  simp

-- The number of checks, as a real number.
private theorem checks_succ_cast (H : ℕ) (t : LabelledTree m (H + 1)) :
    (checks (H + 1) t : ℝ) = ∑ k : Fin m,
      (if ∀ j < k, ¬((t j).1 = true ∧ (search H (t j).2).isSome = true) then
        1 + (if (t k).1 then (checks H (t k).2 : ℝ) else 0) else 0) := by
  simp only [checks, Nat.cast_sum]
  refine sum_congr rfl fun k _ => ?_
  split_ifs <;> simp

-- The mean of one function of one candidate of the first step.
private theorem sum_weight_one_add (p : ℝ) (H : ℕ) (g : LabelledTree m H → ℝ) :
    ∑ x : Bool × LabelledTree m H, weight p H x * (1 + if x.1 then g x.2 else 0) =
      1 + p * ∑ t, treeLaw p H t * g t := by
  simp only [mul_add, mul_one, sum_add_distrib, sum_weight_one, sum_weight]

-- The mean of a failure indicator of one candidate.
private theorem sum_weight_fail (p : ℝ) (H : ℕ) :
    ∑ x : Bool × LabelledTree m H,
      weight p H x * (if x.1 = true ∧ (search H x.2).isSome = true then 0 else 1) =
        1 - p * successProb m p H := by
  have hone : ∀ x : Bool × LabelledTree m H,
      (if x.1 = true ∧ (search H x.2).isSome = true then (0 : ℝ) else 1) =
        1 - (if x.1 then (if (search H x.2).isSome then 1 else 0) else 0) := by
    intro x
    by_cases h1 : x.1 <;> by_cases h2 : (search H x.2).isSome <;> simp [h1, h2]
  simp only [hone, mul_sub, mul_one, sum_sub_distrib, sum_weight_one]
  rw [sum_weight p H (fun t => if (search H t).isSome = true then (1 : ℝ) else 0),
    ← successProb_eq_sum]

-- The recursion of the mean number of checks.
private theorem meanChecks_succ (p : ℝ) (H : ℕ) :
    meanChecks m p (H + 1) =
      (1 + p * meanChecks m p H) * ∑ k ∈ range m, (1 - p * successProb m p H) ^ k := by
  have h1 : meanChecks m p (H + 1) = ∑ k : Fin m, ∑ t : LabelledTree m (H + 1),
      treeLaw p (H + 1) t *
        (if ∀ j < k, ¬((t j).1 = true ∧ (search H (t j).2).isSome = true) then
          1 + (if (t k).1 then (checks H (t k).2 : ℝ) else 0) else 0) := by
    unfold meanChecks expectation
    simp only [checks_succ_cast, mul_sum]
    rw [sum_comm]
  have hterm : ∀ k : Fin m, ∑ t : LabelledTree m (H + 1), treeLaw p (H + 1) t *
      (if ∀ j < k, ¬((t j).1 = true ∧ (search H (t j).2).isSome = true) then
        1 + (if (t k).1 then (checks H (t k).2 : ℝ) else 0) else 0) =
      (1 - p * successProb m p H) ^ (k : ℕ) * (1 + p * meanChecks m p H) := by
    intro k
    have hprod : ∀ t : LabelledTree m (H + 1), treeLaw p (H + 1) t *
        (if ∀ j < k, ¬((t j).1 = true ∧ (search H (t j).2).isSome = true) then
          1 + (if (t k).1 then (checks H (t k).2 : ℝ) else 0) else 0) =
        treeLaw p (H + 1) t * ∏ j, (fun j (x : Bool × LabelledTree m H) =>
          if j < k then (if x.1 = true ∧ (search H x.2).isSome = true then 0 else 1)
          else if j = k then 1 + (if x.1 then (checks H x.2 : ℝ) else 0) else 1) j (t j) :=
      fun t => by
        congr 1
        exact ite_forall_eq_prod (fun x : Bool × LabelledTree m H =>
          x.1 = true ∧ (search H x.2).isSome = true)
          (fun x => 1 + (if x.1 then (checks H x.2 : ℝ) else 0)) k t
    rw [sum_congr rfl fun t _ => hprod t]
    refine (sum_treeLaw_succ_mul_prod p H (fun j x =>
      if j < k then (if x.1 = true ∧ (search H x.2).isSome = true then 0 else 1)
      else if j = k then 1 + (if x.1 then (checks H x.2 : ℝ) else 0) else 1)).trans ?_
    rw [← prod_ite_lt k]
    refine prod_congr rfl fun j _ => ?_
    by_cases hji : j < k
    · simp only [hji, ↓reduceIte]
      exact sum_weight_fail p H
    · by_cases hj : j = k
      · simp only [hj, ↓reduceIte, lt_self_iff_false]
        exact sum_weight_one_add p H (fun t => (checks H t : ℝ))
      · simp only [hji, hj, ↓reduceIte, mul_one]
        exact sum_weight_one p H
  rw [h1, sum_congr rfl fun k _ => hterm k, ← sum_mul, mul_comm,
    Fin.sum_univ_eq_sum_range (fun k => (1 - p * successProb m p H) ^ k) m]

-- No checks at depth zero.
private theorem meanChecks_zero (p : ℝ) : meanChecks m p 0 = 0 := by
  simp [meanChecks, expectation, checks]

-- The success probability is positive.
private theorem successProb_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hm : 1 ≤ m) (H : ℕ) :
    0 < successProb m p H := by
  induction H with
  | zero => rw [(successProb_succ_and_tendsto (m := m) p).1]; norm_num
  | succ H ih =>
    rw [successProb_succ]
    have hq := (successProb_mem (m := m) p hp0.le hp1 H).2
    have h1 : 0 ≤ 1 - p * successProb m p H := by nlinarith
    have h2 : 1 - p * successProb m p H < 1 := by nlinarith
    have := pow_lt_one₀ h1 h2 (by omega : m ≠ 0)
    linarith

-- The closed form of the mean number of checks.
private theorem meanChecks_eq {p : ℝ} (hp0 : 0 < p) (hp1 : p ≤ 1) (hm : 1 ≤ m) (H : ℕ) :
    meanChecks m p H = successProb m p H / p * ∑ h ∈ range H, 1 / successProb m p h := by
  induction H with
  | zero => simp [meanChecks_zero]
  | succ H ih =>
    have hq := successProb_pos hp0 hp1 hm H
    have hgeom : (∑ k ∈ range m, (1 - p * successProb m p H) ^ k) =
        successProb m p (H + 1) / (p * successProb m p H) := by
      rw [successProb_succ, eq_div_iff (by positivity), ← geom_sum_mul_neg]
      ring
    rw [meanChecks_succ, ih, hgeom, sum_range_succ]
    field_simp
    ring

/-- **For every real $p$, the weighted sum $C_H$ of the numbers of checks satisfies $C_0 = 0$ and
$C_{H+1} = (1 + p C_H) \sum_{k<m} (1 - p q_H)^k$, and for $0 < p \le 1$ and $m \ge 1$, when it is
the mean number of checks, it is $(q_H / p) \sum_{h<H} 1/q_h$.** For a natural number $m$ and a real
number $p$, give each labelled tree of depth $H$ with $m$ candidates per step the product over its
candidates of $p$ for a right label and $1 - p$ for a wrong one. Let $q_H$ be the total weight of
the trees on which depth-first search succeeds, and $C_H$ the sum, over all these trees, also those
on which the search fails, of their weight times the number of candidates that the search checks on
them. For $0 \le p \le 1$, $C_H$ is the mean number of checks when every label is right with
probability $p$, independently of the others. Then:

1. $C_0 = 0$;
2. $C_{H+1} = (1 + p C_H) \sum_{k<m} (1 - p q_H)^k$ for every $H$;
3. for $0 < p \le 1$ and $m \ge 1$, $C_H = (q_H / p) \sum_{h<H} 1/q_h$ for every $H$.

Source: derived here. -/
theorem meanChecks_succ_and_eq (p : ℝ) :
    meanChecks m p 0 = 0 ∧
      (∀ H, meanChecks m p (H + 1) =
        (1 + p * meanChecks m p H) * ∑ k ∈ range m, (1 - p * successProb m p H) ^ k) ∧
      (0 < p → p ≤ 1 → 1 ≤ m → ∀ H,
        meanChecks m p H = successProb m p H / p * ∑ h ∈ range H, 1 / successProb m p h) :=
  ⟨meanChecks_zero p, meanChecks_succ p, fun hp0 hp1 hm => meanChecks_eq hp0 hp1 hm⟩

-- Depth-first search checks no more candidates than full expansion.
private theorem checks_le_expandAll (H : ℕ) (t : LabelledTree m H) :
    checks H t ≤ expandAll H t := by
  induction H with
  | zero => simp [checks, expandAll]
  | succ H ih =>
    simp only [checks, expandAll]
    refine sum_le_sum fun k _ => ?_
    split_ifs with h1 h2
    · exact Nat.add_le_add_left (ih _) 1
    · exact le_rfl
    · exact Nat.zero_le _
    · exact Nat.zero_le _

-- The mean number of checks of full expansion.
private theorem expectation_expandAll (p : ℝ) (H : ℕ) :
    expectation (treeLaw p H) (fun t : LabelledTree m H => (expandAll H t : ℝ)) =
      m * ∑ h ∈ range H, ((m : ℝ) * p) ^ h := by
  induction H with
  | zero => simp [expectation, expandAll]
  | succ H ih =>
    have hcast : ∀ t : LabelledTree m (H + 1), (expandAll (H + 1) t : ℝ) =
        ∑ k : Fin m, ∏ j, (if j = k then 1 + (if (t j).1 then (expandAll H (t j).2 : ℝ) else 0)
          else 1) := by
      intro t
      simp only [expandAll, Nat.cast_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Fintype.prod_ite_eq']
      split_ifs <;> simp
    simp only [expectation, hcast, mul_sum]
    rw [sum_comm]
    have hterm : ∀ k : Fin m, ∑ t : LabelledTree m (H + 1), treeLaw p (H + 1) t *
        ∏ j, (if j = k then 1 + (if (t j).1 then (expandAll H (t j).2 : ℝ) else 0) else 1) =
        1 + p * (m * ∑ h ∈ range H, ((m : ℝ) * p) ^ h) := by
      intro k
      refine (sum_treeLaw_succ_mul_prod p H (fun j x =>
        if j = k then 1 + (if x.1 then (expandAll H x.2 : ℝ) else 0) else 1)).trans ?_
      rw [Fintype.prod_eq_single k fun j hj => ?_]
      · simp only [↓reduceIte]
        rw [← ih]
        exact sum_weight_one_add p H (fun t => (expandAll H t : ℝ))
      · simp only [hj, ↓reduceIte, mul_one]
        exact sum_weight_one p H
    rw [sum_congr rfl fun k _ => hterm k, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_range_succ']
    simp only [pow_succ', pow_zero, mul_add, mul_one, mul_sum]
    rw [add_comm]
    congr 1
    exact sum_congr rfl fun h _ => by ring

/-- **When every label is right with probability $0 < p \le 1$, independently of the others,
depth-first search checks at most $H/p$ candidates on average, whatever $m$ is.** For natural
numbers $m$ and $H$ and a real number $p$, give each labelled tree of depth $H$ with $m$ candidates
per step the product over its candidates of $p$ for a right label and $1 - p$ for a wrong one, and
let $C_H$ be the sum over these trees of their weight times the number of candidates that
depth-first search checks on them, the mean number of checks for $0 \le p \le 1$. Then:

1. for $0 < p \le 1$, $C_H \le H/p$;
2. on every labelled tree, depth-first search checks at most as many candidates as full expansion;
3. for every real $p$, the sum over these trees of their weight times the number of candidates that
   full expansion checks is $m \sum_{h<H} (mp)^h$;
4. for $0 \le p \le 1$, $C_H \le m \sum_{h<H} (mp)^h$.

Source: derived here, for the number of label checks. Related, on the average cost of depth-first
search: H. S. Stone and P. Sipala, *The average complexity of depth-first search with backtracking
and cutoff*, IBM Journal of Research and Development 30 (1986). -/
theorem meanChecks_le (p : ℝ) (H : ℕ) :
    (0 < p → p ≤ 1 → meanChecks m p H ≤ H / p) ∧
      (∀ t : LabelledTree m H, checks H t ≤ expandAll H t) ∧
      expectation (treeLaw p H) (fun t : LabelledTree m H => (expandAll H t : ℝ)) =
        m * ∑ h ∈ range H, ((m : ℝ) * p) ^ h ∧
      (0 ≤ p → p ≤ 1 → meanChecks m p H ≤ m * ∑ h ∈ range H, ((m : ℝ) * p) ^ h) := by
  refine ⟨fun hp0 hp1 => ?_, checks_le_expandAll H, expectation_expandAll p H,
    fun hp0 hp1 => ?_⟩
  · rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      cases H with
      | zero => simp [meanChecks_zero]
      | succ H =>
        rw [meanChecks_succ]
        simp only [range_zero, sum_empty, mul_zero]
        positivity
    · rw [meanChecks_eq hp0 hp1 hm]
      have hanti := ((successProb_succ_and_tendsto (m := m) p).2.2 hp0.le hp1).1
      have hqH := successProb_pos hp0 hp1 hm H
      have hle : ∑ h ∈ range H, 1 / successProb m p h ≤ H * (1 / successProb m p H) := by
        calc _ ≤ ∑ _h ∈ range H, 1 / successProb m p H :=
              sum_le_sum fun h hh => one_div_le_one_div_of_le hqH (hanti (mem_range.1 hh).le)
          _ = _ := by simp
      calc successProb m p H / p * ∑ h ∈ range H, 1 / successProb m p h
          ≤ successProb m p H / p * (H * (1 / successProb m p H)) :=
            mul_le_mul_of_nonneg_left hle (by positivity)
        _ = H / p := by field_simp
  · rw [← expectation_expandAll]
    have hw := (sum_treeLaw_and_nonneg (m := m) p H).2 hp0 hp1
    refine sum_le_sum fun t _ => mul_le_mul_of_nonneg_left ?_ (hw t)
    change (checks H t : ℝ) ≤ expandAll H t
    exact_mod_cast checks_le_expandAll H t

/-- **When $p \le 1$ and $mp > 1$, depth-first search checks about $H/p$ candidates on average.**
For a natural number $m$ and a real number $p \le 1$ with $mp > 1$, let $C_H$ be the mean number of
candidates that depth-first search checks on a labelled tree of depth $H$ with $m$ candidates per
step whose labels are independent and right with probability $p$. Then $C_H / H \to 1/p$ as
$H \to \infty$.

Source: derived here. Related, on the average cost of depth-first search: H. S. Stone and P. Sipala,
*The average complexity of depth-first search with backtracking and cutoff*, IBM Journal of Research
and Development 30 (1986). -/
theorem tendsto_meanChecks_div {p : ℝ} (hp1 : p ≤ 1) (hmp : 1 < (m : ℝ) * p) :
    Tendsto (fun H : ℕ => meanChecks m p H / H) atTop (𝓝 (1 / p)) := by
  have hp0 : 0 < p := by
    by_contra h
    push Not at h
    nlinarith [(m.cast_nonneg : (0 : ℝ) ≤ m)]
  have hm : 1 ≤ m := by
    by_contra h
    have : m = 0 := by omega
    subst this
    simp at hmp
    linarith
  have hs := StatMech.Percolation.survivalProb_pos_of_supercritical m hp1 hmp
  have hq := ((successProb_succ_and_tendsto (m := m) p).2.2 hp0.le hp1).2.1
  have hinv : Tendsto (fun h => 1 / successProb m p h) atTop (𝓝 (1 / survivalProb m p)) :=
    tendsto_const_nhds.div hq hs.ne'
  have hc := hinv.cesaro
  have hlim := (hq.div_const p).mul hc
  have heq : (fun H : ℕ => meanChecks m p H / H) = fun H : ℕ =>
      successProb m p H / p * ((H : ℝ)⁻¹ * ∑ h ∈ range H, 1 / successProb m p h) := by
    funext H
    rw [meanChecks_eq hp0 hp1 hm]
    ring
  rw [heq]
  convert hlim using 2
  field_simp

end Cslib.Planning.DepthFirstWithChecker
