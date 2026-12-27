/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.CollessIndex
public import MathlibExt.Combinatorics.Enumerative.HortonPruning
public import Domains.Biology.PopulationGenetics.Coalescent.Topology
public import Mathlib.Probability.Distributions.Beta
import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Markov branching models of tree shapes

A labelled tree shape with tips labelled by a finite set `X` is a rooted binary tree whose
leaves are labelled bijectively by `X`, with unordered children (`RootedBinaryTree X`). A tree
with at least two tips is the join of the two subtrees descending from its root
(`RootedBinaryTree.join`). A family of laws `P X` on the trees on every nonempty finite label set
`X` is a *Markov branching model* when there are splitting laws `q_n` on `{1, …, n - 1}`,
symmetric under `i ↦ n - i`, with

`P_{A ⊔ B}(τ' ⊕ τ'') = 2 q_n(i) / C(n, i) · P_A(τ') · P_B(τ'')`, `n = |A| + |B|`, `i = |A|`.

It is *sampling consistent* when deleting the tip labelled `n + 1` from a tree drawn from
`P_{1, …, n + 1}` gives a tree drawn from `P_{1, …, n}`, for every `n ≥ 2`.

## Main definitions

* `treeCount n = (2 n - 3)!!`, for `n ≥ 1` the number of rooted binary trees with `n` labelled
  tips.
* `IsTreeShapeModel`, `IsMarkovBranching`, `IsSamplingConsistent`.
* `deleteTip`: delete one tip of a tree and suppress its parent.
* `pdaLaw`, `pdaSplit`: the uniform (PDA) model and its splitting laws
  `q_n(i) = ½ C(n, i) t_i t_{n-i} / t_n`.
* `rankedHistoryTree`, `ermLaw`, `ermSplit`: the tree of a ranked history, the ERM model (a
  uniform ranked labelled tree with its ranking forgotten) and its splitting laws `1 / (n - 1)`.
* `betaSplit`, `aldousNorm`, `vertexProd`: Aldous' beta-splitting laws, the normalizing
  constants `a_m(β)` and products over the internal vertices of a tree.
* `unlabelledShape`: a labelled tree shape with its tip labels forgotten, as an unordered
  unlabelled shape (`Shape` of `MathlibExt.Combinatorics.Enumerative.HortonPruning`).

## Main results

* `nat_card_rootedBinaryTree_Icc`: for `n ≥ 1` there are `t_n` trees with tips labelled
  `1, …, n`.
* `isMarkovBranching_pdaLaw`: the uniform model is Markov branching with splitting laws
  `pdaSplit`.
* `sum_pdaSplit_numerator`: `∑_{i=1}^{n-1} C(n, i) t_i t_{n-i} = 2 t_n` for `n ≥ 2`.
* `betaSplit_zero`: Aldous' splitting laws at `β = 0` are the ERM laws `1 / (n - 1)`.

## Implementation notes

`mergeDrawings`, `historyStep` and `rankedHistoryTree` adapt `mergeBlocks` and `blocksAfter` of
`Domains.Biology.PopulationGenetics.Coalescent.Topology` from blocks of labels to drawings.

## References

* [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Sections 1.2–1.4)
  (not read; unverified)][lambert2016probabilistic].
-/

public section

namespace Domains.Biology.Phylogenetics.MarkovBranchingTreeShapes

open MathlibExt.Biology.Phylogenetics.TreeCount
open MathlibExt.Biology.PopulationGenetics.Coalescent
open scoped Nat

/-! ### Counting labelled tree shapes -/

/-- **The number of labelled tree shapes.** For $n \ge 1$, the number $t_n = (2n - 3)!!$ of
rooted binary tree shapes with $n$ labelled tips, with $t_1 = t_2 = 1$; natural-number subtraction
gives $2 - 3 = 0$ at $n = 1$, and $0!! = 1$. At $n = 0$ the formula also gives $1$, although no
tree has no tips.

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Proposition 1.2.5)
(not read; unverified)][lambert2016probabilistic]. -/
def treeCount (n : ℕ) : ℕ := (2 * n - 3)‼

-- `treeCount`, unfolded.
theorem treeCount_def (n : ℕ) : treeCount n = (2 * n - 3)‼ := by
  rw [treeCount]

/-- **Counting labelled tree shapes.** For $n \ge 1$ there are $t_n = (2n - 3)!!$ rooted binary
tree shapes with tips labelled $1, \dots, n$. This is the case $X = \{1, \dots, n\}$ of
`nat_card_rootedBinaryTree`, from which it is derived.

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Proposition 1.2.5)
(not read; unverified)][lambert2016probabilistic]; stated there for $n \ge 2$, the case $n = 1$ is
derived here. -/
theorem nat_card_rootedBinaryTree_Icc {n : ℕ} (hn : 1 ≤ n) :
    Nat.card (RootedBinaryTree (Finset.Icc 1 n)) = treeCount n := by
  rw [nat_card_rootedBinaryTree _ ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩, Nat.card_Icc,
    Nat.add_sub_cancel, treeCount]

private theorem treeCount_pos (n : ℕ) : 0 < treeCount n := Nat.doubleFactorial_pos _

private theorem finite_rootedBinaryTree {X : Finset ℕ} (hX : X.Nonempty) :
    Finite (RootedBinaryTree X) :=
  Nat.finite_of_card_ne_zero <| by
    rw [nat_card_rootedBinaryTree X hX]
    exact (Nat.doubleFactorial_pos _).ne'

/-- **Trees have tips.** A rooted binary tree shape with tips labelled by $X$ exists only when
$X$ is nonempty. This restates `isEmpty_rootedBinaryTree_empty`, from which it is derived.

Source: derived here. -/
theorem nonempty_of_rootedBinaryTree {X : Finset ℕ} (τ : RootedBinaryTree X) : X.Nonempty :=
  Finset.nonempty_iff_ne_empty.mpr fun hX =>
    isEmpty_rootedBinaryTree_empty.false (hX ▸ τ : RootedBinaryTree (∅ : Finset ℕ))

/-! ### Markov branching models -/

/-- **Tree-shape model.** A family $P$ that assigns to every nonempty finite set $X$ of labels a
probability law $P_X$ on the rooted binary tree shapes with tips labelled by $X$: the masses
$P_X(\tau)$ are nonnegative and sum to $1$. No condition is put on the empty label set, which
carries no tree. The law on trees labelled by $\{1, \dots, n\}$, $n \ge 1$, is $P_n$. A law $P_X$ is
given for each nonempty label set $X$; no condition relates the laws on different label sets. The
source takes $P_n$ invariant under relabelling and independent of the label set (the remark after
Definition 1.4.1) (not read; unverified).

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Section 1.4.1, the remark
after Definition 1.4.1) (not read; unverified)][lambert2016probabilistic]. -/
def IsTreeShapeModel (P : (X : Finset ℕ) → RootedBinaryTree X → ℝ) : Prop :=
  ∀ X : Finset ℕ, X.Nonempty → (∀ τ, 0 ≤ P X τ) ∧ ∑' τ, P X τ = 1

-- `IsTreeShapeModel`, unfolded.
theorem isTreeShapeModel_iff (P : (X : Finset ℕ) → RootedBinaryTree X → ℝ) :
    IsTreeShapeModel P ↔ ∀ X : Finset ℕ, X.Nonempty → (∀ τ, 0 ≤ P X τ) ∧ ∑' τ, P X τ = 1 :=
  Iff.rfl

/-- **Markov branching model.** A tree-shape model $P$ is Markov branching, with splitting laws
$(q_n)$, when each $q_n$ ($n \ge 2$) is a probability law on $\{1, \dots, n - 1\}$ with
$q_n(i) = q_n(n - i)$, and for all disjoint label sets $A$, $B$ and trees $\tau'$ on $A$ and
$\tau''$ on $B$, the tree $\tau = \tau' \oplus \tau''$ on $A \cup B$ whose root subtrees are
$\tau'$ and $\tau''$ has

$$P_{A \cup B}(\tau) = \frac{2\, q_n(i)}{\binom{n}{i}}\, P_A(\tau')\, P_B(\tau''),$$

where $n = |A| + |B|$ and $i = |A|$.

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Definition 1.4.1, after
Aldous) (not read; unverified)][lambert2016probabilistic]. -/
def IsMarkovBranching (P : (X : Finset ℕ) → RootedBinaryTree X → ℝ) (q : ℕ → ℕ → ℝ) : Prop :=
  IsTreeShapeModel P ∧
    (∀ n, 2 ≤ n → (∀ i ∈ Finset.Icc 1 (n - 1), 0 ≤ q n i ∧ q n i = q n (n - i)) ∧
      ∑ i ∈ Finset.Icc 1 (n - 1), q n i = 1) ∧
    ∀ (A B : Finset ℕ) (h : Disjoint A B) (l : RootedBinaryTree A) (r : RootedBinaryTree B),
      P (A.disjUnion B h) (RootedBinaryTree.join h l r) =
        2 * q (A.card + B.card) A.card / ((A.card + B.card).choose A.card) * P A l * P B r

-- `IsMarkovBranching`, unfolded.
theorem isMarkovBranching_iff (P : (X : Finset ℕ) → RootedBinaryTree X → ℝ) (q : ℕ → ℕ → ℝ) :
    IsMarkovBranching P q ↔ IsTreeShapeModel P ∧
      (∀ n, 2 ≤ n → (∀ i ∈ Finset.Icc 1 (n - 1), 0 ≤ q n i ∧ q n i = q n (n - i)) ∧
        ∑ i ∈ Finset.Icc 1 (n - 1), q n i = 1) ∧
      ∀ (A B : Finset ℕ) (h : Disjoint A B) (l : RootedBinaryTree A) (r : RootedBinaryTree B),
        P (A.disjUnion B h) (RootedBinaryTree.join h l r) =
          2 * q (A.card + B.card) A.card / ((A.card + B.card).choose A.card) * P A l * P B r :=
  Iff.rfl

/-! ### The PDA model -/

/-- **The PDA model.** For a nonempty finite label set $X$, the uniform law on the rooted binary
tree shapes with tips labelled by $X$: every tree has mass $1 / t_{|X|}$, where $t_n = (2n - 3)!!$
is the number of trees for $n \ge 1$ (`treeCount`).

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Definition 1.3.1 and
Remark 1.3.2) (not read; unverified)][lambert2016probabilistic]. -/
noncomputable def pdaLaw (X : Finset ℕ) (_τ : RootedBinaryTree X) : ℝ := 1 / treeCount X.card

-- `pdaLaw`, unfolded.
theorem pdaLaw_def (X : Finset ℕ) (τ : RootedBinaryTree X) :
    pdaLaw X τ = 1 / treeCount X.card := by
  rw [pdaLaw]

/-- **Splitting laws of the PDA model.** The law
$q^{\rm pda}_n(i) = \frac12 \binom ni \frac{t_i\, t_{n-i}}{t_n}$ of the number of tips of a
root subtree chosen uniformly at random, where $t_n = (2n - 3)!!$ (`treeCount`); only the values
for $1 \le i \le n - 1$ are used.

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Theorem 1.4.4)
(not read; unverified)][lambert2016probabilistic]. -/
noncomputable def pdaSplit (n i : ℕ) : ℝ :=
  n.choose i * treeCount i * treeCount (n - i) / (2 * treeCount n)

-- `pdaSplit`, unfolded.
theorem pdaSplit_def (n i : ℕ) :
    pdaSplit n i = n.choose i * treeCount i * treeCount (n - i) / (2 * treeCount n) := by
  rw [pdaSplit]

private theorem treeCount_succ_succ (k : ℕ) :
    treeCount (k + 2) = (2 * k + 1) * treeCount (k + 1) := by
  have h1 : 2 * (k + 2) - 3 = 2 * k + 1 := by omega
  have h2 : 2 * (k + 1) - 3 = 2 * k - 1 := by omega
  rw [treeCount, treeCount, h1, h2, Nat.doubleFactorial_add_one]

private theorem treeCount_mul_two_pow (k : ℕ) :
    treeCount (k + 1) * 2 ^ k = (k + 1)! * catalan k := by
  induction k with
  | zero => simp [treeCount]
  | succ k ih =>
    have hc : (k + 2) * catalan (k + 1) = 2 * (2 * k + 1) * catalan k := by
      have h1 := succ_mul_catalan_eq_centralBinom (k + 1)
      have h2 := Nat.succ_mul_centralBinom_succ k
      have h3 := succ_mul_catalan_eq_centralBinom k
      have : (k + 1) * ((k + 2) * catalan (k + 1)) = (k + 1) * (2 * (2 * k + 1) * catalan k) := by
        rw [h1, h2, ← h3]
        ring
      exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) this
    change treeCount (k + 2) * 2 ^ (k + 1) = (k + 2)! * catalan (k + 1)
    rw [treeCount_succ_succ, Nat.factorial_succ, pow_succ]
    calc (2 * k + 1) * treeCount (k + 1) * (2 ^ k * 2)
        = 2 * (2 * k + 1) * (treeCount (k + 1) * 2 ^ k) := by ring
      _ = 2 * (2 * k + 1) * ((k + 1)! * catalan k) := by rw [ih]
      _ = (k + 1)! * ((k + 2) * catalan (k + 1)) := by rw [hc]; ring
      _ = (k + 1 + 1) * (k + 1)! * catalan (k + 1) := by ring

/-- **Counting trees by their root split.** For $n \ge 2$,
$\sum_{i=1}^{n-1} \binom ni t_i\, t_{n-i} = 2\, t_n$, where $t_n = (2n - 3)!!$ (`treeCount`):
the splitting laws of the PDA model sum to one.

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Exercise 1.2.7)
(not read; unverified)][lambert2016probabilistic]. -/
theorem sum_pdaSplit_numerator {n : ℕ} (hn : 2 ≤ n) :
    ∑ i ∈ Finset.Icc 1 (n - 1), n.choose i * treeCount i * treeCount (n - i) =
      2 * treeCount n := by
  -- The proof goes through Mathlib's Catalan numbers.
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  have hre : ∑ i ∈ Finset.Icc 1 (m + 2 - 1), (m + 2).choose i * treeCount i *
      treeCount (m + 2 - i) = ∑ j ∈ Finset.range (m + 1),
        (m + 2).choose (j + 1) * treeCount (j + 1) * treeCount (m + 1 - j) := by
    have himg : Finset.Icc 1 (m + 1) = (Finset.range (m + 1)).image (· + 1) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro hx
        exact ⟨x - 1, by omega, by omega⟩
      · rintro ⟨y, hy, rfl⟩
        omega
    rw [show m + 2 - 1 = m + 1 by omega, himg,
      Finset.sum_image fun a _ b _ hab => by simpa using hab]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [show m + 2 - (j + 1) = m + 1 - j by omega]
  rw [hre]
  apply Nat.eq_of_mul_eq_mul_right (pow_pos two_pos m)
  rw [Finset.sum_mul]
  have hterm : ∀ j ∈ Finset.range (m + 1), (m + 2).choose (j + 1) * treeCount (j + 1) *
      treeCount (m + 1 - j) * 2 ^ m = (m + 2)! * (catalan j * catalan (m - j)) := by
    intro j hj
    have hj' : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have e1 := treeCount_mul_two_pow j
    have e2 := treeCount_mul_two_pow (m - j)
    rw [show m - j + 1 = m + 1 - j by omega] at e2
    have hpow : 2 ^ m = 2 ^ j * 2 ^ (m - j) := by rw [← pow_add, Nat.add_sub_cancel' hj']
    have hfac : (m + 2).choose (j + 1) * ((j + 1)! * (m + 1 - j)!) = (m + 2)! := by
      have := Nat.choose_mul_factorial_mul_factorial (show j + 1 ≤ m + 2 by omega)
      rw [show m + 2 - (j + 1) = m + 1 - j by omega] at this
      rw [← this]
      ring
    calc (m + 2).choose (j + 1) * treeCount (j + 1) * treeCount (m + 1 - j) * 2 ^ m
        = (m + 2).choose (j + 1) * (treeCount (j + 1) * 2 ^ j) *
            (treeCount (m + 1 - j) * 2 ^ (m - j)) := by rw [hpow]; ring
      _ = (m + 2).choose (j + 1) * ((j + 1)! * catalan j) *
            ((m + 1 - j)! * catalan (m - j)) := by rw [e1, e2]
      _ = (m + 2).choose (j + 1) * ((j + 1)! * (m + 1 - j)!) *
            (catalan j * catalan (m - j)) := by ring
      _ = (m + 2)! * (catalan j * catalan (m - j)) := by rw [hfac]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hcat : ∑ j ∈ Finset.range (m + 1), catalan j * catalan (m - j) = catalan (m + 1) := by
    rw [catalan_succ, Finset.sum_range]
  rw [hcat]
  have h := treeCount_mul_two_pow (m + 1)
  rw [pow_succ] at h
  calc (m + 2)! * catalan (m + 1) = treeCount (m + 1 + 1) * (2 ^ m * 2) := h.symm
    _ = 2 * treeCount (m + 2) * 2 ^ m := by ring

/-- **The PDA model is Markov branching.** The uniform laws on rooted binary tree shapes form a
Markov branching model with splitting laws
$q^{\rm pda}_n(i) = \frac12 \binom ni \frac{t_i\, t_{n-i}}{t_n}$, where $t_n = (2n - 3)!!$.

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Theorem 1.4.4, after
Harding, Slowinski and Brown) (not read; unverified)][lambert2016probabilistic]. -/
theorem isMarkovBranching_pdaLaw : IsMarkovBranching pdaLaw pdaSplit := by
  refine ⟨fun X hX => ⟨fun τ => by unfold pdaLaw; positivity, ?_⟩, fun n hn => ⟨?_, ?_⟩, ?_⟩
  · have := finite_rootedBinaryTree hX
    let _ := Fintype.ofFinite (RootedBinaryTree X)
    rw [tsum_fintype]
    simp only [pdaLaw]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_eq_nat_card,
      nat_card_rootedBinaryTree X hX, nsmul_eq_mul]
    have := treeCount_pos X.card
    unfold pdaLaw treeCount at *
    field_simp
  · intro i hi
    have hin : i ≤ n := by have := (Finset.mem_Icc.mp hi).2; omega
    refine ⟨by unfold pdaSplit; positivity, ?_⟩
    unfold pdaSplit
    rw [Nat.choose_symm hin, Nat.sub_sub_self hin]
    ring
  · simp only [pdaSplit]
    rw [← Finset.sum_div, div_eq_one_iff_eq (by have := treeCount_pos n; positivity)]
    exact_mod_cast sum_pdaSplit_numerator hn
  · intro A B h l r
    have hA := (nonempty_of_rootedBinaryTree l).card_pos
    have hc : (0 : ℝ) < (A.card + B.card).choose A.card := by
      exact_mod_cast Nat.choose_pos (by omega)
    have h1 : (0 : ℝ) < treeCount A.card := by exact_mod_cast treeCount_pos _
    have h2 : (0 : ℝ) < treeCount B.card := by exact_mod_cast treeCount_pos _
    have h3 : (0 : ℝ) < treeCount (A.card + B.card) := by exact_mod_cast treeCount_pos _
    simp only [pdaLaw, pdaSplit, Finset.card_disjUnion, Nat.add_sub_cancel_left]
    field_simp

/-! ### The ERM model -/

/-- **Merging two lineages of drawings.** The drawings at positions $a < b$ of a list are
replaced by one drawing, at position $a$, whose root has the two of them as children; position
$b$ is removed. It is used only with $a < b$ below the length of the list; a position out of
range reads the junk drawing, a single leaf labelled $0$.

Source: derived here. -/
def mergeDrawings (ds : List (PlaneTree ℕ)) (a b : ℕ) : List (PlaneTree ℕ) :=
  (ds.set a (.node (ds.getD a (.leaf 0)) (ds.getD b (.leaf 0)))).eraseIdx b

-- `mergeDrawings`, unfolded.
theorem mergeDrawings_def (ds : List (PlaneTree ℕ)) (a b : ℕ) :
    mergeDrawings ds a b =
      (ds.set a (.node (ds.getD a (.leaf 0)) (ds.getD b (.leaf 0)))).eraseIdx b := by
  rw [mergeDrawings]

/-- **One coalescence event of a ranked history.** At step $i$ the history `h` records the pair
of current lineages that merges; the merged lineage takes the smaller label and the others keep
their relative order.

Source: derived here. -/
def historyStep (X : Finset ℕ) (h : RankedHistory X.card) (ds : List (PlaneTree ℕ))
    (i : Fin (X.card - 1)) : List (PlaneTree ℕ) :=
  let s : Finset ℕ := (h i).1.map Fin.valEmbedding
  mergeDrawings ds (s.min.getD 0) (s.max.getD 0)

-- `historyStep`, unfolded.
theorem historyStep_def (X : Finset ℕ) (h : RankedHistory X.card) (ds : List (PlaneTree ℕ))
    (i : Fin (X.card - 1)) :
    historyStep X h ds i = mergeDrawings ds (((h i).1.map Fin.valEmbedding).min.getD 0)
      (((h i).1.map Fin.valEmbedding).max.getD 0) := by
  rw [historyStep]

/-- **The tree of a ranked history.** Start from the leaves labelled by the elements of $X$ in
increasing order, one lineage each, and apply the $|X| - 1$ coalescence events of the ranked
labelled history `h` (`historyStep`); the last remaining drawing is the tree. For $X = \emptyset$
the result is the junk drawing, a single leaf labelled $0$.

Source: derived here. -/
def rankedHistoryTree (X : Finset ℕ) (h : RankedHistory X.card) : PlaneTree ℕ :=
  ((List.finRange (X.card - 1)).foldl (historyStep X h)
    ((X.sort (· ≤ ·)).map .leaf)).headD (.leaf 0)

-- `rankedHistoryTree`, unfolded.
theorem rankedHistoryTree_def (X : Finset ℕ) (h : RankedHistory X.card) :
    rankedHistoryTree X h = ((List.finRange (X.card - 1)).foldl (historyStep X h)
      ((X.sort (· ≤ ·)).map .leaf)).headD (.leaf 0) := by
  rw [rankedHistoryTree]

private def leavesSum (ds : List (PlaneTree ℕ)) : Multiset ℕ := (ds.map PlaneTree.leaves).sum

private theorem leavesSum_set : ∀ (ds : List (PlaneTree ℕ)) (a : ℕ) (v : PlaneTree ℕ),
    a < ds.length → leavesSum (ds.set a v) + (ds.getD a (.leaf 0)).leaves =
      leavesSum ds + v.leaves
  | [], _, _, h => absurd h (Nat.not_lt_zero _)
  | d :: ds, 0, v, _ => by
    simp only [leavesSum, List.set_cons_zero, List.map_cons, List.sum_cons, List.getD_cons_zero]
    abel
  | d :: ds, a + 1, v, h => by
    have ih := leavesSum_set ds a v (by simp at h; omega)
    simp only [leavesSum, List.set_cons_succ, List.map_cons, List.sum_cons,
      List.getD_cons_succ] at ih ⊢
    rw [add_assoc, ih, add_assoc]

private theorem leavesSum_eraseIdx : ∀ (ds : List (PlaneTree ℕ)) (b : ℕ), b < ds.length →
    leavesSum (ds.eraseIdx b) + (ds.getD b (.leaf 0)).leaves = leavesSum ds
  | [], _, h => absurd h (Nat.not_lt_zero _)
  | d :: ds, 0, _ => by simp [leavesSum, add_comm]
  | d :: ds, b + 1, h => by
    have ih := leavesSum_eraseIdx ds b (by simp at h; omega)
    simp only [leavesSum, List.eraseIdx_cons_succ, List.map_cons, List.sum_cons,
      List.getD_cons_succ] at ih ⊢
    rw [add_assoc, ih]

private theorem mergeDrawings_spec (ds : List (PlaneTree ℕ)) {a b : ℕ} (hab : a < b)
    (hb : b < ds.length) : (mergeDrawings ds a b).length = ds.length - 1 ∧
      leavesSum (mergeDrawings ds a b) = leavesSum ds := by
  have hlen : (ds.set a (.node (ds.getD a (.leaf 0)) (ds.getD b (.leaf 0)))).length =
      ds.length := List.length_set ..
  refine ⟨by rw [mergeDrawings, List.length_eraseIdx, hlen]; simp [hb], ?_⟩
  have h1 := leavesSum_set ds a (.node (ds.getD a (.leaf 0)) (ds.getD b (.leaf 0))) (by omega)
  have h2 := leavesSum_eraseIdx (ds.set a (.node (ds.getD a (.leaf 0)) (ds.getD b (.leaf 0)))) b
    (by rw [hlen]; exact hb)
  have hget : (ds.set a (.node (ds.getD a (.leaf 0)) (ds.getD b (.leaf 0)))).getD b (.leaf 0) =
      ds.getD b (.leaf 0) := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show a ≠ b by omega)]
  rw [hget] at h2
  apply add_right_cancel (b := (ds.getD b (.leaf 0)).leaves + (ds.getD a (.leaf 0)).leaves)
  rw [mergeDrawings, ← add_assoc, h2, h1]
  simp only [PlaneTree.leaves]
  rw [add_comm (ds.getD a (.leaf 0)).leaves]

private theorem pair_min_max {a b : ℕ} (hab : a < b) :
    (({a, b} : Finset ℕ).min.getD 0) = a ∧ (({a, b} : Finset ℕ).max.getD 0) = b := by
  constructor
  · rw [Finset.min_insert, Finset.min_singleton, min_eq_left (WithTop.coe_le_coe.mpr hab.le)]
    rfl
  · rw [Finset.max_insert, Finset.max_singleton, max_eq_right (WithBot.coe_le_coe.mpr hab.le)]
    rfl

private theorem historyStep_spec (X : Finset ℕ) (h : RankedHistory X.card)
    (ds : List (PlaneTree ℕ)) (i : Fin (X.card - 1)) (hlen : ds.length = X.card - i) :
    (historyStep X h ds i).length = X.card - i - 1 ∧
      leavesSum (historyStep X h ds i) = leavesSum ds := by
  obtain ⟨x, y, hxy, hs⟩ := Finset.card_eq_two.mp (h i).2
  have hx := x.2
  have hy := y.2
  have hval : (x : ℕ) ≠ y := fun e => hxy (Fin.ext e)
  unfold historyStep
  simp only [hs, Finset.map_insert, Finset.map_singleton, Fin.valEmbedding_apply]
  rcases lt_or_gt_of_ne hval with hlt | hlt
  · obtain ⟨e1, e2⟩ := pair_min_max hlt
    rw [e1, e2]
    obtain ⟨h1, h2⟩ := mergeDrawings_spec ds hlt (by omega)
    exact ⟨by rw [h1, hlen], h2⟩
  · obtain ⟨e1, e2⟩ := pair_min_max hlt
    rw [Finset.pair_comm, e1, e2]
    obtain ⟨h1, h2⟩ := mergeDrawings_spec ds hlt (by omega)
    exact ⟨by rw [h1, hlen], h2⟩

private theorem leavesSum_leaves (l : List ℕ) :
    leavesSum (l.map PlaneTree.leaf) = (l : Multiset ℕ) := by
  induction l <;> simp_all [leavesSum, PlaneTree.leaves, Multiset.singleton_add]

private theorem fold_spec (X : Finset ℕ) (h : RankedHistory X.card) : ∀ t ≤ X.card - 1,
    (((List.finRange (X.card - 1)).take t).foldl (historyStep X h)
      ((X.sort (· ≤ ·)).map .leaf)).length = X.card - t ∧
    leavesSum (((List.finRange (X.card - 1)).take t).foldl (historyStep X h)
      ((X.sort (· ≤ ·)).map .leaf)) = X.val
  | 0, _ => by simp [Finset.length_sort, leavesSum_leaves, Finset.sort_eq]
  | t + 1, ht => by
    obtain ⟨ih1, ih2⟩ := fold_spec X h t (by omega)
    have hget : (List.finRange (X.card - 1))[t]? = some ⟨t, by omega⟩ := by
      rw [List.getElem?_eq_getElem (by simp; omega), List.getElem_finRange]
      rfl
    rw [List.take_add_one, List.foldl_append, hget, Option.toList_some, List.foldl_cons,
      List.foldl_nil]
    obtain ⟨h1, h2⟩ := historyStep_spec X h _ ⟨t, by omega⟩ ih1
    exact ⟨by rw [h1]; simp; omega, by rw [h2, ih2]⟩

/-- **The tree of a ranked history has the right tips.** For a nonempty label set $X$, the tree
of a ranked labelled history (`rankedHistoryTree`) is a drawing with leaf set $X$.

Source: derived here. -/
theorem rankedHistoryTree_leaves {X : Finset ℕ} (hX : X.Nonempty) (h : RankedHistory X.card) :
    (rankedHistoryTree X h).leaves = X.val := by
  obtain ⟨h1, h2⟩ := fold_spec X h (X.card - 1) le_rfl
  rw [List.take_of_length_le (by simp)] at h1 h2
  have hlen : ((List.finRange (X.card - 1)).foldl (historyStep X h)
      ((X.sort (· ≤ ·)).map .leaf)).length = 1 := by
    rw [h1]
    have := hX.card_pos
    omega
  obtain ⟨d, hd⟩ := List.length_eq_one_iff.mp hlen
  rw [hd] at h2
  simp only [leavesSum, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero] at h2
  rw [rankedHistoryTree, hd]
  exact h2

/-- **The labelled tree of a ranked history.** The rooted binary tree shape with tips labelled
by $X$ drawn by the tree of a ranked labelled history on $X$ (`rankedHistoryTree`).

Source: derived here. -/
def rankedHistoryShape {X : Finset ℕ} (hX : X.Nonempty) (h : RankedHistory X.card) :
    RootedBinaryTree X :=
  ⟦⟨rankedHistoryTree X h, rankedHistoryTree_leaves hX h⟩⟧

-- `rankedHistoryShape`, unfolded.
theorem rankedHistoryShape_def {X : Finset ℕ} (hX : X.Nonempty) (h : RankedHistory X.card) :
    rankedHistoryShape hX h = ⟦⟨rankedHistoryTree X h, rankedHistoryTree_leaves hX h⟩⟧ := by
  rw [rankedHistoryShape]

/-- **The ERM model.** For a nonempty finite label set $X$, the law of a uniform ranked labelled
tree with tips labelled by $X$ after its ranking is forgotten (the ERM model). The ranked labelled
trees are encoded by the ranked histories of `RankedHistory`, and the uniform law on them is random
joining (`randomJoining`), which gives every ranked history the same probability; the mass of a tree
$\tau$ is the probability that the tree of the history (`rankedHistoryShape`) is $\tau$.

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Definition 1.3.1 and
Remark 1.3.2) (not read; unverified)][lambert2016probabilistic]. -/
noncomputable def ermLaw (X : Finset ℕ) (τ : RootedBinaryTree X) : ℝ :=
  (randomJoining X.card {h | rankedHistoryShape (nonempty_of_rootedBinaryTree τ) h = τ}).toReal

-- `ermLaw`, unfolded.
theorem ermLaw_def (X : Finset ℕ) (τ : RootedBinaryTree X) :
    ermLaw X τ = (randomJoining X.card
      {h | rankedHistoryShape (nonempty_of_rootedBinaryTree τ) h = τ}).toReal := by
  rw [ermLaw]

/-- **Splitting laws of the ERM model.** The uniform law $q^{\rm erm}_n(i) = 1 / (n - 1)$ on
$\{1, \dots, n - 1\}$, for $n \ge 2$; only $1 \le i \le n - 1$ is used, the formula being the
same for every $i$ (at $n = 1$, Lean's convention $t / 0 = 0$ gives $0$; at $n = 0$ the formula
gives $-1$).

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Theorem 1.4.4)
(not read; unverified)][lambert2016probabilistic]. -/
noncomputable def ermSplit (n _i : ℕ) : ℝ := 1 / ((n : ℝ) - 1)

-- `ermSplit`, unfolded.
theorem ermSplit_def (n i : ℕ) : ermSplit n i = 1 / ((n : ℝ) - 1) := by
  rw [ermSplit]

/-! ### Unlabelled shapes -/

/-- **The unlabelled shape of a labelled tree shape.** The unordered unlabelled shape (`Shape`)
of a rooted binary tree shape with its tip labels forgotten.

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Section 1.2.1, the
forgetful map ℓ after Definition 1.2.4) (not read; unverified)][lambert2016probabilistic], defined
there for the tips $1, \dots, n$. -/
def unlabelledShape {X : Finset ℕ} : RootedBinaryTree X → MathlibExt.Combinatorics.Horton.Shape :=
  RootedBinaryTree.lift (fun t => MathlibExt.Combinatorics.Horton.shape (t.relabel fun _ => ()))
    fun h => Quot.sound (h.relabel _)

-- `unlabelledShape` on a drawing.
theorem unlabelledShape_mk {X : Finset ℕ} (t : PlaneTree.On X) :
    unlabelledShape (⟦t⟧ : RootedBinaryTree X) =
      MathlibExt.Combinatorics.Horton.shape (t.1.relabel fun _ => ()) := by
  rw [unlabelledShape]
  rfl

/-! ### Aldous' beta-splitting model -/

/-- **Aldous' beta-splitting laws.** For $\beta > -2$, the splitting law

$$q^\beta_n(i) \propto \binom ni\, B(\beta + i + 1, \beta + n - i + 1), \qquad 1 \le i \le n - 1,$$

normalized to sum to one over $i \in \{1, \dots, n - 1\}$, where $B$ is the beta function
(`ProbabilityTheory.beta`, $B(a, b) = \Gamma(a)\Gamma(b) / \Gamma(a + b)$). It is the splitting
law of the interval-splitting model with weight function $f_\beta(x) = x^\beta (1 - x)^\beta$.
The definition evaluates the same formula for every real $\beta$ and every $i$, but only
$1 \le i \le n - 1$ is used; it is $0$ when the sum vanishes, as for $n \le 1$ (Lean's
convention $t / 0 = 0$).

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Section 1.4.2, on Aldous'
β-splitting model, with Section 1.4.1) (not read; unverified)][lambert2016probabilistic]. -/
noncomputable def betaSplit (β : ℝ) (n i : ℕ) : ℝ :=
  n.choose i * ProbabilityTheory.beta (β + i + 1) (β + (n - i : ℕ) + 1) /
    ∑ j ∈ Finset.Icc 1 (n - 1),
      n.choose j * ProbabilityTheory.beta (β + j + 1) (β + (n - j : ℕ) + 1)

-- `betaSplit`, unfolded.
theorem betaSplit_def (β : ℝ) (n i : ℕ) :
    betaSplit β n i = n.choose i * ProbabilityTheory.beta (β + i + 1) (β + (n - i : ℕ) + 1) /
      ∑ j ∈ Finset.Icc 1 (n - 1),
        n.choose j * ProbabilityTheory.beta (β + j + 1) (β + (n - j : ℕ) + 1) := by
  rw [betaSplit]

/-- **Normalizing constants of the beta-splitting model.** For a real $\beta$ and $m \ge 1$,

$$a_m(\beta) = \frac{\Gamma(2\beta + m + 2)}{\Gamma(m + 1)} \int_0^1 \bigl(1 - x^m - (1 - x)^m\bigr)
\, x^\beta (1 - x)^\beta \, dx.$$

The integral converges for $\beta > -2$; Lean's integral is $0$ for a non-integrable integrand.

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Exercise 1.4.6)
(not read; unverified)][lambert2016probabilistic]. -/
noncomputable def aldousNorm (β : ℝ) (m : ℕ) : ℝ :=
  Real.Gamma (2 * β + m + 2) / Real.Gamma (m + 1) *
    ∫ x in (0 : ℝ)..1, (1 - x ^ m - (1 - x) ^ m) * x ^ β * (1 - x) ^ β

-- `aldousNorm`, unfolded.
theorem aldousNorm_def (β : ℝ) (m : ℕ) :
    aldousNorm β m = Real.Gamma (2 * β + m + 2) / Real.Gamma (m + 1) *
      ∫ x in (0 : ℝ)..1, (1 - x ^ m - (1 - x) ^ m) * x ^ β * (1 - x) ^ β := by
  rw [aldousNorm]

/-- **Product over the internal vertices of a drawing.** The product of $f(\lambda(v))$ over
the internal vertices $v$ of a planar drawing, where $\lambda(v)$ is the number of leaves below
$v$.

Source: derived here. -/
def vertexProdDrawing (f : ℕ → ℝ) : PlaneTree ℕ → ℝ
  | .leaf _ => 1
  | .node l r =>
    f (l.leaves.card + r.leaves.card) * vertexProdDrawing f l * vertexProdDrawing f r

-- `vertexProdDrawing` on a leaf and on an internal vertex.
@[simp] theorem vertexProdDrawing_leaf (f : ℕ → ℝ) (b : ℕ) :
    vertexProdDrawing f (.leaf b) = 1 := by
  simp only [vertexProdDrawing]

@[simp] theorem vertexProdDrawing_node (f : ℕ → ℝ) (l r : PlaneTree ℕ) :
    vertexProdDrawing f (.node l r) =
      f (l.leaves.card + r.leaves.card) * vertexProdDrawing f l * vertexProdDrawing f r := by
  simp only [vertexProdDrawing]

/-- **The vertex product ignores the order of children.** Exchanging the two children of a
vertex does not change `vertexProdDrawing`.

Source: derived here. -/
theorem vertexProdDrawing_swap (f : ℕ → ℝ) {s t : PlaneTree ℕ} (h : PlaneTree.Swap s t) :
    vertexProdDrawing f s = vertexProdDrawing f t := by
  induction h with
  | root l r => rw [vertexProdDrawing, vertexProdDrawing, add_comm, mul_right_comm]
  | left r h ih | right l h ih => rw [vertexProdDrawing, vertexProdDrawing, ih, swap_leaves h]

/-- **Product over the internal vertices of a tree.** For a rooted binary tree shape $\tau$,
the product $\prod_v f(\lambda(v))$ over the internal vertices $v$ of $\tau$, where
$\lambda(v)$ is the number of tips descending from $v$.

Source: derived here. -/
def vertexProd (f : ℕ → ℝ) {X : Finset ℕ} : RootedBinaryTree X → ℝ :=
  RootedBinaryTree.lift (vertexProdDrawing f) fun h => vertexProdDrawing_swap f h

-- `vertexProd` on a drawing.
theorem vertexProd_mk (f : ℕ → ℝ) {X : Finset ℕ} (t : PlaneTree.On X) :
    vertexProd f (⟦t⟧ : RootedBinaryTree X) = vertexProdDrawing f t.1 := by
  rw [vertexProd]
  rfl

private theorem choose_mul_beta_zero {n j : ℕ} (hj : j ≤ n) :
    (n.choose j : ℝ) * ProbabilityTheory.beta (0 + j + 1) (0 + (n - j : ℕ) + 1) =
      1 / (n + 1) := by
  rw [ProbabilityTheory.beta, zero_add, zero_add]
  have e1 : Real.Gamma ((j : ℝ) + 1) = j ! := Real.Gamma_nat_eq_factorial j
  have e2 : Real.Gamma (((n - j : ℕ) : ℝ) + 1) = (n - j)! := Real.Gamma_nat_eq_factorial (n - j)
  have e3 : Real.Gamma ((j : ℝ) + 1 + (((n - j : ℕ) : ℝ) + 1)) = (n + 1)! := by
    rw [show (j : ℝ) + 1 + (((n - j : ℕ) : ℝ) + 1) = ((n + 1 : ℕ) : ℝ) + 1 by
      push_cast [Nat.cast_sub hj]; ring]
    exact Real.Gamma_nat_eq_factorial (n + 1)
  rw [e1, e2, e3]
  have hc : (n.choose j : ℝ) * j ! * (n - j)! = n ! := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hj
  have hf : ((n + 1)! : ℝ) = (n + 1) * n ! := by push_cast [Nat.factorial_succ]; ring
  have hpos : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [hf]
  field_simp
  linear_combination hc

/-- **The beta-splitting laws at $\beta = 0$ are the ERM laws.** For $n \ge 2$ and
$1 \le i \le n - 1$, $q^0_n(i) = 1 / (n - 1)$.

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Section 1.4.2, the case
$\beta = 0$) (not read; unverified)][lambert2016probabilistic]. -/
theorem betaSplit_zero {n : ℕ} (hn : 2 ≤ n) {i : ℕ} (hi : i ∈ Finset.Icc 1 (n - 1)) :
    betaSplit 0 n i = ermSplit n i := by
  have hi' : i ≤ n := by have := (Finset.mem_Icc.mp hi).2; omega
  unfold betaSplit ermSplit
  rw [choose_mul_beta_zero hi', Finset.sum_congr rfl fun j hj =>
    choose_mul_beta_zero (by have := (Finset.mem_Icc.mp hj).2; omega), Finset.sum_const,
    Nat.card_Icc, nsmul_eq_mul]
  have hcard : ((n - 1 + 1 - 1 : ℕ) : ℝ) = n - 1 := by
    rw [show n - 1 + 1 - 1 = n - 1 by omega, Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  rw [hcard]
  have hn' : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp

/-! ### Deleting a tip -/

/-- **Deleting a leaf of a drawing.** Delete the leaves labelled $a$ from a planar drawing and
suppress the vertices left with one child; the result is `none` when every leaf is labelled
$a$.

Source: derived here. -/
def eraseLeaf (a : ℕ) : PlaneTree ℕ → Option (PlaneTree ℕ)
  | .leaf b => if b = a then none else some (.leaf b)
  | .node l r =>
    match eraseLeaf a l, eraseLeaf a r with
    | none, r' => r'
    | some l', none => some l'
    | some l', some r' => some (.node l' r')

-- `eraseLeaf` on a leaf and, case by case, on an internal vertex.
@[simp] theorem eraseLeaf_leaf (a b : ℕ) :
    eraseLeaf a (.leaf b) = if b = a then none else some (.leaf b) := by
  simp only [eraseLeaf]

theorem eraseLeaf_node_of_left_none {a : ℕ} {l : PlaneTree ℕ} (hl : eraseLeaf a l = none)
    (r : PlaneTree ℕ) : eraseLeaf a (.node l r) = eraseLeaf a r := by
  simp only [eraseLeaf, hl]

theorem eraseLeaf_node_of_right_none {a : ℕ} {l r : PlaneTree ℕ} {l' : PlaneTree ℕ}
    (hl : eraseLeaf a l = some l') (hr : eraseLeaf a r = none) :
    eraseLeaf a (.node l r) = some l' := by
  simp only [eraseLeaf, hl, hr]

theorem eraseLeaf_node_of_some {a : ℕ} {l r : PlaneTree ℕ} {l' r' : PlaneTree ℕ}
    (hl : eraseLeaf a l = some l') (hr : eraseLeaf a r = some r') :
    eraseLeaf a (.node l r) = some (.node l' r') := by
  simp only [eraseLeaf, hl, hr]

private theorem eraseLeaf_leaves (a : ℕ) : ∀ t : PlaneTree ℕ,
    (∀ t', eraseLeaf a t = some t' → t'.leaves = t.leaves.filter (· ≠ a)) ∧
      (eraseLeaf a t = none → t.leaves.filter (· ≠ a) = 0)
  | .leaf b => by
    by_cases hb : b = a
    · simp [eraseLeaf, hb, PlaneTree.leaves]
    · simp [eraseLeaf, hb, PlaneTree.leaves, Multiset.filter_singleton]
  | .node l r => by
    obtain ⟨hl1, hl0⟩ := eraseLeaf_leaves a l
    obtain ⟨hr1, hr0⟩ := eraseLeaf_leaves a r
    rcases hl : eraseLeaf a l with _ | l' <;> rcases hr : eraseLeaf a r with _ | r' <;>
      simp [eraseLeaf, hl, hr, PlaneTree.leaves, Multiset.filter_add, hl0, hr0, hl1, hr1]

private theorem optionRel_refl (o : Option (PlaneTree ℕ)) :
    Option.Rel (Relation.EqvGen PlaneTree.Swap) o o := by
  cases o
  · exact .none
  · exact .some (.refl _)

private theorem eraseLeaf_swap (a : ℕ) {s t : PlaneTree ℕ} (h : PlaneTree.Swap s t) :
    Option.Rel (Relation.EqvGen PlaneTree.Swap) (eraseLeaf a s) (eraseLeaf a t) := by
  induction h with
  | root l r =>
    rcases hl : eraseLeaf a l with _ | l' <;> rcases hr : eraseLeaf a r with _ | r' <;>
      simp only [eraseLeaf, hl, hr]
    · exact .none
    · exact .some (.refl _)
    · exact .some (.refl _)
    · exact .some (.rel _ _ (.root l' r'))
  | @left l l' r _ ih =>
    rcases hl : eraseLeaf a l with _ | x <;> rcases hl' : eraseLeaf a l' with _ | x' <;>
      rw [hl, hl'] at ih <;> cases ih
    · simp only [eraseLeaf, hl, hl']
      exact optionRel_refl _
    · rename_i hx
      rcases hr : eraseLeaf a r with _ | y <;> simp only [eraseLeaf, hl, hl', hr]
      · exact .some hx
      · exact .some (PlaneTree.eqvGen_swap_node hx (.refl y))
  | @right l r r' _ ih =>
    rcases hr : eraseLeaf a r with _ | y <;> rcases hr' : eraseLeaf a r' with _ | y' <;>
      rw [hr, hr'] at ih <;> cases ih
    · rcases hl : eraseLeaf a l with _ | x <;> simp only [eraseLeaf, hl, hr, hr']
      · exact .none
      · exact .some (.refl x)
    · rename_i hy
      rcases hl : eraseLeaf a l with _ | x <;> simp only [eraseLeaf, hl, hr, hr']
      · exact .some hy
      · exact .some (PlaneTree.eqvGen_swap_node (.refl x) hy)

private theorem eraseLeaf_eqvGen (a : ℕ) {s t : PlaneTree ℕ}
    (h : Relation.EqvGen PlaneTree.Swap s t) :
    Option.Rel (Relation.EqvGen PlaneTree.Swap) (eraseLeaf a s) (eraseLeaf a t) := by
  induction h with
  | rel s t h => exact eraseLeaf_swap a h
  | refl s => exact optionRel_refl _
  | symm s t _ ih =>
    revert ih
    generalize eraseLeaf a s = x
    generalize eraseLeaf a t = y
    intro ih
    cases ih with
    | none => exact .none
    | some h => exact .some (.symm _ _ h)
  | trans s t u _ _ ih ih' =>
    revert ih ih'
    generalize eraseLeaf a s = x
    generalize eraseLeaf a t = y
    generalize eraseLeaf a u = z
    intro ih ih'
    cases ih with
    | none => cases ih' with
      | none => exact .none
    | some h => cases ih' with
      | some h' => exact .some (.trans _ _ _ h h')

/-- **Leaves after deleting a leaf.** If deleting the leaf $a$ from a drawing with leaf set
$X$ leaves a drawing, its leaf set is $X \setminus \{a\}$.

Source: derived here. -/
theorem leaves_of_eraseLeaf {a : ℕ} {X Y : Finset ℕ} (hY : X.erase a = Y)
    (s : PlaneTree.On X) {t : PlaneTree ℕ} (h : eraseLeaf a s.1 = some t) :
    t.leaves = Y.val := by
  rw [(eraseLeaf_leaves a s.1).1 t h, s.2, ← hY, Finset.erase_val, X.nodup.erase_eq_filter]

/-- **Deleting a leaf of a drawing on `X`.** The tree on $Y = X \setminus \{a\}$ drawn by
deleting the leaf $a$ from a drawing on $X$ (`eraseLeaf`), or `none` when nothing is left.

Source: derived here. -/
def deleteDrawing (a : ℕ) {X Y : Finset ℕ} (hY : X.erase a = Y) (s : PlaneTree.On X) :
    Option (RootedBinaryTree Y) :=
  match h : eraseLeaf a s.1 with
  | none => none
  | some t => some ⟦⟨t, leaves_of_eraseLeaf hY s h⟩⟧

-- `deleteDrawing` when the leaf deletion leaves nothing, or a drawing.
theorem deleteDrawing_of_eraseLeaf_none {a : ℕ} {X Y : Finset ℕ} (hY : X.erase a = Y)
    {s : PlaneTree.On X} (h : eraseLeaf a s.1 = none) : deleteDrawing a hY s = none := by
  unfold deleteDrawing
  split
  · rfl
  · next t ht => rw [h] at ht; cases ht

theorem deleteDrawing_of_eraseLeaf_some {a : ℕ} {X Y : Finset ℕ} (hY : X.erase a = Y)
    {s : PlaneTree.On X} {t : PlaneTree ℕ} (h : eraseLeaf a s.1 = some t)
    (ht : t.leaves = Y.val) :
    deleteDrawing a hY s = some ⟦⟨t, ht⟩⟧ := by
  unfold deleteDrawing
  split
  · next h' => rw [h] at h'; cases h'
  · next t' h' => rw [h] at h'; cases h'; rfl

/-- **Deleting a leaf respects exchanges of children.** Two drawings of the same tree give
the same tree after deleting a leaf.

Source: derived here. -/
theorem deleteDrawing_congr (a : ℕ) {X Y : Finset ℕ} (hY : X.erase a = Y)
    {s s' : PlaneTree.On X} (hss' : s ≈ s') : deleteDrawing a hY s = deleteDrawing a hY s' := by
  have hrel := eraseLeaf_eqvGen a hss'
  unfold deleteDrawing
  split <;> split
  · rfl
  · next h1 t' h2 => rw [h1, h2] at hrel; cases hrel
  · next t h1 h2 => rw [h1, h2] at hrel; cases hrel
  · next t h1 t' h2 =>
    rw [h1, h2] at hrel
    cases hrel with
    | some h => exact congrArg some (Quotient.sound h)

/-- **Deleting a tip.** For a tree $\tau$ with tips labelled by $X$, the tree with tips labelled
by $Y = X \setminus \{a\}$ obtained by deleting the tip labelled $a$ and suppressing its parent;
`none` when $\tau$ has the single tip $a$. Only the case $a \in X$ is used.

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Section 1.4.3; the
projection $p_n$ in the proof of Proposition 1.2.5)
(not read; unverified)][lambert2016probabilistic]. -/
def deleteTip (a : ℕ) {X Y : Finset ℕ} (hY : X.erase a = Y) :
    RootedBinaryTree X → Option (RootedBinaryTree Y) :=
  Quotient.lift (deleteDrawing a hY) fun _ _ hss' => deleteDrawing_congr a hY hss'

-- `deleteTip` on a drawing.
theorem deleteTip_mk (a : ℕ) {X Y : Finset ℕ} (hY : X.erase a = Y) (s : PlaneTree.On X) :
    deleteTip a hY (⟦s⟧ : RootedBinaryTree X) = deleteDrawing a hY s := by
  rw [deleteTip]
  rfl

/-- **Removing the last label.** $\{1, \dots, n + 1\} \setminus \{n + 1\} = \{1, \dots, n\}$,
derived from Mathlib's `Finset.Icc_erase_right` and `Finset.Ico_succ_right_eq_Icc`.

Source: derived here. -/
theorem erase_Icc_succ (n : ℕ) : (Finset.Icc 1 (n + 1)).erase (n + 1) = Finset.Icc 1 n := by
  rw [Finset.Icc_erase_right, ← Finset.Ico_succ_right_eq_Icc]
  rfl

/-- **Sampling consistency.** A tree-shape model $P$ is sampling consistent when, for every
$n \ge 2$, deleting the tip labelled $n + 1$ (and suppressing its parent) from a tree with law
$P_{n+1}$ on the tips $\{1, \dots, n + 1\}$ gives a tree with law $P_n$ on $\{1, \dots, n\}$:
for every tree $\tau$ on $\{1, \dots, n\}$, $P_n(\tau)$ is the total $P_{n+1}$-mass of the trees
that `deleteTip` maps to $\tau$.

Source: [A. Lambert, *Probabilistic models for the (sub)tree(s) of life* (Section 1.4.3, after
Aldous) (not read; unverified)][lambert2016probabilistic]. -/
def IsSamplingConsistent (P : (X : Finset ℕ) → RootedBinaryTree X → ℝ) : Prop :=
  ∀ n, 2 ≤ n → ∀ τ : RootedBinaryTree (Finset.Icc 1 n),
    P (Finset.Icc 1 n) τ = ∑' σ : RootedBinaryTree (Finset.Icc 1 (n + 1)),
      {σ | deleteTip (n + 1) (erase_Icc_succ n) σ = some τ}.indicator
        (P (Finset.Icc 1 (n + 1))) σ

-- `IsSamplingConsistent`, unfolded.
theorem isSamplingConsistent_iff (P : (X : Finset ℕ) → RootedBinaryTree X → ℝ) :
    IsSamplingConsistent P ↔ ∀ n, 2 ≤ n → ∀ τ : RootedBinaryTree (Finset.Icc 1 n),
      P (Finset.Icc 1 n) τ = ∑' σ : RootedBinaryTree (Finset.Icc 1 (n + 1)),
        {σ | deleteTip (n + 1) (erase_Icc_succ n) σ = some τ}.indicator
          (P (Finset.Icc 1 (n + 1))) σ :=
  Iff.rfl

end Domains.Biology.Phylogenetics.MarkovBranchingTreeShapes
