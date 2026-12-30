/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import WantedExt.Biology.YuleSecondMomentWanted
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Harmonic.Defs

/-!
# The squared path-difference distance under the Yule model

In a rooted binary phylogenetic tree `T` whose leaves are labelled bijectively by a finite set `X`,
`pathLength T i j` is the number of edges on the path between the leaves labelled `i` and `j`. The
path-difference distance `pathDifferenceDist T T'` between two such trees on the same labels is the
Euclidean distance between their vectors of path lengths, indexed by the unordered pairs of labels.

The Yule law on the trees with leaves `1, …, n` is `yuleLaw` of
`WantedExt.Biology.YuleSecondMomentWanted`, the formula `2^(n-1)/n! * ∏ᵥ 1/(ℓ(v)-1)` over the
internal vertices `v`, where `ℓ(v)` counts the leaves below `v`. With its means `yuleMoment I 1 n`,
this module states the expected squared path-difference distance of two independent Yule trees,
`yuleMeanSqPathDifference n`, and the expected values of the sums of the path lengths and of their
squares over the pairs of leaves (`pathLengthSum`, `pathLengthSqSum`) that it reduces to.

## Main definitions

* `drawingLeafDepth`, `drawingPathLength`: the depth of a leaf and the path length between two
  leaves in a planar drawing, by recursion on the root split.
* `pathLength`: the path length between two leaves of an unordered tree.
* `pathLengthSum`, `pathLengthSqSum`: the sums `D(T)` and `D⁽²⁾(T)` of the path lengths and of their
  squares over the unordered pairs of leaves.
* `pathDifferenceDist`: the path-difference distance.
* `yuleMeanSqPathDifference`: the expected squared path-difference distance of two independent Yule
  trees with `n` leaves.

## Main statements

* `yule_expected_sq_pathDifferenceDist`: the reduction of the expected squared distance to the
  expected values of `D` and `D⁽²⁾`, the two expected values, and the closed formula for `n ≥ 2`.

## Implementation notes

The recursions of `drawingLeafDepth` and `drawingPathLength` add up the contributions of both
children of the root, each counted only for the labels that label leaves below that child. So
they do not depend on the order of the children, for every planar tree, including trees whose
labels repeat, which is what `RootedBinaryTree.lift` needs. In a drawing whose leaves carry
distinct labels, at most one contribution is counted at each vertex, and the recursions compute
the depth of a leaf (the number of edges from the root) and the number of edges on the path
between two leaves (not proved here). The examples at the end evaluate them on small trees.

## References

* G. Cardona, A. Mir and F. Rosselló, *The expected value under the Yule model of the squared
  path-difference distance*, arXiv:1203.2503v1 (2012), https://arxiv.org/abs/1203.2503v1.
-/

@[expose] public section

namespace WantedExt.Biology.YulePathDifferenceWanted

open MathlibExt.Biology.Phylogenetics.TreeCount
open WantedExt.Biology.YuleSecondMomentWanted

variable {α : Type*} [DecidableEq α]

/-- **Depth of a leaf in a planar drawing.** For a planar rooted binary tree $t$ whose leaves
carry labels, and a label $a$, the depth $\delta_t(a)$ is defined by recursion on $t$: it is $0$
when $t$ is a single leaf, and when the root of $t$ has left subtree $l$ and right subtree $r$, it
is $\mathbf{1}_{a \in l}\,(\delta_l(a) + 1) + \mathbf{1}_{a \in r}\,(\delta_r(a) + 1)$, where
$\mathbf{1}_{a \in s}$ is $1$ when some leaf of $s$ is labelled $a$ and $0$ otherwise.

Source: introduced here, for the depth $\delta_T(v)$, the number of arcs on the path from the root
to $v$, of G. Cardona, A. Mir and F. Rosselló, *The expected value under the Yule model of the
squared path-difference distance*, arXiv:1203.2503v1 (2012), §2. -/
def drawingLeafDepth (a : α) : PlaneTree α → ℕ
  | .leaf _ => 0
  | .node l r =>
      (if a ∈ l.leaves then drawingLeafDepth a l + 1 else 0) +
        (if a ∈ r.leaves then drawingLeafDepth a r + 1 else 0)

/-- **Path length between two leaves of a planar drawing.** For a planar rooted binary tree $t$
whose leaves carry labels, and labels $i$ and $j$, the path length $d_t(i, j)$ is defined by
recursion on $t$: it is $0$ when $t$ is a single leaf, and when the root of $t$ has left subtree $l$
and right subtree $r$, it is the sum of the following terms, each counted only when its condition
holds:

* $d_l(i, j)$, when both $i$ and $j$ label leaves of $l$;
* $d_r(i, j)$, when both $i$ and $j$ label leaves of $r$;
* $\delta_l(i) + \delta_r(j) + 2$, when $i$ labels a leaf of $l$ and $j$ a leaf of $r$;
* $\delta_r(i) + \delta_l(j) + 2$, when $i$ labels a leaf of $r$ and $j$ a leaf of $l$.

Here $\delta_s(a)$ is the depth of the label $a$ in a planar tree $s$: $0$ when $s$ is a single
leaf, and $\mathbf{1}_{a \in p}\,(\delta_p(a) + 1) + \mathbf{1}_{a \in q}\,(\delta_q(a) + 1)$ when
the root of $s$ has subtrees $p$ and $q$, where $\mathbf{1}_{a \in s'}$ is $1$ when some leaf of
$s'$ is labelled $a$ and $0$ otherwise.

Source: introduced here, for the distance $d_T(u, v)$, the number of arcs on the undirected path
between $u$ and $v$, of G. Cardona, A. Mir and F. Rosselló, *The expected value under the Yule
model of the squared path-difference distance*, arXiv:1203.2503v1 (2012), §2. -/
def drawingPathLength (i j : α) : PlaneTree α → ℕ
  | .leaf _ => 0
  | .node l r =>
      (if i ∈ l.leaves ∧ j ∈ l.leaves then drawingPathLength i j l else 0) +
        (if i ∈ r.leaves ∧ j ∈ r.leaves then drawingPathLength i j r else 0) +
        (if i ∈ l.leaves ∧ j ∈ r.leaves then
          drawingLeafDepth i l + drawingLeafDepth j r + 2 else 0) +
        (if i ∈ r.leaves ∧ j ∈ l.leaves then
          drawingLeafDepth i r + drawingLeafDepth j l + 2 else 0)

-- The two inductions on swaps below follow those of `PlaneTree.Swap.collessIndex_eq` in
-- `CollessIndex.lean` and of the private `internalLeafCounts_swap` in
-- `YuleSecondMomentWanted.lean`.
private theorem drawingLeafDepth_swap (a : α) {s t : PlaneTree α} (h : PlaneTree.Swap s t) :
    drawingLeafDepth a s = drawingLeafDepth a t := by
  induction h with
  | root l r => simp only [drawingLeafDepth]; exact Nat.add_comm _ _
  | left r h ih => simp only [drawingLeafDepth, swap_leaves h, ih]
  | right l h ih => simp only [drawingLeafDepth, swap_leaves h, ih]

private theorem drawingPathLength_swap (i j : α) {s t : PlaneTree α} (h : PlaneTree.Swap s t) :
    drawingPathLength i j s = drawingPathLength i j t := by
  induction h with
  | root l r => simp only [drawingPathLength]; ac_rfl
  | left r h ih =>
    simp only [drawingPathLength, swap_leaves h, ih, drawingLeafDepth_swap i h,
      drawingLeafDepth_swap j h]
  | right l h ih =>
    simp only [drawingPathLength, swap_leaves h, ih, drawingLeafDepth_swap i h,
      drawingLeafDepth_swap j h]

/-- **Path length between two leaves of a rooted binary phylogenetic tree.** For a rooted binary
phylogenetic tree $T$ whose leaves are labelled bijectively by a finite set $X$, and labels $i$ and
$j$, $d_T(i, j)$ is the value $d_t(i, j)$ of the following recursion on any planar drawing $t$ of
$T$, a value that does not depend on the drawing. When $t$ is a single leaf, $d_t(i, j) = 0$. When
the root of $t$ has subtrees $l$ and $r$, $d_t(i, j)$ is $d_l(i, j)$ if $i$ and $j$ both label
leaves of $l$, $d_r(i, j)$ if both label leaves of $r$, $\delta_l(i) + \delta_r(j) + 2$ if $i$
labels a leaf of $l$ and $j$ a leaf of $r$, $\delta_r(i) + \delta_l(j) + 2$ if $i$ labels a leaf of
$r$ and $j$ a leaf of $l$, and $0$ if $i$ or $j$ labels no leaf of $t$. Here $\delta_s(a)$ is the
depth of the leaf labelled $a$ in $s$: $0$ when $s$ is a single leaf, and otherwise
$\delta_{s'}(a) + 1$ for the subtree $s'$ at the root of $s$ that has a leaf labelled $a$.

Source: introduced here, for the distance $d_T(u, v)$, the number of arcs on the undirected path
between $u$ and $v$, of G. Cardona, A. Mir and F. Rosselló, *The expected value under the Yule
model of the squared path-difference distance*, arXiv:1203.2503v1 (2012), §2. -/
def pathLength {X : Finset α} (T : RootedBinaryTree X) (i j : α) : ℕ :=
  RootedBinaryTree.lift (drawingPathLength i j) (fun h => by exact drawingPathLength_swap i j h) T

/-- **Sum of the leaf path lengths of a tree.** For a rooted binary phylogenetic tree $T$ whose
leaves are labelled bijectively by a finite set $X$ of natural numbers,
$D(T) = \sum_{i < j} d_T(i, j)$, the sum running over the pairs of labels $i < j$ in $X$, where
$d_T(i, j)$ is the path length between the leaves $i$ and $j$ of $T$, the number of edges on the
path between them; $D(T)$ is taken as a real number.

Source: introduced here, for the sum $D(T)$ of G. Cardona, A. Mir and F. Rosselló, *The expected
value under the Yule model of the squared path-difference distance*, arXiv:1203.2503v1 (2012),
§3, which is defined there for the trees with leaves $\{1, \dots, n\}$. -/
noncomputable def pathLengthSum (X : Finset ℕ) (T : RootedBinaryTree X) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ X with i < j, (pathLength T i j : ℝ)

/-- **Sum of the squared leaf path lengths of a tree.** For a rooted binary phylogenetic tree $T$
whose leaves are labelled bijectively by a finite set $X$ of natural numbers,
$D^{(2)}(T) = \sum_{i < j} d_T(i, j)^2$, the sum running over the pairs of labels $i < j$ in $X$,
where $d_T(i, j)$ is the path length between the leaves $i$ and $j$ of $T$, the number of edges on
the path between them; $D^{(2)}(T)$ is taken as a real number.

Source: introduced here, for the sum $D^{(2)}(T)$ of G. Cardona, A. Mir and F. Rosselló, *The
expected value under the Yule model of the squared path-difference distance*, arXiv:1203.2503v1
(2012), §3, which is defined there for the trees with leaves $\{1, \dots, n\}$. -/
noncomputable def pathLengthSqSum (X : Finset ℕ) (T : RootedBinaryTree X) : ℝ :=
  ∑ i ∈ X, ∑ j ∈ X with i < j, (pathLength T i j : ℝ) ^ 2

/-- **Path-difference distance.** For two rooted binary phylogenetic trees $T$ and $T'$ whose
leaves are labelled bijectively by the same finite set $X$ of natural numbers,
$d_\nu(T, T') = \bigl(\sum_{i < j} (d_T(i, j) - d_{T'}(i, j))^2\bigr)^{1/2}$, the sum running over
the pairs of labels $i < j$ in $X$, where $d_T(i, j)$ is the path length between the leaves $i$ and
$j$ of $T$, the number of edges on the path between them.

Source: introduced here, for the path-difference distance $d_\nu$ of G. Cardona, A. Mir and
F. Rosselló, *The expected value under the Yule model of the squared path-difference distance*,
arXiv:1203.2503v1 (2012), §2, which is defined there for the trees with leaves
$\{1, \dots, n\}$. -/
noncomputable def pathDifferenceDist {X : Finset ℕ} (T T' : RootedBinaryTree X) : ℝ :=
  √(∑ i ∈ X, ∑ j ∈ X with i < j, ((pathLength T i j : ℝ) - pathLength T' i j) ^ 2)

/-- **Mean squared path-difference distance of independent Yule trees.** For a natural number $n$,
the sum of $P_Y(T)\,P_Y(T')\,d_\nu(T, T')^2$ over all pairs of rooted binary phylogenetic trees
$T, T'$ whose leaves are labelled bijectively by $\{1, \dots, n\}$. Here
$P_Y(T) = \frac{2^{n-1}}{n!} \prod_v \frac{1}{\ell_T(v) - 1}$ is the Yule weight of $T$, the product
running over the internal vertices $v$ of $T$ and $\ell_T(v)$ being the number of leaves below
$v$, and $d_\nu(T, T') = \bigl(\sum_{i < j} (d_T(i, j) - d_{T'}(i, j))^2\bigr)^{1/2}$ is the
path-difference distance, the sum running over $1 \le i < j \le n$ and $d_T(i, j)$ being the number
of edges on the path between the leaves $i$ and $j$ of $T$. There are finitely many such trees,
and none for $n = 0$, where the sum is $0$.

Source: introduced here, for the expected value $E_Y(N_n^2)$ of G. Cardona, A. Mir and
F. Rosselló, *The expected value under the Yule model of the squared path-difference distance*,
arXiv:1203.2503v1 (2012), §3, where $N_n^2$ is the squared path-difference distance of two trees
with leaves $\{1, \dots, n\}$ chosen independently under the Yule model, whose probability of a
tree is the formula above (§2). -/
noncomputable def yuleMeanSqPathDifference (n : ℕ) : ℝ :=
  ∑' T : RootedBinaryTree (Finset.Icc 1 n), ∑' T' : RootedBinaryTree (Finset.Icc 1 n),
    yuleLaw (Finset.Icc 1 n) T * yuleLaw (Finset.Icc 1 n) T' * pathDifferenceDist T T' ^ 2

/-- **The squared path-difference distance under the Yule model.** For a natural number $n$, let
$P_Y(T) = \frac{2^{n-1}}{n!} \prod_v \frac{1}{\ell_T(v) - 1}$ be the Yule weight of a rooted binary
phylogenetic tree $T$ whose leaves are labelled bijectively by $\{1, \dots, n\}$, the product
running over the internal vertices $v$ of $T$ and $\ell_T(v)$ being the number of leaves below
$v$. Let $d_T(i, j)$ be the number of edges on the path between the leaves $i$ and $j$ of $T$, and
put $D(T) = \sum_{i < j} d_T(i, j)$ and $D^{(2)}(T) = \sum_{i < j} d_T(i, j)^2$, the sums running
over $1 \le i < j \le n$. Let $E_Y(D_n) = \sum_T P_Y(T)\,D(T)$ and
$E_Y(D^{(2)}_n) = \sum_T P_Y(T)\,D^{(2)}(T)$, the sums running over the finitely many such trees
$T$ (none for $n = 0$, where the sums are $0$), and let
$E_Y(N_n^2) = \sum_{T, T'} P_Y(T)\,P_Y(T')\,d_\nu(T, T')^2$, where
$d_\nu(T, T') = \bigl(\sum_{i < j} (d_T(i, j) - d_{T'}(i, j))^2\bigr)^{1/2}$ is the path-difference
distance. Let $H_n = \sum_{i=1}^n 1/i$ and $H^{(2)}_n = \sum_{i=1}^n 1/i^2$. Then:

1. $E_Y(N_n^2) = 2\bigl(E_Y(D^{(2)}_n) - E_Y(D_n)^2 / \binom{n}{2}\bigr)$, the quotient being read
   as $0$ for $n \le 1$, where $\binom{n}{2} = 0$;
2. $E_Y(D_n) = 2n(n + 1)H_n - 4n^2$;
3. $E_Y(D^{(2)}_n) = 8n(n + 1)\bigl(H_n^2 - H^{(2)}_n\bigr) - 2n(15n + 7)H_n + 45n^2 - n$;
4. if $n \ge 2$, then $E_Y(N_n^2) = \frac{2n}{n - 1} M_n$, where
   $M_n = 2(n^2 + 24n + 7)H_n + 13n^2 - 46n + 1 - 16(n + 1)H_n^2 - 8(n^2 - 1)H^{(2)}_n$.

Source: G. Cardona, A. Mir and F. Rosselló, *The expected value under the Yule model of the
squared path-difference distance*, arXiv:1203.2503v1 (2012), §3: Proposition 2, the value of
$E_Y(D_n)$ stated after its proof, Theorem 3 and Theorem 1. The reading of the quotient as $0$ for
$n \le 1$, and the case $n = 0$, are not from the source. -/
public theorem_wanted yule_expected_sq_pathDifferenceDist (n : ℕ) :
    let H : ℝ := harmonic n
    let H₂ : ℝ := ∑ i ∈ Finset.Icc 1 n, ((i : ℝ) ^ 2)⁻¹
    let ED : ℝ := yuleMoment pathLengthSum 1 n
    let ED₂ : ℝ := yuleMoment pathLengthSqSum 1 n
    yuleMeanSqPathDifference n = 2 * (ED₂ - ED ^ 2 / (n.choose 2 : ℝ)) ∧
      ED = 2 * (n : ℝ) * ((n : ℝ) + 1) * H - 4 * (n : ℝ) ^ 2 ∧
      ED₂ = 8 * (n : ℝ) * ((n : ℝ) + 1) * (H ^ 2 - H₂) -
          2 * (n : ℝ) * (15 * (n : ℝ) + 7) * H + 45 * (n : ℝ) ^ 2 - (n : ℝ) ∧
      (2 ≤ n → yuleMeanSqPathDifference n =
        2 * (n : ℝ) / ((n : ℝ) - 1) *
          (2 * ((n : ℝ) ^ 2 + 24 * (n : ℝ) + 7) * H + 13 * (n : ℝ) ^ 2 - 46 * (n : ℝ) + 1 -
            16 * ((n : ℝ) + 1) * H ^ 2 - 8 * ((n : ℝ) ^ 2 - 1) * H₂))

/-! ### Small cases -/

-- In the drawing `((1, 2), 3)` the leaves `1` and `2` are two edges apart, the leaf `3` is three
-- edges from each of them, and the leaves `1`, `2` and `3` have depths `2`, `2` and `1`.
example :
    let t : PlaneTree ℕ := .node (.node (.leaf 1) (.leaf 2)) (.leaf 3)
    (drawingPathLength 1 2 t, drawingPathLength 1 3 t, drawingPathLength 2 3 t,
      drawingPathLength 3 1 t, drawingPathLength 2 2 t) = (2, 3, 3, 3, 0) ∧
      (drawingLeafDepth 1 t, drawingLeafDepth 2 t, drawingLeafDepth 3 t) = (2, 2, 1) := by
  decide

-- The drawing `(3, (2, 1))` depicts the same unordered tree, with the same path lengths.
example :
    let t : PlaneTree ℕ := .node (.leaf 3) (.node (.leaf 2) (.leaf 1))
    (drawingPathLength 1 2 t, drawingPathLength 1 3 t, drawingPathLength 2 3 t) = (2, 3, 3) := by
  decide

-- The trees with leaves `{1, 2, 3, 4}` drawn as the caterpillar `(((1, 2), 3), 4)` and as the
-- balanced tree `((1, 2), (3, 4))`. Over the pairs `{1, 2}`, `{1, 3}`, `{1, 4}`, `{2, 3}`, `{2, 4}`
-- and `{3, 4}` their path lengths are `2, 3, 4, 3, 4, 3` and `2, 4, 4, 4, 4, 2`: `D` is `19` and
-- `20`, `D⁽²⁾` is `63` and `72`, and the two trees differ by one edge on the pairs `{1, 3}`,
-- `{2, 3}` and `{3, 4}` only, so their path-difference distance is `√3`.
example :
    let c : RootedBinaryTree (Finset.Icc 1 4) :=
      ⟦⟨.node (.node (.node (.leaf 1) (.leaf 2)) (.leaf 3)) (.leaf 4), by decide⟩⟧
    let b : RootedBinaryTree (Finset.Icc 1 4) :=
      ⟦⟨.node (.node (.leaf 1) (.leaf 2)) (.node (.leaf 3) (.leaf 4)), by decide⟩⟧
    pathLengthSum _ c = 19 ∧ pathLengthSum _ b = 20 ∧ pathLengthSqSum _ c = 63 ∧
      pathLengthSqSum _ b = 72 ∧ pathDifferenceDist c b = √3 := by
  intro c b
  have h₁ : ∑ i ∈ Finset.Icc 1 4, ∑ j ∈ Finset.Icc 1 4 with i < j, pathLength c i j = 19 := by
    decide
  have h₂ : ∑ i ∈ Finset.Icc 1 4, ∑ j ∈ Finset.Icc 1 4 with i < j, pathLength b i j = 20 := by
    decide
  have h₃ : ∑ i ∈ Finset.Icc 1 4, ∑ j ∈ Finset.Icc 1 4 with i < j, pathLength c i j ^ 2 = 63 := by
    decide
  have h₄ : ∑ i ∈ Finset.Icc 1 4, ∑ j ∈ Finset.Icc 1 4 with i < j, pathLength b i j ^ 2 = 72 := by
    decide
  have h₅ : ∑ i ∈ Finset.Icc 1 4, ∑ j ∈ Finset.Icc 1 4 with i < j,
      ((pathLength c i j : ℤ) - pathLength b i j) ^ 2 = 3 := by
    decide
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [pathLengthSum]; exact_mod_cast h₁
  · rw [pathLengthSum]; exact_mod_cast h₂
  · rw [pathLengthSqSum]; exact_mod_cast h₃
  · rw [pathLengthSqSum]; exact_mod_cast h₄
  · rw [pathDifferenceDist]; congr 1; exact_mod_cast h₅

end WantedExt.Biology.YulePathDifferenceWanted
