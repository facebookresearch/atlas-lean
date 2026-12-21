/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Nat.ModEq
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.TFAE
public import MathlibExt.Combinatorics.EuclideanChainLength
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Data.List.TFAE

/-!
# Arithmetical structures on coconut trees

The vertex equation expresses the product of the two labels at a vertex as the sum
of its neighbours' labels. Starting at a leaf, this equation propagates a common
divisor of the leaf labels back along the path. For an arithmetical structure on a
coconut tree, the nonterminal path vertices have `d`-labels at least two exactly
when the `r`-labels strictly increase along the path, or equivalently when their
successive differences are positive and nondecreasing.

When at least one leaf is present and the positive leaf labels are proper divisors of the
central label, with no common divisor of all the prescribed labels except one, a reversed
Euclidean chain gives the unique path length and smooth labeling. For any smooth
structure on a nonempty path, the path length is one less than the chain length
starting from the leaf sum and the centre label.

## References

* Alexander Diaz-Lopez, Brian Ha, Pamela E. Harris, Jonathan Rogers, Theo Koss, and Dorian Smith,
  *Arithmetical Structures on Coconut Trees*, INTEGERS **25** (2025), Article A82, pp. 1–23,
  Definitions 1–3, Lemmas 1–3, Propositions 7 (pp. 19–20) and 8, and
  Corollaries 6 (p. 20) and 7 (p. 21).
  The smoothness characterization is Lemma 2; the chain construction and path length formula
  are Proposition 7 and Corollary 6, respectively.
* K. Archer, A. C. Bishop, A. Diaz-Lopez, L. D. García Puente, D. Glass, and J. Louwsma,
  *Arithmetical structures on bidents*, Discrete Mathematics **343**, no. 7 (2020),
  Article 111850, Lemma 2.1, credited for the path monotonicity argument in Lemma 1 above.
* The Lean proof of Lemma 1 reuses `IsSmoothCoconut.path_equation`,
  `IsSmoothCoconut.levelSum_path`, and the growth induction in `IsSmoothCoconut.levelSum_lt_succ`
  from `MathlibExt.Combinatorics.ArithmeticalStructureCoconutTree`.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Arithmetical structure.** An arithmetical structure on a graph $G$ with vertex set $V$ is a
pair of labelings $d, r : V \to \mathbb{N}$ such that $d(v) > 0$ and $r(v) > 0$ for every vertex
$v$, $d(v)\, r(v) = \sum_{w \sim v} r(w)$ for every vertex $v$, where the sum runs over the
neighbours $w$ of $v$, and the only natural number dividing every $r(v)$ is $1$. For a finite graph
with adjacency matrix $A$ the middle condition reads $(\operatorname{diag}(d) - A)\, r = 0$.

The neighbour sum is taken to be $0$ when $v$ has infinitely many neighbours, so no arithmetical
structure exists on a graph with a vertex of infinite degree.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Definition 2.1
(arXiv numbering). -/
public def IsArithmeticalStructure {V : Type*} (G : SimpleGraph V) (d r : V → ℕ) : Prop :=
  (∀ v, 0 < d v) ∧ (∀ v, 0 < r v) ∧
    (∀ v, d v * r v = ∑ᶠ w ∈ {w | G.Adj v w}, r w) ∧
    ∀ g : ℕ, (∀ v, g ∣ r v) → g = 1

open scoped Classical in
private theorem finsum_neighbors_eq_sum {V : Type*} [Fintype V] (G : SimpleGraph V)
    (r : V → ℕ) (v : V) :
    (∑ᶠ w ∈ {w | G.Adj v w}, r w) = ∑ w, if G.Adj v w then r w else 0 := by
  rw [finsum_mem_def, finsum_eq_sum_of_fintype]
  simp only [Set.indicator_apply, Set.mem_ofPred_eq]

open scoped Classical in
/-- **Arithmetical structures on finite vertex types.** A pair of labelings on a graph with a
finite vertex type is an arithmetical structure if and only if the labels are positive, the
product at each vertex equals the finite sum of labels over its neighbors, and the only
common divisor of the `r`-labels is `1`. -/
public theorem isArithmeticalStructure_iff_fintype {V : Type*} [Fintype V] {G : SimpleGraph V}
    {d r : V → ℕ} :
    IsArithmeticalStructure G d r ↔ (∀ v, 0 < d v) ∧ (∀ v, 0 < r v) ∧
      (∀ v, d v * r v = ∑ w, if G.Adj v w then r w else 0) ∧
      ∀ g : ℕ, (∀ v, g ∣ r v) → g = 1 := by
  simp only [IsArithmeticalStructure, finsum_neighbors_eq_sum]

/-- **The all-ones structure on a single edge.** On the graph with two vertices joined by an edge,
the labelings $d = (1, 1)$ and $r = (1, 1)$ form an arithmetical structure.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Definition 2.1
(arXiv numbering). -/
public theorem isArithmeticalStructure_top_fin_two :
    IsArithmeticalStructure (⊤ : SimpleGraph (Fin 2)) 1 1 := by
  refine ⟨fun _ => one_pos, fun _ => one_pos, fun v => ?_, fun g hg => Nat.dvd_one.mp (hg 0)⟩
  rcases (show v = 0 ∨ v = 1 by fin_cases v <;> simp) with rfl | rfl
  · have : {w : Fin 2 | (⊤ : SimpleGraph (Fin 2)).Adj 0 w} = {1} := by
      ext w; fin_cases w <;> simp
    rw [this, finsum_mem_singleton]
    rfl
  · have : {w : Fin 2 | (⊤ : SimpleGraph (Fin 2)).Adj 1 w} = {0} := by
      ext w; fin_cases w <;> simp
    rw [this, finsum_mem_singleton]
    rfl

/-- **Coconut tree.** For natural numbers $p$ and $s$, the coconut tree $\mathrm{CT}(p, s)$ is the
graph whose vertices are the path vertices $v_1, \dots, v_p$ and the leaves
$v_{\ell_1}, \dots, v_{\ell_s}$, in which $v_i$ and $v_{i+1}$ are adjacent for $1 \le i < p$, every
leaf is adjacent to $v_p$, and there are no other edges. For $p = 0$ it consists of $s$ isolated
vertices.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Definition 2.2
(arXiv numbering). -/
public def coconutTree (p s : ℕ) : SimpleGraph (Fin p ⊕ Fin s) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | .inl i, .inl j => i.val + 1 = j.val
    | .inl i, .inr _ => i.val + 1 = p
    | .inr _, _ => False

/-- **Adjacent path vertices of a coconut tree.** Let the coconut tree $CT(p, s)$ have path
vertices $v_1, \dots, v_p$. Two path vertices $v_a$ and $v_b$ are adjacent if and only if
$|a - b| = 1$.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Definition 2.2
(arXiv numbering). -/
public theorem coconutTree_adj_inl_inl {p s : ℕ} (i j : Fin p) :
    (coconutTree p s).Adj (.inl i) (.inl j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val := by
  simp only [coconutTree, SimpleGraph.fromRel_adj, ne_eq, Sum.inl.injEq]
  constructor
  · rintro ⟨-, h⟩
    exact h
  · intro h
    refine ⟨fun hij => ?_, h⟩
    subst hij
    omega

/-- **Adjacency of leaves and path vertices in a coconut tree.** Let the coconut tree
$CT(p, s)$ have path vertices $v_1, \dots, v_p$, with central vertex $v_p$. A leaf of $CT(p, s)$
is adjacent to a path vertex $v_k$ if and only if $k = p$.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Definition 2.2
(arXiv numbering). -/
public theorem coconutTree_adj_inl_inr {p s : ℕ} (i : Fin p) (j : Fin s) :
    (coconutTree p s).Adj (.inl i) (.inr j) ↔ i.val + 1 = p := by
  simp [coconutTree, SimpleGraph.fromRel_adj]

/-- **Leaves of a coconut tree are pairwise nonadjacent.** No leaf of the coconut tree $CT(p, s)$
is adjacent to a leaf.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Definition 2.2
(arXiv numbering). -/
public theorem coconutTree_not_adj_inr_inr {p s : ℕ} (j j' : Fin s) :
    ¬(coconutTree p s).Adj (.inr j) (.inr j') := by
  simp [coconutTree, SimpleGraph.fromRel_adj]

/-- **Smooth arithmetical structure on a coconut tree.** Let $CT(p, s)$ be the coconut tree with
path vertices $v_1, \dots, v_p$ and leaves $\ell_1, \dots, \ell_s$ adjacent to $v_p$. An
arithmetical structure $(d, r)$ on $CT(p, s)$ is smooth if $d(v_i) \ge 2$ for $1 \le i \le p - 1$
and $d(\ell_j) \ge 2$ for $1 \le j \le s$; there is no condition on $d(v_p)$.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Definition 2.3
(arXiv numbering). -/
public def IsSmoothCoconut (p s : ℕ) (d r : Fin p ⊕ Fin s → ℕ) : Prop :=
  IsArithmeticalStructure (coconutTree p s) d r ∧
    (∀ i : Fin p, i.val + 1 < p → 2 ≤ d (.inl i)) ∧ ∀ j, 2 ≤ d (.inr j)

/-- **Leaves of a smooth coconut structure have label at least 2.** If $(d, r)$ is a smooth
arithmetical structure on the coconut tree $\mathrm{CT}(p, s)$, then $d_{\ell_j} \ge 2$ for every
leaf $\ell_j$, $1 \le j \le s$.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Definition 2.3
(arXiv numbering). -/
public theorem IsSmoothCoconut.two_le_leaf {p s : ℕ} {d r : Fin p ⊕ Fin s → ℕ}
    (h : IsSmoothCoconut p s d r) (j : Fin s) : 2 ≤ d (.inr j) :=
  h.2.2 j

namespace coconutTree

/-- The vertices of `coconutTree p s` at level `k`: the path vertex `i` is at level `i + 1`,
and every leaf is at level `p + 1`. -/
def level (p s k : ℕ) : Set (Fin p ⊕ Fin s) :=
  {v | Sum.elim (fun i : Fin p => i.val + 1) (fun _ : Fin s => p + 1) v = k}

/-- The sum of a vertex labelling `r` over the vertices at level `k`. -/
noncomputable def levelSum {p s : ℕ} (r : Fin p ⊕ Fin s → ℕ) (k : ℕ) : ℕ :=
  ∑ᶠ w ∈ level p s k, r w

/-- Level `i + 1` holds only the path vertex `i`. -/
theorem levelSum_path {p s : ℕ} (r : Fin p ⊕ Fin s → ℕ) (i : Fin p) :
    levelSum r (i.val + 1) = r (.inl i) := by
  have heq : level p s (i.val + 1) = {Sum.inl i} := by
    ext (j | j)
    · simp [level, Fin.ext_iff]
    · simp [level, Nat.ne_of_gt i.isLt]
  rw [levelSum, heq, finsum_mem_singleton]

/-- Level `p + 1` holds exactly the leaves. -/
theorem levelSum_leaves {p s : ℕ} (r : Fin p ⊕ Fin s → ℕ) :
    levelSum r (p + 1) = ∑ j, r (.inr j) := by
  have heq : level p s (p + 1) = Set.range Sum.inr := by
    ext (i | j)
    · simp [level, Nat.ne_of_lt i.isLt]
    · simp [level]
  rw [levelSum, heq, finsum_mem_range Sum.inr_injective, finsum_eq_sum_of_fintype]

/-- No vertex is at level `0`. -/
theorem levelSum_zero {p s : ℕ} (r : Fin p ⊕ Fin s → ℕ) : levelSum r 0 = 0 := by
  have hempty : level p s 0 = ∅ := by
    ext (i | j) <;> simp [level]
  rw [levelSum, hempty, finsum_mem_empty]

/-- The neighbours of the path vertex `i` are the vertices at levels `i` and `i + 2`. -/
theorem finsum_adj_inl {p s : ℕ} (r : Fin p ⊕ Fin s → ℕ) (i : Fin p) :
    (∑ᶠ w ∈ {w | (coconutTree p s).Adj (.inl i) w}, r w) =
      levelSum r i.val + levelSum r (i.val + 2) := by
  have hadj : {w | (coconutTree p s).Adj (.inl i) w} =
      level p s i.val ∪ level p s (i.val + 2) := by
    ext (j | j)
    · simp [level, coconutTree_adj_inl_inl]
      omega
    · simp [level, coconutTree_adj_inl_inr]
      omega
  have hdisj : Disjoint (level p s i.val) (level p s (i.val + 2)) := by
    rw [Set.disjoint_left]
    intro w hw hw'
    simp only [level, Set.mem_ofPred_eq] at hw hw'
    omega
  rw [hadj]
  exact finsum_mem_union hdisj (Set.toFinite _) (Set.toFinite _)

end coconutTree

namespace IsSmoothCoconut

open coconutTree

private theorem path_equation {p s : ℕ} {d r : Fin p ⊕ Fin s → ℕ}
    (h : IsArithmeticalStructure (coconutTree p s) d r) (i : Fin p) :
    d (.inl i) * levelSum r (i.val + 1) = levelSum r i.val + levelSum r (i.val + 2) := by
  rw [levelSum_path, h.2.2.1 (.inl i), finsum_adj_inl]

-- The nonterminal d-label bounds force growth from level 0 up to the central vertex.
private theorem levelSum_lt_succ {p s : ℕ} {d r : Fin p ⊕ Fin s → ℕ}
    (h : IsArithmeticalStructure (coconutTree p s) d r)
    (hd : ∀ i : Fin p, i.val + 1 < p → 2 ≤ d (.inl i)) (k : ℕ) (hk : k < p) :
    levelSum r k < levelSum r (k + 1) := by
  induction k with
  | zero =>
    rw [levelSum_zero]
    exact (h.2.1 _).trans_eq (levelSum_path r (⟨0, hk⟩ : Fin p)).symm
  | succ k ih =>
    let i : Fin p := ⟨k, by omega⟩
    have heq := path_equation h i
    have hbound := Nat.mul_le_mul_right (levelSum r (k + 1)) (hd i hk)
    have hlt := ih (by omega)
    change d (.inl i) * levelSum r (k + 1) = levelSum r k + levelSum r (k + 2) at heq
    change levelSum r (k + 1) < levelSum r (k + 2)
    omega

/-- For a smooth arithmetical structure $(d, r)$ on $CT(n + 1, s)$ with central vertex $v_{n+1}$
and leaves $\ell_1, \dots, \ell_s$, we have $d(v_{n+1}) r(v_{n+1}) = q + \sum_j r(\ell_j)$ for some
$q < r(v_{n+1})$. -/
private theorem center_equation {n s : ℕ} {d r : Fin (n + 1) ⊕ Fin s → ℕ}
    (h : IsSmoothCoconut (n + 1) s d r) :
    ∃ q < r (.inl (Fin.last n)),
      d (.inl (Fin.last n)) * r (.inl (Fin.last n)) = q + ∑ j, r (.inr j) := by
  have hc : levelSum r (n + 1) = r (.inl (Fin.last n)) := levelSum_path r (Fin.last n)
  refine ⟨levelSum r n, hc ▸ levelSum_lt_succ h.1 h.2.1 n (Nat.lt_succ_self n), ?_⟩
  simpa only [Fin.val_last, hc, levelSum_leaves] using path_equation h.1 (Fin.last n)

-- The centre's equation forces a positive leaf sum, even for a one-vertex path.
private theorem leafSum_pos {n s : ℕ} {d r : Fin (n + 1) ⊕ Fin s → ℕ}
    (h : IsSmoothCoconut (n + 1) s d r) : 0 < ∑ j, r (.inr j) := by
  obtain ⟨q, hq, heq⟩ := center_equation h
  have hbound := Nat.mul_le_mul_right (r (.inl (Fin.last n))) (h.1.1 (.inl (Fin.last n)))
  omega

private theorem sum_neighbors_leaf {p s : ℕ} (r : Fin p ⊕ Fin s → ℕ) (hp : 0 < p) (j : Fin s) :
    (∑ᶠ w ∈ {w | (coconutTree p s).Adj (.inr j) w}, r w) = r (.inl ⟨p - 1, by omega⟩) := by
  have hadj : {w | (coconutTree p s).Adj (.inr j) w} = {Sum.inl ⟨p - 1, by omega⟩} := by
    ext (k | k)
    · rw [Set.mem_ofPred_eq, SimpleGraph.adj_comm, coconutTree_adj_inl_inr]
      simp only [Set.mem_singleton_iff, Sum.inl.injEq, Fin.ext_iff]
      omega
    · simp [coconutTree_not_adj_inr_inr]
  rw [hadj, finsum_mem_singleton]

private theorem leaf_equation {n s : ℕ} {d r : Fin (n + 1) ⊕ Fin s → ℕ}
    (h : IsArithmeticalStructure (coconutTree (n + 1) s) d r) (j : Fin s) :
    d (.inr j) * r (.inr j) = r (.inl (Fin.last n)) := by
  rw [h.2.2.1 (.inr j), sum_neighbors_leaf r (Nat.succ_pos n)]
  rfl

end IsSmoothCoconut

/-- **Monotonicity criteria for arithmetical structures on coconut trees.** Let $(d, r)$ be an
arithmetical structure on the coconut tree $CT(p, s)$ with path vertices $v_1, \dots, v_p$, and
write $d_k = d(v_k)$ and $r_k = r(v_k)$. The following are equivalent: (1) $d_k \ge 2$ for
$1 \le k \le p - 1$; (2) $0 < r_2 - r_1 \le r_3 - r_2 \le \cdots \le r_p - r_{p-1}$; (3)
$r_1 < r_2 < \cdots < r_p$.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Lemma 1
(`integers-2025-A82-lem-1`). -/
public theorem IsArithmeticalStructure.coconut_tfae {p s : ℕ}
    {d r : Fin p ⊕ Fin s → ℕ} (h : IsArithmeticalStructure (coconutTree p s) d r) :
    [∀ i : Fin p, i.val + 1 < p → 2 ≤ d (.inl i),
      (∀ hp : 1 < p, r (.inl ⟨0, by omega⟩) < r (.inl ⟨1, hp⟩)) ∧
        ∀ (i : ℕ) (hi : i + 2 < p),
          (r (.inl ⟨i + 1, by omega⟩) : ℤ) - r (.inl ⟨i, by omega⟩)
            ≤ (r (.inl ⟨i + 2, hi⟩) : ℤ) - r (.inl ⟨i + 1, by omega⟩),
      StrictMono fun i : Fin p => r (.inl i)].TFAE := by
  open IsSmoothCoconut coconutTree in
  tfae_have 1 → 2 := by
    intro hd
    constructor
    · intro hp
      rw [← levelSum_path r (⟨0, by omega⟩ : Fin p), ← levelSum_path r (⟨1, hp⟩ : Fin p)]
      exact levelSum_lt_succ h hd 1 hp
    · intro i hi
      let j : Fin p := ⟨i + 1, by omega⟩
      have heq := path_equation h j
      change d (.inl j) * levelSum r (i + 2) = levelSum r (i + 1) + levelSum r (i + 3) at heq
      have hmul := Nat.mul_le_mul_right (levelSum r (i + 2)) (hd j hi)
      rw [← levelSum_path r (⟨i, by omega⟩ : Fin p), ← levelSum_path r j,
        ← levelSum_path r (⟨i + 2, hi⟩ : Fin p)]
      change (levelSum r (i + 2) : ℤ) - levelSum r (i + 1) ≤
        (levelSum r (i + 3) : ℤ) - levelSum r (i + 2)
      omega
  tfae_have 2 → 3 := by
    rintro ⟨hfirst, hstep⟩
    cases p with
    | zero =>
      intro i
      exact Fin.elim0 i
    | succ n =>
      apply Fin.strictMono_iff_lt_succ.mpr
      have hadj (i : ℕ) (hi : i + 1 < n + 1) :
          r (.inl ⟨i, by omega⟩) < r (.inl ⟨i + 1, hi⟩) := by
        induction i with
        | zero => exact hfirst hi
        | succ i ih =>
          have hprev := ih (by omega)
          have hdiff := hstep i hi
          change r (.inl ⟨i + 1, by omega⟩) < r (.inl ⟨i + 2, hi⟩)
          omega
      intro i
      exact hadj i.val (by omega)
  open IsSmoothCoconut coconutTree in
  tfae_have 3 → 1 := by
    intro hm i hi
    let j : Fin p := ⟨i.val + 1, hi⟩
    have hlt : r (.inl i) < r (.inl j) := hm (show i < j from Nat.lt_succ_self i.val)
    have heq := path_equation h i
    rw [levelSum_path r i, show levelSum r (i.val + 2) = r (.inl j) from levelSum_path r j] at heq
    have hmul : 1 * r (.inl i) < d (.inl i) * r (.inl i) := by omega
    exact (Nat.mul_lt_mul_right (h.2.1 _)).mp hmul
  tfae_finish

/-- **Characterization of smooth coconut structures.** Let $p \ge 1$ and let $(d, r)$ be an
arithmetical structure on the coconut tree $CT(p, s)$ with path vertices $v_1, \dots, v_p$ and
leaves $\ell_1, \dots, \ell_s$ adjacent to $v_p$. Then $(d, r)$ is smooth if and only if
$r(\ell_j) < r(v_p)$ for every $j$ and $r(v_1) < r(v_2) < \dots < r(v_p)$.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Lemma 2
(`integers-2025-A82-lem-2`). -/
public theorem IsArithmeticalStructure.isSmoothCoconut_iff {p s : ℕ}
    {d r : Fin p ⊕ Fin s → ℕ} (hp : 0 < p)
    (h : IsArithmeticalStructure (coconutTree p s) d r) :
    IsSmoothCoconut p s d r ↔
      (∀ j, r (.inr j) < r (.inl ⟨p - 1, by omega⟩)) ∧ StrictMono fun i : Fin p => r (.inl i) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  change IsSmoothCoconut (n + 1) s d r ↔
    (∀ j, r (.inr j) < r (.inl (Fin.last n))) ∧ StrictMono fun i : Fin (n + 1) => r (.inl i)
  have hleaf (j : Fin s) : 2 ≤ d (.inr j) ↔ r (.inr j) < r (.inl (Fin.last n)) := by
    rw [← IsSmoothCoconut.leaf_equation h j]
    have hpos := h.2.1 (.inr j)
    constructor
    · intro hd
      have hmul := Nat.mul_le_mul_right (r (.inr j)) hd
      omega
    · intro hr
      by_contra! hd
      have hmul := Nat.mul_le_mul_right (r (.inr j)) (show d (.inr j) ≤ 1 by omega)
      rw [one_mul] at hmul
      omega
  have hpath := h.coconut_tfae.out 1 3
  constructor
  · intro hs
    exact ⟨fun j => (hleaf j).mp (hs.2.2 j), hpath.mp hs.2.1⟩
  · rintro ⟨hl, hm⟩
    exact ⟨h, hpath.mpr hm, fun j => (hleaf j).mpr (hl j)⟩

open coconutTree in
/-- **The leaf labels of a smooth arithmetical structure on a coconut tree are coprime.** Let
$(d, r)$ be a smooth arithmetical structure on the coconut tree $\mathrm{CT}(p, s)$ with leaves
$v_{\ell_1}, \dots, v_{\ell_s}$. If a natural number $g$ divides $r(v_{\ell_j})$ for every
$j = 1, \dots, s$, then $g = 1$.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Lemma 3
(`integers-2025-A82-lem-3`). -/
public theorem IsSmoothCoconut.eq_one_of_dvd_leaves {p s : ℕ}
    {d r : Fin p ⊕ Fin s → ℕ} (h : IsSmoothCoconut p s d r) {g : ℕ}
    (hg : ∀ j, g ∣ r (.inr j)) : g = 1 := by
  apply h.1.2.2.2 g
  rintro (i | j)
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_zero_of_lt i.isLt)
    obtain ⟨j, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (leafSum_pos h).ne'
    have hleaf := leaf_equation h.1 j
    have hpair (k : ℕ) (hk : k ≤ n + 1) :
        g ∣ levelSum r k ∧ g ∣ levelSum r (k + 1) := by
      induction hk using Nat.decreasingInduction with
      | self =>
        rw [show levelSum r (n + 1) = _ from levelSum_path r (Fin.last n), ← hleaf,
          levelSum_leaves]
        exact ⟨dvd_mul_of_dvd_right (hg j) _, Finset.dvd_sum fun l _ => hg l⟩
      | of_succ k hk ih =>
        have heq := path_equation h.1 (⟨k, hk⟩ : Fin (n + 1))
        have hdvd := dvd_mul_of_dvd_right ih.1 (d (.inl ⟨k, hk⟩))
        rw [heq] at hdvd
        exact ⟨(Nat.dvd_add_iff_left ih.2).2 hdvd, ih.1⟩
    rw [← levelSum_path r i]
    exact (hpair i.val i.isLt.le).2
  · exact hg j

/-- **Smooth coconut structures with central label above one.** Let $p \ge 1$ and let $(d, r)$ be
a smooth arithmetical structure on the coconut tree $\mathrm{CT}(p, s)$, with central vertex $v_p$
and leaves $\ell_1, \ldots, \ell_s$. Then $d_{v_p} > 1$ if and only if
$r_{v_p} < \sum_{j=1}^{s} r_{\ell_j}$.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Proposition 8
(`integers-2025-A82-prop-8`). -/
public theorem IsSmoothCoconut.one_lt_center_iff {p s : ℕ} (hp : 0 < p)
    {d r : Fin p ⊕ Fin s → ℕ} (h : IsSmoothCoconut p s d r) :
    1 < d (.inl ⟨p - 1, by omega⟩) ↔ r (.inl ⟨p - 1, by omega⟩) < ∑ j, r (.inr j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  let c : Fin (n + 1) ⊕ Fin s := .inl (Fin.last n)
  change 1 < d c ↔ r c < ∑ j, r (.inr j)
  obtain ⟨q, hprev, heq⟩ : ∃ q < r c, d c * r c = q + ∑ j, r (.inr j) := center_equation h
  constructor
  · intro hd
    have hmul := Nat.mul_le_mul_right (r c) (show 2 ≤ d c from hd)
    omega
  · intro hsum
    have hmul : 1 * r c < d c * r c := by omega
    exact (Nat.mul_lt_mul_right (h.1.2.1 c)).mp hmul

/-- **Smooth structures on coconut trees with two leaves.** Let $p \ge 1$ and let $(d, r)$ be a
smooth arithmetical structure on the coconut tree $CT(p, 2)$, whose path is
$v_1, \dots, v_p$ and whose two leaves are attached to the central vertex $v_p$. Then
$d(v_p) \le 1$.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Corollary 7
(`integers-2025-A82-cor-7`). -/
public theorem IsSmoothCoconut.center_le_one_of_two {p : ℕ} (hp : 0 < p)
    {d r : Fin p ⊕ Fin 2 → ℕ} (h : IsSmoothCoconut p 2 d r) :
    d (.inl ⟨p - 1, by omega⟩) ≤ 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp)
  let c : Fin (n + 1) ⊕ Fin 2 := .inl (Fin.last n)
  change d c ≤ 1
  have hleaf (j : Fin 2) : 2 * r (.inr j) ≤ r c := calc
    _ ≤ d (.inr j) * r (.inr j) := Nat.mul_le_mul_right _ (h.two_le_leaf j)
    _ = r c := leaf_equation h.1 j
  have hsum : (∑ j, r (.inr j)) ≤ r c := by
    rw [Fin.sum_univ_two]
    have h₀ := hleaf 0
    have h₁ := hleaf 1
    omega
  obtain ⟨q, hprev, heq⟩ : ∃ q < r c, d c * r c = q + ∑ j, r (.inr j) := center_equation h
  have hmul : d c * r c < 2 * r c := by omega
  exact Nat.le_of_lt_succ ((Nat.mul_lt_mul_right (h.1.2.1 c)).mp hmul)

-- The unique representative of `-x` modulo `y` in `[0, y)` when `y` is positive.
private def negativeRemainder (x y : ℕ) : ℕ := (y - x % y) % y

private theorem dvd_add_negativeRemainder (x : ℕ) {y : ℕ} (hy : 0 < y) :
    y ∣ x + negativeRemainder x y := by
  rw [Nat.dvd_iff_mod_eq_zero, negativeRemainder, Nat.add_mod_mod,
    ← Nat.mod_add_mod, Nat.add_sub_of_le (Nat.mod_lt x hy).le, Nat.mod_self]

private theorem eq_negativeRemainder_of_dvd_add {x y z : ℕ} (hz : z < y) (hd : y ∣ x + z) :
    z = negativeRemainder x y := by
  have hm : x + z ≡ x + negativeRemainder x y [MOD y] :=
    (Nat.modEq_zero_iff_dvd.mpr hd).trans (Nat.modEq_zero_iff_dvd.mpr
      (dvd_add_negativeRemainder x (Nat.zero_lt_of_lt hz))).symm
  have hz' : negativeRemainder x y < y := Nat.mod_lt _ (Nat.zero_lt_of_lt hz)
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt hz, Nat.mod_eq_of_lt hz'] using hm.add_left_cancel' x

-- The chain starts at the leaf sum, then the centre, and is padded with zeros.
private def coconutChain : ℕ → ℕ → ℕ → ℕ
  | x, _, 0 => x
  | _, y, 1 => y
  | x, y, k + 2 => coconutChain y (negativeRemainder x y) (k + 1)

private theorem coconutChain_shift (x y k : ℕ) :
    coconutChain x y (k + 1) = coconutChain y (negativeRemainder x y) k := by
  cases k <;> rfl

private theorem coconutChain_step (x y k : ℕ) :
    coconutChain x y (k + 2) =
      negativeRemainder (coconutChain x y k) (coconutChain x y (k + 1)) := by
  induction k generalizing x y with
  | zero => rfl
  | succ k ih =>
    rw [coconutChain_shift x y (k + 2), coconutChain_shift x y k,
      coconutChain_shift x y (k + 1)]
    exact ih _ _

private theorem coconutChain_pos_iff (x y k : ℕ) :
    0 < coconutChain x y (k + 1) ↔ k + 1 < euclideanChainLength x y := by
  induction k generalizing x y with
  | zero =>
    change 0 < y ↔ 1 < euclideanChainLength x y
    by_cases hy : y = 0
    · simp [hy, euclideanChainLength_zero]
    · rw [euclideanChainLength_of_ne_zero x hy]
      have hpos : 0 < euclideanChainLength y (negativeRemainder x y) := by
        by_cases hr : negativeRemainder x y = 0
        · simp [hr, euclideanChainLength_zero]
        · rw [euclideanChainLength_of_ne_zero y hr]
          omega
      refine iff_of_true (Nat.pos_of_ne_zero hy) ?_
      change 1 < 1 + euclideanChainLength y (negativeRemainder x y)
      omega
  | succ k ih =>
    rw [coconutChain_shift x y (k + 1), ih]
    by_cases hy : y = 0
    · simp [hy, negativeRemainder, euclideanChainLength_zero]
    · rw [euclideanChainLength_of_ne_zero x hy]
      change k + 1 < euclideanChainLength y (negativeRemainder x y) ↔
        k + 1 + 1 < 1 + euclideanChainLength y (negativeRemainder x y)
      omega

-- The chain determines a smooth labeling when read from the centre back to the end of the path.
open IsSmoothCoconut coconutTree in
private theorem reverse_levelSum_eq_coconutChain {p s : ℕ} (hp : 0 < p)
    {d r : Fin p ⊕ Fin s → ℕ} (h : IsSmoothCoconut p s d r) (k : ℕ) :
    levelSum r (p + 1 - k) =
      coconutChain (∑ j, r (.inr j)) (r (.inl ⟨p - 1, by omega⟩)) k := by
  induction k using Nat.twoStepInduction with
  | zero => exact levelSum_leaves r
  | one =>
    change levelSum r (p + 1 - 1) = r (.inl ⟨p - 1, by omega⟩)
    simpa only [Nat.add_sub_cancel, show p - 1 + 1 = p by omega] using
      levelSum_path r ⟨p - 1, by omega⟩
  | more k ih₀ ih₁ =>
    rw [coconutChain_step, ← ih₀, ← ih₁]
    by_cases hk : k < p
    · let i : Fin p := ⟨p - (k + 1), by omega⟩
      have h₀ : p + 1 - (k + 2) = i.val := by dsimp [i]; omega
      have h₁ : p + 1 - (k + 1) = i.val + 1 := by dsimp [i]; omega
      have h₂ : p + 1 - k = i.val + 2 := by dsimp [i]; omega
      rw [h₀, h₁, h₂]
      apply eq_negativeRemainder_of_dvd_add (levelSum_lt_succ h.1 h.2.1 i i.isLt)
      rw [Nat.add_comm (levelSum r (i.val + 2)), ← path_equation h.1 i]
      exact dvd_mul_left _ _
    · rw [show p + 1 - (k + 2) = 0 by omega, show p + 1 - (k + 1) = 0 by omega,
        levelSum_zero]
      simp [negativeRemainder]

-- The last path vertex in the reversed chain is positive, and the next entry is zero.
open IsSmoothCoconut coconutTree in
/-- **Path length of a smooth arithmetical structure on a coconut tree.** Let $F$ be the
Euclidean chain function, let $p \ge 1$, and let $(d, r)$ be a smooth arithmetical structure on
the coconut tree $\mathrm{CT}(p, s)$, with path vertices $v_1, \dots, v_p$ and leaves
$v_{\ell_1}, \dots, v_{\ell_s}$. Then $p = F(r(v_{\ell_1}) + \dots + r(v_{\ell_s}), r(v_p)) - 1$.

The source states this for the smooth arithmetical structure that Proposition 7 constructs from
labels $a_1, \dots, a_s$ and $c$; every smooth arithmetical structure is the one constructed from
its own labels $a_j = r(v_{\ell_j})$ and $c = r(v_p)$.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Corollary 6
(`integers-2025-A82-cor-6`). -/
public theorem IsSmoothCoconut.eq_euclideanChainLength_sub_one {p s : ℕ}
    (hp : 0 < p) {d r : Fin p ⊕ Fin s → ℕ} (h : IsSmoothCoconut p s d r) :
    p = euclideanChainLength (∑ j, r (.inr j)) (r (.inl ⟨p - 1, by omega⟩)) - 1 := by
  let x := ∑ j, r (.inr j)
  let y := r (.inl ⟨p - 1, by omega⟩)
  have hpos : 0 < coconutChain x y ((p - 1) + 1) := by
    have h₀ : levelSum r 1 = r (.inl ⟨0, hp⟩) := levelSum_path r ⟨0, hp⟩
    rw [show (p - 1) + 1 = p by omega, ← reverse_levelSum_eq_coconutChain hp h p,
      show p + 1 - p = 1 by omega, h₀]
    exact h.1.2.1 _
  have hzero : ¬0 < coconutChain x y (p + 1) := by
    rw [← reverse_levelSum_eq_coconutChain hp h (p + 1), Nat.sub_self, levelSum_zero]
    exact Nat.lt_irrefl _
  have hlt := (coconutChain_pos_iff x y (p - 1)).1 hpos
  have hge := mt (coconutChain_pos_iff x y p).2 hzero
  change p = euclideanChainLength x y - 1
  omega

open IsSmoothCoconut coconutTree in
/-- **Smooth coconut structures with prescribed labels.** Let $s \ge 1$ and let $c$ and
$a_1, \dots, a_s$ be natural numbers with $a_i > 0$, $a_i \mid c$ and $a_i < c$ for every $i$, such
that the only natural number dividing $c$ and all of $a_1, \dots, a_s$ is $1$. Write $CT(p, s)$ for
the coconut tree with path vertices $v_1, \dots, v_p$ and leaves $\ell_1, \dots, \ell_s$ adjacent
to $v_p$. Then there is exactly one $p \ge 1$ such that $CT(p, s)$ carries a smooth arithmetical
structure $(d, r)$ with $r(\ell_i) = a_i$ for every $i$ and $r(v_p) = c$. Moreover, for every
$p \ge 1$, any two smooth arithmetical structures $(d, r)$ and $(d', r')$ on $CT(p, s)$ with
$r(\ell_i) = r'(\ell_i) = a_i$ for every $i$ and $r(v_p) = r'(v_p) = c$ are equal.

Source: Diaz-Lopez, Ha, Harris, Rogers, Koss and Smith, *Arithmetical
Structures on Coconut Trees*, INTEGERS 25 (2025), Article A82, Proposition 7
(`integers-2025-A82-prop-7`). -/
public theorem existsUnique_isSmoothCoconut {s : ℕ} (hs : 1 ≤ s) {c : ℕ}
    (a : Fin s → ℕ) (ha : ∀ i, 0 < a i) (hdvd : ∀ i, a i ∣ c) (hlt : ∀ i, a i < c)
    (hgcd : ∀ g : ℕ, g ∣ c → (∀ i, g ∣ a i) → g = 1) :
    (∃! p : ℕ, ∃ hp : 0 < p, ∃ d r : Fin p ⊕ Fin s → ℕ, IsSmoothCoconut p s d r ∧
        (∀ i, r (.inr i) = a i) ∧ r (.inl ⟨p - 1, by omega⟩) = c) ∧
      ∀ (p : ℕ) (hp : 0 < p) (d r d' r' : Fin p ⊕ Fin s → ℕ),
        IsSmoothCoconut p s d r → (∀ i, r (.inr i) = a i) →
        r (.inl ⟨p - 1, by omega⟩) = c →
        IsSmoothCoconut p s d' r' → (∀ i, r' (.inr i) = a i) →
        r' (.inl ⟨p - 1, by omega⟩) = c → d = d' ∧ r = r' := by
  classical
  let x := ∑ j, a j
  let f := coconutChain x c
  let p := euclideanChainLength x c - 1
  let j₀ : Fin s := ⟨0, hs⟩
  have hc : 0 < c := (ha j₀).trans (hlt j₀)
  have hx : 0 < x := (ha j₀).trans_le (Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ j₀))
  have hfpos (k : ℕ) : 0 < f (k + 1) ↔ k < p := by
    change 0 < coconutChain x c (k + 1) ↔ _
    rw [coconutChain_pos_iff]
    dsimp [p]
    omega
  have hp : 0 < p := (hfpos 0).1 hc
  constructor
  · refine ⟨p, ?_, ?_⟩
    · let r : Fin p ⊕ Fin s → ℕ := Sum.elim (fun i => f (p - i.val)) a
      have hrcenter : r (.inl ⟨p - 1, by omega⟩) = c := by
        change f (p - (p - 1)) = c
        rw [show p - (p - 1) = 1 by omega]
        rfl
      have hpos (k : ℕ) (hk : k ≤ p) : 0 < f k := by
        cases k with
        | zero => exact hx
        | succ k => exact (hfpos k).2 (by omega)
      have hrpos : ∀ v, 0 < r v := by
        rintro (i | j)
        · exact hpos _ (Nat.sub_le ..)
        · exact ha j
      have hlevel (k : ℕ) (hk : k ≤ p + 1) : levelSum r (p + 1 - k) = f k := by
        rcases k with _ | k
        · exact levelSum_leaves r
        by_cases hkp : k < p
        · let i : Fin p := ⟨p - (k + 1), by omega⟩
          have hidx : p + 1 - (k + 1) = i.val + 1 := by dsimp [i]; omega
          rw [hidx, levelSum_path]
          change f (p - (p - (k + 1))) = f (k + 1)
          rw [show p - (p - (k + 1)) = k + 1 by omega]
        · have he : k = p := by omega
          subst k
          rw [Nat.sub_self, levelSum_zero]
          exact (Nat.eq_zero_of_not_pos (mt (hfpos p).1 (Nat.lt_irrefl p))).symm
      let N (v : Fin p ⊕ Fin s) := ∑ᶠ w ∈ {w | (coconutTree p s).Adj v w}, r w
      have hN : ∀ v, 0 < N v ∧ r v ∣ N v := by
        rintro (i | j)
        · let k := p - (i.val + 1)
          have hk : k < p := by dsimp [k]; omega
          have h₁ : p + 1 - (k + 1) = i.val + 1 := by dsimp [k]; omega
          have h₂ : p + 1 - (k + 2) = i.val := by dsimp [k]; omega
          have h₀ : p + 1 - k = i.val + 2 := by dsimp [k]; omega
          have hlabel : r (.inl i) = f (k + 1) :=
            (levelSum_path r i).symm.trans (h₁ ▸ hlevel (k + 1) (by omega))
          have hsum : N (.inl i) = f k + f (k + 2) := calc
            _ = levelSum r i.val + levelSum r (i.val + 2) := finsum_adj_inl r i
            _ = f k + f (k + 2) := by
              rw [add_comm]
              exact congrArg₂ Nat.add (h₀ ▸ hlevel k (by omega)) (h₂ ▸ hlevel (k + 2) (by omega))
          rw [hlabel, hsum, show f (k + 2) = negativeRemainder (f k) (f (k + 1)) from
            coconutChain_step x c k]
          exact ⟨by have := hpos k hk.le; omega, dvd_add_negativeRemainder _ ((hfpos k).2 hk)⟩
        · have hsum : N (.inr j) = c := (sum_neighbors_leaf r hp j).trans hrcenter
          rw [hsum]
          exact ⟨hc, hdvd j⟩
      let d (v : Fin p ⊕ Fin s) := N v / r v
      have hd (v : Fin p ⊕ Fin s) : d v * r v = N v := Nat.div_mul_cancel (hN v).2
      have hA : IsArithmeticalStructure (coconutTree p s) d r := by
        apply isArithmeticalStructure_iff_fintype.mpr
        refine ⟨fun v => Nat.pos_of_ne_zero ?_, hrpos, ?_,
          fun g hg => hgcd g ?_ (fun j => hg (.inr j))⟩
        · intro hzero
          have he := hd v
          rw [hzero, zero_mul] at he
          exact (hN v).1.ne' he.symm
        · exact fun v => (hd v).trans (finsum_neighbors_eq_sum _ _ _)
        · rw [← hrcenter]
          exact hg _
      refine ⟨hp, d, r, (hA.isSmoothCoconut_iff hp).2 ⟨fun j => hrcenter ▸ hlt j, ?_⟩,
        fun _ => rfl, hrcenter⟩
      have hstep (k : ℕ) : f (k + 2) = negativeRemainder (f k) (f (k + 1)) :=
        coconutChain_step x c k
      have hlt_step (k : ℕ) (hk : 0 < f (k + 1)) : f (k + 2) < f (k + 1) := by
        rw [hstep]
        exact Nat.mod_lt _ hk
      have hanti : Antitone fun k => f (k + 1) := by
        apply antitone_nat_of_succ_le
        intro k
        rcases Nat.eq_zero_or_pos (f (k + 1)) with hz | hz
        · simp [hstep k, hz, negativeRemainder]
        · exact (hlt_step k hz).le
      intro i j hij
      let k := p - (j.val + 1)
      have hk : k < p := by dsimp [k]; omega
      change f (p - i.val) < f (p - j.val)
      rw [show p - j.val = k + 1 by dsimp [k]; omega]
      have hij' : i.val < j.val := hij
      have hidx : p - i.val = (p - (i.val + 1)) + 1 := by omega
      rw [hidx]
      exact (hanti (show k + 1 ≤ p - (i.val + 1) by dsimp [k]; omega)).trans_lt
        (hlt_step k ((hfpos k).2 hk))
    · rintro q ⟨hq, d, r, h, hleaf, hcenter⟩
      simpa only [hleaf, hcenter] using h.eq_euclideanChainLength_sub_one hq
  · intro q hq d r d' r' h hleaf hcenter h' hleaf' hcenter'
    have hrr' : r = r' := by
      funext v
      rcases v with i | j
      · have hR (k : ℕ) : levelSum r (q + 1 - k) = f k := by
          simpa only [hleaf, hcenter] using reverse_levelSum_eq_coconutChain hq h k
        have hR' (k : ℕ) : levelSum r' (q + 1 - k) = f k := by
          simpa only [hleaf', hcenter'] using reverse_levelSum_eq_coconutChain hq h' k
        have he := (hR (q - i.val)).trans (hR' (q - i.val)).symm
        rw [show q + 1 - (q - i.val) = i.val + 1 by have := i.isLt; omega,
          levelSum_path, levelSum_path] at he
        exact he
      · exact (hleaf j).trans (hleaf' j).symm
    subst r'
    refine ⟨funext fun v => ?_, rfl⟩
    exact Nat.eq_of_mul_eq_mul_right (h.1.2.1 v) ((h.1.2.2.1 v).trans (h'.1.2.2.1 v).symm)

end

end MetaMathlibExt
