/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.BayesianNetwork

/-!
# Expectations of products as probabilities of evidence on auxiliary binary children

Let `b : BayesNet α n` be a Bayesian network on the nodes `0, …, n - 1` with values in a finite
nonempty type `α`, with joint distribution `P`, and let `h(x) = ∏_j h_j (x_{B_j})` be a product of
nonnegative factors, the factor `h_j` depending only on the values on a set `B_j` of nodes. For
each factor pick `k_j ≥ h_j` and add a binary child `Y^j` of the nodes of `B_j` that takes the
value `true` with probability `h_j (x_{B_j}) / k_j`. Then the expectation of the product of any
subfamily of the factors is the probability that the corresponding children all take the value
`true`, times the product of their constants. It is also `N₂ / N₁` for every unnormalized
representation `g` of the extended joint distribution, where `N₁` is the sum of `g` and `N₂` the
sum of `g` times the likelihood evidence that is `k_j` on `Y^j = true` and `0` on the other values
of `Y^j`.

## Main definitions

* `BayesNet.addBinaryChildren b B p`: the network on the nodes `0, …, n + m - 1` with values in
  `α ⊕ Bool` that keeps the nodes, parents and tables of `b` (values in `α`) and adds, for each
  `j < m`, a node `n + j` with the nodes of `B j` as parents and the table `p j` on `Bool`.

## Main results

* `BayesNet.joint_addBinaryChildren_append`: at the state that gives the nodes of `b` the values
  `x` and the children the values `y`, the joint of the extended network is
  `P(x) ∏_j p_j (y_j | x_{B_j})`.
* `BayesNet.expectation_prod_eq_evidence`: for every set `S` of factors,
  `∑_x P(x) ∏_{j ∈ S} h_j (x_{B_j}) = P'(Y^j = true for all j ∈ S) ∏_{j ∈ S} k_j`, and this equals
  `N₂ / N₁` for every function `g` with `P' = g / N₁`, where `N₁ = ∑_w g w` and `N₂` is the sum of
  `g` weighted by the likelihood evidence.

## Implementation notes

`BayesNet` has one value type for all nodes, so the extended network takes values in `α ⊕ Bool`:
the nodes of `b` take values in `α` and the children in `Bool`, with probability one. The tables
of the extended network must be defined at every parent assignment; a parent value outside `α`
(which has probability zero) is read as a fixed arbitrary element of `α`. The children's tables
are given as data `p`, and the results assume `p_j (true | z) = h_j (z) / k_j` with `0 ≤ h_j ≤ k_j`;
when `k_j = 0` the quotient is `0` and `h_j = 0`, so the identities still hold.

Three further theorems are also available separately, without docstrings:
`BayesNet.joint_addBinaryChildren_eq_zero` (every state outside those of
`BayesNet.joint_addBinaryChildren_append` has probability zero), and the two parts of
`BayesNet.expectation_prod_eq_evidence`, `BayesNet.sum_joint_mul_prod_eq_sum_filter_mul_prod` and
`BayesNet.sum_joint_mul_prod_eq_div_sum`; the page theorem is their conjunction.

## References

* [T. Graversen and S. Lauritzen, *Computational aspects of DNA mixture analysis* (Section 3.1,
  Propositions 1 and 2)][graversen2013dnamixture]
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels

open Finset Convexity

variable {α : Type*} {n m : ℕ}

namespace BayesNet

/-- **Adding binary children to a Bayesian network.** Let $b$ be a Bayesian network on the nodes
$0, \dots, n - 1$ with values in a nonempty type $\alpha$. Let $B_0, \dots, B_{m-1}$ be sets of
nodes of $b$, and for each $j < m$ let $p_j$ assign to every assignment $z$ of values in $\alpha$
to the nodes of $B_j$ a finitely supported probability distribution $p_j(\cdot \mid z)$ on
$\{\mathrm{false}, \mathrm{true}\}$. The network with binary children is the Bayesian network on
the nodes $0, \dots, n + m - 1$, with values in the disjoint union of $\alpha$ and
$\{\mathrm{false}, \mathrm{true}\}$, in which each node $i < n$ has the parents of $i$ in $b$ and
the table of $i$ in $b$, with its values in $\alpha$, and each node $n + j$ with $j < m$ has the
nodes of $B_j$ as parents and the table $p_j$, with its values in
$\{\mathrm{false}, \mathrm{true}\}$. In these tables, a parent value in
$\{\mathrm{false}, \mathrm{true}\}$ is read as a fixed arbitrary element of $\alpha$.

Source: introduced here, for the extended network of [T. Graversen and S. Lauritzen,
*Computational aspects of DNA mixture analysis* (Section 3.1, (3) and
p. 5)][graversen2013dnamixture], which adds to a Bayesian network of discrete variables a binary
child $Y^B$ of the nodes of each set $B$ of a family, taking the value $1$ with probability
$h_B(x_B)/k_B$ given the values $x_B$ of those nodes, for nonnegative functions $h_B$ and
constants $k_B$ with $h_B/k_B \le 1$. -/
noncomputable def addBinaryChildren [Nonempty α] (b : BayesNet α n) (B : Fin m → Finset (Fin n))
    (p : (j : Fin m) → (B j → α) → StdSimplex ℝ Bool) : BayesNet (α ⊕ Bool) (n + m) where
  pa := Fin.addCases (motive := fun k => Finset (Fin k)) (fun i => b.pa i)
    (fun j => (B j).map (Fin.castLEEmb (Nat.le_add_right n j)))
  cpt := Fin.addCases
    (motive := fun k => (Fin.addCases (motive := fun k => Finset (Fin k)) (fun i => b.pa i)
      (fun j => (B j).map (Fin.castLEEmb (Nat.le_add_right n j))) k → α ⊕ Bool) →
        StdSimplex ℝ (α ⊕ Bool))
    (fun i z => (b.cpt i fun l => (z ⟨l.1, by simp⟩).elim id
      fun _ => Classical.arbitrary α).map Sum.inl)
    (fun j z => (p j fun l => (z ⟨Fin.castLE (Nat.le_add_right n j) l.1, by simp⟩).elim
      id fun _ => Classical.arbitrary α).map Sum.inr)

variable [Nonempty α] (b : BayesNet α n) (B : Fin m → Finset (Fin n))
  (p : (j : Fin m) → (B j → α) → StdSimplex ℝ Bool)

private theorem cpt_addBinaryChildren_castAdd (i : Fin n) (w : Fin (n + m) → α ⊕ Bool) :
    ((b.addBinaryChildren B p).cpt (Fin.castAdd m i)
      fun l => w (Fin.castLE (Fin.castAdd m i).2.le l)).weights (w (Fin.castAdd m i)) =
    ((b.cpt i fun l => (w (Fin.castAdd m (Fin.castLE i.2.le l.1))).elim id
      fun _ => Classical.arbitrary α).map Sum.inl).weights (w (Fin.castAdd m i)) := by
  simp only [addBinaryChildren, Fin.addCases_left]
  rfl

private theorem cpt_addBinaryChildren_natAdd (j : Fin m) (w : Fin (n + m) → α ⊕ Bool) :
    ((b.addBinaryChildren B p).cpt (Fin.natAdd n j)
      fun l => w (Fin.castLE (Fin.natAdd n j).2.le l)).weights (w (Fin.natAdd n j)) =
    ((p j fun l => (w (Fin.castAdd m l.1)).elim id
      fun _ => Classical.arbitrary α).map Sum.inr).weights (w (Fin.natAdd n j)) := by
  simp only [addBinaryChildren, Fin.addCases_right]
  rfl

-- The joint of the network with binary children at any state, as the product of the tables of
-- the original nodes and of the children.
private theorem joint_addBinaryChildren (w : Fin (n + m) → α ⊕ Bool) :
    (b.addBinaryChildren B p).joint w =
      (∏ i : Fin n, ((b.cpt i fun l => (w (Fin.castAdd m (Fin.castLE i.2.le l.1))).elim id
        fun _ => Classical.arbitrary α).map Sum.inl).weights (w (Fin.castAdd m i))) *
      ∏ j : Fin m, ((p j fun l => (w (Fin.castAdd m l.1)).elim id
        fun _ => Classical.arbitrary α).map Sum.inr).weights (w (Fin.natAdd n j)) := by
  rw [joint_eq_prod, Fin.prod_univ_add]
  simp only [cpt_addBinaryChildren_castAdd, cpt_addBinaryChildren_natAdd]

/-- **Joint law of a Bayesian network with binary children.** Let $b$ be a Bayesian network on
the nodes $0, \dots, n - 1$ with values in a nonempty type $\alpha$ and joint distribution $P$,
let $B_0, \dots, B_{m-1}$ be sets of nodes of $b$, and for each $j < m$ let $p_j(\cdot \mid z)$
be a finitely supported probability distribution on $\{\mathrm{false}, \mathrm{true}\}$ for
every assignment $z$ of values in $\alpha$ to the nodes of $B_j$. Let $P'$ be the joint
distribution of the network with binary children, on the nodes $0, \dots, n + m - 1$ with values
in the disjoint union of $\alpha$ and $\{\mathrm{false}, \mathrm{true}\}$, in which each node
$i < n$ keeps its parents and its table from $b$ and node $n + j$ has the nodes of $B_j$ as
parents and the table $p_j$. For every $x \in \alpha^n$ and every
$y \in \{\mathrm{false}, \mathrm{true}\}^m$, the state $w$ with $w_i = x_i$ for $i < n$ and
$w_{n+j} = y_j$ for $j < m$ has

$$P'(w) = P(x) \prod_{j < m} p_j(y_j \mid x_{B_j}),$$

where $x_{B_j}$ is the restriction of $x$ to $B_j$.

Source: [T. Graversen and S. Lauritzen, *Computational aspects of DNA mixture analysis*
(Section 3.1, (3) and p. 5)][graversen2013dnamixture], stated there for the extended network of
a Bayesian network of discrete variables, whose child of the nodes of a set $B$ takes the value
$1$ with probability $h_B(x_B)/k_B$. -/
theorem joint_addBinaryChildren_append (x : Fin n → α) (y : Fin m → Bool) :
    (b.addBinaryChildren B p).joint (Fin.append (Sum.inl ∘ x) (Sum.inr ∘ y)) =
      b.joint x * ∏ j, (p j fun l => x l).weights (y j) := by
  rw [joint_addBinaryChildren, joint_eq_prod]
  simp [Fin.append_left, Fin.append_right, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
    Finsupp.mapDomain_apply_of_injective Sum.inr_injective]

-- Every state in which an original node takes a value outside `α`, or a child a value outside
-- `Bool`, has probability zero in the network with binary children.
theorem joint_addBinaryChildren_eq_zero {w : Fin (n + m) → α ⊕ Bool}
    (hw : ∀ x y, w ≠ Fin.append (Sum.inl ∘ x) (Sum.inr ∘ y)) :
    (b.addBinaryChildren B p).joint w = 0 := by
  rw [joint_addBinaryChildren]
  by_contra h0
  obtain ⟨hX, hY⟩ := mul_ne_zero_iff.1 h0
  have hX' : ∀ i, ∃ a, w (Fin.castAdd m i) = Sum.inl a := by
    intro i
    have hi := (Finset.prod_ne_zero_iff.1 hX) i (mem_univ i)
    rcases hwi : w (Fin.castAdd m i) with a | t
    · exact ⟨a, rfl⟩
    · rw [hwi] at hi
      exact absurd (Finsupp.mapDomain_of_notMem_range _ _ (by simp)) hi
  have hY' : ∀ j, ∃ t, w (Fin.natAdd n j) = Sum.inr t := by
    intro j
    have hj := (Finset.prod_ne_zero_iff.1 hY) j (mem_univ j)
    rcases hwj : w (Fin.natAdd n j) with a | t
    · rw [hwj] at hj
      exact absurd (Finsupp.mapDomain_of_notMem_range _ _ (by simp)) hj
    · exact ⟨t, rfl⟩
  choose x hx using hX'
  choose y hy using hY'
  refine hw x y (funext fun k => ?_)
  refine Fin.addCases (fun i => ?_) (fun j => ?_) k
  · simp [Fin.append_left, hx]
  · simp [Fin.append_right, hy]

-- Proposition 1 of the source: the expectation of a product of factors is the probability that
-- the corresponding children all take the value `true`, times the product of their constants.
theorem sum_joint_mul_prod_eq_sum_filter_mul_prod [Fintype α] [DecidableEq α]
    (h : (j : Fin m) → (B j → α) → ℝ) (k : Fin m → ℝ) (hh : ∀ j z, 0 ≤ h j z)
    (hk : ∀ j z, h j z ≤ k j) (hp : ∀ j z, (p j z).weights true = h j z / k j)
    (S : Finset (Fin m)) :
    ∑ x, b.joint x * ∏ j ∈ S, h j (fun l => x l) =
      (∑ w with ∀ j ∈ S, w (Fin.natAdd n j) = Sum.inr true,
        (b.addBinaryChildren B p).joint w) * ∏ j ∈ S, k j := by
  set e : (Fin n → α) × (Fin m → Bool) → (Fin (n + m) → α ⊕ Bool) :=
    fun xy => Fin.append (Sum.inl ∘ xy.1) (Sum.inr ∘ xy.2) with he_def
  have he : Function.Injective e := by
    rintro ⟨x, y⟩ ⟨x', y'⟩ hxy
    simp only [he_def] at hxy
    refine Prod.ext (funext fun i => ?_) (funext fun j => ?_)
    · simpa [Fin.append_left] using congrFun hxy (Fin.castAdd m i)
    · simpa [Fin.append_right] using congrFun hxy (Fin.natAdd n j)
  -- The probability is a sum over the states that give the original nodes values in `α` and
  -- the children values in `Bool`.
  have h1 : (∑ w with ∀ j ∈ S, w (Fin.natAdd n j) = Sum.inr true,
      (b.addBinaryChildren B p).joint w) =
      ∑ x, b.joint x * ∏ j ∈ S, (p j fun l => x l).weights true := by
    rw [sum_filter]
    rw [← Fintype.sum_of_injective e he
      (fun xy => if ∀ j ∈ S, e xy (Fin.natAdd n j) = Sum.inr true then
        (b.addBinaryChildren B p).joint (e xy) else 0) _ ?_ (fun _ => rfl)]
    swap
    · intro w hw
      rw [joint_addBinaryChildren_eq_zero b B p fun x y hxy => hw ⟨(x, y), hxy.symm⟩, ite_self]
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    simp only [he_def, Fin.append_right, Function.comp_apply, Sum.inr.injEq,
      joint_addBinaryChildren_append]
    rw [← sum_filter, ← mul_sum]
    congr 1
    -- Summing out the children's values.
    set F : Fin m → Bool → ℝ := fun j t => if j ∈ S then
      (if t = true then (p j fun l => x l).weights t else 0) else (p j fun l => x l).weights t
      with hF
    have hprod : ∀ y : Fin m → Bool, (if ∀ j ∈ S, y j = true then
        ∏ j, (p j fun l => x l).weights (y j) else 0) = ∏ j, F j (y j) := by
      intro y
      split_ifs with hy
      · exact prod_congr rfl fun j _ => by simp only [hF]; split_ifs with hj <;> simp_all
      · push Not at hy
        obtain ⟨j, hjS, hj⟩ := hy
        exact (prod_eq_zero (mem_univ j) (by simp [hF, hjS, hj])).symm
    rw [sum_filter]
    simp_rw [hprod]
    rw [← Fintype.prod_sum F, ← Fintype.prod_ite_mem S]
    refine prod_congr rfl fun j _ => ?_
    simp only [hF]
    split_ifs with hj
    · simp
    · rw [Fintype.sum_bool, ← (p j fun l => x l).total_of_fintype, Fintype.sum_bool]
  rw [h1, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_assoc, ← prod_mul_distrib]
  congr 1
  refine prod_congr rfl fun j _ => ?_
  rw [hp]
  rcases eq_or_ne (k j) 0 with hk0 | hk0
  · have : h j (fun l => x l) = 0 := le_antisymm (hk0 ▸ hk _ _) (hh _ _)
    simp [hk0, this]
  · rw [div_mul_cancel₀ _ hk0]

-- Proposition 2 of the source: the same expectation is the ratio of the normalizing constants
-- of any unnormalized representation `g` of the extended joint distribution, after and before
-- the likelihood evidence `k_j` on `Y^j = true` (and `0` on its other values) is entered.
theorem sum_joint_mul_prod_eq_div_sum [Fintype α] [DecidableEq α]
    (h : (j : Fin m) → (B j → α) → ℝ) (k : Fin m → ℝ) (hh : ∀ j z, 0 ≤ h j z)
    (hk : ∀ j z, h j z ≤ k j) (hp : ∀ j z, (p j z).weights true = h j z / k j)
    (S : Finset (Fin m)) (g : (Fin (n + m) → α ⊕ Bool) → ℝ)
    (hg : ∀ w, (b.addBinaryChildren B p).joint w = g w / ∑ w', g w') :
    ∑ x, b.joint x * ∏ j ∈ S, h j (fun l => x l) =
      (∑ w, g w * ∏ j ∈ S, if w (Fin.natAdd n j) = Sum.inr true then k j else 0) /
        ∑ w, g w := by
  set N := ∑ w, g w with hN_def
  have hN : N ≠ 0 := by
    intro hN
    have := (b.addBinaryChildren B p).sum_joint
    simp only [hg, hN, div_zero, sum_const_zero] at this
    exact zero_ne_one this
  have hgw : ∀ w, g w = N * (b.addBinaryChildren B p).joint w := fun w => by
    rw [hg, mul_div_cancel₀ _ hN]
  simp_rw [hgw, mul_assoc, ← mul_sum]
  rw [mul_div_cancel_left₀ _ hN, sum_joint_mul_prod_eq_sum_filter_mul_prod b B p h k hh hk hp S,
    sum_filter, sum_mul]
  refine sum_congr rfl fun w _ => ?_
  rw [prod_ite_zero]
  split_ifs <;> simp

/-- **Expectations of products of factors as probabilities of evidence.** Let $b$ be a Bayesian
network on the nodes $0, \dots, n - 1$ with values in a finite nonempty type $\alpha$ and joint
distribution $P$, and let $X$ be a random assignment with law $P$. Let $B_0, \dots, B_{m-1}$ be
sets of nodes of $b$; for each $j < m$ let $h_j \ge 0$ be a real function of the assignments $z$
of values in $\alpha$ to the nodes of $B_j$, and let $k_j$ be a real number with
$h_j(z) \le k_j$ for all $z$. Let $p_j(\cdot \mid z)$ be finitely supported probability
distributions on $\{\mathrm{false}, \mathrm{true}\}$ with
$p_j(\mathrm{true} \mid z) = h_j(z) / k_j$ for all $z$, where $h_j(z)/k_j$ is read as $0$ when
$k_j = 0$. Let $P'$ be the joint distribution of the network with binary children, on the nodes
$0, \dots, n + m - 1$ with values in the disjoint union of $\alpha$ and
$\{\mathrm{false}, \mathrm{true}\}$ (false and true playing the roles of $0$ and $1$), in which
each node $i < n$ keeps its parents and its table from $b$ and node $n + j$ (the child $Y^j$) has
the nodes of $B_j$ as parents and the table $p_j$. Let $S$ be a set of indices $j < m$, and write
$x_{B_j}$ for the restriction of $x \in \alpha^n$ to $B_j$. Then:

1. The expectation of the product of the factors in $S$ is the probability that the children in
   $S$ all take the value $\mathrm{true}$, times the product of their constants:
   $\sum_{x \in \alpha^n} P(x) \prod_{j \in S} h_j(x_{B_j}) = P'(E_S) \prod_{j \in S} k_j$,
   where $P'(E_S)$ is the sum of $P'(w)$ over the states $w$ with $w_{n+j} = \mathrm{true}$ for
   every $j \in S$.
2. For every real function $g$ on the states of the network with binary children with
   $P'(w) = g(w) / N_1$ for every state $w$, where $N_1 = \sum_w g(w)$, the same expectation
   equals $N_2 / N_1$, where $N_2 = \sum_w g(w) \prod_{j \in S} \ell_j(w_{n+j})$ and the
   likelihood evidence $\ell_j$ takes the value $k_j$ at $\mathrm{true}$ and $0$ at every other
   value.

Source: [T. Graversen and S. Lauritzen, *Computational aspects of DNA mixture analysis*
(Section 3.1, Propositions 1 and 2)][graversen2013dnamixture], stated there for discrete
variables whose law is a Bayesian network, with each $k_j$ chosen so that $h_j / k_j$ takes
values in $[0, 1]$, and, in Proposition 2, for the charge of a junction tree of the extended
network, with $N_2$ the normalizing constant after the evidence is propagated. -/
theorem expectation_prod_eq_evidence [Fintype α] [DecidableEq α]
    (h : (j : Fin m) → (B j → α) → ℝ) (k : Fin m → ℝ) (hh : ∀ j z, 0 ≤ h j z)
    (hk : ∀ j z, h j z ≤ k j) (hp : ∀ j z, (p j z).weights true = h j z / k j)
    (S : Finset (Fin m)) :
    ∑ x, b.joint x * ∏ j ∈ S, h j (fun l => x l) =
        (∑ w with ∀ j ∈ S, w (Fin.natAdd n j) = Sum.inr true,
          (b.addBinaryChildren B p).joint w) * ∏ j ∈ S, k j ∧
      ∀ g : (Fin (n + m) → α ⊕ Bool) → ℝ,
        (∀ w, (b.addBinaryChildren B p).joint w = g w / ∑ w', g w') →
        ∑ x, b.joint x * ∏ j ∈ S, h j (fun l => x l) =
          (∑ w, g w * ∏ j ∈ S, if w (Fin.natAdd n j) = Sum.inr true then k j else 0) /
            ∑ w, g w :=
  ⟨sum_joint_mul_prod_eq_sum_filter_mul_prod b B p h k hh hk hp S,
    fun g hg => sum_joint_mul_prod_eq_div_sum b B p h k hh hk hp S g hg⟩

end BayesNet

end Cslib.MachineLearning.GraphicalModels
