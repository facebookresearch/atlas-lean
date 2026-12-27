/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.FelsensteinZone
public import CSLibExt.Bioinformatics.Phylogenetics.Parsimony
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import CSLibExt.Computability.Kolmogorov.Incompressible
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Root reconstruction by parsimony on the infinite binary tree

The vertices of the infinite complete binary tree rooted at $\rho$ are the finite binary words,
$\rho$ being the empty word and the children of $x$ being $x0$ and $x1$; the edge into a vertex
$z \ne \rho$ carries a weight $\theta_z \in [0, 1]$ (the setting of the source, p. 1; the
definitions below accept any real weights). Under the Cavender–Farris–Neyman model the root state
is uniform on $\{0, 1\}$ and each child copies its parent's state with probability $\theta_z$ and
is otherwise drawn uniformly; it differs from its parent with probability $(1 - \theta_z)/2$.
Given the states on a cutset $\pi$, Fitch's method computes the set of
maximum parsimony root states, and parsimony guesses the root state uniformly from that set; its
reconstruction accuracy $\mathrm{RA}^\pi$ is the probability that the guess is right. This module
defines these notions after [Roch and Wang][roch2017parsimony], reusing the binary trees `Tree`,
Felsenstein's likelihood `bruteLik`, the symmetric two-state transition `twoState` and Fitch's
method `fitch` of `CSLibExt`.

That the hypotheses of Theorem 1 of the source follow from those of its Corollary 1 is
`branching_hypotheses_of_le`: when every weight is in $[0, 1]$ and every substitution probability
is at most some $p_* < 1/8$, the infimum of the weights is positive and the weighted branching
number in condition (1) exceeds $3/2$. The reconstruction theorems are stated in
`WantedExt.Biology.Phylogenetics.ParsimonyRootReconstructionWanted`.

## Main definitions

* `IsCutset`: cutsets of the infinite binary tree.
* `cutsetTree`: the finite tree above a cutset, whose edges carry `twoState` with change
  probability $(1 - \theta_z)/2$.
* `reconstructionAccuracy`: the reconstruction accuracy $\mathrm{RA}^\pi$ of parsimony.

## Implementation notes

Words are `List Bool`, with `false` and `true` for $0$ and $1$, and an infinite path from the root
is a sequence `p : ℕ → Bool`; it visits the word `x` when `x` is its prefix of length
`x.length`. The weight of the edge into `z` is `θ z`; `θ []` is not used. The states on a cutset
are given by the set of its vertices in state $1$.

## References

* [S. Roch and K.-C. Wang, *Sufficient condition for root reconstruction by parsimony on binary
  trees with general weights*][roch2017parsimony]
-/

@[expose] public section

namespace Domains.Biology.Phylogenetics.ParsimonyRootReconstruction

open Cslib.Bioinformatics.Phylogenetics.FelsensteinPruning
open Cslib.Bioinformatics.Phylogenetics.FelsensteinZone (twoState)
open Cslib.Bioinformatics.Phylogenetics.Parsimony

/-- **Cutsets of the infinite binary tree.** The vertices of the infinite complete binary tree
rooted at $\rho$ are the finite binary words, with the empty word as $\rho$ and the words $x0$
and $x1$ as the children of $x$; an infinite path from $\rho$ is an infinite binary sequence,
and it visits a word when the word is one of its prefixes. A finite set $\pi$ of words is a
*cutset* if every infinite path from $\rho$ visits a word of $\pi$, and no proper subset of $\pi$
has this property.

Source: [S. Roch and K.-C. Wang, *Sufficient condition for root reconstruction by parsimony on
binary trees with general weights* (Definition 1, p. 2)][roch2017parsimony]. -/
def IsCutset (π : Finset (List Bool)) : Prop :=
  (∀ p : ℕ → Bool, ∃ x ∈ π, x = (List.range x.length).map p) ∧
    ∀ π' ⊆ π, (∀ p : ℕ → Bool, ∃ x ∈ π', x = (List.range x.length).map p) → π' = π

/-- **The tree above a cutset.** The finite binary tree below the word $x$ with depth budget
$n$, cut at the set of words $\pi$, for the edge weights $\theta$: $x$ is a leaf, labelled by
$x$, if $x \in \pi$ or $n = 0$; otherwise its children are the trees below $x0$ and $x1$ with
budget $n - 1$, and the edge into each child $z$ carries the symmetric two-state transition
`twoState` with change probability $(1 - \theta_z)/2$. For weights $\theta_z \in [0, 1]$ these
are the transition probabilities of the Cavender–Farris–Neyman model, under which the child
copies its parent's state with probability $\theta_z$ and is otherwise drawn uniformly from
$\{0, 1\}$.

Source: introduced here, for the tree $T^\pi$ of [S. Roch and K.-C. Wang, *Sufficient condition
for root reconstruction by parsimony on binary trees with general weights* (Definition 1 and the
Cavender–Farris model, p. 2)][roch2017parsimony], the tree obtained from the infinite binary tree
by removing the descendants of the vertices of a cutset $\pi$. -/
noncomputable def cutsetTree (θ : List Bool → ℝ) (π : Finset (List Bool)) :
    ℕ → List Bool → Tree (List Bool) Bool ℝ
  | 0, x => .leaf x
  | n + 1, x =>
    if x ∈ π then .leaf x
    else .node (twoState ((1 - θ (x ++ [false])) / 2)) (cutsetTree θ π n (x ++ [false]))
      (twoState ((1 - θ (x ++ [true])) / 2)) (cutsetTree θ π n (x ++ [true]))

/-- **Reconstruction accuracy of parsimony.** For edge weights $\theta$ and a finite set $\pi$ of
words, let $T^\pi$ be the tree below the root with depth budget the largest length of a word of
$\pi$ (`cutsetTree`), and let

$$\mathrm{RA}^\pi = \sum_{r \in \{0, 1\}} \sum_{A \subseteq \pi} \frac12 \,
L_A(r) \, \frac{\mathbf 1[r \in S_A]}{|S_A|},$$

where $A$ stands for the states of the leaves of $T^\pi$ with exactly the leaves in $A$ in
state $1$ (a leaf of $T^\pi$ outside $\pi$ is in state $0$), $L_A(r)$ (`bruteLik`) is the sum,
over the states of the internal vertices of $T^\pi$ other than the root, with the root in state
$r$ and the leaves in the states $A$, of the products of the transitions on its edges, and $S_A$
is Fitch's set of root states (`fitch`) for the leaf states $A$. As a model,
$\theta_z \in [0, 1]$ for $z \ne \rho$ and $\pi$ is a cutset: the root state $\sigma_\rho$ is
uniform on $\{0, 1\}$, the states evolve along the edges of $T^\pi$ by the
Cavender–Farris–Neyman model, $L_A(r)$ is the probability of the states $A$ on $\pi$ given
$\sigma_\rho = r$, parsimony returns the state in $S_A$ if $|S_A| = 1$ and a uniformly random
state otherwise, and the *reconstruction accuracy* $\mathrm{RA}^\pi$ is the probability that it
returns $\sigma_\rho$.

Source: [S. Roch and K.-C. Wang, *Sufficient condition for root reconstruction by parsimony on
binary trees with general weights* (the setting, p. 1; p. 2, and Definition 2,
p. 3)][roch2017parsimony], where the reconstruction accuracy is written
$\mathrm{RA}^\pi_{T, \theta}$. -/
noncomputable def reconstructionAccuracy (θ : List Bool → ℝ) (π : Finset (List Bool)) : ℝ :=
  ∑ r : Bool, ∑ A ∈ π.powerset,
    1 / 2 * bruteLik (fun x b => if b = decide (x ∈ A) then (1 : ℝ) else 0)
        (cutsetTree θ π (π.sup List.length) []) r *
      if r ∈ (fitch (fun x => decide (x ∈ A)) (cutsetTree θ π (π.sup List.length) [])).1 then
        ((fitch (fun x => decide (x ∈ A)) (cutsetTree θ π (π.sup List.length) [])).1.card : ℝ)⁻¹
      else 0

-- The symmetric two-state transition with change probability `(1 - θ) / 2` is the transition of
-- the Cavender–Farris–Neyman model on an edge of weight `θ`: the child copies its parent's state
-- with probability `θ` and is otherwise drawn uniformly.
theorem twoState_one_sub_div_two (θ : ℝ) (a b : Bool) :
    twoState ((1 - θ) / 2) a b = θ * (if a = b then 1 else 0) + (1 - θ) / 2 := by
  unfold twoState
  split_ifs <;> ring

-- A child keeps the state of its parent with probability `(1 + θ) / 2`.
theorem twoState_one_sub_div_two_self (θ : ℝ) (a : Bool) :
    twoState ((1 - θ) / 2) a a = (1 + θ) / 2 := by
  rw [twoState_one_sub_div_two]
  simp only [↓reduceIte]
  ring

/-! ### Cutsets -/

-- A word starting with `b` is a prefix of `p` exactly when `p 0 = b` and the rest of the word is
-- a prefix of the shifted sequence.
private theorem cons_eq_map_range {b : Bool} {y : List Bool} {p : ℕ → Bool} :
    (b :: y = (List.range (b :: y).length).map p) ↔
      b = p 0 ∧ y = (List.range y.length).map fun i => p (i + 1) := by
  simp [List.range_succ_eq_map, List.map_map, Function.comp_def]

-- The prefix of length `n` of `p` is a word of length `n` visited by `p`.
private theorem prefix_visits (n : ℕ) (p : ℕ → Bool) :
    (List.range n).map p = (List.range ((List.range n).map p).length).map p := by
  simp

-- A word visited by `p` is the prefix of `p` of its length.
private theorem visits_unique {x y : List Bool} {p : ℕ → Bool}
    (hx : x = (List.range x.length).map p) (hy : y = (List.range y.length).map p)
    (h : x.length = y.length) : x = y := by
  rw [hx, hy, h]

-- The words of length `n` form a cutset.
private theorem isCutset_level (n : ℕ) : IsCutset (Cslib.Kolmogorov.stringsOfLength n) := by
  refine ⟨fun p => ⟨(List.range n).map p, Cslib.Kolmogorov.mem_stringsOfLength.mpr (by simp),
    prefix_visits n p⟩, ?_⟩
  intro π' hsub hcov
  refine Finset.Subset.antisymm hsub fun x hx => ?_
  have hlen := Cslib.Kolmogorov.mem_stringsOfLength.mp hx
  obtain ⟨y, hy, hyp⟩ := hcov fun i => if h : i < x.length then x[i] else false
  have hylen : y.length = n := Cslib.Kolmogorov.mem_stringsOfLength.mp (hsub hy)
  have hx' : x = (List.range x.length).map fun i => if h : i < x.length then x[i] else false := by
    apply List.ext_getElem (by simp)
    intro i h1 h2
    simp [h1]
  rw [visits_unique hx' hyp (by rw [hlen, hylen])]
  exact hy

-- The root alone is a cutset.
private theorem isCutset_root : IsCutset {[]} := by
  refine ⟨fun p => ⟨[], Finset.mem_singleton_self _, rfl⟩, fun π' hsub hcov => ?_⟩
  obtain ⟨x, hx, -⟩ := hcov fun _ => false
  have : x = [] := Finset.mem_singleton.mp (hsub hx)
  subst this
  exact Finset.Subset.antisymm hsub (Finset.singleton_subset_iff.mpr hx)

-- **Kraft's inequality for covering sets**: if every infinite path visits a word of `π`, then
-- `∑ x ∈ π, (1/2) ^ |x| ≥ 1`.
private theorem one_le_sum_half_pow :
    ∀ (n : ℕ) (π : Finset (List Bool)), (∀ x ∈ π, x.length ≤ n) →
      (∀ p : ℕ → Bool, ∃ x ∈ π, x = (List.range x.length).map p) →
        1 ≤ ∑ x ∈ π, (1 / 2 : ℝ) ^ x.length := by
  intro n
  induction n with
  | zero =>
    intro π hlen hcov
    obtain ⟨x, hx, -⟩ := hcov fun _ => false
    have hx0 : x = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp (hlen x hx))
    subst hx0
    calc (1 : ℝ) = (1 / 2 : ℝ) ^ ([] : List Bool).length := by simp
      _ ≤ ∑ x ∈ π, (1 / 2 : ℝ) ^ x.length :=
        Finset.single_le_sum (f := fun x : List Bool => (1 / 2 : ℝ) ^ x.length)
          (fun x _ => by positivity) hx
  | succ m ih =>
    intro π hlen hcov
    by_cases hnil : [] ∈ π
    · calc (1 : ℝ) = (1 / 2 : ℝ) ^ ([] : List Bool).length := by simp
        _ ≤ ∑ x ∈ π, (1 / 2 : ℝ) ^ x.length :=
          Finset.single_le_sum (f := fun x : List Bool => (1 / 2 : ℝ) ^ x.length)
            (fun x _ => by positivity) hnil
    -- The words of `π` that start with `b`, without their first letter.
    have half : ∀ b : Bool, (1 / 2 : ℝ) ≤
        ∑ x ∈ π.filter (fun x => x.head? = some b), (1 / 2 : ℝ) ^ x.length := by
      intro b
      set πb := (π.filter fun x => x.head? = some b).image List.tail
      have hinj : Set.InjOn List.tail
          (↑(π.filter fun x => x.head? = some b) : Set (List Bool)) := by
        intro x hx y hy hxy
        simp only [Finset.mem_coe, Finset.mem_filter] at hx hy
        cases x with
        | nil => simp at hx
        | cons c x =>
          cases y with
          | nil => simp at hy
          | cons d y =>
            simp only [List.head?_cons, Option.some.injEq] at hx hy
            simp only [List.tail_cons] at hxy
            rw [hx.2, hy.2, hxy]
      have hsum : ∑ y ∈ πb, (1 / 2 : ℝ) ^ y.length =
          2 * ∑ x ∈ π.filter (fun x => x.head? = some b), (1 / 2 : ℝ) ^ x.length := by
        rw [Finset.sum_image hinj, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x hx => ?_
        simp only [Finset.mem_filter] at hx
        cases x with
        | nil => simp at hx
        | cons c x => simp [pow_succ]; ring
      have hπb : 1 ≤ ∑ y ∈ πb, (1 / 2 : ℝ) ^ y.length := by
        refine ih πb (fun y hy => ?_) fun p => ?_
        · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
          have := hlen x (Finset.mem_filter.mp hx).1
          rw [List.length_tail]
          omega
        · obtain ⟨x, hx, hxp⟩ := hcov fun i => if i = 0 then b else p (i - 1)
          cases x with
          | nil => exact absurd hx hnil
          | cons c y =>
            obtain ⟨hc, hy⟩ := cons_eq_map_range.mp hxp
            have hcb : c = b := by simpa using hc
            refine ⟨y, Finset.mem_image.mpr ⟨c :: y, Finset.mem_filter.mpr ⟨hx, by simp [hcb]⟩,
              rfl⟩, ?_⟩
            simpa using hy
      linarith
    have hsplit : ∑ x ∈ π, (1 / 2 : ℝ) ^ x.length =
        ∑ x ∈ π.filter (fun x => x.head? = some false), (1 / 2 : ℝ) ^ x.length +
          ∑ x ∈ π.filter (fun x => x.head? = some true), (1 / 2 : ℝ) ^ x.length := by
      rw [← Finset.sum_filter_add_sum_filter_not π fun x => x.head? = some false]
      congr 1
      refine Finset.sum_congr (Finset.filter_congr fun x hx => ?_) fun _ _ => rfl
      cases x with
      | nil => exact absurd hx hnil
      | cons c x => cases c <;> simp
    linarith [half false, half true]

/-! ### The hypotheses of Theorem 1 below the threshold -/

-- **Corollary 1 of the source reduces to its Theorem 1**: if every weight `θ z`, `z ≠ []`, is in
-- `[0, 1]` and every substitution probability `(1 - θ z) / 2` is at most some `p < 1/8`, then
-- the weights have a positive infimum and the weighted branching number of condition (1) of
-- Theorem 1 exceeds `3/2`; it is at least `2 (1 - 2p)`, as in Example 1 of the source.
theorem branching_hypotheses_of_le {θ : List Bool → ℝ} {p : ℝ}
    (hθ : ∀ z, z ≠ [] → θ z ∈ Set.Icc 0 1) (hp : ∀ z, z ≠ [] → (1 - θ z) / 2 ≤ p)
    (hp8 : p < 1 / 8) :
    0 < (⨅ z : {z : List Bool // z ≠ []}, θ z) ∧
      3 / 2 < sSup {κ : ℝ | 0 < κ ∧ 0 < ⨅ π : {π : Finset (List Bool) // IsCutset π},
        ∑ x ∈ π.1, ∏ i ∈ Finset.range x.length, κ⁻¹ * θ (x.take (i + 1))} := by
  have hlow : ∀ z, z ≠ [] → 1 - 2 * p ≤ θ z := fun z hz => by linarith [hp z hz]
  have hconst : ∀ (c : ℝ) (n : ℕ), c ^ n = ∏ _i ∈ Finset.range n, c := fun c n => by
    rw [Finset.prod_const, Finset.card_range]
  have hne : Nonempty {z : List Bool // z ≠ []} := ⟨⟨[false], by simp⟩⟩
  have hcut : Nonempty {π : Finset (List Bool) // IsCutset π} := ⟨⟨{[]}, isCutset_root⟩⟩
  refine ⟨lt_of_lt_of_le (by linarith) (le_ciInf fun z => hlow z.1 z.2), ?_⟩
  set S := {κ : ℝ | 0 < κ ∧ 0 < ⨅ π : {π : Finset (List Bool) // IsCutset π},
    ∑ x ∈ π.1, ∏ i ∈ Finset.range x.length, κ⁻¹ * θ (x.take (i + 1))}
  -- The prefixes `x.take (i + 1)` with `i < |x|` are not the root.
  have htake : ∀ (x : List Bool) (i : ℕ), i < x.length → x.take (i + 1) ≠ [] := by
    intro x i hi h
    have := congrArg List.length h
    simp only [List.length_take, List.length_nil] at this
    omega
  -- Each sum is nonnegative for `κ > 0`.
  have hnonneg : ∀ κ : ℝ, 0 < κ → ∀ π : Finset (List Bool),
      0 ≤ ∑ x ∈ π, ∏ i ∈ Finset.range x.length, κ⁻¹ * θ (x.take (i + 1)) := by
    intro κ hκ π
    refine Finset.sum_nonneg fun x _ => Finset.prod_nonneg fun i hi => ?_
    exact mul_nonneg (inv_nonneg.mpr hκ.le)
      (hθ _ (htake x i (Finset.mem_range.mp hi))).1
  -- The set of admissible `κ` is bounded by `2`, through the cutsets of the words of length `n`.
  have hbdd : BddAbove S := by
    refine ⟨2, fun κ ⟨hκ, hpos⟩ => ?_⟩
    by_contra h2
    replace h2 : 2 < κ := not_le.mp h2
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hpos (show 2 / κ < 1 by
      rw [div_lt_one hκ]; exact h2)
    have hle := ciInf_le (f := fun π : {π : Finset (List Bool) // IsCutset π} =>
        ∑ x ∈ π.1, ∏ i ∈ Finset.range x.length, κ⁻¹ * θ (x.take (i + 1)))
      ⟨0, by rintro _ ⟨π, rfl⟩; exact hnonneg κ hκ π.1⟩ ⟨_, isCutset_level n⟩
    have hsum : ∑ x ∈ Cslib.Kolmogorov.stringsOfLength n,
        ∏ i ∈ Finset.range x.length, κ⁻¹ * θ (x.take (i + 1)) ≤ (2 / κ) ^ n := by
      calc _ ≤ ∑ x ∈ Cslib.Kolmogorov.stringsOfLength n, κ⁻¹ ^ n := by
            refine Finset.sum_le_sum fun x hx => ?_
            rw [← Cslib.Kolmogorov.mem_stringsOfLength.mp hx, hconst κ⁻¹ x.length]
            refine Finset.prod_le_prod₀ (fun i hi => ?_) fun i hi => ?_
            · exact mul_nonneg (inv_nonneg.mpr hκ.le)
                (hθ _ (htake x i (Finset.mem_range.mp hi))).1
            · exact mul_le_of_le_one_right (inv_nonneg.mpr hκ.le)
                (hθ _ (htake x i (Finset.mem_range.mp hi))).2
        _ = (2 / κ) ^ n := by
            rw [Finset.sum_const, Cslib.Kolmogorov.card_stringsOfLength, nsmul_eq_mul,
              div_eq_mul_inv, mul_pow]
            push_cast
            ring
    linarith
  -- The weight `2 (1 - 2p)` is admissible: each factor is at least `1/2`, and Kraft's inequality
  -- bounds every sum below by `1`.
  have hκ₀ : 2 * (1 - 2 * p) ∈ S := by
    refine ⟨by linarith, lt_of_lt_of_le one_pos (le_ciInf fun π => ?_)⟩
    calc (1 : ℝ) ≤ ∑ x ∈ π.1, (1 / 2 : ℝ) ^ x.length :=
          one_le_sum_half_pow _ π.1 (fun x hx => Finset.le_sup (f := List.length) hx) π.2.1
      _ ≤ _ := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [hconst (1 / 2) x.length]
          refine Finset.prod_le_prod₀ (fun i _ => by norm_num) fun i hi => ?_
          have h1 := hlow _ (htake x i (Finset.mem_range.mp hi))
          rw [inv_mul_eq_div, le_div_iff₀ (by linarith)]
          linarith
  exact lt_of_lt_of_le (by linarith) (le_csSup hbdd hκ₀)

end Domains.Biology.Phylogenetics.ParsimonyRootReconstruction
