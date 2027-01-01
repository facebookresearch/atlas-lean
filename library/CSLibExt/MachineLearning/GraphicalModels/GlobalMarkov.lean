/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.GraphicalModels.CausalBayesNet
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# The global Markov property of Bayesian networks

For a Bayesian network (`BayesNet`, nodes in a topological order, finite state space), d-separation
in its graph implies conditional independence under its joint law: **the global Markov
property** (Geiger, Verma & Pearl 1990; Lauritzen, Dawid, Larsen & Leimer 1990; Pearl 2009,
Theorem 1.2.4). d-separation `BayesNet.DSeparated` is that of
`CSLibExt/MachineLearning/GraphicalModels/CausalBayesNet.lean`; marginals and conditional
independence are `MetaMathlibExt.FiniteWeight.marginal` and `MetaMathlibExt.FiniteWeight.CondIndep`
of `MathlibExt/Probability/FiniteWeight.lean`, applied to `Finset`s of nodes through the
coercion to `Set`.

## Main definitions

* `BayesNet.IsAncestral b A`: `A` contains the parents of each of its nodes.
* `BayesNet.ancProd b A`: the product of the tables of the nodes of `A`, with the uniform law on
  the other nodes.

## Main results

* `marginal_eq_sum_insert`, `marginal_le_of_subset`, and the semi-graphoid properties
  `condIndep_symm`, `condIndep_mono_left` (decomposition) and `condIndep_weak_union`.
* `BayesNet.marginal_joint_eq_ancProd`: the law of an ancestral set depends only on the tables
  of its nodes.
* `BayesNet.condIndep_of_dSeparated`: **the global Markov property**.

## Proof

By induction over ancestral sets `A`, removing the last node `s` of `A` (a sink of the subgraph
on `A`), for d-separation in the subgraph on `A`. When `s` is in the conditioning set, one of the
two sides absorbs all its parents outside the conditioning set; otherwise a path through `s`
gives an active walk, and active walks shorten to active paths. The probabilistic steps use
decomposition and weak union of `CondIndep`.

## References

* D. Geiger, T. Verma and J. Pearl, *Identifying independence in Bayesian networks*, Networks
  20(5) (1990), 507–534.
* S. L. Lauritzen, A. P. Dawid, B. N. Larsen and H.-G. Leimer, *Independence properties of
  directed Markov fields*, Networks 20(5) (1990), 491–505.
* J. Pearl, *Causality: Models, Reasoning, and Inference*, 2nd ed., Cambridge University Press
  (2009), §1.2.
-/

@[expose] public section

namespace Cslib.MachineLearning.GraphicalModels

open Finset Convexity MetaMathlibExt.FiniteWeight

variable {α : Type*}

/-! ### Properties of `marginal` and `CondIndep` -/

section CondIndep

variable {n : ℕ} [Fintype α]

/-- `FiniteWeight.marginal` on a `Finset` of nodes, as a sum over a decidable filter. -/
theorem marginal_coe [DecidableEq α] (P : (Fin n → α) → ℝ) (S : Finset (Fin n)) (x' : Fin n → α) :
    marginal P ↑S x' = ∑ x with ∀ i ∈ S, x i = x' i, P x := by
  simp [marginal]

/-- `FiniteWeight.CondIndep` for `Finset`s of nodes, with the unions taken in `Finset`. -/
theorem condIndep_coe_iff {P : (Fin n → α) → ℝ} {X Y Z : Finset (Fin n)} :
    CondIndep P ↑X ↑Y ↑Z ↔ ∀ x', marginal P ↑(X ∪ Y ∪ Z) x' * marginal P ↑Z x' =
      marginal P ↑(X ∪ Z) x' * marginal P ↑(Y ∪ Z) x' := by
  simp only [CondIndep, coe_union]

/-- `marginal P S x'` depends only on the values of `x'` on `S`. -/
theorem marginal_congr_of_eqOn (P : (Fin n → α) → ℝ) (S : Finset (Fin n)) {x y : Fin n → α}
    (h : ∀ i ∈ S, x i = y i) : marginal P ↑S x = marginal P ↑S y := by
  classical
  simp only [marginal_coe]
  congr 1
  exact Finset.filter_congr fun z _ => forall₂_congr fun i hi => by rw [h i hi]

/-- Fixing more variables decreases the probability. -/
theorem marginal_le_of_subset {P : (Fin n → α) → ℝ} (hP : ∀ x, 0 ≤ P x)
    {S T : Finset (Fin n)} (hST : S ⊆ T) (x' : Fin n → α) :
    marginal P ↑T x' ≤ marginal P ↑S x' :=
  marginal_anti hP (coe_subset.2 hST) x'

/-- Summing out one more variable `i ∉ S`. -/
theorem marginal_eq_sum_insert (P : (Fin n → α) → ℝ) {S : Finset (Fin n)} {i : Fin n}
    (hi : i ∉ S) (x' : Fin n → α) :
    marginal P ↑S x' = ∑ a, marginal P ↑(insert i S) (Function.update x' i a) := by
  classical
  simp only [marginal_coe]
  rw [← Finset.sum_fiberwise (univ.filter fun x : Fin n → α => ∀ j ∈ S, x j = x' j)
    (fun x => x i)]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.filter_filter]
  refine sum_congr (Finset.filter_congr fun x _ => ?_) fun _ _ => rfl
  grind

/-- Conditional independence is symmetric. -/
theorem condIndep_symm {P : (Fin n → α) → ℝ} {X Y Z : Finset (Fin n)}
    (h : CondIndep P ↑X ↑Y ↑Z) : CondIndep P ↑Y ↑X ↑Z := by
  grind [condIndep_coe_iff]

/-- Removing one variable `i ∉ Y` from the first set preserves conditional independence. -/
private lemma condIndep_of_insert {P : (Fin n → α) → ℝ} {X Y Z : Finset (Fin n)} {i : Fin n}
    (hiY : i ∉ Y) (h : CondIndep P ↑(insert i X) ↑Y ↑Z) : CondIndep P ↑X ↑Y ↑Z := by
  classical
  rw [condIndep_coe_iff] at h ⊢
  by_cases hiX : i ∈ X
  · rwa [Finset.insert_eq_of_mem hiX] at h
  by_cases hiZ : i ∈ Z
  · grind
  intro x'
  have hi1 : i ∉ X ∪ Y ∪ Z := by simp [hiX, hiY, hiZ]
  have hi2 : i ∉ X ∪ Z := by simp [hiX, hiZ]
  rw [marginal_eq_sum_insert P hi1, marginal_eq_sum_insert P hi2, sum_mul, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  grind [marginal_congr_of_eqOn]

/-- **Decomposition**: if `X ⫫ Y | Z` then `X' ⫫ Y | Z` for `X' ⊆ X`. -/
theorem condIndep_mono_left {P : (Fin n → α) → ℝ} {X X' Y Z : Finset (Fin n)}
    (h : CondIndep P ↑X ↑Y ↑Z) (hX' : X' ⊆ X) (hXY : Disjoint X Y) : CondIndep P ↑X' ↑Y ↑Z := by
  classical
  have key : ∀ (D X' : Finset (Fin n)), CondIndep P ↑(X' ∪ D) ↑Y ↑Z → Disjoint (X' ∪ D) Y →
      CondIndep P ↑X' ↑Y ↑Z := by
    intro D
    induction D using Finset.induction_on with
    | empty => intro X' h _; simpa using h
    | insert i D _ ih => grind [condIndep_of_insert]
  rw [← union_sdiff_of_subset hX'] at h hXY
  exact key _ _ h hXY

/-- **Weak union**: if `X ∪ W ⫫ Y | Z` then `X ⫫ Y | Z ∪ W` (for a nonnegative law). -/
theorem condIndep_weak_union {P : (Fin n → α) → ℝ} (hP : ∀ x, 0 ≤ P x)
    {X W Y Z : Finset (Fin n)} (h : CondIndep P ↑(X ∪ W) ↑Y ↑Z) (hXY : Disjoint (X ∪ W) Y) :
    CondIndep P ↑X ↑Y ↑(Z ∪ W) := by
  classical
  have hW : CondIndep P ↑W ↑Y ↑Z := condIndep_mono_left h subset_union_right hXY
  rw [condIndep_coe_iff] at h hW ⊢
  intro x'
  have e1 : X ∪ Y ∪ (Z ∪ W) = X ∪ W ∪ Y ∪ Z := by ext; simp only [mem_union]; tauto
  have e2 : X ∪ (Z ∪ W) = X ∪ W ∪ Z := by ext; simp only [mem_union]; tauto
  have e3 : Y ∪ (Z ∪ W) = W ∪ Y ∪ Z := by ext; simp only [mem_union]; tauto
  rw [e1, e2, e3, union_comm Z W]
  have h1 := h x'
  have h2 := hW x'
  by_cases hz : marginal P ↑Z x' = 0
  · have z1 : marginal P ↑(W ∪ Z) x' = 0 := le_antisymm
      (hz ▸ marginal_le_of_subset hP subset_union_right x') (marginal_nonneg hP _ _)
    have z2 : marginal P ↑(X ∪ W ∪ Z) x' = 0 := le_antisymm
      (hz ▸ marginal_le_of_subset hP subset_union_right x') (marginal_nonneg hP _ _)
    rw [z1, z2, mul_zero, zero_mul]
  · apply mul_left_cancel₀ hz
    linear_combination marginal P ↑(W ∪ Z) x' * h1 - marginal P ↑(X ∪ W ∪ Z) x' * h2

end CondIndep

section Split

variable {n : ℕ}

/-- Sums over assignments split at the coordinate `s`. -/
private lemma sum_split_at [Fintype α] (s : Fin n) (g : (Fin n → α) → ℝ) :
    ∑ x, g x = ∑ y : {j // j ≠ s} → α, ∑ a, g ((Equiv.funSplitAt s α).symm (a, y)) := by
  rw [← (Equiv.funSplitAt s α).symm.sum_comp, Fintype.sum_prod_type, sum_comm]

private lemma funSplitAt_symm_self (s : Fin n) (a : α) (y : {j // j ≠ s} → α) :
    (Equiv.funSplitAt s α).symm (a, y) s = a := by
  simp [Equiv.funSplitAt, Equiv.piSplitAt]

private lemma funSplitAt_symm_of_ne (s : Fin n) (a : α) (y : {j // j ≠ s} → α)
    {j : Fin n} (h : j ≠ s) : (Equiv.funSplitAt s α).symm (a, y) j = y ⟨j, h⟩ := by
  simp [Equiv.funSplitAt, Equiv.piSplitAt, h]

end Split

namespace BayesNet

section Graph

variable {n : ℕ} (b : BayesNet α n)

/-- A set of nodes is ancestral if it contains the parents of each of its nodes. -/
def IsAncestral (A : Finset (Fin n)) : Prop :=
  ∀ ⦃i j : Fin n⦄, b.Edge i j → j ∈ A → i ∈ A

/-! ### d-separation inside an ancestral set -/

/-- `j` is a descendant of `i` through nodes of `A`. -/
private def DescIn (A : Finset (Fin n)) (i j : Fin n) : Prop :=
  Relation.ReflTransGen (fun u v => b.Edge u v ∧ v ∈ A) i j

/-- The consecutive nodes `u, m, w` are blocked by `Z` in the subgraph on `A`. -/
private def BlockedIn (A Z : Finset (Fin n)) (u m w : Fin n) : Prop :=
  (b.Edge u m ∧ b.Edge w m ∧ ∀ d, b.DescIn A m d → d ∉ Z) ∨
    (¬(b.Edge u m ∧ b.Edge w m) ∧ m ∈ Z)

/-- An active walk given `Z` in the subgraph on `A`: consecutive nodes adjacent, all nodes in
`A`, no three consecutive nodes blocked. Nodes may repeat. -/
private def ActiveIn (A Z : Finset (Fin n)) (p : List (Fin n)) : Prop :=
  p.IsChain b.Adj ∧ (∀ v ∈ p, v ∈ A) ∧
    ∀ (i : ℕ) (h : i + 2 < p.length), ¬b.BlockedIn A Z p[i] p[i + 1] p[i + 2]

/-- d-separation in the subgraph on `A`: no path from `X` to `Y` is active given `Z`. -/
private def DSepIn (A X Y Z : Finset (Fin n)) : Prop :=
  ∀ x ∈ X, ∀ y ∈ Y, ∀ p, b.IsPath x y p → b.ActiveIn A Z p → False

private lemma descIn_mono {A A' : Finset (Fin n)} (hA : A' ⊆ A) {i j : Fin n}
    (h : b.DescIn A' i j) : b.DescIn A i j := by
  unfold DescIn at h ⊢
  induction h <;> grind

private lemma blockedIn_comm {A Z : Finset (Fin n)} {u m w : Fin n} :
    b.BlockedIn A Z u m w ↔ b.BlockedIn A Z w m u := by
  unfold BlockedIn
  grind

/-- Activity transfers to a larger subgraph and a conditioning set that agrees on the smaller
subgraph. -/
private lemma activeIn_mono {A A' Z Z' : Finset (Fin n)} (hA : A' ⊆ A) (hZ' : Z' ⊆ Z)
    (hZ : ∀ m ∈ A', m ∈ Z → m ∈ Z') {p : List (Fin n)} (h : b.ActiveIn A' Z' p) :
    b.ActiveIn A Z p := by
  refine ⟨h.1, fun v hv => hA (h.2.1 v hv), fun i hi hb => h.2.2 i hi ?_⟩
  have hm : p[i + 1] ∈ A' := h.2.1 _ (List.getElem_mem _)
  rcases hb with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
  · exact Or.inl ⟨h1, h2, fun d hd hdZ => h3 d (b.descIn_mono hA hd) (hZ' hdZ)⟩
  · exact Or.inr ⟨h1, hZ _ hm h2⟩

private lemma activeIn_tail {A Z : Finset (Fin n)} {v : Fin n} {l : List (Fin n)}
    (h : b.ActiveIn A Z (v :: l)) : b.ActiveIn A Z l :=
  ⟨h.1.tail, fun u hu => h.2.1 u (List.mem_cons_of_mem _ hu), fun i hi =>
    h.2.2 (i + 1) (by simp; omega)⟩

private lemma activeIn_cons {A Z : Finset (Fin n)} {v w : Fin n} {l : List (Fin n)}
    (h : b.ActiveIn A Z (w :: l)) (hv : v ∈ A) (hvw : b.Adj v w)
    (h0 : ∀ hl : 0 < l.length, ¬b.BlockedIn A Z v w l[0]) : b.ActiveIn A Z (v :: w :: l) := by
  refine ⟨List.IsChain.cons_cons hvw h.1, ?_, ?_⟩
  · intro u hu
    rcases List.mem_cons.1 hu with rfl | hu
    exacts [hv, h.2.1 u hu]
  · intro i hi
    cases i with
    | zero => exact h0 (by simp at hi; omega)
    | succ i => exact h.2.2 i (by simp at hi ⊢; omega)

private lemma activeIn_reverse {A Z : Finset (Fin n)} {p : List (Fin n)}
    (h : b.ActiveIn A Z p) : b.ActiveIn A Z p.reverse := by
  refine ⟨List.isChain_reverse.2 (h.1.imp fun a b hab => hab.symm),
    fun v hv => h.2.1 v (List.mem_reverse.1 hv), fun i hi hb => ?_⟩
  simp only [List.length_reverse] at hi
  refine h.2.2 (p.length - 3 - i) (by omega) ?_
  grind [blockedIn_comm]

private lemma activeIn_append {A Z : Finset (Fin n)} {m : Fin n} {l₂ : List (Fin n)} :
    ∀ {l₁ : List (Fin n)}, b.ActiveIn A Z (l₁ ++ [m]) → b.ActiveIn A Z (m :: l₂) →
      (∀ u w, l₁.getLast? = some u → l₂.head? = some w → ¬b.BlockedIn A Z u m w) →
      b.ActiveIn A Z (l₁ ++ m :: l₂)
  | [], _, h2, _ => by simpa using h2
  | v :: l₁, h1, h2, hj => by
    have ih : b.ActiveIn A Z (l₁ ++ m :: l₂) :=
      activeIn_append (b.activeIn_tail h1) h2 fun u w hu hw => hj u w (by
        cases l₁ with
        | nil => simp at hu
        | cons a l => simpa [List.getLast?_cons_cons] using hu) hw
    have hv : v ∈ A := h1.2.1 v (by simp)
    cases l₁ with
    | nil =>
      refine b.activeIn_cons h2 hv (by simpa using h1.1) fun hl => ?_
      exact hj v l₂[0] (by simp) (by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem hl])
    | cons w l₁ =>
      refine b.activeIn_cons ih hv (List.isChain_cons_cons.1 (by simpa using h1.1)).1 fun hl => ?_
      have := h1.2.2 0 (by simp)
      cases l₁ <;> simpa using this

/-- In an active walk with at least three nodes, the second node is not blocked between the first
and the third. -/
private lemma not_blockedIn {A Z : Finset (Fin n)} {u m w : Fin n} {l : List (Fin n)}
    (h : b.ActiveIn A Z (u :: m :: w :: l)) : ¬b.BlockedIn A Z u m w :=
  h.2.2 0 (by simp)

private lemma activeIn_right {A Z : Finset (Fin n)} {l₁ l₂ : List (Fin n)}
    (h : b.ActiveIn A Z (l₁ ++ l₂)) : b.ActiveIn A Z l₂ := by
  induction l₁ with
  | nil => exact h
  | cons a l ih => exact ih (b.activeIn_tail h)

private lemma activeIn_left {A Z : Finset (Fin n)} {l₁ l₂ : List (Fin n)}
    (h : b.ActiveIn A Z (l₁ ++ l₂)) : b.ActiveIn A Z l₁ :=
  List.reverse_reverse l₁ ▸ b.activeIn_reverse
    (b.activeIn_right (l₁ := l₂.reverse) (List.reverse_append ▸ b.activeIn_reverse h))

/-- Let an active walk with at least one step start at `a`, with an edge out of `a`, and end at `e`.
If no descendant of `a` through nodes of `A` (`a` itself included) lies in `Z`, then the last step
is an edge into `e`. -/
private lemma activeIn_forward {A Z : Finset (Fin n)} {e : Fin n} :
    ∀ (l : List (Fin n)) (a : Fin n), b.ActiveIn A Z (a :: l ++ [e]) →
      (∀ d, b.DescIn A a d → d ∉ Z) → (∀ w ∈ (l ++ [e]).head?, b.Edge a w) →
      ∃ u ∈ (a :: l).getLast?, b.Edge u e
  | [], a, _, _, he => ⟨a, by simp, he e (by simp)⟩
  | c :: l, a, h, hz, he => by
    have hac : b.Edge a c := he c (by simp)
    have h : b.ActiveIn A Z (a :: c :: (l ++ [e])) := h
    have ht := b.activeIn_tail h
    have hdc : b.DescIn A a c := .single ⟨hac, ht.2.1 c (by simp)⟩
    obtain ⟨u, hu, hue⟩ := activeIn_forward l c ht (fun d hd => hz d (hdc.trans hd)) fun w hw => by
      obtain ⟨t, ht'⟩ := List.head?_eq_some_iff.1 hw
      rw [ht'] at h ht
      exact (List.isChain_cons_cons.1 ht.1).1.resolve_right fun hwc =>
        b.not_blockedIn h (Or.inl ⟨hac, hwc, fun d hd => hz d (hdc.trans hd)⟩)
    exact ⟨u, by simpa [List.getLast?_cons_cons] using hu, hue⟩

/-- If a node `v` occurs twice in an active walk, then removing the nodes after one occurrence, up
to and including a later one, leaves an active walk. -/
private lemma activeIn_shortcut {A Z : Finset (Fin n)} {l₁ l₂ l₃ : List (Fin n)} {v : Fin n}
    (h : b.ActiveIn A Z (l₁ ++ v :: (l₂ ++ v :: l₃))) : b.ActiveIn A Z (l₁ ++ v :: l₃) := by
  have h1 : b.ActiveIn A Z (l₁ ++ [v]) := b.activeIn_left (l₂ := l₂ ++ v :: l₃) (by simpa using h)
  have h3 : b.ActiveIn A Z (v :: l₃) := b.activeIn_right (l₁ := l₁ ++ v :: l₂) (by simpa using h)
  have h2 : b.ActiveIn A Z (v :: l₂ ++ [v]) :=
    b.activeIn_left (l₂ := l₃) (b.activeIn_right (l₁ := l₁) (by simpa using h))
  refine b.activeIn_append h1 h3 fun u w hu hw hb => ?_
  obtain ⟨s, rfl⟩ := List.getLast?_eq_some_iff.1 hu
  obtain ⟨t, rfl⟩ := List.head?_eq_some_iff.1 hw
  -- the node `m₁` after the first `v` and the node `m₂` before the second one
  obtain ⟨m₁, r₁, e₁⟩ : ∃ m₁ r₁, l₂ ++ [v] = m₁ :: r₁ := by cases l₂ <;> simp
  obtain ⟨r₂, m₂, e₂⟩ : ∃ r₂ m₂, v :: l₂ = r₂ ++ [m₂] :=
    ⟨_, _, (List.dropLast_append_getLast (List.cons_ne_nil v l₂)).symm⟩
  have hA : ¬b.BlockedIn A Z u v m₁ := by
    have e : l₂ ++ v :: w :: t = (l₂ ++ [v]) ++ w :: t := by simp
    rw [e, e₁, List.append_assoc] at h
    exact b.not_blockedIn (b.activeIn_right h)
  have hB : ¬b.BlockedIn A Z m₂ v w := by
    have e : s ++ [u] ++ v :: (l₂ ++ v :: w :: t) = s ++ [u] ++ (v :: l₂) ++ v :: w :: t := by simp
    rw [e, e₂, ← List.append_assoc, List.append_assoc _ [m₂]] at h
    exact b.not_blockedIn (b.activeIn_right h)
  rcases hb with ⟨huv, hwv, hz⟩ | ⟨hc, hz⟩
  · obtain ⟨m, hm, hmv⟩ := b.activeIn_forward l₂ v h2 hz fun x hx => by
      rw [List.cons_append, e₁] at h2
      obtain rfl : m₁ = x := by simpa [e₁] using hx
      exact (List.isChain_cons_cons.1 h2.1).1.resolve_right fun hm => hA (Or.inl ⟨huv, hm, hz⟩)
    obtain rfl : m₂ = m := by simpa [e₂] using hm
    exact hB (Or.inl ⟨hmv, hwv, hz⟩)
  · exact hc ⟨(not_not.1 fun h => hA (Or.inr ⟨h, hz⟩)).1,
      (not_not.1 fun h => hB (Or.inr ⟨h, hz⟩)).2⟩

/-- An active walk from `x` to `y` can be shortened to an active path (no repeated node). -/
private theorem exists_path_of_activeIn {A Z : Finset (Fin n)} {p : List (Fin n)}
    {x y : Fin n} (hp : b.ActiveIn A Z p) (hx : p.head? = some x) (hy : p.getLast? = some y) :
    ∃ q, b.IsPath x y q ∧ b.ActiveIn A Z q := by
  classical
  induction hlen : p.length using Nat.strong_induction_on generalizing p with
  | ind l ih =>
    by_cases hn : p.Nodup
    · exact ⟨p, ⟨hn, hp.1, hx, hy⟩, hp⟩
    obtain ⟨v, hv⟩ := List.exists_duplicate_iff_not_nodup.2 hn
    obtain ⟨r₁, r₂, rfl, h1, h2⟩ := List.cons_sublist_iff.1 (List.duplicate_iff_sublist.1 hv)
    obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem h1
    obtain ⟨l₃, l₄, rfl⟩ := List.append_of_mem (List.singleton_sublist.1 h2)
    refine ih _ ?_ (b.activeIn_shortcut (l₁ := l₁) (l₂ := l₂ ++ l₃) (v := v) (l₃ := l₄)
      (by simpa using hp)) ?_ ?_ rfl
    · simp at hlen ⊢; omega
    · cases l₁ <;> simpa using hx
    · rw [← List.append_assoc, List.getLast?_append_cons] at hy
      rwa [List.getLast?_append_cons]

private lemma dSepIn_mono {A A' X X' Y Y' Z Z' : Finset (Fin n)} (hA : A' ⊆ A) (hZ' : Z' ⊆ Z)
    (hZ : ∀ m ∈ A', m ∈ Z → m ∈ Z') (hX : X' ⊆ X) (hY : Y' ⊆ Y) (h : b.DSepIn A X Y Z) :
    b.DSepIn A' X' Y' Z' :=
  fun x hx y hy p hp ha => h x (hX hx) y (hY hy) p hp (b.activeIn_mono hA hZ' hZ ha)

private lemma dSepIn_symm {A X Y Z : Finset (Fin n)} (h : b.DSepIn A X Y Z) :
    b.DSepIn A Y X Z :=
  fun y hy x hx p hp ha => h x hx y hy p.reverse (b.isPath_reverse hp) (b.activeIn_reverse ha)

/-- d-separation forces disjointness: a node of `X ∩ Y` is a one-node active path. -/
private lemma dSepIn_disjoint {A X Y Z : Finset (Fin n)} (hX : X ⊆ A) (h : b.DSepIn A X Y Z) :
    Disjoint X Y :=
  Finset.disjoint_left.2 fun x hx hy => h x hx x hy [x]
    ⟨List.nodup_singleton x, List.isChain_singleton x, rfl, rfl⟩
    ⟨List.isChain_singleton x, fun v hv => by
      rw [List.mem_singleton] at hv; exact hv ▸ hX hx,
      fun i hi => by simp at hi⟩

/-- Prepending a sink: if `s ∈ A` has no child in `A` and `x0 ∈ A` with `x0 ∉ Z` is a parent of
`s`, then an active walk `x0 :: t` stays active with `s` prepended. -/
private lemma activeIn_cons_sink {A Z : Finset (Fin n)} {s x0 : Fin n} {t : List (Fin n)}
    (hs : s ∈ A) (hch : ∀ j ∈ A, ¬b.Edge s j) (hxs : b.Edge x0 s) (hxZ : x0 ∉ Z) (hxA : x0 ∈ A)
    (h : b.ActiveIn A Z (x0 :: t)) : b.ActiveIn A Z (s :: x0 :: t) := by
  refine b.activeIn_cons h hs (Or.inr hxs) fun _ hb => ?_
  rcases hb with ⟨h1, -, -⟩ | ⟨-, h2⟩
  exacts [hch x0 hxA h1, hxZ h2]

/-- The step of the global Markov property removing a sink `s ∈ X`. -/
private lemma dSepIn_erase_of_mem {A X Y Z Ps : Finset (Fin n)} {s : Fin n} (hs : s ∈ A)
    (hch : ∀ j ∈ A, ¬b.Edge s j) (hsX : s ∈ X) (hPs : ∀ i ∈ Ps, b.Edge i s ∧ i ∉ Z)
    (h : b.DSepIn A X Y Z) : b.DSepIn (A.erase s) (X.erase s ∪ Ps) Y Z := by
  intro x hx y hy p hp ha
  have ha' := b.activeIn_mono (erase_subset s A) subset_rfl (fun _ _ h => h) ha
  rcases mem_union.1 hx with hx | hx
  · exact h x (mem_of_mem_erase hx) y hy p hp ha'
  obtain ⟨hxs, hxZ⟩ := hPs x hx
  obtain ⟨hnd, hch', hhead, hlast⟩ := hp
  cases p with
  | nil => simp at hhead
  | cons x0 rest =>
    simp only [List.head?_cons, Option.some.injEq] at hhead
    subst hhead
    have hsp : s ∉ x0 :: rest := fun hm => by simpa using ha.2.1 s hm
    have hxA : x0 ∈ A := mem_of_mem_erase (ha.2.1 x0 (by simp))
    exact h s hsX y hy (s :: x0 :: rest) ⟨List.nodup_cons.2 ⟨hsp, hnd⟩,
      List.IsChain.cons_cons (Or.inr hxs) hch', rfl, by simpa using hlast⟩
      (b.activeIn_cons_sink hs hch hxs hxZ hxA ha')

/-- The step of the global Markov property removing a sink `s ∈ Z`: one side absorbs all the
parents of `s` outside `Z`. -/
private lemma dSepIn_erase_of_mem_cond {A X Y Z Ps : Finset (Fin n)} {s : Fin n} (hs : s ∈ A)
    (hch : ∀ j ∈ A, ¬b.Edge s j) (hsZ : s ∈ Z) (hPsA : Ps ⊆ A)
    (hPs : ∀ i ∈ Ps, b.Edge i s ∧ i ∉ Z) (h : b.DSepIn A X Y Z) :
    b.DSepIn (A.erase s) (X ∪ Ps) Y (Z.erase s) ∨
      b.DSepIn (A.erase s) X (Y ∪ Ps) (Z.erase s) := by
  have hmono : ∀ {p}, b.ActiveIn (A.erase s) (Z.erase s) p → b.ActiveIn A Z p := fun ha =>
    b.activeIn_mono (erase_subset s A) (erase_subset s Z)
      (fun m hm hmZ => mem_erase.2 ⟨ne_of_mem_erase hm, hmZ⟩) ha
  by_contra hcon
  obtain ⟨h1, h2⟩ := not_or.1 hcon
  simp only [DSepIn, not_forall] at h1 h2
  obtain ⟨u, hu, y, hy, π, hπ, hπa, -⟩ := h1
  rcases mem_union.1 hu with hu | hu
  · exact h u hu y hy π hπ (hmono hπa)
  obtain ⟨x, hx, w, hw, σ, hσ, hσa, -⟩ := h2
  rcases mem_union.1 hw with hw | hw
  · exact h x hx w hw σ hσ (hmono hσa)
  obtain ⟨hus, huZ⟩ := hPs u hu
  obtain ⟨hws, hwZ⟩ := hPs w hw
  have hσA := hmono hσa
  have hπA := hmono hπa
  obtain ⟨-, -, hσh, hσl⟩ := hσ
  obtain ⟨-, -, hπh, hπl⟩ := hπ
  -- the walk `σ ++ s :: π`
  have hrev : b.ActiveIn A Z (s :: σ.reverse) := by
    have hr : σ.reverse.head? = some w := by simpa using hσl
    have hσr := b.activeIn_reverse hσA
    cases hσ' : σ.reverse with
    | nil => simp [hσ'] at hr
    | cons w' t =>
      rw [hσ'] at hr hσr
      simp only [List.head?_cons, Option.some.injEq] at hr
      subst hr
      exact b.activeIn_cons_sink hs hch hws hwZ (hPsA hw) hσr
  have h1' : b.ActiveIn A Z (σ ++ [s]) := by simpa using b.activeIn_reverse hrev
  have h2' : b.ActiveIn A Z (s :: π) := by
    cases π with
    | nil => simp at hπh
    | cons u' t =>
      simp only [List.head?_cons, Option.some.injEq] at hπh
      subst hπh
      exact b.activeIn_cons_sink hs hch hus huZ (hPsA hu) hπA
  have hW := b.activeIn_append h1' h2' fun u' w' hu' hw' hb => by
    rw [hσl, Option.some.injEq] at hu'
    rw [hπh, Option.some.injEq] at hw'
    subst hu' hw'
    rcases hb with ⟨-, -, h3⟩ | ⟨h3, -⟩
    exacts [h3 s .refl hsZ, h3 ⟨hws, hus⟩]
  have hWh : (σ ++ s :: π).head? = some x := by grind
  have hWl : (σ ++ s :: π).getLast? = some y := by grind
  obtain ⟨q, hq, hqa⟩ := b.exists_path_of_activeIn hW hWh hWl
  exact h x hx y hy q hq hqa

end Graph

variable {n : ℕ} [Nonempty α] (b : BayesNet α n)


/-- The product of the tables of the nodes in `A`, with the uniform distribution on the other
nodes. For an ancestral `A` it has the same marginals on `A` as the joint
(`marginal_joint_eq_ancProd`). -/
noncomputable def ancProd [Fintype α] (A : Finset (Fin n)) (x : Fin n → α) : ℝ :=
  ∏ j, if j ∈ A then (b.cpt j (b.paVal j x)).weights (x j) else (Fintype.card α : ℝ)⁻¹

/-- On all nodes, `ancProd` is the joint. -/
theorem ancProd_univ [Fintype α] : b.ancProd univ = b.joint := by
  funext x
  rw [ancProd, joint_eq_prod]
  simp only [mem_univ, ite_true]
  rfl

omit [Nonempty α] in
/-- Splitting `ancProd B` at a node `s`. Let `α` be finite with decidable equality, let
`e = (Equiv.funSplitAt s α).symm`, and let `s ∉ S` have no child in `B`. The restriction of
`ancProd B (e (a, y))` to assignments agreeing with `x'` on `S` (zero on disagreement)
equals the split-off factor of `s`
times the restriction of the product over `j ≠ s` of the factors for `B.erase s`. The factor of
`s` is the table weight `(cpt s (paVal s _)).weights a` if `s ∈ B` and the uniform weight
`(card α)⁻¹` otherwise. Apart from the value `a`, the right side is evaluated at `e (a', y)` for
an arbitrary `a'`. -/
private lemma ancProd_split [Fintype α] [DecidableEq α] {B S : Finset (Fin n)} {s : Fin n}
    (hch : ∀ j ∈ B, ¬b.Edge s j) (hsS : s ∉ S) (x' : Fin n → α) (y : {j // j ≠ s} → α)
    (a a' : α) :
    (if ∀ i ∈ S, (Equiv.funSplitAt s α).symm (a, y) i = x' i then
        b.ancProd B ((Equiv.funSplitAt s α).symm (a, y)) else 0) =
      (if s ∈ B then (b.cpt s (b.paVal s ((Equiv.funSplitAt s α).symm (a', y)))).weights a
        else (Fintype.card α : ℝ)⁻¹) *
      if ∀ i ∈ S, (Equiv.funSplitAt s α).symm (a', y) i = x' i then
        ∏ j ∈ univ.erase s, (if j ∈ B.erase s then
          (b.cpt j (b.paVal j ((Equiv.funSplitAt s α).symm (a', y)))).weights
            ((Equiv.funSplitAt s α).symm (a', y) j)
          else (Fintype.card α : ℝ)⁻¹)
      else 0 := by
  set e := (Equiv.funSplitAt s α).symm with he
  have hcond : (∀ i ∈ S, e (a, y) i = x' i) ↔ ∀ i ∈ S, e (a', y) i = x' i :=
    forall₂_congr fun i hi => by
      have hi' : i ≠ s := fun h => hsS (h ▸ hi)
      rw [he, funSplitAt_symm_of_ne s a y hi', funSplitAt_symm_of_ne s a' y hi']
  by_cases hc : ∀ i ∈ S, e (a', y) i = x' i
  swap
  · rw [ite_eq_right (mt hcond.1 hc), ite_eq_right hc, mul_zero]
  have hpas : b.paVal s (e (a, y)) = b.paVal s (e (a', y)) := by
    grind [paVal, funSplitAt_symm_of_ne]
  have hrest : ∏ j ∈ univ.erase s, (if j ∈ B then
        (b.cpt j (b.paVal j (e (a, y)))).weights (e (a, y) j) else (Fintype.card α : ℝ)⁻¹) =
      ∏ j ∈ univ.erase s, (if j ∈ B.erase s then
        (b.cpt j (b.paVal j (e (a', y)))).weights (e (a', y) j) else (Fintype.card α : ℝ)⁻¹) := by
    refine prod_congr rfl fun j hj => ?_
    have hjs := ne_of_mem_erase hj
    simp only [mem_erase, hjs, ne_eq, not_false_eq_true, true_and]
    split_ifs with hjB
    · have hpa : b.paVal j (e (a, y)) = b.paVal j (e (a', y)) := by
        grind [paVal, Edge, funSplitAt_symm_of_ne]
      rw [hpa, he, funSplitAt_symm_of_ne s a y hjs, funSplitAt_symm_of_ne s a' y hjs]
    · rfl
  rw [ite_eq_left (hcond.2 hc), ite_eq_left hc, ancProd, ← mul_prod_erase univ _ (mem_univ s),
    hrest, hpas, he, funSplitAt_symm_self]

/-- Removing from `B` a node `s` with no child in `B` does not change the marginals of `ancProd`
on sets not containing `s`: the factor of `s` sums to one either way. -/
private lemma marginal_ancProd_erase [Fintype α] {B : Finset (Fin n)}
    {s : Fin n} (hch : ∀ j ∈ B, ¬b.Edge s j) {S : Finset (Fin n)} (hsS : s ∉ S)
    (x' : Fin n → α) :
    marginal (b.ancProd B) ↑S x' = marginal (b.ancProd (B.erase s)) ↑S x' := by
  classical
  by_cases hsB : s ∈ B
  swap
  · rw [erase_eq_of_notMem hsB]
  simp only [marginal_coe]
  rw [sum_filter, sum_filter, sum_split_at s, sum_split_at s]
  refine sum_congr rfl fun y _ => ?_
  obtain ⟨a₀⟩ := (inferInstance : Nonempty α)
  rw [sum_congr rfl fun a _ => b.ancProd_split hch hsS x' y a a₀,
    sum_congr rfl fun a _ =>
      b.ancProd_split (fun j hj => hch j (mem_of_mem_erase hj)) hsS x' y a a₀,
    ← sum_mul, ← sum_mul, erase_idem]
  simp_all

/-- Fixing in addition the value of a node `s ∈ A` with no child in `A`, whose parents are in
`S`, multiplies the marginal by the table of `s`. -/
private lemma marginal_ancProd_insert [Fintype α] {A : Finset (Fin n)}
    {s : Fin n} (hs : s ∈ A) (hch : ∀ j ∈ A, ¬b.Edge s j) {S : Finset (Fin n)} (hsS : s ∉ S)
    (hpa : ∀ i, b.Edge i s → i ∈ S) (x' : Fin n → α) :
    marginal (b.ancProd A) ↑(insert s S) x' =
      (b.cpt s (b.paVal s x')).weights (x' s) * marginal (b.ancProd (A.erase s)) ↑S x' := by
  classical
  simp only [marginal_coe]
  rw [sum_filter, sum_filter, sum_split_at s, sum_split_at s, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  have hins : ∀ a, (∀ i ∈ insert s S, (Equiv.funSplitAt s α).symm (a, y) i = x' i) ↔
      a = x' s ∧ ∀ i ∈ S, (Equiv.funSplitAt s α).symm (a, y) i = x' i := fun a => by
    rw [forall_mem_insert, funSplitAt_symm_self]
  simp_rw [hins, ite_and]
  rw [sum_ite_eq' univ (x' s), ite_eq_left (mem_univ _),
    b.ancProd_split hch hsS x' y (x' s) (x' s),
    sum_congr rfl fun a _ =>
      b.ancProd_split (fun j hj => hch j (mem_of_mem_erase hj)) hsS x' y a (x' s),
    ← sum_mul, erase_idem]
  simp only [hs, ite_true, notMem_erase, ite_false]
  rw [sum_const, card_univ, nsmul_eq_mul,
    mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_mul]
  split_ifs with hc
  · have hpas : b.paVal s ((Equiv.funSplitAt s α).symm (x' s, y)) = b.paVal s x' := by
      grind [paVal, Edge]
    rw [hpas]
  · simp

/-- One-node step of the global Markov property: if `B ⫫ Y | Z` for the tables on `A.erase s`
and the parents of `s` lie in `B ∪ Z`, then `insert s B ⫫ Y | Z` for the tables on `A`. -/
private lemma condIndep_ancProd_insert [Fintype α] {A : Finset (Fin n)}
    {s : Fin n} (hs : s ∈ A) (hch : ∀ j ∈ A, ¬b.Edge s j) {B Y Z : Finset (Fin n)}
    (hsB : s ∉ B) (hsY : s ∉ Y) (hsZ : s ∉ Z) (hpa : ∀ i, b.Edge i s → i ∈ B ∪ Z)
    (h : CondIndep (b.ancProd (A.erase s)) ↑B ↑Y ↑Z) :
    CondIndep (b.ancProd A) ↑(insert s B) ↑Y ↑Z := by
  grind [condIndep_coe_iff, marginal_ancProd_insert, marginal_ancProd_erase]

/-- **The law of an ancestral set depends only on its tables**: for an ancestral set `A` and
`S ⊆ A`, the marginals of the joint on `S` are those of `ancProd A`. -/
theorem marginal_joint_eq_ancProd [Fintype α] {A : Finset (Fin n)}
    (hA : b.IsAncestral A) {S : Finset (Fin n)} (hS : S ⊆ A) (x' : Fin n → α) :
    marginal b.joint ↑S x' = marginal (b.ancProd A) ↑S x' := by
  classical
  have key : ∀ m : ℕ, ∀ B : Finset (Fin n), A ⊆ B → (B \ A).card = m →
      marginal (b.ancProd B) ↑S x' = marginal (b.ancProd A) ↑S x' := by
    intro m
    induction m with
    | zero =>
      intro B hAB hc
      rw [card_eq_zero, sdiff_eq_empty_iff_subset] at hc
      rw [subset_antisymm hc hAB]
    | succ m ih =>
      intro B hAB hc
      have hne : (B \ A).Nonempty := by rw [← card_pos, hc]; omega
      have hsBA : (B \ A).max' hne ∈ B \ A := max'_mem _ _
      set s := (B \ A).max' hne
      have hsA : s ∉ A := (mem_sdiff.1 hsBA).2
      have hch : ∀ j ∈ B, ¬b.Edge s j := by
        intro j hj hE
        by_cases hjA : j ∈ A
        · exact hsA (hA hE hjA)
        · have h1 : j ≤ s := le_max' _ j (mem_sdiff.2 ⟨hj, hjA⟩)
          obtain ⟨hlt, _⟩ := hE
          exact absurd h1 (not_le.2 hlt)
      rw [marginal_ancProd_erase b hch (fun h => hsA (hS h)) x']
      grind
  rw [← b.ancProd_univ]
  exact key _ univ (subset_univ A) rfl

/-- The global Markov property for the product of the tables on an ancestral set. -/
private theorem condIndep_ancProd [Fintype α] (A : Finset (Fin n))
    (hA : b.IsAncestral A) (X Y Z : Finset (Fin n)) (hX : X ⊆ A) (hY : Y ⊆ A) (hZ : Z ⊆ A)
    (h : b.DSepIn A X Y Z) : CondIndep (b.ancProd A) ↑X ↑Y ↑Z := by
  classical
  suffices key : ∀ (m : ℕ) (A : Finset (Fin n)), A.card = m → b.IsAncestral A →
      ∀ X Y Z : Finset (Fin n), X ⊆ A → Y ⊆ A → Z ⊆ A → Disjoint X Z → Disjoint Y Z →
        b.DSepIn A X Y Z → CondIndep (b.ancProd A) ↑X ↑Y ↑Z by
    have hc := key _ A rfl hA (X \ Z) (Y \ Z) Z (sdiff_subset.trans hX) (sdiff_subset.trans hY)
      hZ disjoint_sdiff_self_left disjoint_sdiff_self_left
      (b.dSepIn_mono subset_rfl subset_rfl (fun _ _ h => h) sdiff_subset sdiff_subset h)
    rw [condIndep_coe_iff] at hc ⊢
    intro x'
    have e1 : X \ Z ∪ Y \ Z ∪ Z = X ∪ Y ∪ Z := by
      ext i; simp only [mem_union, mem_sdiff]; tauto
    have := hc x'
    rwa [e1, sdiff_union_self_eq_union, sdiff_union_self_eq_union] at this
  intro m
  induction m with
  | zero =>
    intro A hcard _ X Y Z hX hY hZ _ _ _
    rw [card_eq_zero] at hcard
    subst hcard
    rw [subset_empty] at hX hY hZ
    subst hX hY hZ
    intro x'
    simp
  | succ m ih =>
    intro A hcard hA X Y Z hX hY hZ hXZ hYZ h
    classical
    have hne : A.Nonempty := by rw [← card_pos, hcard]; omega
    have hs : A.max' hne ∈ A := max'_mem A hne
    set s := A.max' hne
    have hch : ∀ j ∈ A, ¬b.Edge s j := fun j hj hE =>
      absurd (le_max' A j hj) (not_le.2 (Fin.lt_def.2 hE.1))
    have hA' : b.IsAncestral (A.erase s) := fun i j hE hj =>
      mem_erase.2 ⟨fun hi => hch j (mem_of_mem_erase hj) (hi ▸ hE), hA hE (mem_of_mem_erase hj)⟩
    have hcard' : (A.erase s).card = m := by rw [card_erase_of_mem hs, hcard]; rfl
    have IH := ih (A.erase s) hcard' hA'
    have hsub : ∀ T ⊆ A, s ∉ T → T ⊆ A.erase s := fun T hT hsT i hi =>
      mem_erase.2 ⟨fun h => hsT (h ▸ hi), hT hi⟩
    have hnn : ∀ x, 0 ≤ b.ancProd A x := fun x => prod_nonneg fun j _ => by
      split_ifs <;> simp
    have hss : ¬b.Edge s s := fun hE => lt_irrefl _ hE.1
    set Ps := univ.filter fun i => b.Edge i s ∧ i ∉ Z with hPsdef
    have hPs : ∀ i ∈ Ps, b.Edge i s ∧ i ∉ Z := fun i hi => (mem_filter.1 hi).2
    have hPsA : Ps ⊆ A.erase s := fun i hi => mem_erase.2
      ⟨fun h => hss (h ▸ (hPs i hi).1), hA (hPs i hi).1 hs⟩
    have hsPs : s ∉ Ps := fun h => hss (hPs s h).1
    have hpa : ∀ i, b.Edge i s → i ∈ Ps ∪ Z := by grind
    -- the case of a sink in the first set
    have caseX : ∀ X Y : Finset (Fin n), X ⊆ A → Y ⊆ A → Disjoint X Z → Disjoint Y Z →
        b.DSepIn A X Y Z → s ∈ X → CondIndep (b.ancProd A) ↑X ↑Y ↑Z := by
      intro X Y hX hY hXZ hYZ h hsX
      have hsZ : s ∉ Z := disjoint_left.1 hXZ hsX
      have hsY : s ∉ Y := disjoint_left.1 (b.dSepIn_disjoint hX h) hsX
      have hB : b.DSepIn (A.erase s) (X.erase s ∪ Ps) Y Z :=
        b.dSepIn_erase_of_mem hs hch hsX hPs h
      have hBA : X.erase s ∪ Ps ⊆ A.erase s := union_subset (erase_subset_erase s hX) hPsA
      have hBZ : Disjoint (X.erase s ∪ Ps) Z := disjoint_union_left.2
        ⟨hXZ.mono_left (erase_subset s X), disjoint_left.2 fun i hi hiZ => (hPs i hi).2 hiZ⟩
      have hci := IH _ Y Z hBA (hsub Y hY hsY) (hsub Z hZ hsZ) hBZ hYZ hB
      have hsB : s ∉ X.erase s ∪ Ps := by simp [hsPs]
      have h2 := b.condIndep_ancProd_insert hs hch hsB hsY hsZ (by simp_all) hci
      refine condIndep_mono_left h2 (fun i hi => ?_)
        (disjoint_insert_left.2 ⟨hsY, b.dSepIn_disjoint hBA hB⟩)
      by_cases his : i = s <;> simp_all
    by_cases hsX : s ∈ X
    · exact caseX X Y hX hY hXZ hYZ h hsX
    by_cases hsY : s ∈ Y
    · exact condIndep_symm (caseX Y X hY hX hYZ hXZ (b.dSepIn_symm h) hsY)
    by_cases hsZ : s ∈ Z
    · have caseZ : ∀ X Y : Finset (Fin n), X ⊆ A → Y ⊆ A → s ∉ X → s ∉ Y → Disjoint X Z →
          Disjoint Y Z → b.DSepIn (A.erase s) (X ∪ Ps) Y (Z.erase s) →
          CondIndep (b.ancProd A) ↑X ↑Y ↑Z := by
        intro X Y hX hY hsX hsY hXZ hYZ hd
        have hXPA : X ∪ Ps ⊆ A.erase s := union_subset (hsub X hX hsX) hPsA
        have hXPZ : Disjoint (X ∪ Ps) (Z.erase s) := by
          refine disjoint_left.2 fun i hi hiZ => ?_
          rcases mem_union.1 hi with hi | hi
          · exact disjoint_left.1 hXZ hi (mem_of_mem_erase hiZ)
          · exact (hPs i hi).2 (mem_of_mem_erase hiZ)
        have hci := IH (X ∪ Ps) Y (Z.erase s) hXPA (hsub Y hY hsY) (erase_subset_erase s hZ) hXPZ
          (hYZ.mono_right (erase_subset s Z)) hd
        have hsXP : s ∉ X ∪ Ps := by simp [hsX, hsPs]
        have h2 := b.condIndep_ancProd_insert hs hch hsXP hsY (by simp) (fun i hi => by
          rcases mem_union.1 (hpa i hi) with h' | h'
          · exact mem_union_left _ (mem_union_right _ h')
          · exact mem_union_right _ (mem_erase.2 ⟨fun h => hss (h ▸ hi), h'⟩)) hci
        have hdXY : Disjoint (insert s (X ∪ Ps)) Y :=
          disjoint_insert_left.2 ⟨hsY, b.dSepIn_disjoint hXPA hd⟩
        have hsub' : X ∪ {s} ⊆ insert s (X ∪ Ps) := fun i hi => by
          rcases mem_union.1 hi with hi | hi <;> simp_all
        have h4 := condIndep_weak_union hnn (condIndep_mono_left h2 hsub' hdXY)
          (hdXY.mono_left hsub')
        simp_all
      rcases b.dSepIn_erase_of_mem_cond hs hch hsZ (hPsA.trans (erase_subset s A)) hPs h with
        hd | hd
      · exact caseZ X Y hX hY hsX hsY hXZ hYZ hd
      · exact condIndep_symm (caseZ Y X hY hX hsY hsX hYZ hXZ (b.dSepIn_symm hd))
    · have hci := IH X Y Z (hsub X hX hsX) (hsub Y hY hsY) (hsub Z hZ hsZ) hXZ hYZ
        (b.dSepIn_mono (erase_subset s A) subset_rfl (fun _ _ h => h) subset_rfl subset_rfl h)
      rw [condIndep_coe_iff] at hci ⊢
      intro x'
      have h1 : s ∉ X ∪ Y ∪ Z := by simp [hsX, hsY, hsZ]
      grind [marginal_ancProd_erase]

/-- The global Markov property for `Finset`s of nodes; `condIndep_of_dSeparated` is the
statement for arbitrary sets of nodes. -/
theorem condIndep_of_dSeparated_finset [Fintype α] {X Y Z : Finset (Fin n)}
    (h : b.DSeparated (X : Set (Fin n)) (Y : Set (Fin n)) (Z : Set (Fin n))) :
    CondIndep b.joint ↑X ↑Y ↑Z := by
  classical
  have hdesc : ∀ {i j : Fin n}, b.DescIn univ i j → b.IsDescendant i j := by
    intro i j hij
    unfold DescIn at hij
    induction hij <;> grind [IsDescendant]
  have hd : b.DSepIn univ X Y Z := fun x hx y hy p hp ha => by
    obtain ⟨i, hi, hb⟩ := h x hx y hy p hp
    refine ha.2.2 i hi ?_
    rcases hb with ⟨h1, h2, h3⟩ | ⟨h1, h2⟩
    · exact Or.inl ⟨h1, h2, fun d hd hdZ => h3 d (hdesc hd) (mem_coe.2 hdZ)⟩
    · exact Or.inr ⟨h1, mem_coe.1 h2⟩
  rw [← b.ancProd_univ]
  exact b.condIndep_ancProd univ (fun _ _ _ _ => mem_univ _) X Y Z (subset_univ _)
    (subset_univ _) (subset_univ _) hd

/-- **The global Markov property** (soundness of d-separation: Geiger, Verma & Pearl 1990;
Lauritzen, Dawid, Larsen & Leimer 1990): if `Z` d-separates `X` from `Y` in the graph of a
Bayesian network, then `X` and `Y` are conditionally independent given `Z` under its joint
law. No disjointness of `X`, `Y`, `Z` is needed. -/
theorem condIndep_of_dSeparated [Fintype α] {X Y Z : Set (Fin n)} (h : b.DSeparated X Y Z) :
    CondIndep b.joint X Y Z := by
  classical
  have := b.condIndep_of_dSeparated_finset (X := X.toFinset) (Y := Y.toFinset)
    (Z := Z.toFinset) (by simpa only [Set.coe_toFinset] using h)
  simpa only [Set.coe_toFinset] using this

end BayesNet

end Cslib.MachineLearning.GraphicalModels
