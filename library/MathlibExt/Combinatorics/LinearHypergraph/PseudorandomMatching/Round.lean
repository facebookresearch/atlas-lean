/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.LinearHypergraph.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Cast
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Pairwise.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# One round of the Rödl nibble with equalising coins

This file holds the deterministic part of one round of the nibble used to prove the
sparsified pseudorandom matching result (Corollary 4.3 of D. Y. Kang, T. Kelly, D. Kühn,
A. Methuku and D. Osthus, *A proof of the Erdős–Faber–Lovász conjecture*, Ann. of Math. 198
(2023), 537–618). A round is described by the outcome of its coins: a set `Sel` of selected
edges and a set `Q` of vertices whose equalising coin fired. A vertex is hit if it lies in a
selected edge or its own coin fired. The round keeps the selected edges that no other coin
hits (a matching) and deletes every hit vertex.

The probabilistic analysis bounds the quantities it tracks (covered vertices of a set, the
surviving edge weight of a set, degrees) by linear and quadratic expressions in the coin
counts. This file proves those deterministic Bonferroni-type bounds.

## Main definitions

* `hitSet Sel Q`: the hit vertices.
* `conflicts Sel Q e`: the number of other fired coins hitting a vertex of `e`.
* `roundMatching Sel Q`: the selected edges with no conflict.
* `hits Sel Q e`, `hitsOff Sel Q v e`: the fired coins hitting `e`, and those not at `v`.
* `survivors H Sel Q`: the edges of `H` that contain no hit vertex.

## Main results

* `roundMatching_pairwiseDisjoint`: the round matching is a matching.
* `sum_roundMatching_ge`, `sum_survivors_ge`, `degree_survivors_le`: the Bonferroni bounds.
* `card_inter_biUnion_union`, `card_sdiff_biUnion_of_subset`: bookkeeping of covered vertices
  across rounds and under deletion of matching edges.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Bonferroni-type counting bounds -/

/-- **First-order Bonferroni bound for weighted counts.** If `w ≥ 0` on `A` and every `i ∈ A`
failing `P` has `N i ≥ 1`, then
$\sum_{i \in A} w_i - \sum_{i \in A} w_i N_i \le \sum_{i \in A,\, P i} w_i$. -/
private theorem sum_sub_sum_mul_le_sum_filter {ι : Type*} (A : Finset ι) (P : ι → Prop)
    [DecidablePred P] (w : ι → ℝ) (hw : ∀ i ∈ A, 0 ≤ w i) (N : ι → ℕ)
    (hN : ∀ i ∈ A, ¬ P i → 1 ≤ N i) :
    ∑ i ∈ A, w i - ∑ i ∈ A, w i * N i ≤ ∑ i ∈ A with P i, w i := by
  rw [← sum_sub_distrib, sum_filter]
  refine sum_le_sum fun i hi => ?_
  split_ifs with h
  · have := mul_nonneg (hw i hi) (Nat.cast_nonneg (α := ℝ) (N i))
    linarith
  · have h1 : (1 : ℝ) ≤ N i := by exact_mod_cast hN i hi h
    nlinarith [mul_nonneg (hw i hi) (sub_nonneg.2 h1)]

/-- For every natural number `m`, $0 \le 1 - m + \binom{m}{2}$. -/
private theorem one_sub_add_choose_two_nonneg (m : ℕ) : 0 ≤ 1 - (m : ℝ) + (m.choose 2 : ℝ) := by
  rw [Nat.cast_choose_two]
  rcases m with _ | _ | m
  · norm_num
  · norm_num
  · push_cast
    have hm : (0 : ℝ) ≤ m := m.cast_nonneg
    nlinarith [mul_nonneg hm hm]

-- **Second-order Bonferroni bound for counts.** If every `i ∈ A` satisfying `P` has `N i = 0`, then
-- $|\{i \in A : P i\}| \le \sum_{i \in A} \bigl(1 - N_i + \binom{N_i}{2}\bigr)$.
theorem card_filter_le_sum_bonferroni {ι : Type*} (A : Finset ι) (P : ι → Prop)
    [DecidablePred P] (N : ι → ℕ) (hN : ∀ i ∈ A, P i → N i = 0) :
    ((A.filter P).card : ℝ) ≤ ∑ i ∈ A, (1 - (N i : ℝ) + ((N i).choose 2 : ℝ)) := by
  rw [card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_le_sum fun i hi => ?_
  split_ifs with h
  · simp [hN i hi h]
  · exact one_sub_add_choose_two_nonneg (N i)

/-! ### One round -/

-- **Hit vertices of a round.** For selected edges `Sel` and fired vertices `Q`, the set
-- $Q \cup \bigcup_{e \in Sel} e$.
def hitSet (Sel : Finset (Finset V)) (Q : Finset V) : Finset V :=
  Q ∪ Sel.biUnion id

-- **Conflicts of an edge.** The number of fired coins other than `e` itself that hit a vertex of
-- `e`: $|\{f \in Sel : f \ne e,\ f \cap e \ne \emptyset\}| + |Q \cap e|$.
def conflicts (Sel : Finset (Finset V)) (Q : Finset V) (e : Finset V) : ℕ :=
  (Sel.filter fun f => f ≠ e ∧ ¬ Disjoint f e).card + (Q ∩ e).card

-- **Matching of a round.** For a finite set $\mathrm{Sel}$ of finite subsets of a vertex set $V$
-- and a finite set $Q \subseteq V$, the round matching is the set of $e \in \mathrm{Sel}$ that meet
-- no other member of $\mathrm{Sel}$ and no vertex of $Q$:
-- $$\{e \in \mathrm{Sel} : e \cap f = \emptyset \text{ for all } f \in \mathrm{Sel} \text{ with } f
-- \ne e, \text{ and } e \cap Q = \emptyset\}.$$
-- In a round of the nibble, $\mathrm{Sel}$ is the set of selected edges and $Q$ the set of fired
-- vertices.
def roundMatching (Sel : Finset (Finset V)) (Q : Finset V) : Finset (Finset V) :=
  Sel.filter fun e => conflicts Sel Q e = 0

-- **Coins hitting an edge.** $|\{f \in Sel : f \cap e \ne \emptyset\}| + |Q \cap e|$.
def hits (Sel : Finset (Finset V)) (Q : Finset V) (e : Finset V) : ℕ :=
  (Sel.filter fun f => ¬ Disjoint f e).card + (Q ∩ e).card

-- **Coins hitting an edge away from a vertex.** The fired coins that hit `e` and are not coins at
-- `v`: $|\{f \in Sel : v \notin f,\ f \ne e,\ f \cap e \ne \emptyset\}| + |(Q \cap e) \setminus
-- \{v\}|$.
def hitsOff (Sel : Finset (Finset V)) (Q : Finset V) (v : V) (e : Finset V) : ℕ :=
  (Sel.filter fun f => v ∉ f ∧ f ≠ e ∧ ¬ Disjoint f e).card + ((Q ∩ e).erase v).card

-- **Surviving edges of a round.** For finite sets $H$ and $\mathrm{Sel}$ of finite subsets of a
-- vertex set $V$ and a finite set $Q \subseteq V$, the surviving edges are the edges of $H$ that
-- contain no vertex of $Q$ and no vertex of any member of $\mathrm{Sel}$:
-- $$\Bigl\{e \in H : e \cap \Bigl(Q \cup \bigcup_{f \in \mathrm{Sel}} f\Bigr) = \emptyset\Bigr\}.$$
-- In a round of the nibble, $\mathrm{Sel}$ is the set of selected edges and $Q$ the set of fired
-- vertices.
def survivors (H Sel : Finset (Finset V)) (Q : Finset V) : Finset (Finset V) :=
  H.filter fun e => Disjoint e (hitSet Sel Q)

theorem roundMatching_subset (Sel : Finset (Finset V)) (Q : Finset V) :
    roundMatching Sel Q ⊆ Sel :=
  filter_subset _ _

theorem conflicts_eq_zero_iff {Sel : Finset (Finset V)} {Q : Finset V} {e : Finset V} :
    conflicts Sel Q e = 0 ↔ (∀ f ∈ Sel, f ≠ e → Disjoint f e) ∧ Disjoint Q e := by
  rw [conflicts, Nat.add_eq_zero_iff, card_eq_zero, card_eq_zero, filter_eq_empty_iff,
    ← disjoint_iff_inter_eq_empty]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun f hf hne => by_contra fun hd => h1 hf ⟨hne, hd⟩, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun f hf h => h.2 (h1 f hf h.1), h2⟩

theorem hits_eq_zero_iff {Sel : Finset (Finset V)} {Q : Finset V} {e : Finset V} :
    hits Sel Q e = 0 ↔ (∀ f ∈ Sel, Disjoint f e) ∧ Disjoint Q e := by
  rw [hits, Nat.add_eq_zero_iff, card_eq_zero, card_eq_zero, filter_eq_empty_iff,
    ← disjoint_iff_inter_eq_empty]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨fun f hf => by_contra fun hd => h1 hf hd, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨fun f hf h => h (h1 f hf), h2⟩

-- **The round matching is a matching.** Distinct edges of `roundMatching Sel Q` are disjoint.
theorem roundMatching_pairwiseDisjoint (Sel : Finset (Finset V)) (Q : Finset V) :
    ((roundMatching Sel Q : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
  intro e he f hf hne
  have he' := mem_filter.1 he
  have hf' := mem_filter.1 hf
  exact (conflicts_eq_zero_iff.1 hf'.2).1 e he'.1 hne

/-- Every selected edge consists of hit vertices. -/
private theorem subset_hitSet_of_mem {Sel : Finset (Finset V)} {Q : Finset V} {e : Finset V}
    (he : e ∈ Sel) : e ⊆ hitSet Sel Q :=
  (subset_biUnion_of_mem id he).trans subset_union_right

theorem survivors_subset (H Sel : Finset (Finset V)) (Q : Finset V) :
    survivors H Sel Q ⊆ H :=
  filter_subset _ _

-- **Surviving edges avoid the round matching.** An edge that survives the round is disjoint from
-- every edge of the round matching.
theorem disjoint_of_mem_survivors_of_mem_roundMatching {H Sel : Finset (Finset V)}
    {Q : Finset V} {e f : Finset V} (hf : f ∈ survivors H Sel Q)
    (he : e ∈ roundMatching Sel Q) : Disjoint f e :=
  (mem_filter.1 hf).2.mono_right (subset_hitSet_of_mem (roundMatching_subset Sel Q he))

-- An edge of `H` survives the round if and only if no fired coin hits it.
theorem mem_survivors_iff {H Sel : Finset (Finset V)} {Q : Finset V} {e : Finset V} :
    e ∈ survivors H Sel Q ↔ e ∈ H ∧ hits Sel Q e = 0 := by
  rw [survivors, mem_filter, hits_eq_zero_iff, hitSet, disjoint_union_right,
    disjoint_biUnion_right]
  constructor
  · rintro ⟨he, hQ, hS⟩
    exact ⟨he, fun f hf => (hS f hf).symm, hQ.symm⟩
  · rintro ⟨he, hS, hQ⟩
    exact ⟨he, hQ.symm, fun f hf => (hS f hf).symm⟩

theorem hitsOff_le_hits (Sel : Finset (Finset V)) (Q : Finset V) (v : V) (e : Finset V) :
    hitsOff Sel Q v e ≤ hits Sel Q e := by
  refine Nat.add_le_add (card_le_card fun f hf => ?_) card_erase_le
  rw [mem_filter] at hf ⊢
  exact ⟨hf.1, hf.2.2.2⟩

-- **Coverage lower bound (first-order Bonferroni).** For weights `w ≥ 0` on the selected edges,
-- $\sum_{e \in Sel} w(e) - \sum_{e \in Sel} w(e)\,\mathrm{conflicts}(e) \le \sum_{e \in
-- \mathrm{roundMatching}} w(e)$.
theorem sum_roundMatching_ge (Sel : Finset (Finset V)) (Q : Finset V) (w : Finset V → ℝ)
    (hw : ∀ e ∈ Sel, 0 ≤ w e) :
    ∑ e ∈ Sel, w e - ∑ e ∈ Sel, w e * conflicts Sel Q e ≤
      ∑ e ∈ roundMatching Sel Q, w e :=
  sum_sub_sum_mul_le_sum_filter Sel _ w hw _ fun _ _ h => Nat.one_le_iff_ne_zero.2 h

-- **Surviving weight lower bound (first-order Bonferroni).** For weights `w ≥ 0` on `H`, $\sum_{e
-- \in H} w(e) - \sum_{e \in H} w(e)\,\mathrm{hits}(e) \le \sum_{e \in \mathrm{survivors}} w(e)$.
theorem sum_survivors_ge (H Sel : Finset (Finset V)) (Q : Finset V) (w : Finset V → ℝ)
    (hw : ∀ e ∈ H, 0 ≤ w e) :
    ∑ e ∈ H, w e - ∑ e ∈ H, w e * hits Sel Q e ≤ ∑ e ∈ survivors H Sel Q, w e := by
  refine sum_sub_sum_mul_le_sum_filter H _ w hw _ fun e he h => ?_
  refine Nat.one_le_iff_ne_zero.2 fun h0 => h ?_
  exact (mem_survivors_iff.2 ⟨he, h0⟩ |> mem_filter.1).2

/-- **Degree upper bound (second-order Bonferroni).** The degree of `v` among the surviving
edges is at most $\sum_{e \in H,\, v \in e} \bigl(1 - N_e + \binom{N_e}{2}\bigr)$ where
$N_e = \mathrm{hitsOff}(v, e)$ counts the fired coins hitting `e` that are not coins at `v`. -/
private theorem degree_survivors_le (H Sel : Finset (Finset V)) (Q : Finset V) (v : V) :
    (degree (survivors H Sel Q) v : ℝ) ≤
      ∑ e ∈ H.filter (fun e => v ∈ e),
        (1 - (hitsOff Sel Q v e : ℝ) + ((hitsOff Sel Q v e).choose 2 : ℝ)) := by
  have heq : (survivors H Sel Q).filter (fun e => v ∈ e) =
      (H.filter fun e => v ∈ e).filter fun e => Disjoint e (hitSet Sel Q) := by
    rw [survivors, filter_filter, filter_filter]
    exact filter_congr fun _ _ => and_comm
  rw [degree, heq]
  refine card_filter_le_sum_bonferroni _ _ _ fun e he hd => ?_
  have hmem : e ∈ survivors H Sel Q := mem_filter.2 ⟨(mem_filter.1 he).1, hd⟩
  have h0 := (mem_survivors_iff.1 hmem).2
  exact Nat.eq_zero_of_le_zero (h0 ▸ hitsOff_le_hits Sel Q v e)

/-! ### Bookkeeping of covered vertices -/

-- **Covered vertices of a matching.** For a matching `M`,
-- $|S \cap V(M)| = \sum_{e \in M} |S \cap e|$.
theorem card_inter_biUnion_eq_sum (S : Finset V) {M : Finset (Finset V)}
    (hM : (M : Set (Finset V)).PairwiseDisjoint id) :
    (S ∩ M.biUnion id).card = ∑ e ∈ M, (S ∩ e).card := by
  rw [inter_biUnion, card_biUnion]
  · rfl
  · intro e he f hf hne
    exact (hM he hf hne).mono inter_subset_right inter_subset_right

-- **Combining matchings of consecutive rounds.** If `M₁` and `M₂` are matchings and every edge of
-- `M₂` is disjoint from every edge of `M₁`, then `M₁ ∪ M₂` is a matching.
theorem pairwiseDisjoint_union {M₁ M₂ : Finset (Finset V)}
    (h₁ : (M₁ : Set (Finset V)).PairwiseDisjoint id)
    (h₂ : (M₂ : Set (Finset V)).PairwiseDisjoint id)
    (h : ∀ e ∈ M₁, ∀ f ∈ M₂, Disjoint f e) :
    ((M₁ ∪ M₂ : Finset (Finset V)) : Set (Finset V)).PairwiseDisjoint id := by
  rw [coe_union]
  exact h₁.union h₂ fun e he f hf _ => (h e he f hf).symm

-- **Covered vertices add up across rounds.** If every edge of `M₂` is disjoint from every edge of
-- `M₁`, then $|S \cap V(M_1 \cup M_2)| = |S \cap V(M_1)| + |S \cap V(M_2)|$.
theorem card_inter_biUnion_union (S : Finset V) {M₁ M₂ : Finset (Finset V)}
    (h : ∀ e ∈ M₁, ∀ f ∈ M₂, Disjoint f e) :
    (S ∩ (M₁ ∪ M₂).biUnion id).card =
      (S ∩ M₁.biUnion id).card + (S ∩ M₂.biUnion id).card := by
  rw [union_biUnion, inter_union_distrib_left]
  refine card_union_of_disjoint ?_
  refine (Disjoint.mono inter_subset_right inter_subset_right) ?_
  rw [disjoint_biUnion_left]
  intro e he
  rw [disjoint_biUnion_right]
  intro f hf
  exact (h e he f hf).symm

-- **Uncovered vertices after deleting matching edges.** If `M ⊆ M₀` and `M₀` is a matching, then
-- $|S \setminus V(M)| = |S \setminus V(M_0)| + \sum_{e \in M_0 \setminus M} |S \cap e|$.
theorem card_sdiff_biUnion_of_subset (S : Finset V) {M M₀ : Finset (Finset V)} (hsub : M ⊆ M₀)
    (hM₀ : (M₀ : Set (Finset V)).PairwiseDisjoint id) :
    (S \ M.biUnion id).card =
      (S \ M₀.biUnion id).card + ∑ e ∈ M₀ \ M, (S ∩ e).card := by
  have hunion : M ∪ (M₀ \ M) = M₀ := union_sdiff_of_subset hsub
  have hdisj : ∀ e ∈ M, ∀ f ∈ M₀ \ M, Disjoint f e := fun e he f hf =>
    hM₀ (mem_sdiff.1 hf).1 (hsub he) fun hfe => (mem_sdiff.1 hf).2 (hfe ▸ he)
  have h3 := card_inter_biUnion_union S hdisj
  rw [hunion] at h3
  have h4 := card_inter_biUnion_eq_sum S (M := M₀ \ M)
    (hM₀.subset (by rw [coe_sdiff]; exact Set.sdiff_subset))
  have h1 := card_sdiff_add_card_inter S (M.biUnion id)
  have h2 := card_sdiff_add_card_inter S (M₀.biUnion id)
  omega

end MathlibExt.Combinatorics.LinearHypergraph.PseudorandomMatching
