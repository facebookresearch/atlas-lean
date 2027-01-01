/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Phylogenetics.FitchLabeling

/-!
# Optimality of Fitch's top-down labeling

`fitchLabeling_optimal`: for a finite set of states and a rooted binary tree with unit costs,
Fitch's top-down labeling from Fitch's root state agrees with the observed leaf states, costs
exactly Fitch's count, and costs no more than any labeling that agrees with the observed leaf
states, whatever its root state.
-/

set_option autoImplicit false

namespace Cslib.Bioinformatics.Phylogenetics.Parsimony

open FelsensteinPruning Tree MinTropical

variable {L S : Type*} [DecidableEq S]

-- Every child receives a state of its own Fitch set, so an induction over the tree, with the root
-- state in the root's Fitch set, gives agreement and the cost. Optimality then follows from
-- Sankoff's lower bound and `fitch_score_eq`.

/-- Fitch's candidate set is never empty. -/
private theorem fitch_fst_nonempty {R : Type*} (σ : L → S) :
    ∀ t : Tree L S R, (fitch σ t).1.Nonempty
  | leaf l => by simp [fitch]
  | node _ l _ r => by
    by_cases h : ((fitch σ l).1 ∩ (fitch σ r).1).Nonempty
    · simp [fitch, h]
    · simpa [fitch, h] using (fitch_fst_nonempty σ l).mono Finset.subset_union_left

/-- The state that Fitch's labeling gives a child lies in the child's Fitch set. -/
private theorem child_state_mem {R : Type*} (σ : L → S)
    (ch : {choose : Finset S → S // ∀ A : Finset S, A.Nonempty → choose A ∈ A})
    (u : Tree L S R) (s : S) :
    (if s ∈ (fitch σ u).1 then s else ch.val (fitch σ u).1) ∈ (fitch σ u).1 := by
  split_ifs with h
  · exact h
  · exact ch.2 _ (fitch_fst_nonempty σ u)

/-- The unit cost of the edge from a parent in state `s` to the state that Fitch's labeling gives
the child `u` is `0` if `s` lies in the child's Fitch set and `1` otherwise. -/
private theorem untrop_unitCost_child {R : Type*} (σ : L → S)
    (ch : {choose : Finset S → S // ∀ A : Finset S, A.Nonempty → choose A ∈ A})
    (u : Tree L S R) (s : S) :
    untrop (unitCost s (if s ∈ (fitch σ u).1 then s else ch.val (fitch σ u).1)) =
      if s ∈ (fitch σ u).1 then 0 else 1 := by
  by_cases h : s ∈ (fitch σ u).1
  · simp [unitCost, h]
  · have hne : s ≠ ch.val (fitch σ u).1 := fun e => h (e ▸ ch.2 _ (fitch_fst_nonempty σ u))
    simp [unitCost, h, hne]

/-- From a root state in the root's Fitch set, Fitch's labeling agrees with the leaf states. -/
private theorem agrees_fitchLabeling (σ : L → S)
    (ch : {choose : Finset S → S // ∀ A : Finset S, A.Nonempty → choose A ∈ A}) :
    ∀ (t : Tree L S Cost) (s : S), s ∈ (fitch σ t).1 → Agrees σ t s (fitchLabeling σ ch t s)
  | leaf l, s, hs => by simpa [fitch, Agrees] using hs
  | node P l Q r, s, _ =>
    ⟨agrees_fitchLabeling σ ch l _ (child_state_mem σ ch l s),
      agrees_fitchLabeling σ ch r _ (child_state_mem σ ch r s)⟩

/-- With unit costs and a root state in the root's Fitch set, Fitch's labeling costs Fitch's
count. -/
private theorem edgeCost_fitchLabeling (σ : L → S)
    (ch : {choose : Finset S → S // ∀ A : Finset S, A.Nonempty → choose A ∈ A}) :
    ∀ t : Tree L S Cost, IsUnitCost t → ∀ s ∈ (fitch σ t).1,
      edgeCost t s (fitchLabeling σ ch t s) = (fitch σ t).2
  | leaf l, _, s, _ => by simp [edgeCost, fitch]
  | node P l Q r, ht, s, hs => by
    obtain ⟨rfl, rfl, hl, hr⟩ := ht
    have el := edgeCost_fitchLabeling σ ch l hl _ (child_state_mem σ ch l s)
    have er := edgeCost_fitchLabeling σ ch r hr _ (child_state_mem σ ch r s)
    simp only [edgeCost, fitchLabeling]
    rw [untrop_unitCost_child, untrop_unitCost_child, el, er]
    by_cases hi : ((fitch σ l).1 ∩ (fitch σ r).1).Nonempty
    · have hs' : s ∈ (fitch σ l).1 ∩ (fitch σ r).1 := by simpa [fitch, hi] using hs
      obtain ⟨ha, hb⟩ := Finset.mem_inter.mp hs'
      simp [fitch, hi, ha, hb]
    · have hs' : s ∈ (fitch σ l).1 ∪ (fitch σ r).1 := by simpa [fitch, hi] using hs
      have hab : ¬(s ∈ (fitch σ l).1 ∧ s ∈ (fitch σ r).1) :=
        fun h => hi ⟨s, Finset.mem_inter.mpr h⟩
      by_cases ha : s ∈ (fitch σ l).1 <;> by_cases hb : s ∈ (fitch σ r).1
      · exact absurd ⟨ha, hb⟩ hab
      · simp only [fitch, hi, ha, hb, ite_true, ite_false]
        push_cast
        ac_rfl
      · simp only [fitch, hi, ha, hb, ite_true, ite_false]
        push_cast
        ac_rfl
      · simp [ha, hb] at hs'

/-- **Fitch's top-down labeling is optimal.** Let $S$ be a finite set of states, $\sigma$ the
observed states at the leaves, $\mathrm{ch}$ a choice function picking an element of every
nonempty set of states, and $t$ a rooted binary tree with unit costs on every edge. Let $F(t)$ be
the root's candidate set from Fitch's algorithm on $t$ and $m$ the count it returns, let
$s = \mathrm{ch}(F(t))$ be Fitch's root state, and let $z$ be Fitch's top-down labeling of $t$ from
$s$. Then $z$ with root state $s$ agrees with $\sigma$, the total cost of $z$ is $m$, and $z$ is
optimal: its total cost is at most that of every labeling $z'$ with any root state $s'$ that agrees
with $\sigma$. For the single-leaf tree $t = l$, $s = \sigma(l)$, $z$ is empty and both costs are
$0$.

Source: as stated on the repository page `graph/roadmap/Biology/phylogenetics/`
`likelihood-and-parsimony/small-parsimony-problem/fitch-labeling-optimal.md`, which credits
[*Algorithms for Phylogenetic Reconstructions* (Bielefeld University lecture notes, §5.2,
p. 29)][bielefeld2019phylogenetic] (not read; unverified); and Y. Inbar and T. Hartman (scribes;
lecturer R. Shamir), *Algorithms for Molecular Biology*, Lecture 8, Tel Aviv University,
December 18, 2000 (section "Small Parsimony") (not read; unverified). -/
public theorem fitchLabeling_optimal [Finite S] (σ : L → S)
    (ch : {choose : Finset S → S // ∀ A : Finset S, A.Nonempty → choose A ∈ A})
    (t : Tree L S Cost) (ht : IsUnitCost t) :
    Agrees σ t (ch.val (fitch σ t).1) (fitchLabeling σ ch t) ∧
      edgeCost t (ch.val (fitch σ t).1) (fitchLabeling σ ch t) = (fitch σ t).2 ∧
      ∀ (s' : S) (z' : Labeling t), Agrees σ t s' z' →
        edgeCost t (ch.val (fitch σ t).1) (fitchLabeling σ ch t) ≤ edgeCost t s' z' := by
  have := Fintype.ofFinite S
  have hs := ch.2 _ (fitch_fst_nonempty σ t)
  have hc := edgeCost_fitchLabeling σ ch t ht _ hs
  refine ⟨agrees_fitchLabeling σ ch t _ hs, hc, fun s' z' hz' => ?_⟩
  rw [hc, fitch_score_eq σ t ht]
  exact (Finset.inf_le (Finset.mem_univ s')).trans (sankoff_le_edgeCost σ t s' z' hz')

end Cslib.Bioinformatics.Phylogenetics.Parsimony
