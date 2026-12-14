/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.BooleanFunctions.Certificate
public import CSLibExt.Complexity.BooleanFunctions.DecisionTreeReindex

import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Positivity

/-!
# Effective proof length of adaptive PCP verifiers

At a fixed input, a possibly adaptive verifier that tosses `r` coins and queries at most `q`
positions of a binary proof is a family of binary decision trees `T ρ`, one for each random
string `ρ : Fin r → Bool`, of depth at most `q`: a tree queries a position of the proof and
continues according to the answer. This module bounds the set of positions that the verifier can
query, on some random string and some proof, by `2 ^ (q + r)`, and deduces that a proof of length
`2 ^ (q + r)` suffices.

## Main results

* `Cslib.Complexity.PCP.effective_proof_length`: at most `2 ^ (q + r)` positions are queryable,
  and the verifier is equivalent to one whose proofs have length `2 ^ (q + r)`.

## References

* [O. Goldreich, *Computational Complexity: A Conceptual Perspective* (§9.3.1,
  Exercise 9.15)][goldreich2008complexity].
-/

@[expose] public section

namespace StatMech.OSSS.DecisionTree

variable {E F : Type*}

-- The positions that label the nodes of a decision tree, whichever the answers.
@[nolint docBlame]
def nodeLabels [DecidableEq E] : DecisionTree E → Finset E
  | leaf _ => ∅
  | node e t f => insert e (t.nodeLabels ∪ f.nodeLabels)

-- The positions queried on an input label nodes of the tree.
theorem queried_subset_nodeLabels [DecidableEq E] (T : DecisionTree E) (ω : ConfigSpace E) :
    T.queried ω ⊆ T.nodeLabels := by
  induction T with
  | leaf b => simp [queried]
  | node e t f iht ihf =>
    simp only [queried, nodeLabels]
    refine Finset.insert_subset_insert _ ?_
    split
    · exact iht.trans Finset.subset_union_left
    · exact ihf.trans Finset.subset_union_right

-- A tree of depth `d` has at most `2 ^ d - 1` internal nodes, hence fewer than `2 ^ d` labels.
theorem card_nodeLabels_add_one_le [DecidableEq E] (T : DecisionTree E) :
    T.nodeLabels.card + 1 ≤ 2 ^ T.depth := by
  induction T with
  | leaf b => simp [nodeLabels, depth]
  | node e t f iht ihf =>
    have h1 : 2 ^ t.depth ≤ 2 ^ (max t.depth f.depth) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_left _ _)
    have h2 : 2 ^ f.depth ≤ 2 ^ (max t.depth f.depth) :=
      Nat.pow_le_pow_right (by norm_num) (le_max_right _ _)
    have hc : (insert e (t.nodeLabels ∪ f.nodeLabels)).card ≤
        1 + (t.nodeLabels.card + f.nodeLabels.card) :=
      (Finset.card_insert_le _ _).trans (by
        have := Finset.card_union_le t.nodeLabels f.nodeLabels
        omega)
    simp only [nodeLabels, depth]
    rw [pow_add, pow_one]
    omega

-- Relabelling the queries of a tree does not change its depth.
theorem depth_reindex (iota : E → F) (T : DecisionTree E) : (T.reindex iota).depth = T.depth := by
  induction T with
  | leaf b => rfl
  | node e t f iht ihf => simp [reindex, depth, iht, ihf]

end StatMech.OSSS.DecisionTree

namespace Cslib.Complexity.PCP

open StatMech.OSSS StatMech.OSSS.DecisionTree

variable {P : Type*} [DecidableEq P] {r q : ℕ}

-- The positions that label a node of some tree of a family, which contain the queryable ones,
-- number at most `2 ^ (q + r)` when the trees have depth at most `q`.
theorem card_biUnion_nodeLabels_le (T : (Fin r → Bool) → DecisionTree P)
    (hT : ∀ ρ, (T ρ).depth ≤ q) :
    (Finset.univ.biUnion fun ρ => (T ρ).nodeLabels).card ≤ 2 ^ (q + r) := by
  calc (Finset.univ.biUnion fun ρ => (T ρ).nodeLabels).card
      ≤ ∑ ρ, (T ρ).nodeLabels.card := Finset.card_biUnion_le
    _ ≤ ∑ _ρ : Fin r → Bool, 2 ^ q := by
        refine Finset.sum_le_sum fun ρ _ => ?_
        have h1 := card_nodeLabels_add_one_le (T ρ)
        have h2 : 2 ^ (T ρ).depth ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (hT ρ)
        omega
    _ = 2 ^ (q + r) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_bool, smul_eq_mul, pow_add, mul_comm]

-- At most `2 ^ (q + r)` positions are queryable.
theorem encard_queryable_le (T : (Fin r → Bool) → DecisionTree P)
    (hT : ∀ ρ, (T ρ).depth ≤ q) :
    (⋃ ρ, ⋃ π : P → Bool, (↑((T ρ).queried π) : Set P)).encard ≤ 2 ^ (q + r) := by
  have hsub : (⋃ ρ, ⋃ π : P → Bool, (↑((T ρ).queried π) : Set P)) ⊆
      ↑(Finset.univ.biUnion fun ρ => (T ρ).nodeLabels) := by
    intro p hp
    simp only [Set.mem_iUnion, Finset.mem_coe] at hp
    obtain ⟨ρ, π, hp⟩ := hp
    simp only [Finset.coe_biUnion, Finset.coe_univ, Set.mem_univ, Set.iUnion_true, Set.mem_iUnion,
      Finset.mem_coe]
    exact ⟨ρ, queried_subset_nodeLabels (T ρ) π hp⟩
  refine (Set.encard_le_encard hsub).trans ?_
  rw [Set.encard_coe_eq_coe_finsetCard]
  exact_mod_cast card_biUnion_nodeLabels_le T hT

-- The verifier is equivalent to one with proofs of length `2 ^ (q + r)`.
omit [DecidableEq P] in
theorem exists_equivalent_verifier (T : (Fin r → Bool) → DecisionTree P)
    (hT : ∀ ρ, (T ρ).depth ≤ q) :
    ∃ T' : (Fin r → Bool) → DecisionTree (Fin (2 ^ (q + r))),
      (∀ ρ, (T' ρ).depth ≤ q) ∧
      (∀ π : P → Bool, ∃ π' : Fin (2 ^ (q + r)) → Bool,
        ∀ ρ, (T' ρ).eval π' = (T ρ).eval π) ∧
      (∀ π' : Fin (2 ^ (q + r)) → Bool, ∃ π : P → Bool,
        ∀ ρ, (T ρ).eval π = (T' ρ).eval π') := by
  classical
  have hNpos : 0 < 2 ^ (q + r) := by positivity
  set S : Finset P := Finset.univ.biUnion fun ρ => (T ρ).nodeLabels with hSdef
  have hS : S.card ≤ 2 ^ (q + r) := card_biUnion_nodeLabels_le T hT
  let e : P → Fin (2 ^ (q + r)) := fun p =>
    if hp : p ∈ S then Fin.castLE hS (S.equivFin ⟨p, hp⟩) else ⟨0, hNpos⟩
  have he : ∀ p ∈ S, ∀ p' ∈ S, e p = e p' → p = p' := by
    intro p hp p' hp' h
    simp only [e, hp, hp', dite_true] at h
    have := (S.equivFin).injective (Fin.castLE_injective hS h)
    exact congrArg Subtype.val this
  have hlab : ∀ ρ, (T ρ).nodeLabels ⊆ S := fun ρ =>
    Finset.subset_biUnion_of_mem (fun ρ => (T ρ).nodeLabels) (Finset.mem_univ ρ)
  refine ⟨fun ρ => (T ρ).reindex e, fun ρ => by rw [depth_reindex]; exact hT ρ, ?_, ?_⟩
  · intro π
    refine ⟨fun k => if h : ∃ p ∈ S, e p = k then π h.choose else false, fun ρ => ?_⟩
    rw [eval_reindex]
    refine eval_eq_of_agree_on_queried (T ρ) π _ fun x hx => ?_
    have hxS : x ∈ S := hlab ρ (queried_subset_nodeLabels (T ρ) π hx)
    have h : ∃ p ∈ S, e p = e x := ⟨x, hxS, rfl⟩
    have hc := h.choose_spec
    have : h.choose = x := he _ hc.1 _ hxS hc.2
    simp only [restrictConfig, h, dite_true, this]
  · intro π'
    exact ⟨fun p => π' (e p), fun ρ => by rw [eval_reindex]; rfl⟩

/-- **Effective proof length of adaptive PCP verifiers.** Fix an input and let a possibly
adaptive verifier that tosses `r` coins and queries at most `q` positions of a binary proof be
given as a family `T ρ` of binary decision trees over the proof positions `P`, one for each
random string `ρ : Fin r → Bool`, each of depth at most `q`. Then at most `2 ^ (q + r)`
positions can be queried, over all random strings and all proofs: the set of positions `p` with
`p ∈ (T ρ).queried π` for some `ρ` and `π` has at most `2 ^ (q + r)` elements. Consequently, the
proofs of the verifier can be taken to be binary strings of length `2 ^ (q + r)`: there are trees
`T' ρ` over the positions `Fin (2 ^ (q + r))`, of depth at most `q`, such that each proof `π`
of `T` has a proof `π'` of `T'` with `(T' ρ).eval π' = (T ρ).eval π` for all `ρ`, and each proof
`π'` of `T'` has such a proof `π` of `T`. Evaluating a tree gives whether the verifier accepts.

Source: [O. Goldreich, *Computational Complexity: A Conceptual Perspective* (§9.3.1, the
paragraph "Randomness versus proof length"; Exercise 9.15)][goldreich2008complexity] defines the
positions relevant to an input, those queried for some coin tosses and some oracle, and the
effective proof length, and bounds it by `2 ^ (r + q)`, the bound of this statement, and by
`2 ^ r * q` for nonadaptive systems. These passages were read in the author's draft of Chapters 9
and 10 of April 2007, on pp. 420–421 and 448–449 of that draft. The nonadaptive bound is also in
[S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (Ch. 18, note 1 after
Theorem 18.2, p. 18.3)][arora2007complexity]. The proof here, using the bound of `2 ^ q - 1`
internal nodes for a tree of depth `q`, and the explicit short-proof verifier `T'` are derived
here. -/
theorem effective_proof_length (T : (Fin r → Bool) → DecisionTree P)
    (hT : ∀ ρ, (T ρ).depth ≤ q) :
    (⋃ ρ, ⋃ π : P → Bool, (↑((T ρ).queried π) : Set P)).encard ≤ 2 ^ (q + r) ∧
    ∃ T' : (Fin r → Bool) → DecisionTree (Fin (2 ^ (q + r))),
      (∀ ρ, (T' ρ).depth ≤ q) ∧
      (∀ π : P → Bool, ∃ π' : Fin (2 ^ (q + r)) → Bool,
        ∀ ρ, (T' ρ).eval π' = (T ρ).eval π) ∧
      (∀ π' : Fin (2 ^ (q + r)) → Bool, ∃ π : P → Bool,
        ∀ ρ, (T ρ).eval π = (T' ρ).eval π') :=
  ⟨encard_queryable_le T hT, exists_equivalent_verifier T hT⟩

end Cslib.Complexity.PCP
