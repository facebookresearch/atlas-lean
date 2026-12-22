/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.Propositional.SemanticTableau

/-! Concrete tableaux for the propositional expansion rules. -/

namespace Cslib.Logic.PL.Tableau

open Calculus Tree

private abbrev P : Formula Bool := .atom false
private abbrev Q : Formula Bool := .atom true
private abbrev A : Formula Bool := .neg (.imp P P)
private abbrev N : Formula Bool := .neg .bot

local notation "𝒯" => propositionalTableau Bool

-- Truth and falsum do not depend on the valuation; the mixed connectives do.
example : (.neg (.imp (.and .top Q) (.or .bot P)) : Formula Bool).evalBool id = true := by simp

example : (.neg (.imp (.and .top Q) (.or .bot P)) : Formula Bool).evalBool (! ·) = false := by simp

-- Constructor simp lemmas stop at the symbolic subformulas instead of turning them into matches.
example (v : Bool → Bool) (F G : Formula Bool) :
    ((Formula.top.and F).imp (Formula.bot.or G.neg)).evalBool v =
      (!F.evalBool v || !G.evalBool v) := by simp

example : (𝒯).rule (.neg (.neg P)) = some (.unary P) ∧
    (𝒯).rule (.neg .top) = some (.unary .bot) ∧ (𝒯).rule N = some (.unary .top) := by
  simp [propositionalTableau_rule_eq_some_iff]

example : (𝒯).rule (.and P Q) = some (.alpha P Q) ∧
    (𝒯).rule (.neg (.or P Q)) = some (.alpha (.neg P) (.neg Q)) ∧
    (𝒯).rule (.neg (.imp P Q)) = some (.alpha P (.neg Q)) := by
  simp [propositionalTableau_rule_eq_some_iff]

example : (𝒯).rule (.neg (.and P Q)) = some (.beta (.neg P) (.neg Q)) ∧
    (𝒯).rule (.or P Q) = some (.beta P Q) ∧ (𝒯).rule (.imp P .bot) = some (.beta (.neg P) .bot) := by
  simp [propositionalTableau_rule_eq_some_iff]

example : (𝒯).rule P = none ∧ (𝒯).rule (.neg P) = none ∧
    (𝒯).rule .top = none ∧ (𝒯).rule .bot = none := by
  simp [propositionalTableau_rule_eq_none_iff]

private abbrev prefixes (p : List Bool) : Set (List Bool) := {q | q <+: p}

-- With empty input the only node is the unlabelled root. Its branch is open, but there is
-- no formula left to expand, so the tableau is maximal.
private abbrev emptySeed : Tree Bool := Tree.seed []

private theorem empty_no_formula (path : Set (List Bool)) (F : Formula Bool) :
    ¬ emptySeed.HasOn path F := by
  simp [Tree.hasOn_iff, Tree.mem_seed_labels]

example : (𝒯).IsTableau ∅ emptySeed ∧ ¬ emptySeed.Closed ∧ (𝒯).Maximal emptySeed := by
  have hb : emptySeed.IsBranch (prefixes []) :=
    (isBranch_iff _ _).2 (Or.inl ⟨[], by simp [Tree.isLeaf_iff, Tree.isNode_iff, mem_seed_labels], rfl⟩)
  have ho : emptySeed.BranchOpen (prefixes []) := by
    simp [branchOpen_iff, branchClosed_iff, empty_no_formula]
  refine ⟨(isTableau_iff _ _ _).2 ⟨[], by simp, fun _ ↦ by simp, .refl⟩, ?_, ?_⟩
  · intro hc
    exact (branchOpen_iff _ _).1 ho ((closed_iff _).1 hc _ hb)
  · apply (maximal_iff _ _).2
    intro path _
    exact Or.inr ((branchMaximal_iff _ _ _).2 fun F _ hF _ ↦ (empty_no_formula path F hF).elim)

-- The alpha expansion of ¬(p → p) adds first p and then ¬p, with no sibling.
private abbrev beforeAlpha : Tree Bool := ⟨{([false], A)}, ∅⟩
private abbrev afterAlpha : Tree Bool :=
  ⟨{([false], A), ([false, false], P), ([false, false, false], .neg P)}, {([false], A)}⟩

private theorem singletonSeed : Tree.seed [A] = beforeAlpha := by
  apply Tree.ext
  · ext ⟨p, F⟩
    rw [mem_seed_labels]
    constructor
    · rintro ⟨i, rfl, h⟩
      cases i with
      | zero => simpa using h.symm
      | succ i => simp at h
    · simp only [Set.mem_singleton_iff, Prod.mk.injEq]
      rintro ⟨rfl, rfl⟩
      exact ⟨0, rfl, rfl⟩
  · exact seed_expansions _

private theorem alphaStep : (𝒯).Step beforeAlpha afterAlpha := by
  apply (step_iff _ _ _).2
  refine ⟨[false], A, .alpha P (.neg P), ?_, ?_, ?_, ?_⟩
  · simp [Tree.isLeaf_iff, Tree.isNode_iff]
  · exact (Tree.hasOn_iff _ _ _).2 ⟨[false], List.prefix_refl _, by simp⟩
  · simp [propositionalTableau_rule_eq_some_iff]
  · apply Tree.ext
    · ext q
      simp only [Tree.labels_graft, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
      tauto
    · simp

private theorem alphaClosure : afterAlpha.Closed := by
  apply (closed_iff _).2
  intro path hpath
  rcases (isBranch_iff _ _).1 hpath with ⟨p, hp, rfl⟩ | ⟨b, hb, _⟩
  · have hp' : p = [false, false, false] := by
      have hnode := (Tree.isLeaf_iff _ _).1 hp
      simp only [Tree.isNode_iff, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
        at hnode
      rcases hnode.1 with rfl | ⟨F, hF⟩
      · exact (hnode.2.1 (Or.inr ⟨A, by simp⟩)).elim
      · rcases hF with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (hnode.2.1 (Or.inr ⟨P, by simp⟩)).elim
        · exact (hnode.2.1 (Or.inr ⟨.neg P, by simp⟩)).elim
        · rfl
    subst p
    apply (branchClosed_iff _ _).2
    exact Or.inr ⟨P, (Tree.hasOn_iff _ _ _).2 ⟨[false, false], by decide, by simp⟩,
      (Tree.hasOn_iff _ _ _).2 ⟨[false, false, false], by decide, by simp⟩⟩
  · have h := (Tree.isNode_iff _ _).1 (hb 4)
    have hlen : (List.ofFn fun i : Fin 4 ↦ b i).length = 4 := List.length_ofFn
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at h
    rcases h with h | ⟨_, ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩⟩ <;> rw [h] at hlen <;> contradiction

-- Use the public tableau API after independently verifying the closing branch.
example : (𝒯).IsProof (.imp P P) afterAlpha := by
  apply (isProof_iff _ _ _).2
  refine ⟨(isTableau_iff _ _ _).2 ⟨[A], by simp, fun F ↦ by simp, ?_⟩, alphaClosure⟩
  rw [singletonSeed]
  exact Relation.ReflTransGen.single alphaStep

example : (𝒯).Maximal afterAlpha := by
  exact (maximal_iff _ _).2 fun path hb ↦ Or.inl ((closed_iff _).1 alphaClosure path hb)

-- Falsum closes the branch without a complementary pair.
example : (⟨{([false], .bot)}, ∅⟩ : Tree Bool).BranchClosed (prefixes [false]) := by
  apply (branchClosed_iff _ _).2
  exact Or.inl ((Tree.hasOn_iff _ _ _).2 ⟨[false], List.prefix_refl _, by simp⟩)

-- The same set admits either order of its initial path. The first formula has address [false].
example : (𝒯).IsTableau {P, Q} (Tree.seed [Q, P]) ∧ ([false], Q) ∈ (Tree.seed [Q, P]).labels := by
  exact ⟨(isTableau_iff _ _ _).2 ⟨[Q, P], by simp, fun F ↦ by simp [or_comm], .refl⟩,
    (mem_seed_labels _ _ _).2 ⟨0, rfl, rfl⟩⟩

-- A conclusion already on the path does not count as applying the rule.
private abbrev unexpanded : Tree Bool := ⟨{([false], N), ([false, false], .top)}, ∅⟩

example : ¬ (𝒯).BranchMaximal unexpanded (prefixes [false, false]) := by
  intro h
  have hN := (Tree.hasOn_iff unexpanded (prefixes [false, false]) N).2
    ⟨[false], by decide, by simp⟩
  obtain ⟨_, _, hrecord⟩ := (branchMaximal_iff _ _ _).1 h N (.unary .top) hN
    (by simp [propositionalTableau_rule_eq_some_iff])
  exact hrecord

-- A beta rule acts at a leaf even when its premise is an ancestor, and adds siblings.
private abbrev beforeBeta : Tree Bool := ⟨{([false], .or P Q), ([false, false], N)}, ∅⟩
private abbrev afterBeta : Tree Bool :=
  ⟨{([false], .or P Q), ([false, false], N), ([false, false, false], P), ([false, false, true], Q)},
    {([false, false], .or P Q)}⟩

example : (𝒯).Step beforeBeta afterBeta := by
  apply (step_iff _ _ _).2
  refine ⟨[false, false], .or P Q, .beta P Q, ?_, ?_, by simp [propositionalTableau_rule_eq_some_iff], ?_⟩
  · simp [Tree.isLeaf_iff, Tree.isNode_iff]
  · exact (Tree.hasOn_iff _ _ _).2 ⟨[false], by decide, by simp⟩
  · apply Tree.ext
    · ext q
      simp only [Tree.labels_graft, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
      tauto
    · simp

-- Splitting p ∨ ¬⊥ puts ¬⊥ only on the right branch. It cannot be used at the left leaf.
private abbrev beforeSiblingSplit : Tree Bool := ⟨{([false], .or P N)}, ∅⟩
private abbrev siblingSplit : Tree Bool :=
  ⟨{([false], .or P N), ([false, false], P), ([false, true], N)}, {([false], .or P N)}⟩

example : (𝒯).Step beforeSiblingSplit siblingSplit ∧ siblingSplit.IsLeaf [false, false] ∧
    (𝒯).rule N = some (.unary .top) ∧
    ¬ (𝒯).Step siblingSplit (siblingSplit.graft [false, false] N (.unary .top)) := by
  refine ⟨?_, by simp [Tree.isLeaf_iff, Tree.isNode_iff], by simp [propositionalTableau_rule_eq_some_iff], ?_⟩
  · apply (step_iff _ _ _).2
    refine ⟨[false], .or P N, .beta P N, ?_, ?_, by simp [propositionalTableau_rule_eq_some_iff], ?_⟩
    · simp [Tree.isLeaf_iff, Tree.isNode_iff]
    · exact (Tree.hasOn_iff _ _ _).2 ⟨[false], List.prefix_refl _, by simp⟩
    · apply Tree.ext
      · ext q
        simp only [Tree.labels_graft, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_union]
        tauto
      · simp
  · intro h
    obtain ⟨p, F, r, hp, hF, _, hg⟩ := (step_iff _ _ _).1 h
    -- A hypothetical step must record its site and premise in the proposed result.
    have he : (p, F) ∈ (siblingSplit.graft [false, false] N (.unary .top)).expansions := by
      rw [hg, Tree.expansions_graft]
      exact Set.mem_insert _ _
    simp only [Tree.expansions_graft, Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at he
    rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨q, hq, hlabel⟩ := (Tree.hasOn_iff _ _ _).1 hF
      have hright : q = [false, true] := by simpa using hlabel
      subst q
      exact (by decide : ¬ [false, true] <+: [false, false]) hq
    · exact (by simp [Tree.isLeaf_iff, Tree.isNode_iff] : ¬ siblingSplit.IsLeaf [false]) hp

-- Replaying the same beta graft would leave every label and record unchanged, but the
-- recorded split site is no longer a leaf.
example : ¬ (𝒯).Step siblingSplit siblingSplit := by
  intro h
  obtain ⟨p, F, r, hp, _, _, hg⟩ := (step_iff _ _ _).1 h
  have hrecord : (p, F) ∈ siblingSplit.expansions := by
    rw [hg, Tree.expansions_graft]
    exact Set.mem_insert _ _
  obtain ⟨rfl, _⟩ : p = [false] ∧ F = .or P N := by
    simpa only [Set.mem_singleton_iff, Prod.mk.injEq] using hrecord
  exact (by simp [Tree.isLeaf_iff, Tree.isNode_iff] : ¬ siblingSplit.IsLeaf [false]) hp

-- Branchwise strictness allows the same premise to be used at incomparable sites.
private abbrev splitRecords : Tree Bool :=
  ⟨{([false], .or P Q), ([false, false], N), ([false, false, false], P),
      ([false, false, true], Q), ([false, false, false, false], .top),
      ([false, false, true, false], .top)},
    {([false, false], .or P Q), ([false, false, false], N), ([false, false, true], N)}⟩

private theorem branch_linear (T : Tree Bool) (path : Set (List Bool))
    (hb : T.IsBranch path) {p q : List Bool} (hp : p ∈ path) (hq : q ∈ path) :
    p <+: q ∨ q <+: p := by
  rcases (isBranch_iff _ _).1 hb with ⟨k, _, rfl⟩ | ⟨b, _, rfl⟩
  · exact List.prefix_or_prefix_of_prefix hp hq
  · obtain ⟨n, rfl⟩ := hp
    obtain ⟨m, rfl⟩ := hq
    have hprefix {i j : ℕ} (h : i ≤ j) :
        (List.ofFn fun k : Fin i ↦ b k) <+: (List.ofFn fun k : Fin j ↦ b k) :=
      List.prefix_iff_getElem.2 ⟨by simpa using h, fun k _ ↦ by simp [List.getElem_ofFn]⟩
    exact (le_total n m).imp hprefix hprefix

example : splitRecords.Strict := by
  apply (strict_iff _).2
  intro path hb F p q hp hq hep heq
  have hcmp := branch_linear _ _ hb hp hq
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hep heq
  rcases hep with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    rcases heq with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;>
    first
    | rfl
    | solve | cases h
    | exact False.elim (by rcases hcmp with hcmp | hcmp <;> revert hcmp <;> decide)

-- An infinite expansion can keep using ¬⊥ from the first labelled node. In stage n there are
-- exactly n truth labels and n expansion records; only the rightmost leaf is extended each time.
private abbrev line (n : ℕ) : List Bool := List.replicate n false

private def chainStage (n : ℕ) : Tree Bool where
  labels := {q | q = (line 1, N) ∨ ∃ i < n, q = (line (i + 2), .top)}
  expansions := {q | ∃ i < n, q = (line (i + 1), N)}

private theorem chainStart : (𝒯).IsTableau {N} (chainStage 0) := by
  apply (isTableau_iff _ _ _).2
  refine ⟨[N], by simp, fun F ↦ by simp, ?_⟩
  have hs : Tree.seed [N] = chainStage 0 := by
    apply Tree.ext
    · ext ⟨p, F⟩
      rw [mem_seed_labels]
      simp only [chainStage, Set.mem_ofPred_eq, Nat.not_lt_zero, false_and, exists_false,
        or_false, Prod.mk.injEq]
      constructor
      · rintro ⟨i, rfl, hi⟩
        cases i with
        | zero => exact ⟨rfl, by simpa using hi.symm⟩
        | succ i => simp at hi
      · rintro ⟨rfl, rfl⟩
        exact ⟨0, rfl, rfl⟩
    · rw [seed_expansions]
      ext q
      simp [chainStage]
  rw [hs]

private theorem chainStep (n : ℕ) : (𝒯).Step (chainStage n) (chainStage (n + 1)) := by
  apply (step_iff _ _ _).2
  refine ⟨line (n + 1), N, .unary .top, ?_, ?_, by simp [propositionalTableau_rule_eq_some_iff], ?_⟩
  · rw [Tree.isLeaf_iff]
    have hchild (b : Bool) : ¬ (chainStage n).IsNode (line (n + 1) ++ [b]) := by
      intro h
      have hlen : (line (n + 1) ++ [b]).length = n + 2 := by simp
      rcases (Tree.isNode_iff _ _).1 h with hh | ⟨F, hh⟩
      · simp [hh] at hlen
      · rcases hh with hh | ⟨i, hi, hh⟩ <;>
          have heq := congrArg (List.length ∘ Prod.fst) hh <;>
          (simp only [Function.comp_apply, hlen, List.length_replicate] at heq; omega)
    refine ⟨(Tree.isNode_iff _ _).2 (Or.inr ?_), hchild false, hchild true⟩
    cases n with
    | zero => exact ⟨N, Or.inl rfl⟩
    | succ n => exact ⟨.top, Or.inr ⟨n, Nat.lt_succ_self n, rfl⟩⟩
  · apply (Tree.hasOn_iff _ _ _).2
    exact ⟨line 1, List.prefix_iff_exists_append_eq.2
      ⟨line n, (List.replicate_add 1 n false).symm.trans (congrArg line (Nat.add_comm 1 n))⟩,
      Or.inl rfl⟩
  · have ha : line (n + 1) ++ [false] = line (n + 2) := by
      simpa [Nat.add_assoc] using (List.replicate_add (n + 1) 1 false).symm
    apply Tree.ext
    · ext q
      simp only [Tree.labels_graft, ha, chainStage, Set.mem_ofPred_eq, Set.mem_union,
        Set.mem_singleton_iff]
      constructor
      · rintro (h | ⟨i, hi, h⟩)
        · exact Or.inl (Or.inl h)
        · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
          · exact Or.inl (Or.inr ⟨i, hi, h⟩)
          · exact Or.inr h
      · rintro ((h | ⟨i, hi, h⟩) | h)
        · exact Or.inl h
        · exact Or.inr ⟨i, Nat.lt_succ_of_lt hi, h⟩
        · exact Or.inr ⟨n, Nat.lt_succ_self n, h⟩
    · ext q
      simp only [Tree.expansions_graft, chainStage, Set.mem_ofPred_eq, Set.mem_insert_iff]
      constructor
      · rintro ⟨i, hi, h⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
        · exact Or.inr ⟨i, hi, h⟩
        · exact Or.inl h
      · rintro (h | ⟨i, hi, h⟩)
        · exact ⟨n, Nat.lt_succ_self n, h⟩
        · exact ⟨i, Nat.lt_succ_of_lt hi, h⟩

private theorem chainBranch : (Tree.limit chainStage).IsBranch (Set.range line) := by
  apply (isBranch_iff _ _).2
  refine Or.inr ⟨fun _ ↦ false, ?_, ?_⟩
  · intro n
    rw [List.ofFn_const]
    cases n with
    | zero => exact (Tree.isNode_iff _ _).2 (Or.inl rfl)
    | succ n =>
      apply (Tree.isNode_iff _ _).2
      right
      cases n with
      | zero => exact ⟨N, (mem_limit_labels _ _ _).2 ⟨0, Or.inl rfl⟩⟩
      | succ n => exact ⟨.top, (mem_limit_labels _ _ _).2 ⟨n + 1, Or.inr
          ⟨n, Nat.lt_succ_self n, rfl⟩⟩⟩
  · simp [List.ofFn_const]

example : (𝒯).IsLimit {N} (Tree.limit chainStage) ∧
    (Tree.limit chainStage).IsBranch (Set.range line) ∧ ¬ (Tree.limit chainStage).Strict := by
  refine ⟨(isLimit_iff _ _ _).2 ⟨chainStage, chainStart, chainStep, rfl⟩, chainBranch, ?_⟩
  intro h
  have h₁ := (mem_limit_expansions chainStage (line 1) N).2 ⟨1, 0, by decide, rfl⟩
  have h₂ := (mem_limit_expansions chainStage (line 2) N).2 ⟨2, 1, by decide, rfl⟩
  have heq := (strict_iff _).1 h _ chainBranch N (line 1) (line 2) ⟨1, rfl⟩ ⟨2, rfl⟩ h₁ h₂
  exact (by decide : line 1 ≠ line 2) heq

end Cslib.Logic.PL.Tableau
