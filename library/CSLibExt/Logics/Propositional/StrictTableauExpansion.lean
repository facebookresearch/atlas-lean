/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Logics.Propositional.SemanticTableau
import CSLibExt.Logics.Propositional.TableauSatisfiability
import Mathlib.Data.Set.Finite.List
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Preorder.Finite

/-!
# Strict propositional tableau expansions are finite

For every set `Γ` of formulas, there is no infinite sequence of finite tableaux for `Γ` of the
calculus `propositionalTableau`, each obtained from the previous one by an expansion step, all of
which are strict. A strict finite tableau for `Γ` that no expansion step turns into a strict tableau
is maximal, and every finite `Γ` has a strict maximal finite tableau
(`strict_tableau_expansions_finite`). So, for a finite set of formulas, the process that starts from
its initial chain and applies an expansion step that keeps the tableau strict, as long as there is
one, stops after finitely many steps, at a strict maximal tableau.

## Implementation notes

The formulas of a tableau for the initial chain of a list `xs` lie in a finite set: truth, falsum,
and the subformulas of the formulas of `xs` with at most one negation in front, a set that contains
the conclusions of the rule of each of its formulas. Every node of the tableau is at depth at most
`xs.length` plus twice the number of the addresses strictly above it that carry an expansion
record, since each node below the initial chain is added by an expansion one or two levels above
it. In a strict tableau the records on a branch have pairwise different premises, so every node is
at depth at most `xs.length` plus twice the size of that finite set. Each expansion step adds a node
at an address that was no node before, so the addresses that the steps of a strict expansion add
are pairwise different, and they are all short: there are only finitely many of them. This
counting argument replaces the appeal to König's lemma in Waldmann's proof.

A strict finite tableau with a branch that is not maximal has a leaf whose path carries a formula
with a rule and no expansion record on the path, and expanding that formula at the leaf keeps the
tableau strict. A finite tableau has no infinite branch.

Trees are given by sets of labels and expansion records, so no computable construction is defined
here; the construction above is stated through its termination and its result.

## References

* U. Waldmann, *Automated Reasoning I*, lecture notes, Max Planck Institute for Informatics, winter
  term 2019/2020, https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf, Section 3.18:
  Theorem 3.53, its proof and the conclusion after it, p. 97; Lemma 1.9 (König's lemma),
  Section 1.4, p. 9.
-/

public section

namespace Cslib.Logic.PL.Tableau

variable {Atom : Type*}

open Relation

/-! ### The formulas that can occur -/

-- The subformulas of a formula, the formula itself included.
private def sub : Formula Atom → Set (Formula Atom)
  | .atom a => {.atom a}
  | .top => {.top}
  | .bot => {.bot}
  | .neg F => insert (.neg F) (sub F)
  | .and F G => insert (.and F G) (sub F ∪ sub G)
  | .or F G => insert (.or F G) (sub F ∪ sub G)
  | .imp F G => insert (.imp F G) (sub F ∪ sub G)

private theorem finite_sub : ∀ F : Formula Atom, (sub F).Finite
  | .atom _ | .top | .bot => Set.finite_singleton _
  | .neg F => (finite_sub F).insert _
  | .and F G | .or F G | .imp F G => ((finite_sub F).union (finite_sub G)).insert _

private theorem mem_sub_self (F : Formula Atom) : F ∈ sub F := by
  cases F <;> simp [sub]

private theorem sub_subset {G : Formula Atom} : ∀ {F : Formula Atom}, G ∈ sub F → sub G ⊆ sub F
  | .atom _, h | .top, h | .bot, h => by
    obtain rfl := h
    exact subset_rfl
  | .neg F, h => by
    simp only [sub, Set.mem_insert_iff] at h
    rcases h with rfl | h
    · exact subset_rfl
    · exact (sub_subset h).trans (Set.subset_insert _ _)
  | .and F H, h | .or F H, h | .imp F H, h => by
    simp only [sub, Set.mem_insert_iff, Set.mem_union] at h
    rcases h with rfl | h | h
    · exact subset_rfl
    · exact (sub_subset h).trans (Set.subset_union_left.trans (Set.subset_insert _ _))
    · exact (sub_subset h).trans (Set.subset_union_right.trans (Set.subset_insert _ _))

-- The subformulas of the formulas of `xs`.
private def base (xs : List (Formula Atom)) : Set (Formula Atom) := {G | ∃ K ∈ xs, G ∈ sub K}

-- The formulas that can occur in a tableau for `xs`: truth, falsum, and the subformulas of the
-- formulas of `xs` with at most one negation in front.
private def cl (xs : List (Formula Atom)) : Set (Formula Atom) :=
  insert .top (insert .bot (base xs ∪ Formula.neg '' base xs))

private theorem finite_cl (xs : List (Formula Atom)) : (cl xs).Finite := by
  have hb : (base xs).Finite := by
    refine ((List.finite_toSet xs).biUnion fun K _ => finite_sub K).subset ?_
    rintro G ⟨K, hK, hG⟩
    exact Set.mem_biUnion hK hG
  exact ((hb.union (hb.image _)).insert _).insert _

private theorem mem_cl_of_base {xs : List (Formula Atom)} {G : Formula Atom} (h : G ∈ base xs) :
    G ∈ cl xs :=
  .inr (.inr (.inl h))

private theorem neg_mem_cl_of_base {xs : List (Formula Atom)} {G : Formula Atom}
    (h : G ∈ base xs) : G.neg ∈ cl xs :=
  .inr (.inr (.inr ⟨G, h, rfl⟩))

private theorem base_of_child {xs : List (Formula Atom)} {G H : Formula Atom} (h : H ∈ base xs)
    (hG : G ∈ sub H) : G ∈ base xs := by
  obtain ⟨K, hK, hH⟩ := h
  exact ⟨K, hK, sub_subset hH hG⟩

private theorem base_of_neg_mem_cl {xs : List (Formula Atom)} {A : Formula Atom}
    (h : A.neg ∈ cl xs) : A ∈ base xs := by
  rcases h with h | h | h | ⟨L, hL, hLA⟩
  · cases h
  · cases h
  · exact base_of_child h (by simp [sub, mem_sub_self])
  · cases hLA
    exact hL

-- A formula of the closure that is no negation, truth or falsum is a subformula of the input.
private theorem base_of_mem_cl {xs : List (Formula Atom)} {G : Formula Atom} (h : G ∈ cl xs)
    (htop : G ≠ .top) (hbot : G ≠ .bot) (hneg : ∀ A, G ≠ .neg A) : G ∈ base xs := by
  rcases h with h | h | h | ⟨L, -, rfl⟩
  · exact absurd h htop
  · exact absurd h hbot
  · exact h
  · exact absurd rfl (hneg L)

-- The conclusions of a rule.
private def concl : Rule Atom → Set (Formula Atom)
  | .unary G => {G}
  | .alpha G H => {G, H}
  | .beta G H => {G, H}

-- The two arguments of a conjunction, disjunction or implication that is a subformula of the input
-- are subformulas of the input.
private theorem base_args {xs : List (Formula Atom)} {G A B : Formula Atom} (h : G ∈ base xs)
    (hG : G = A.and B ∨ G = A.or B ∨ G = A.imp B) : A ∈ base xs ∧ B ∈ base xs := by
  constructor <;> refine base_of_child h ?_ <;>
    rcases hG with rfl | rfl | rfl <;> simp [sub, mem_sub_self]

-- The conclusions of the rule of a formula of the closure are in the closure.
private theorem concl_subset_cl {xs : List (Formula Atom)} {F : Formula Atom} {r : Rule Atom}
    (hF : F ∈ cl xs) (hr : (propositionalTableau Atom).rule F = some r) : concl r ⊆ cl xs := by
  have top_mem : (Formula.top : Formula Atom) ∈ cl xs := .inl rfl
  have bot_mem : (Formula.bot : Formula Atom) ∈ cl xs := .inr (.inl rfl)
  rw [propositionalTableau_rule_eq_some_iff] at hr
  cases r with
  | unary G =>
    rcases hr with rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h := base_of_neg_mem_cl hF
      simpa [concl] using mem_cl_of_base (base_of_child h (by simp [sub, mem_sub_self]))
    · simpa [concl] using bot_mem
    · simpa [concl] using top_mem
  | alpha G H =>
    rcases hr with rfl | ⟨A, B, rfl, rfl, rfl⟩ | ⟨B, rfl, rfl⟩
    · obtain ⟨hG, hH⟩ := base_args (base_of_mem_cl hF (by simp) (by simp) (by simp)) (.inl rfl)
      simp [concl, Set.insert_subset_iff, mem_cl_of_base hG, mem_cl_of_base hH]
    · obtain ⟨hA, hB⟩ := base_args (base_of_neg_mem_cl hF) (.inr (.inl rfl))
      simp [concl, Set.insert_subset_iff, neg_mem_cl_of_base hA, neg_mem_cl_of_base hB]
    · obtain ⟨hG, hB⟩ := base_args (base_of_neg_mem_cl hF) (.inr (.inr rfl))
      simp [concl, Set.insert_subset_iff, mem_cl_of_base hG, neg_mem_cl_of_base hB]
  | beta G H =>
    rcases hr with ⟨A, B, rfl, rfl, rfl⟩ | rfl | ⟨A, rfl, rfl⟩
    · obtain ⟨hA, hB⟩ := base_args (base_of_neg_mem_cl hF) (.inl rfl)
      simp [concl, Set.insert_subset_iff, neg_mem_cl_of_base hA, neg_mem_cl_of_base hB]
    · obtain ⟨hG, hH⟩ :=
        base_args (base_of_mem_cl hF (by simp) (by simp) (by simp)) (.inr (.inl rfl))
      simp [concl, Set.insert_subset_iff, mem_cl_of_base hG, mem_cl_of_base hH]
    · obtain ⟨hA, hH⟩ :=
        base_args (base_of_mem_cl hF (by simp) (by simp) (by simp)) (.inr (.inr rfl))
      simp [concl, Set.insert_subset_iff, neg_mem_cl_of_base hA, mem_cl_of_base hH]

/-! ### Trees grown from an initial chain -/

-- Every graft at `p` adds a conclusion at `p ++ [false]`.
private theorem isNode_graft_false (T : Tree Atom) (p : List Bool) (F : Formula Atom)
    (r : Rule Atom) : (T.graft p F r).IsNode (p ++ [false]) := by
  rw [Tree.isNode_graft]
  cases r <;> simp

private theorem finite_graft {T : Tree Atom} (h : T.labels.Finite) (p : List Bool)
    (F : Formula Atom) (r : Rule Atom) : (T.graft p F r).labels.Finite := by
  cases r <;> simp only [Tree.labels_graft] <;> exact h.union (Set.toFinite _)

-- A new label of a graft is a conclusion of its rule.
private theorem mem_labels_graft {T : Tree Atom} {p : List Bool} {F : Formula Atom}
    {r : Rule Atom} {q : List Bool} {G : Formula Atom} (h : (q, G) ∈ (T.graft p F r).labels) :
    (q, G) ∈ T.labels ∨ G ∈ concl r := by
  cases r <;>
    simp only [Tree.labels_graft, Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff,
      Prod.mk.injEq] at h <;>
    simp only [concl, Set.mem_insert_iff, Set.mem_singleton_iff] <;>
    tauto

-- The nodes of a tree with finitely many labels are finitely many.
private theorem finite_nodes {T : Tree Atom} (h : T.labels.Finite) : {q | T.IsNode q}.Finite := by
  refine ((h.image Prod.fst).insert []).subset ?_
  rintro q (rfl | ⟨G, hG⟩)
  · exact Set.mem_insert _ _
  · exact Set.mem_insert_of_mem _ ⟨(q, G), hG, rfl⟩

-- Below every node of a tree with finitely many labels there is a leaf.
private theorem exists_leaf {T : Tree Atom} (h : T.labels.Finite) {a : List Bool}
    (ha : T.IsNode a) : ∃ ℓ, T.IsLeaf ℓ ∧ a <+: ℓ := by
  obtain ⟨ℓ, ⟨hℓ, haℓ⟩, hmax⟩ := Set.Finite.exists_maximalFor List.length
    {q | T.IsNode q ∧ a <+: q} ((finite_nodes h).subset fun q hq => hq.1)
    ⟨a, ha, List.prefix_refl a⟩
  have hchild : ∀ c, ¬ T.IsNode (ℓ ++ [c]) := fun c hc => by
    have := hmax ⟨hc, haℓ.trans (List.prefix_append _ _)⟩ (by simp)
    simp at this
    omega
  exact ⟨ℓ, ⟨hℓ, hchild _, hchild _⟩, haℓ⟩

-- A tree with finitely many labels has no infinite branch.
private theorem not_infinite_branch {T : Tree Atom} (h : T.labels.Finite) (b : ℕ → Bool)
    (hb : ∀ n, T.IsNode (List.ofFn fun i : Fin n => b i)) : False := by
  have hinj : Function.Injective fun n => List.ofFn fun i : Fin n => b i := by
    intro m n hmn
    simpa using congrArg List.length hmn
  exact Set.infinite_of_injective_forall_mem hinj hb (finite_nodes h)

-- In a tree whose nodes are closed under prefixes, no node lies strictly below a leaf.
private theorem eq_of_isLeaf_prefix {T : Tree Atom}
    (hpre : ∀ p q, T.IsNode p → q <+: p → T.IsNode q) {ℓ q : List Bool} (hℓ : T.IsLeaf ℓ)
    (hq : T.IsNode q) (h : ℓ <+: q) : q = ℓ := by
  obtain ⟨t, rfl⟩ := h
  cases t with
  | nil => simp
  | cons c t => exact absurd hq (Tree.not_isNode_append hpre hℓ c t)

-- The invariants of a tree grown from the initial chain for `xs` by legal steps: finitely many
-- labels, all of them and all expansion premises in the closure, expansion records only at nodes
-- with a child, nodes closed under prefixes, and every node no deeper than `xs.length` plus twice
-- the number of the addresses with an expansion record strictly above it.
private structure Grown (xs : List (Formula Atom)) (T : Tree Atom) : Prop where
  finite : T.labels.Finite
  labels_mem : ∀ q G, (q, G) ∈ T.labels → G ∈ cl xs
  exp_mem : ∀ q G, (q, G) ∈ T.expansions → G ∈ cl xs
  exp_node : ∀ q G, (q, G) ∈ T.expansions → T.IsNode (q ++ [false])
  prefix_closed : ∀ p q, T.IsNode p → q <+: p → T.IsNode q
  depth : ∀ p, T.IsNode p → ∃ R : Finset (List Bool),
    (∀ q ∈ R, q <+: p ∧ q ≠ p ∧ ∃ G, (q, G) ∈ T.expansions) ∧
      p.length ≤ xs.length + 2 * R.card

private theorem grown_seed (xs : List (Formula Atom)) : Grown xs (Tree.seed xs) where
  finite := by
    refine (Set.finite_range fun i : Fin xs.length => (List.replicate (i + 1) false, xs[i])).subset
      ?_
    rintro ⟨q, G⟩ ⟨i, hq, hi⟩
    obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hi
    exact ⟨⟨i, hi'⟩, by simp_all⟩
  labels_mem := by
    rintro q G ⟨i, -, hi⟩
    exact mem_cl_of_base ⟨G, List.mem_of_getElem? hi, mem_sub_self G⟩
  exp_mem := by simp
  exp_node := by simp
  prefix_closed := ((propositionalTableau Atom).shape_of_reflTransGen .refl).2.1
  depth := by
    intro p hp
    obtain ⟨k, hk, rfl⟩ := (Tree.isNode_seed xs p).mp hp
    exact ⟨∅, by simp, by simpa using hk⟩

private theorem grown_step {xs : List (Formula Atom)} {T U : Tree Atom} (hT : Grown xs T)
    (h : (propositionalTableau Atom).Step T U) : Grown xs U := by
  obtain ⟨p, F, r, hp, ⟨q0, -, hFq⟩, hr, rfl⟩ := h
  have hF : F ∈ cl xs := hT.labels_mem _ _ hFq
  have hpnode : T.IsNode p := hp.1
  obtain ⟨R, hR, hlen⟩ := hT.depth p hpnode
  have hpR : p ∉ R := fun h => (hR p h).2.1 rfl
  -- The depth witness of a new node.
  have hext : ∀ c : List Bool, c ≠ [] → c.length ≤ 2 → ∃ R' : Finset (List Bool),
      (∀ q ∈ R', q <+: p ++ c ∧ q ≠ p ++ c ∧ ∃ G, (q, G) ∈ (T.graft p F r).expansions) ∧
        (p ++ c).length ≤ xs.length + 2 * R'.card := by
    intro c hc hc2
    refine ⟨insert p R, fun q hq => ?_, ?_⟩
    · rw [Finset.mem_insert] at hq
      rcases hq with rfl | hq
      · exact ⟨List.prefix_append _ _, by simpa using hc, F, by simp⟩
      · obtain ⟨hqp, -, G, hG⟩ := hR q hq
        refine ⟨hqp.trans (List.prefix_append _ _), fun heq => ?_, G, by simp [hG]⟩
        have h1 := hqp.length_le
        have h2 : 0 < c.length := List.length_pos_iff.mpr hc
        rw [heq, List.length_append] at h1
        omega
    · rw [Finset.card_insert_of_notMem hpR, List.length_append]
      omega
  refine ⟨finite_graft hT.finite p F r, fun q G hG => ?_, fun q G hG => ?_, fun q G hG => ?_,
    Tree.graft_prefix_closed hT.prefix_closed hpnode F r, fun q hq => ?_⟩
  · rcases mem_labels_graft hG with hG | hG
    · exact hT.labels_mem _ _ hG
    · exact concl_subset_cl hF hr hG
  · rw [Tree.expansions_graft, Set.mem_insert_iff, Prod.mk.injEq] at hG
    rcases hG with ⟨-, rfl⟩ | hG
    · exact hF
    · exact hT.exp_mem _ _ hG
  · rw [Tree.expansions_graft, Set.mem_insert_iff, Prod.mk.injEq] at hG
    rcases hG with ⟨rfl, -⟩ | hG
    · exact isNode_graft_false ..
    · exact (hT.exp_node _ _ hG).graft p F r
  · -- The depth bound.
    rcases (Tree.isNode_graft ..).mp hq with hq | hq
    · obtain ⟨R0, hR0, hl⟩ := hT.depth q hq
      refine ⟨R0, fun q' h => ?_, hl⟩
      obtain ⟨h1, h2, G, hG⟩ := hR0 q' h
      exact ⟨h1, h2, G, by simp [hG]⟩
    · cases r <;> rcases hq with rfl | rfl <;> exact hext _ (by simp) (by simp)

private theorem grown_of_reflTransGen {xs : List (Formula Atom)} {T : Tree Atom}
    (h : ReflTransGen (propositionalTableau Atom).Step (Tree.seed xs) T) : Grown xs T := by
  induction h with
  | refl => exact grown_seed xs
  | tail _ hstep ih => exact grown_step ih hstep

/-! ### Strict tableaux -/

-- In a strict tableau grown from the initial chain for `xs`, every node has depth at most
-- `xs.length` plus twice the number of formulas of the closure.
private theorem length_le_of_strict {xs : List (Formula Atom)} {T : Tree Atom} (hT : Grown xs T)
    (hs : T.Strict) {a : List Bool} (ha : T.IsNode a) :
    a.length ≤ xs.length + 2 * (finite_cl xs).toFinset.card := by
  classical
  obtain ⟨R, hR, hlen⟩ := hT.depth a ha
  obtain ⟨ℓ, hℓ, haℓ⟩ := exists_leaf hT.finite ha
  let φ : List Bool → Formula Atom := fun q =>
    if h : ∃ G, (q, G) ∈ T.expansions then h.choose else .top
  have hφ : ∀ q ∈ R, (q, φ q) ∈ T.expansions := by
    intro q hq
    have h := (hR q hq).2.2
    simp only [φ, dite_eq_left h]
    exact h.choose_spec
  have hcard : R.card ≤ (finite_cl xs).toFinset.card := by
    refine Finset.card_le_card_of_injOn φ (fun q hq => ?_) (fun q hq q' hq' h => ?_)
    · simpa using hT.exp_mem _ _ (hφ q hq)
    · exact hs {q | q <+: ℓ} (.inl ⟨ℓ, hℓ, rfl⟩) (φ q) q q' ((hR q hq).1.trans haℓ)
        ((hR q' hq').1.trans haℓ) (hφ q hq) (by rw [h]; exact hφ q' hq')
  omega

-- Expanding, at a leaf of a strict tableau, a premise with no expansion record on the path to the
-- leaf gives a strict tableau.
private theorem strict_graft {xs : List (Formula Atom)} {T : Tree Atom} (hT : Grown xs T)
    (hs : T.Strict) {ℓ : List Bool} (hℓ : T.IsLeaf ℓ) {F : Formula Atom} (r : Rule Atom)
    (hnone : ∀ q, q <+: ℓ → (q, F) ∉ T.expansions) : (T.graft ℓ F r).Strict := by
  have hrec_node : ∀ q G, (q, G) ∈ T.expansions → T.IsNode q := fun q G h =>
    hT.prefix_closed _ _ (hT.exp_node q G h) (List.prefix_append _ _)
  have hrec_ne : ∀ q G, (q, G) ∈ T.expansions → q ≠ ℓ := fun q G h hq =>
    hℓ.2.1 (hq ▸ hT.exp_node q G h)
  -- The new record and an old record of the same premise are never on one branch.
  have hmixed : ∀ ℓ' q, ℓ <+: ℓ' → q <+: ℓ' → (q, F) ∈ T.expansions → False := by
    intro ℓ' q h1 h2 hq
    rcases List.prefix_or_prefix_of_prefix h1 h2 with h | h
    · exact hrec_ne q F hq (eq_of_isLeaf_prefix hT.prefix_closed hℓ (hrec_node q F hq) h)
    · exact hnone q h hq
  intro path hpath G p1 p2 hp1 hp2 he1 he2
  rcases hpath with ⟨ℓ', -, rfl⟩ | ⟨b, hb, -⟩
  · simp only [Tree.expansions_graft, Set.mem_insert_iff, Prod.mk.injEq] at he1 he2
    change p1 <+: ℓ' at hp1
    change p2 <+: ℓ' at hp2
    rcases he1 with ⟨h1, hG1⟩ | he1 <;> rcases he2 with ⟨h2, hG2⟩ | he2
    · exact h1.trans h2.symm
    · subst hG1
      exact (hmixed ℓ' p2 (h1 ▸ hp1) hp2 he2).elim
    · subst hG2
      exact (hmixed ℓ' p1 (h2 ▸ hp2) hp1 he1).elim
    · rcases List.prefix_or_prefix_of_prefix hp1 hp2 with h | h
      · obtain ⟨ℓ'', hℓ'', h2⟩ := exists_leaf hT.finite (hrec_node p2 G he2)
        exact hs {q | q <+: ℓ''} (.inl ⟨ℓ'', hℓ'', rfl⟩) G p1 p2 (h.trans h2) h2 he1 he2
      · obtain ⟨ℓ'', hℓ'', h1⟩ := exists_leaf hT.finite (hrec_node p1 G he1)
        exact hs {q | q <+: ℓ''} (.inl ⟨ℓ'', hℓ'', rfl⟩) G p1 p2 h1 (h.trans h1) he1 he2
  · exact (not_infinite_branch (finite_graft hT.finite ℓ F r) b hb).elim

private theorem no_infinite_strict (Γ : Set (Formula Atom)) :
    ¬ ∃ stages : ℕ → Tree Atom, (propositionalTableau Atom).IsTableau Γ (stages 0) ∧
      (∀ n, (propositionalTableau Atom).Step (stages n) (stages (n + 1))) ∧
      ∀ n, (stages n).Strict := by
  rintro ⟨stages, ⟨xs, -, -, h0⟩, hstep, hstrict⟩
  have hgrown : ∀ n, Grown xs (stages n) := by
    intro n
    induction n with
    | zero => exact grown_of_reflTransGen h0
    | succ n ih => exact grown_step ih (hstep n)
  have hstep' : ∀ n, ∃ p F r, (stages n).IsLeaf p ∧ (stages n).HasOn {q | q <+: p} F ∧
      (propositionalTableau Atom).rule F = some r ∧ stages (n + 1) = (stages n).graft p F r :=
    hstep
  choose p F r hp _hF _hr heq using hstep'
  have hmono : ∀ m k, m ≤ k → ∀ q, (stages m).IsNode q → (stages k).IsNode q := by
    intro m k hmk q hq
    induction hmk with
    | refl => exact hq
    | step _ ih => exact heq _ ▸ ih.graft _ _ _
  have hnew : ∀ n, (stages (n + 1)).IsNode (p n ++ [false]) := by
    intro n
    rw [heq n]
    exact isNode_graft_false ..
  have hinj : Function.Injective fun n => p n ++ [false] := by
    intro m k hmk
    have hmk' : p m ++ [false] = p k ++ [false] := hmk
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · exact (hp k).2.1 (hmk' ▸ hmono (m + 1) k h _ (hnew m))
    · exact (hp m).2.1 (hmk' ▸ hmono (k + 1) m h _ (hnew k))
  have hmem : ∀ n, p n ++ [false] ∈
      {q : List Bool | q.length ≤ xs.length + 2 * (finite_cl xs).toFinset.card} := fun n =>
    length_le_of_strict (hgrown (n + 1)) (hstrict (n + 1)) (hnew n)
  exact Set.infinite_of_injective_forall_mem hinj hmem (List.finite_length_le _ _)

private theorem maximal_of_no_strict_step {Γ : Set (Formula Atom)} {T : Tree Atom}
    (hT : (propositionalTableau Atom).IsTableau Γ T) (hs : T.Strict)
    (hno : ∀ U, (propositionalTableau Atom).Step T U → ¬ U.Strict) :
    (propositionalTableau Atom).Maximal T := by
  obtain ⟨xs, -, -, hreach⟩ := hT
  have hg := grown_of_reflTransGen hreach
  intro path hpath
  right
  rcases hpath with ⟨ℓ, hℓ, rfl⟩ | ⟨b, hb, -⟩
  · intro F r hF hr
    by_contra hnone
    push Not at hnone
    exact hno _ ⟨ℓ, F, r, hℓ, hF, hr, rfl⟩ (strict_graft hg hs hℓ r hnone)
  · exact (not_infinite_branch hg.finite b hb).elim

private theorem exists_strict_maximal {Γ : Set (Formula Atom)} (hΓ : Γ.Finite) :
    ∃ T, (propositionalTableau Atom).IsTableau Γ T ∧ T.Strict ∧
      (propositionalTableau Atom).Maximal T := by
  classical
  by_contra hne
  push Not at hne
  let S := {T : Tree Atom // (propositionalTableau Atom).IsTableau Γ T ∧ T.Strict}
  have hnext : ∀ T : S, ∃ U : S, (propositionalTableau Atom).Step T.1 U.1 := by
    rintro ⟨T, hT, hs⟩
    by_contra h
    push Not at h
    refine hne T hT hs (maximal_of_no_strict_step hT hs fun U hU hUs => h ⟨U, ?_, hUs⟩ hU)
    obtain ⟨xs, hnd, hmem, hr⟩ := hT
    exact ⟨xs, hnd, hmem, hr.tail hU⟩
  choose f hf using hnext
  let xs := hΓ.toFinset.toList
  let s0 : S := ⟨Tree.seed xs, ⟨xs, Finset.nodup_toList _, fun F => by simp [xs], .refl⟩,
    fun _ _ _ _ _ _ _ hp _ => by simp at hp⟩
  exact no_infinite_strict Γ ⟨fun n => (f^[n] s0).1, (f^[0] s0).2.1,
    fun n => by
      change (propositionalTableau Atom).Step (f^[n] s0).1 (f^[n + 1] s0).1
      rw [Function.iterate_succ_apply']
      exact hf _, fun n => (f^[n] s0).2.2⟩

/-! ### Strict expansions -/

/-- **Termination of strict propositional tableau expansion.** Let $\Gamma$ be a set of
formulas. There is no infinite sequence of trees, starting with a finite tableau for $\Gamma$ of
the propositional tableau calculus, in which each tree is obtained from the previous one by an
expansion step and every tree is strict. A strict finite tableau for $\Gamma$ that no expansion
step turns into a strict tableau is maximal. If $\Gamma$ is finite, it has a finite tableau that is
strict and maximal.

Source: U. Waldmann, *Automated Reasoning I*, lecture notes, Max Planck Institute for Informatics,
winter term 2019/2020, Section 3.18, p. 97: Theorem 3.53 for the first statement, and the
conclusion after it for the third, without its claim of an effective construction; the second
statement, the maximality criterion, is derived here. -/
theorem strict_tableau_expansions_finite (Γ : Set (Formula Atom)) :
    (¬ ∃ stages : ℕ → Tree Atom, (propositionalTableau Atom).IsTableau Γ (stages 0) ∧
        (∀ n, (propositionalTableau Atom).Step (stages n) (stages (n + 1))) ∧
        ∀ n, (stages n).Strict) ∧
      (∀ T, (propositionalTableau Atom).IsTableau Γ T → T.Strict →
        (∀ U, (propositionalTableau Atom).Step T U → ¬ U.Strict) →
          (propositionalTableau Atom).Maximal T) ∧
      (Γ.Finite → ∃ T, (propositionalTableau Atom).IsTableau Γ T ∧ T.Strict ∧
        (propositionalTableau Atom).Maximal T) :=
  ⟨no_infinite_strict Γ, fun _ hT hs hno => maximal_of_no_strict_step hT hs hno,
    exists_strict_maximal⟩

end Cslib.Logic.PL.Tableau
