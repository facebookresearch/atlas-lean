/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.AcyclicSchema.JoinTreeQueries
public import CSLibExt.Databases.AcyclicSchema.JoinTreeSeparators
public import CSLibExt.Databases.AcyclicSchema.SemijoinPostorder

/-!
# Bottom-up semijoins on a supplied join tree

A parent row must have a witness in each child subtree. To combine the witnesses, use the
parent assignment on its own variables; anywhere else, the running-intersection property
prevents two different child branches from claiming inconsistent values for the same variable.
The resulting assignment satisfies the original atoms, not just the reduced extents.
-/

public section
namespace Cslib.Databases.AcyclicSchema
open ConjunctiveQueries (DB)
open ConjunctiveQueries.WithConstants

namespace JoinWitness

open ConjunctiveQueries (Assign DB)
open ConjunctiveQueries.WithConstants

variable {N A : Type*} [DecidableEq A] (q : Query) (D : DB) (sch : N → Finset A) (label : A → ℕ)

-- The body atoms assigned to one node are kept together, including variable-free atoms.
private abbrev realizes (s : N) (σ : Assign) : Prop :=
  ∀ a ∈ q.body, (a.2.flatMap Term.vars).toFinset = (sch s).image label →
    a.2.map (Term.eval σ) ∈ D a.1

private def view (s : N) (σ : Assign) : Tuple A ℕ := fun v =>
  if v ∈ sch s then some (σ (label v)) else none

omit [DecidableEq A] in
private theorem realizes_congr {s : N} {σ τ : Assign} (h : realizes q D sch label s σ)
    (eq : ∀ a ∈ sch s, τ (label a) = σ (label a)) : realizes q D sch label s τ := by
  intro atom mem scope
  have same : atom.2.map (Term.eval τ) = atom.2.map (Term.eval σ) := by
    apply List.map_congr_left; intro t ht
    cases t with
    | const c => rfl
    | var v =>
      have hv : v ∈ (atom.2.flatMap Term.vars).toFinset := by
        apply List.mem_toFinset.mpr; apply List.mem_flatMap.mpr
        exact ⟨.var v, ht, by simp [Term.vars]⟩
      rw [scope] at hv; obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv; exact eq a ha
  rw [same]; exact h atom mem scope

private theorem view_compat {s t : N} (σ : Assign) :
    (view sch label s σ).Compatible (view sch label t σ) := by
  intro a; by_cases hs : a ∈ sch s <;> by_cases ht : a ∈ sch t <;> simp [view, hs, ht]

-- Glue one parent assignment and a witness for every child, using only values that
-- occur in that branch. Values of the supplied total assignments elsewhere may disagree.
private theorem glue (s : N) (kids : List N) (below : N → N → Prop)
    (inj : Function.Injective label)
    (split : ∀ u, below s u ↔ u = s ∨ ∃ c ∈ kids, below c u)
    (edge : ∀ c ∈ kids, ∀ u, below c u → ∀ a ∈ sch u, a ∈ sch s → a ∈ sch c)
    (fork : ∀ c ∈ kids, ∀ d ∈ kids, c ≠ d → ∀ u, below c u → ∀ v, below d v →
      ∀ a ∈ sch u, a ∈ sch v → a ∈ sch s)
    (t : Tuple A ℕ) (σ : Assign) (localOK : realizes q D sch label s σ)
    (row : t = view sch label s σ)
    (witness : ∀ c ∈ kids, ∃ τ : Assign,
      (∀ u, below c u → realizes q D sch label u τ) ∧ t.Compatible (view sch label c τ)) :
    ∃ ρ : Assign, (∀ u, below s u → realizes q D sch label u ρ) ∧ t = view sch label s ρ := by
  classical
  subst t
  let C := {c // c ∈ kids}
  let τ (c : C) := (witness c.val c.property).choose
  have sub (c : C) := (witness c.val c.property).choose_spec.1
  have agreement (c : C) (a : A) (hp : a ∈ sch s) (hc : a ∈ sch c.val) :
      τ c (label a) = σ (label a) := by
    have h := (witness c.val c.property).choose_spec.2 a
    change view sch label s σ a = none ∨ view sch label c.val (τ c) a = none ∨
      view sch label s σ a = view sch label c.val (τ c) a at h
    simp only [view, ite_eq_left hp, ite_eq_left hc, reduceCtorEq, false_or, Option.some.injEq] at h
    exact h.symm
  let owns (c : C) (z : ℕ) := ∃ u, below c.val u ∧ z ∈ (sch u).image label
  let ρ (z : ℕ) := if z ∈ (sch s).image label then σ z
    else if h : ∃ c : C, owns c z then τ h.choose z else σ z
  have atRoot (a : A) (ha : a ∈ sch s) : ρ (label a) = σ (label a) := by
    simp only [ρ, ite_eq_left (Finset.mem_image_of_mem label ha)]
  have atBranch (c : C) (u) (hu : below c.val u) (a : A) (ha : a ∈ sch u) :
      ρ (label a) = τ c (label a) := by
    by_cases hp : a ∈ sch s
    · exact (atRoot a hp).trans (agreement c a hp (edge _ c.property u hu a ha hp)).symm
    · have off : label a ∉ (sch s).image label := by
        intro h; obtain ⟨b, hb, e⟩ := Finset.mem_image.mp h; exact hp (inj e ▸ hb)
      have owner : ∃ d : C, owns d (label a) := ⟨c, u, hu, Finset.mem_image_of_mem label ha⟩
      have same : owner.choose = c := by
        apply Subtype.ext; by_contra ne
        obtain ⟨v, hv, mem⟩ := owner.choose_spec
        obtain ⟨b, hb, eq⟩ := Finset.mem_image.mp mem; obtain rfl := inj eq
        exact hp (fork _ owner.choose.property _ c.property ne v hv u hu _ hb ha)
      simp only [ρ, off, ↓reduceIte, dite_eq_left owner, same]
  refine ⟨ρ, ?_, ?_⟩
  · intro u hu; rcases (split u).mp hu with rfl | ⟨c, hc, hcu⟩
    · exact realizes_congr q D sch label localOK atRoot
    · exact realizes_congr q D sch label (sub ⟨c, hc⟩ u hcu) (atBranch ⟨c, hc⟩ u hcu)
  · funext a; by_cases ha : a ∈ sch s <;> simp [view, ha, atRoot]

end JoinWitness

private theorem node_filter {N A : Type*} [DecidableEq A]
    (q : Query) (D : DB) (sch : N → Finset A) (label : A → ℕ) (inj : Function.Injective label)
    (below : N → N → Prop) (kids : N → List N)
    (split : ∀ s u, below s u ↔ u = s ∨ ∃ c ∈ kids s, below c u)
    (edge : ∀ s c, c ∈ kids s → ∀ u, below c u → ∀ a ∈ sch u, a ∈ sch s → a ∈ sch c)
    (fork : ∀ s c, c ∈ kids s → ∀ d ∈ kids s, c ≠ d → ∀ u, below c u → ∀ v, below d v →
      ∀ a ∈ sch u, a ∈ sch v → a ∈ sch s)
    (loc sub : N → Finset (Tuple A ℕ))
    (localSem : ∀ s t, t ∈ loc s ↔ ∃ σ : ConjunctiveQueries.Assign,
      JoinWitness.realizes q D sch label s σ ∧ t = JoinWitness.view sch label s σ)
    (subSem : ∀ s t, t ∈ sub s ↔ ∃ σ : ConjunctiveQueries.Assign,
      (∀ u, below s u → JoinWitness.realizes q D sch label u σ) ∧
        t = JoinWitness.view sch label s σ)
    (s : N) (t : Tuple A ℕ) :
    t ∈ sub s ↔ t ∈ loc s ∧ ∀ c ∈ kids s, ∃ v ∈ sub c, t.Compatible v := by
  rw [subSem]; constructor
  · rintro ⟨σ, sat, rfl⟩
    refine ⟨(localSem ..).mpr ⟨σ, sat s ((split ..).mpr (Or.inl rfl)), rfl⟩, ?_⟩
    intro c hc
    exact ⟨_, (subSem ..).mpr ⟨σ, fun u hu => sat u ((split ..).mpr (Or.inr ⟨c, hc, hu⟩)), rfl⟩,
      JoinWitness.view_compat sch label σ⟩
  · rintro ⟨hl, witnesses⟩; obtain ⟨σ, hσ, row⟩ := (localSem ..).mp hl
    apply JoinWitness.glue q D sch label s (kids s) below inj (split s) (edge s) (fork s) t σ hσ row
    intro c hc; obtain ⟨v, hv, matchRow⟩ := witnesses c hc
    obtain ⟨τ, hτ, eq⟩ := (subSem ..).mp hv
    exact ⟨τ, hτ, eq ▸ matchRow⟩

/-- **Semijoin recurrence along a join tree for Boolean acyclic queries.** Let `q` be a
Boolean conjunctive query and let the finite nodes of a chosen rooted join tree be exactly
its distinct atom variable sets. `label` injectively identifies the finite attribute type
with query variables. All atoms having the same variable set belong to the same node;
constants and repeated variables in atom arguments retain their usual query semantics.
The tree and running-intersection hypotheses witness `HasJoinTree sch`.

The query at a node outputs its variables once, in `(sch s).toList` order. Its local body
contains all atoms assigned to that node, and its subtree body contains all atoms assigned
to descendants, including the node itself. `joinTreeAnswers` converts the existing finite
query answers in that output order to named tuples, defined exactly on the output scheme.
These are independent query semantics, not definitions by semijoin recursion.

At a leaf the subtree answer is the local answer. At every node it is the left-to-right
semijoin of the local answer with the subtree answers of its children, in any chosen order.
Boolean truth is membership of `[]` in `answers D q`, equivalent to nonemptiness of the
root's subtree answer. Starting with the local answers, process each node once in any
postorder, semijoining it by each child using `semijoinStep`; the resulting extent at every
node is its subtree answer, and root nonemptiness decides the query. No nonemptiness of
relations, schemes or edge separators is required.

Source: M. Arenas, P. Barceló, L. Libkin, W. Martens and A. Pieris, *Database Theory:
Querying Data*, preliminary version of 19 August 2022, Proposition 19.2 and Algorithm 6
(pp. 161–162), <https://github.com/pdm-book/community>. -/
theorem semijoin_recurrence_along_join_tree
    {N A : Type*} [Fintype N] [DecidableEq N] [Fintype A] [DecidableEq A]
    (q : Query) (D : DB) (sch : N → Finset A) (label : A → ℕ)
    (hLabel : Function.Injective label) (hDistinct : Function.Injective sch)
    (hBoolean : q.head = [])
    (hAtoms : ∀ a ∈ q.body, ∃ s,
      (a.2.flatMap Term.vars).toFinset = (sch s).image label)
    (hNodes : ∀ s, ∃ a ∈ q.body,
      (a.2.flatMap Term.vars).toFinset = (sch s).image label)
    (T : SimpleGraph N) (hTree : T.IsTree)
    (hRunning : ∀ i j (p : T.Walk i j), p.IsPath →
      ∀ k ∈ p.support, sch i ∩ sch j ⊆ sch k)
    (r : N) (parent : N → N) (hRoot : parent r = r)
    (hRooted : ∀ s, ∃ n : ℕ, parent^[n] s = r)
    (hParent : ∀ s, s ≠ r → T.Adj s (parent s))
    (children : N → List N) (hChildrenNodup : ∀ s, (children s).Nodup)
    (hChildren : ∀ s t, t ∈ children s ↔ t ≠ r ∧ parent t = s)
    (postorder : List N) (hPostorderNodup : postorder.Nodup)
    (hPostorderAll : ∀ s, s ∈ postorder)
    (hPostorder : ∀ s t, t ∈ children s → postorder.idxOf t < postorder.idxOf s) :
    let localAnswers := fun s =>
      joinTreeAnswers D (joinTreeQuery q sch label s {s}) (sch s) label
    let subtreeAnswers := fun s =>
      joinTreeAnswers D (joinTreeQuery q sch label s {t | ∃ n : ℕ, parent^[n] t = s})
        (sch s) label
    let program := postorder.flatMap (fun s => (children s).map (fun t => (s, t)))
    let computed := runSemijoins sch program localAnswers
    (∀ s, children s = [] → subtreeAnswers s = localAnswers s) ∧
    (∀ s, subtreeAnswers s =
      runSemijoins sch ((children s).map (fun t => (s, t)))
        (Function.update subtreeAnswers s (localAnswers s)) s) ∧
    ([] ∈ answers D q ↔ (subtreeAnswers r).Nonempty) ∧
    (computed = subtreeAnswers ∧ ([] ∈ answers D q ↔ (computed r).Nonempty)) := by
  classical
  let below (s k : N) := ∃ i : ℕ, parent^[i] k = s
  let loc := fun s => joinTreeAnswers D (joinTreeQuery q sch label s {s}) (sch s) label
  let sub := fun s => joinTreeAnswers D (joinTreeQuery q sch label s {k | below s k}) (sch s) label
  have decomp (s u : N) : below s u ↔ u = s ∨ ∃ c ∈ children s, below c u :=
    desc_iff_eq_or_exists_child hRoot hChildren
  have localSem (s t) : t ∈ loc s ↔ ∃ σ : ConjunctiveQueries.Assign,
      JoinWitness.realizes q D sch label s σ ∧ t = JoinWitness.view sch label s σ := by
    have bridge := mem_joinTreeAnswers_iff (D := D) (t := t) (s := s) (nodes := {s})
      (Set.mem_singleton s) (hNodes s)
    constructor
    · intro ht; obtain ⟨σ, sat, row⟩ := bridge.mp ht
      exact ⟨σ, sat s (Set.mem_singleton _), row⟩
    · rintro ⟨σ, sat, row⟩; apply bridge.mpr
      exact ⟨σ, fun k hk => (Set.mem_singleton_iff.mp hk).symm ▸ sat, row⟩
  have subSem (s t) : t ∈ sub s ↔ ∃ σ : ConjunctiveQueries.Assign,
      (∀ u, below s u → JoinWitness.realizes q D sch label u σ) ∧
      t = JoinWitness.view sch label s σ :=
    mem_joinTreeAnswers_iff (nodes := {k | below s k}) (s := s) ⟨0, rfl⟩ (hNodes s)
  have filterLaw := node_filter q D sch label hLabel below children decomp
    (fun _ _ hc _ hu _ ha hp => mem_child_of_mem_parent_of_desc hTree hRunning hRoot hParent
      hChildren hPostorder hc hu hp ha)
    (fun _ _ hc _ hd ne _ hu _ hv _ ha hb => mem_parent_of_desc_distinct_children hTree hRunning
      hRoot hParent hChildren hPostorder hc hd ne hu hv ha hb) loc sub localSem subSem
  have over (s : N) : IsOver (sch s) (loc s) := by
    rintro t ht v; obtain ⟨σ, _, rfl⟩ := (localSem s t).mp ht
    by_cases h : v ∈ sch s <;> simp [JoinWitness.view, h]
  have noSelf (s : N) : s ∉ children s := fun hh => (Nat.lt_irrefl _) (hPostorder _ _ hh)
  have leaf (s) (h : children s = []) : sub s = loc s := by
    ext t
    simpa only [h, List.not_mem_nil, false_implies, implies_true, and_true] using filterLaw s t
  have root : [] ∈ answers D q ↔ (sub r).Nonempty :=
    nil_mem_answers_iff_root_nonempty hBoolean (fun a ha =>
      (existsUnique_scope_node q sch label hLabel hDistinct hAtoms a ha).exists) (hNodes r) hRooted
  have recurrence (s : N) : sub s = runSemijoins sch ((children s).map (fun c => (s, c)))
      (Function.update sub s (loc s)) s := by
    ext t
    exact (filterLaw s t).trans
      ((mem_runSemijoins_children_iff s _ (noSelf s) sub _ (over s) t).symm)
  have full : postorder.toFinset = Finset.univ :=
    Finset.eq_univ_iff_forall.mpr (fun s => List.mem_toFinset.mpr (hPostorderAll s))
  have size : postorder.length = Fintype.card N := by
    rw [← List.toFinset_card_of_nodup hPostorderNodup, full, Finset.card_univ]
  have computed := (postorder_plan_certificate children postorder loc sub recurrence
    hPostorderNodup size hChildrenNodup hPostorder).2
  exact ⟨leaf, recurrence, root, computed, computed ▸ root⟩

end Cslib.Databases.AcyclicSchema
