/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.SAT.AbstractDPLL.Derivation

/-!
# Final states of Abstract DPLL with learning

A finite Abstract DPLL derivation from an input clause set $F$ that ends in a state final for
Basic DPLL ends in the failure state exactly when $F$ is unsatisfiable. If it ends in an active
state, every variable of the current clauses is assigned on the trail, no current clause is false
on the trail, and the trail is a model of $F$.

## Main results

* `Cslib.Algorithms.SAT.AbstractDPLL.reachable_basicFinal`: the final-state theorem.
-/

public section

namespace Cslib.Algorithms.SAT.AbstractDPLL

open Cslib.Logic.LegacyPL

-- Invariants along a derivation from `F`: the current clauses have the same partial models as
-- `F`, and every partial model of the current clauses agrees with each decision-free prefix of
-- the trail.
private def Invariant (F : Finset CNFClause) : State → Prop
  | .fail => True
  | .active trail formula =>
      (∀ σ : Nat → Option Bool,
        (∀ c ∈ formula, SatisfiesClause σ c) ↔ ∀ c ∈ F, SatisfiesClause σ c) ∧
      ∀ pre, pre <+: trail.entries → (∀ e ∈ pre, e.2 = false) →
        ∀ σ : Nat → Option Bool, (∀ c ∈ formula, SatisfiesClause σ c) →
          ∀ e ∈ pre, σ e.1.1 = some e.1.2

-- A partial model of a clause that agrees with a trail on which the other literals of the
-- clause are false makes the remaining literal true.
private theorem forced_of_falsifies {trail : Trail} {clause : CNFClause} {literal : Nat × Bool}
    {σ : Nat → Option Bool} (hsat : SatisfiesClause σ clause)
    (hfalse : trail.Falsifies (clause.filter (· != literal)))
    (hagree : ∀ e ∈ trail.entries, σ e.1.1 = some e.1.2) :
    σ literal.1 = some literal.2 := by
  obtain ⟨l, hl, hs⟩ := satisfiesClause_iff.mp hsat
  by_cases he : l = literal
  · rw [← he]
    exact hs
  · have hm : l ∈ clause.filter (· != literal) := List.mem_filter.mpr ⟨hl, by simpa using he⟩
    obtain ⟨d, hd⟩ := Trail.falsifies_iff.mp hfalse l hm
    have hcompl := hagree _ hd
    simp only at hcompl
    rw [hs] at hcompl
    cases hb : l.2 <;> simp [hb] at hcompl

-- Every step preserves the invariants.
private theorem invariant_step {rules : RuleSet} {F : Finset CNFClause} {state next : State}
    (hstep : Step rules state next) (h : Invariant F state) : Invariant F next := by
  cases hstep with
  | @unitPropagate trail formula clause literal hclause _ hfalse hfree =>
    obtain ⟨hequiv, hforced⟩ := h
    refine ⟨hequiv, fun pre hpre hnd σ hσ e he ↦ ?_⟩
    rw [Trail.entries_push] at hpre
    rcases List.prefix_concat_iff.mp hpre with rfl | hpre'
    · have hagree := hforced trail.entries List.prefix_rfl
        (fun e he ↦ hnd e (List.mem_append_left _ he)) σ hσ
      rcases List.mem_append.mp he with he | he
      · exact hagree e he
      · rw [List.mem_singleton.mp he]
        exact forced_of_falsifies (hσ clause hclause) hfalse hagree
    · exact hforced pre hpre' hnd σ hσ e he
  | @decide trail formula literal _ hfree =>
    obtain ⟨hequiv, hforced⟩ := h
    refine ⟨hequiv, fun pre hpre hnd σ hσ e he ↦ ?_⟩
    rw [Trail.entries_push] at hpre
    rcases List.prefix_concat_iff.mp hpre with rfl | hpre'
    · have hd := hnd (literal, true) (by simp)
      simp at hd
    · exact hforced pre hpre' hnd σ hσ e he
  | fail => trivial
  | @backjump trail kept formula conflict reason decision literal suffix hsplit _ _ hentails _
      hrest hfree _ =>
    obtain ⟨hequiv, hforced⟩ := h
    have hp : kept.entries <+: trail.entries := by
      rw [hsplit]
      exact List.prefix_append _ _
    refine ⟨hequiv, fun pre hpre hnd σ hσ e he ↦ ?_⟩
    rw [Trail.entries_push] at hpre
    rcases List.prefix_concat_iff.mp hpre with rfl | hpre'
    · have hagree := hforced kept.entries hp
        (fun e he ↦ hnd e (List.mem_append_left _ he)) σ hσ
      rcases List.mem_append.mp he with he | he
      · exact hagree e he
      · rw [List.mem_singleton.mp he]
        exact forced_of_falsifies (entails_iff.mp hentails σ hσ) hrest hagree
    · exact hforced pre (hpre'.trans hp) hnd σ hσ e he
  | @learn trail formula clause _ _ hentails =>
    obtain ⟨hequiv, hforced⟩ := h
    have hold : ∀ σ : Nat → Option Bool, (∀ c ∈ insert clause formula, SatisfiesClause σ c) →
        ∀ c ∈ formula, SatisfiesClause σ c :=
      fun σ hσ c hc ↦ hσ c (Finset.mem_insert_of_mem hc)
    refine ⟨fun σ ↦ ⟨fun hσ ↦ (hequiv σ).mp (hold σ hσ), fun hσ c hc ↦ ?_⟩,
      fun pre hpre hnd σ hσ ↦ hforced pre hpre hnd σ (hold σ hσ)⟩
    rcases Finset.mem_insert.mp hc with rfl | hc
    · exact entails_iff.mp hentails σ ((hequiv σ).mpr hσ)
    · exact (hequiv σ).mpr hσ c hc
  | @forget trail formula clause _ hentails =>
    obtain ⟨hequiv, hforced⟩ := h
    have hnew : ∀ σ : Nat → Option Bool, (∀ c ∈ formula, SatisfiesClause σ c) →
        ∀ c ∈ insert clause formula, SatisfiesClause σ c := by
      intro σ hσ c hc
      rcases Finset.mem_insert.mp hc with rfl | hc
      · exact entails_iff.mp hentails σ hσ
      · exact hσ c hc
    exact ⟨fun σ ↦ ⟨fun hσ ↦ (hequiv σ).mp (hnew σ hσ),
        fun hσ c hc ↦ (hequiv σ).mpr hσ c (Finset.mem_insert_of_mem hc)⟩,
      fun pre hpre hnd σ hσ ↦ hforced pre hpre hnd σ (hnew σ hσ)⟩
  | restart =>
    obtain ⟨hequiv, _⟩ := h
    refine ⟨hequiv, fun pre hpre _ σ _ e he ↦ ?_⟩
    rw [Trail.entries_empty, List.prefix_nil] at hpre
    subst hpre
    simp at he

-- Every reachable state satisfies the invariants.
private theorem invariant_of_reachable {rules : RuleSet} {F : Finset CNFClause} {state : State}
    (h : Reachable rules F state) : Invariant F state := by
  induction h with
  | refl =>
    refine ⟨fun σ ↦ Iff.rfl, fun pre hpre _ σ _ e he ↦ ?_⟩
    rw [Trail.entries_empty, List.prefix_nil] at hpre
    subst hpre
    simp at he
  | tail _ hstep ih => exact invariant_step hstep ih

-- A list with an element satisfying `p` splits at its last such element.
private theorem exists_split_last {α : Type*} (p : α → Bool) (l : List α)
    (hex : ∃ a ∈ l, p a = true) :
    ∃ pre a suf, l = pre ++ a :: suf ∧ p a = true ∧ ∀ x ∈ suf, p x = false := by
  induction l using List.reverseRecOn with
  | nil =>
    obtain ⟨a, ha, _⟩ := hex
    simp at ha
  | append_singleton init x ih =>
    by_cases hx : p x = true
    · exact ⟨init, x, [], by simp, hx, by simp⟩
    · obtain ⟨a, ha, hpa⟩ := hex
      rcases List.mem_append.mp ha with ha | ha
      · obtain ⟨pre, b, suf, hl, hb, hsuf⟩ := ih ⟨a, ha, hpa⟩
        refine ⟨pre, b, suf ++ [x], by simp [hl], hb, fun y hy ↦ ?_⟩
        rcases List.mem_append.mp hy with hy | hy
        · exact hsuf y hy
        · rw [List.mem_singleton.mp hy]
          simpa using hx
      · rw [List.mem_singleton.mp ha] at hpa
        exact absurd hpa hx

-- The step that `Reachable.backtrack` provides is a Basic DPLL step: it appends a nondecision
-- to a prefix that ends before a decision, which Fail, Learn, Forget and Restart cannot do.
private theorem basic_of_backtrack_step {rules : RuleSet} {s t : State} (hstep : Step rules s t)
    {trail next kept : Trail} {formula : Finset CNFClause} {decision literal : Nat × Bool}
    {suffix : List ((Nat × Bool) × Bool)} (hs : s = .active trail formula)
    (ht : t = .active next formula)
    (hsplit : trail.entries = kept.entries ++ (decision, true) :: suffix)
    (hnext : next.entries = kept.entries ++ [(literal, false)]) : Step .basic s t := by
  cases hstep with
  | unitPropagate hclause hmem hfalse hfree => exact .unitPropagate hclause hmem hfalse hfree
  | decide hvar hfree => exact .decide hvar hfree
  | fail => cases ht
  | backjump hsplit' hconflict hfalse hentails hmem hrest hfree hvar =>
    exact .backjump hsplit' hconflict hfalse hentails hmem hrest hfree hvar
  | learn =>
    injection hs with hs _
    injection ht with ht _
    have heq : next.entries = trail.entries := by rw [← ht, hs]
    rw [hnext, hsplit] at heq
    simp at heq
  | forget =>
    injection hs with hs _
    injection ht with ht _
    have heq : next.entries = trail.entries := by rw [← ht, hs]
    rw [hnext, hsplit] at heq
    simp at heq
  | restart =>
    injection ht with ht _
    have heq : next.entries = [] := by rw [← ht]; rfl
    rw [hnext] at heq
    simp at heq

-- The partial assignment read off a trail.
private def trailAssignment (trail : Trail) (x : Nat) : Option Bool :=
  if (x, true) ∈ trail.entries.map Prod.fst then some true
  else if (x, false) ∈ trail.entries.map Prod.fst then some false else none

private theorem trailAssignment_eq_some {trail : Trail} {x : Nat} {b : Bool} :
    trailAssignment trail x = some b ↔ (x, b) ∈ trail.entries.map Prod.fst := by
  have hboth : (x, true) ∈ trail.entries.map Prod.fst →
      (x, false) ∉ trail.entries.map Prod.fst := by
    intro ht hf
    obtain ⟨e₁, he₁, h₁⟩ := List.mem_map.mp ht
    obtain ⟨e₂, he₂, h₂⟩ := List.mem_map.mp hf
    have hc := trail.consistent he₁ he₂ (by rw [h₁, h₂])
    rw [h₁, h₂] at hc
    simp at hc
  unfold trailAssignment
  cases b with
  | true =>
    by_cases ht : (x, true) ∈ trail.entries.map Prod.fst
    · simp [ht]
    · by_cases hf : (x, false) ∈ trail.entries.map Prod.fst <;> simp [ht, hf]
  | false =>
    by_cases ht : (x, true) ∈ trail.entries.map Prod.fst
    · simp [ht, hboth ht]
    · by_cases hf : (x, false) ∈ trail.entries.map Prod.fst <;> simp [ht, hf]

/-- **Final states of Abstract DPLL with learning.** Consider Abstract DPLL on a finite set $F$
of clauses, in Basic DPLL or in Basic DPLL with Learn and Forget
(`Cslib.Algorithms.SAT.AbstractDPLL.Step`). A state is either the failure
state or a pair $M \parallel F'$ of a trail $M$ and a finite set $F'$ of clauses. Suppose a finite
derivation goes from the empty trail with $F$ to a state $S$
(`Cslib.Algorithms.SAT.AbstractDPLL.Reachable`), and that no rule of Basic DPLL applies to $S$
(`Cslib.Algorithms.SAT.AbstractDPLL.BasicFinal`). Then:

1. $S$ is the failure state if and only if $F$ is unsatisfiable: no partial assignment of truth
   values to the variables makes a literal of every clause of $F$ true.
2. If $S$ is $M \parallel F'$, then the variable of every literal of $F'$ is assigned on $M$, no
   clause of $F'$ is false on $M$, and $M$ is a model of $F$: every clause of $F$ contains a
   literal of $M$.

The hypothesis that the rule set is one of these two is kept because the repository page cited
below states it; the proof does not use it.

Source: as stated on the repository page `graph/roadmap/Logic/propositional-logic/sat-solving/`
`dpll-conflict-driven-clause-learning-and-solver-states/`
`final-states-of-abstract-dpll-with-learning.md`, which credits R. Nieuwenhuis, A. Oliveras and
C. Tinelli, *Solving SAT and SAT modulo theories: from an abstract
Davis–Putnam–Logemann–Loveland procedure to DPLL(T)*, Journal of the ACM 53(6) (2006), 937–977
(Section 2.5: Lemma 2.7 (invariants of derivations), Lemma 2.8 (Fail or Backjump applies to any
state with a conflicting clause), Lemma 2.9 (final states), and Theorem 2.12 (FailState if and
only if $F$ is unsatisfiable; otherwise $M$ is a model of $F$), with the remark on confluence)
(not read; unverified). -/
theorem reachable_basicFinal {rules : RuleSet} {F : Finset CNFClause} {S : State}
    (_hrules : rules = .basic ∨ rules = .learning) (h : Reachable rules F S)
    (hfinal : BasicFinal S) :
    (S = .fail ↔ ¬∃ σ : Nat → Option Bool, ∀ c ∈ F, SatisfiesClause σ c) ∧
      ∀ (M : Trail) (formula : Finset CNFClause), S = .active M formula →
        (∀ c ∈ formula, ∀ l ∈ c, l.1 ∈ M.entries.map (fun e ↦ e.1.1)) ∧
        (∀ c ∈ formula, ¬M.Falsifies c) ∧
        ∀ c ∈ F, ∃ l ∈ c, l ∈ M.entries.map Prod.fst := by
  have hactive : ∀ (M : Trail) (formula : Finset CNFClause), S = .active M formula →
      (∀ c ∈ formula, ∀ l ∈ c, l.1 ∈ M.entries.map (fun e ↦ e.1.1)) ∧
      (∀ c ∈ formula, ¬M.Falsifies c) ∧
      ∀ c ∈ F, ∃ l ∈ c, l ∈ M.entries.map Prod.fst := by
    intro M formula hS
    subst hS
    have hdef : ∀ c ∈ formula, ∀ l ∈ c, l.1 ∈ M.entries.map (fun e ↦ e.1.1) := by
      intro c hc l hl
      by_contra hfree
      exact hfinal ⟨_, Step.decide (literal := l) ⟨c, hc, CNFClause.mem_vars.mpr ⟨l.2, hl⟩⟩
        hfree⟩
    have hnf : ∀ c ∈ formula, ¬M.Falsifies c := by
      intro c hc hfalse
      by_cases hdec : ∃ e ∈ M.entries, e.2 = true
      · obtain ⟨pre, a, suf, hl, ha, hsuf⟩ :=
          exists_split_last (fun e : (Nat × Bool) × Bool ↦ e.2) M.entries hdec
        let kept : Trail := ⟨pre, fun x y hx hy hxy ↦
          M.consistent (by rw [hl]; exact List.mem_append_left _ hx)
            (by rw [hl]; exact List.mem_append_left _ hy) hxy⟩
        have ha' : a = (a.1, true) := Prod.ext rfl ha
        have hsplit : M.entries = kept.entries ++ (a.1, true) :: suf := by
          rw [hl, ← ha']
        obtain ⟨next, hnext, hstep⟩ := Reachable.backtrack h hsplit hsuf hc hfalse
        exact hfinal ⟨_, basic_of_backtrack_step hstep rfl rfl hsplit hnext⟩
      · simp only [not_exists, not_and] at hdec
        exact hfinal ⟨_, Step.fail hc hfalse (fun e he ↦ by simpa using hdec e he)⟩
    refine ⟨hdef, hnf, fun c hc ↦ ?_⟩
    have hsat : ∀ c ∈ formula, SatisfiesClause (trailAssignment M) c := by
      intro c hc
      have hnot := hnf c hc
      simp only [Trail.Falsifies, not_forall] at hnot
      obtain ⟨l, hl, hnl⟩ := hnot
      obtain ⟨e, he, hel⟩ := List.mem_map.mp (hdef c hc l hl)
      have hlit : l ∈ M.entries.map Prod.fst := by
        have hmem : (l.1, e.1.2) ∈ M.entries.map Prod.fst :=
          List.mem_map.mpr ⟨e, he, by rw [← hel]⟩
        by_cases hb : e.1.2 = l.2
        · rw [hb] at hmem
          exact hmem
        · have hb' : e.1.2 = !l.2 := by
            cases h1 : e.1.2 <;> cases h2 : l.2 <;> simp [h1, h2] at hb ⊢
          rw [hb'] at hmem
          exact absurd hmem hnl
      exact satisfiesClause_iff.mpr ⟨l, hl, trailAssignment_eq_some.mpr hlit⟩
    obtain ⟨hequiv, _⟩ := invariant_of_reachable h
    obtain ⟨l, hl, hs⟩ := satisfiesClause_iff.mp ((hequiv _).mp hsat c hc)
    exact ⟨l, hl, trailAssignment_eq_some.mp hs⟩
  refine ⟨⟨fun hS ⟨σ, hσ⟩ ↦ ?_, fun hunsat ↦ ?_⟩, hactive⟩
  · subst hS
    rcases Relation.ReflTransGen.cases_tail h with hstart | ⟨s, hs, hstep⟩
    · cases hstart
    · cases hstep with
      | @fail trail formula clause hclause hfalse hnoDecision =>
        obtain ⟨hequiv, hforced⟩ := invariant_of_reachable hs
        have hσ' := (hequiv σ).mpr hσ
        have hagree := hforced trail.entries List.prefix_rfl hnoDecision σ hσ'
        obtain ⟨l, hl, hsl⟩ := satisfiesClause_iff.mp (hσ' clause hclause)
        obtain ⟨d, hd⟩ := Trail.falsifies_iff.mp hfalse l hl
        have hcompl := hagree _ hd
        simp only at hcompl
        rw [hsl] at hcompl
        cases hb : l.2 <;> simp [hb] at hcompl
  · cases S with
    | fail => rfl
    | active M formula =>
      exfalso
      obtain ⟨_, _, hmodel⟩ := hactive M formula rfl
      exact hunsat ⟨trailAssignment M, fun c hc ↦ by
        obtain ⟨l, hl, hlM⟩ := hmodel c hc
        exact satisfiesClause_iff.mpr ⟨l, hl, trailAssignment_eq_some.mpr hlM⟩⟩

end Cslib.Algorithms.SAT.AbstractDPLL
