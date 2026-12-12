/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Languages.LogicProgramming.NormalAnswerSets

/-!
# Regression tests for normal answer sets

Compute the expected ground rules and interpretations by hand and check them using the public
membership and rank APIs.
-/

namespace Cslib.LogicProgramming

open FirstOrder FirstOrder.Language Cslib.Logic.FOL
open Classical

noncomputable section

private def fact {A : Type*} (a : A) : NormalRule A := ⟨some a, ∅, ∅⟩

private theorem fact_answerSet_iff {A : Type*} (a : A) (I : Set A) :
    GroundIsAnswerSet {fact a} I ↔ I = {a} := by
  rw [groundIsAnswerSet_iff, groundIsModel_iff]
  constructor
  · rintro ⟨hm, φ, hφ⟩
    have ha : a ∈ I := by simpa [fact] using hm (fact a) (by simp)
    apply Set.Subset.antisymm
    · intro b hb
      obtain ⟨r, hr, hh, -, -⟩ := hφ b hb
      have he : r = fact a := by simpa using hr
      subst r
      simpa [fact, eq_comm] using hh
    · simpa using ha
  · rintro rfl
    refine ⟨?_, fun _ ↦ 0, ?_⟩
    · intro r hr
      have he : r = fact a := by simpa using hr
      subst r
      exact Or.inl ⟨a, by simp, rfl⟩
    · intro b hb
      have he : b = a := by simpa using hb
      subst b
      exact ⟨fact a, by simp, rfl, by simp [fact], by simp [fact]⟩

private def contradiction : NormalRule ℕ := ⟨none, ∅, ∅⟩

example (I : Set ℕ) : ¬ GroundIsModel {contradiction} I := by
  intro h
  simpa [contradiction] using groundIsModel_iff.mp h contradiction (by simp)

private def loop : NormalRule ℕ := ⟨some 0, {0}, ∅⟩

example : GroundIsModel {loop} {0} ∧ ¬ GroundIsAnswerSet {loop} {0} := by
  constructor
  · apply groundIsModel_iff.mpr
    intro r hr
    have he : r = loop := by simpa using hr
    subst r
    exact Or.inl ⟨0, by simp, rfl⟩
  · intro h
    obtain ⟨-, φ, hφ⟩ := groundIsAnswerSet_iff.mp h
    obtain ⟨r, hr, -, -, hp⟩ := hφ 0 (by simp)
    have he : r = loop := by simpa using hr
    subst r
    exact (Nat.lt_irrefl _) (hp 0 (by simp [loop])).2

private def defaultRule : NormalRule ℕ := ⟨some 1, ∅, {0}⟩

example : GroundIsAnswerSet {defaultRule} {1} := by
  refine groundIsAnswerSet_iff.mpr ⟨groundIsModel_iff.mpr ?_, fun _ ↦ 0, ?_⟩
  · intro r hr
    have he : r = defaultRule := by simpa using hr
    subst r
    exact Or.inl ⟨1, by simp, rfl⟩
  · intro a ha
    have he : a = 1 := by simpa using ha
    subst a
    exact ⟨defaultRule, by simp, rfl, by simp [defaultRule], by simp [defaultRule]⟩

example : GroundIsModel {fact 0, defaultRule} {0, 1} ∧
    ¬ GroundIsAnswerSet {fact 0, defaultRule} {0, 1} := by
  constructor
  · apply groundIsModel_iff.mpr
    intro r hr
    rcases (show r = fact 0 ∨ r = defaultRule by simpa using hr) with rfl | rfl
    · exact Or.inl ⟨0, by simp, rfl⟩
    · exact Or.inr (Or.inl ⟨0, by simp [defaultRule], by simp⟩)
  · intro h
    obtain ⟨-, φ, hφ⟩ := groundIsAnswerSet_iff.mp h
    obtain ⟨r, hr, hh, hn, -⟩ := hφ 1 (by simp)
    rcases (show r = fact 0 ∨ r = defaultRule by simpa using hr) with rfl | rfl
    · simp [fact] at hh
    · exact hn 0 (by simp [defaultRule]) (by simp)

-- At I = {0}, discard the first and last rules, erase the surviving negative bodies,
-- and retain the headless surviving rule as a constraint.
example : groundReduct
    ({⟨some 1, {2}, {0, 3}⟩, ⟨some 2, {3}, {4}⟩,
      ⟨none, {2}, {5}⟩, ⟨none, {3}, {0}⟩} : Set (NormalRule ℕ)) {0} =
    {⟨some 2, {3}, ∅⟩, ⟨none, {2}, ∅⟩} := by
  ext r
  rw [mem_groundReduct_iff]
  rcases r with ⟨head, pos, neg⟩
  simp [and_comm, and_left_comm, and_assoc, eq_comm, and_or_left, exists_or]

-- A client of the reduct equivalence, using the independently computed answer set of a fact.
example : Minimal (GroundIsModel (groundReduct {fact 0} ({0} : Set ℕ))) {0} :=
  groundIsAnswerSet_iff_minimal_reduct.mp ((fact_answerSet_iff 0 {0}).mpr rfl)

private abbrev sig : Language := ⟨fun _ ↦ ℕ, fun _ ↦ ℕ⟩
private abbrev Atom (V : Type) := RuleAtom sig V

private def c {V : Type} : sig.Term V := Term.func (0 : sig.Functions 0) Fin.elim0
private def d {V : Type} : sig.Term V := Term.func (1 : sig.Functions 0) Fin.elim0
private def f {V : Type} (t : sig.Term V) : sig.Term V :=
  Term.func (0 : sig.Functions 1) (fun _ ↦ t)

private abbrev p {V : Type} (t : sig.Term V) : Atom V := ⟨1, 0, fun _ ↦ t⟩
private abbrev q {V : Type} (t : sig.Term V) : Atom V := ⟨1, 1, fun _ ↦ t⟩

private def seed : NormalRule (Atom ℕ) := fact (p c)
private def step : NormalRule (Atom ℕ) := ⟨some (p (f (.var 0))), {p (.var 0)}, {q (.var 0)}⟩
private def instanceAt (t : sig.Term Empty) : NormalRule (Atom Empty) :=
  ⟨some (p (f t)), {p t}, {q t}⟩

private theorem seed_safe : seed.IsSafe := by
  rw [NormalRule.isSafe_iff]
  simp [seed, fact, p, c]

private theorem step_safe : step.IsSafe := by
  rw [NormalRule.isSafe_iff]
  intro a ha i x hx
  simp only [step, Option.some.injEq, Finset.mem_singleton] at ha
  have he : x = 0 := by
    rcases ha with rfl | rfl <;> simpa [p, q, f] using hx
  subst x
  exact ⟨p (.var 0), by simp [step], 0, by simp⟩

-- A variable occurring only negatively is unsafe, even in a rule with no head.
example : ¬ (⟨none, ∅, {q (.var 0)}⟩ : NormalRule (Atom ℕ)).IsSafe := by
  intro h
  have hpos := NormalRule.isSafe_iff.mp h (q (.var 0)) (Or.inr (by simp)) 0 0 (by simp)
  simp at hpos

private def prog : SafeNormalProgram sig ℕ :=
  ⟨{seed, step}, by
    intro r hr
    rcases (show r = seed ∨ r = step by simpa using hr) with rfl | rfl
    · exact seed_safe
    · exact step_safe⟩

private theorem prog_uses_c : prog.UsesFunction (0 : sig.Functions 0) := by
  apply SafeNormalProgram.usesFunction_iff.mpr
  exact ⟨seed, by simp [prog], p c, Or.inl rfl, 0, by
    simp [c, mem_termSymbols_func_iff (L := sig) (α := ℕ) (n := 0)]⟩

private theorem prog_uses_f : prog.UsesFunction (0 : sig.Functions 1) := by
  apply SafeNormalProgram.usesFunction_iff.mpr
  exact ⟨step, by simp [prog], p (f (.var 0)), Or.inl rfl, 0, by
    simp [f, mem_termSymbols_func_iff (L := sig) (α := ℕ) (n := 0)]⟩

private theorem prog_not_uses_d : ¬ prog.UsesFunction (1 : sig.Functions 0) := by
  rw [SafeNormalProgram.usesFunction_iff]
  rintro ⟨r, hr, a, ha, i, hi⟩
  rcases (show r = seed ∨ r = step by simpa [prog] using hr) with rfl | rfl
  · have he : p c = a := by simpa [seed, fact] using ha
    subst a
    simp [c, mem_termSymbols_func_iff (L := sig) (α := ℕ) (n := 0)] at hi
  · have he : p (f (.var 0)) = a ∨ a = p (.var 0) ∨ a = q (.var 0) := by
      simpa [step] using ha
    rcases he with rfl | rfl | rfl <;>
      simp [f, mem_termSymbols_func_iff (L := sig) (α := ℕ) (n := 0),
        notMem_termSymbols_var (L := sig) (α := ℕ) (n := 0)] at hi

private theorem subst_elim0 (σ : ℕ → sig.Term Empty) :
    (fun i : Fin 0 ↦ (Fin.elim0 i : sig.Term ℕ).subst σ) = Fin.elim0 :=
  Subsingleton.elim _ _

private theorem seed_ground (σ : seed.variables → sig.Term Empty) :
    seed.groundInstance σ = fact (p c) := by
  have hv (x : seed.variables) : False := by
    simpa [NormalRule.mem_variables_iff, seed, fact, p, c] using x.property
  have hσ : σ = (fun _ : ℕ ↦ (c : sig.Term Empty)) ∘ Subtype.val :=
    funext fun x ↦ (hv x).elim
  rw [hσ]
  simpa [seed, fact, p, c, subst_elim0] using seed.groundInstance_of_total (fun _ ↦ c)

private theorem step_ground_total (σ : ℕ → sig.Term Empty) :
    step.groundInstance (σ ∘ Subtype.val) = instanceAt (σ 0) := by
  simpa [step, instanceAt, p, q, f] using step.groundInstance_of_total σ

private theorem prog_mem_ground_iff {r : NormalRule (Atom Empty)} :
    r ∈ prog.ground ↔ r = fact (p c) ∨ ∃ t ∈ prog.herbrandUniverse, r = instanceAt t := by
  have hc : (c : sig.Term Empty) ∈ prog.herbrandUniverse :=
    SafeNormalProgram.func_mem_herbrandUniverse_iff.mpr ⟨prog_uses_c, fun i ↦ i.elim0⟩
  rw [SafeNormalProgram.mem_ground_iff]
  constructor
  · rintro ⟨s, hs, σ, rfl⟩
    rcases (show s = seed ∨ s = step by simpa [prog] using hs) with rfl | rfl
    · exact Or.inl (seed_ground _)
    · let τ (x : ℕ) : sig.Term Empty := if hx : x ∈ step.variables then (σ ⟨x, hx⟩).val else c
      have ht : (Subtype.val ∘ σ) = τ ∘ Subtype.val := by
        funext x
        simp [τ, x.property]
      have h0 : 0 ∈ step.variables := NormalRule.mem_variables_iff.mpr
        ⟨p (.var 0), Or.inr (Or.inl (by simp [step])), 0, by simp⟩
      have hu : τ 0 ∈ prog.herbrandUniverse := by simp [τ, h0, (σ ⟨0, h0⟩).property]
      exact Or.inr ⟨τ 0, hu, ht ▸ step_ground_total τ⟩
  · rintro (rfl | ⟨t, ht, rfl⟩)
    · exact ⟨seed, by simp [prog], fun _ ↦ ⟨c, hc⟩, seed_ground _⟩
    · exact ⟨step, by simp [prog], fun _ ↦ ⟨t, ht⟩, step_ground_total (fun _ ↦ t)⟩

-- At x = f(c), the head has two nested applications; both body signs are preserved.
example : instanceAt (f c) ∈ prog.ground := by
  have hc : (c : sig.Term Empty) ∈ prog.herbrandUniverse :=
    SafeNormalProgram.func_mem_herbrandUniverse_iff.mpr ⟨prog_uses_c, fun i ↦ i.elim0⟩
  have hfc : f c ∈ prog.herbrandUniverse :=
    SafeNormalProgram.func_mem_herbrandUniverse_iff.mpr ⟨prog_uses_f, fun _ ↦ hc⟩
  exact prog_mem_ground_iff.mpr (Or.inr ⟨f c, hfc, rfl⟩)

-- The symbol stock contains d, but the program does not: x = d yields no ground instance.
example : instanceAt d ∉ prog.ground := by
  intro hr
  rcases prog_mem_ground_iff.mp hr with hfact | ⟨t, ht, he⟩
  · simpa [fact, instanceAt] using congrArg NormalRule.pos hfact
  · have he' : d = t := by
      simpa [instanceAt, p, funext_iff] using congrArg NormalRule.pos he
    rw [← he'] at ht
    exact prog_not_uses_d (SafeNormalProgram.func_mem_herbrandUniverse_iff.mp ht).1

-- This recursive program has exactly one answer set, the infinite chain p(c), p(f(c)), … .
private def chainTerm : ℕ → sig.Term Empty
  | 0 => c
  | n + 1 => f (chainTerm n)

private theorem chainTerm_injective : Function.Injective chainTerm := by
  intro m
  induction m with
  | zero =>
    intro n h
    cases n with
    | zero => rfl
    | succ n => simp [chainTerm, c, f] at h
  | succ m ih =>
    intro n h
    cases n with
    | zero => simp [chainTerm, c, f] at h
    | succ n =>
      congr 1
      apply ih
      simpa [chainTerm, f, funext_iff] using h

private def atomAt (n : ℕ) : Atom Empty := p (chainTerm n)

private theorem atomAt_injective : Function.Injective atomAt := by
  intro m n h
  apply chainTerm_injective
  simpa [atomAt, p, funext_iff] using h

private theorem chainTerm_mem (n : ℕ) : chainTerm n ∈ prog.herbrandUniverse := by
  induction n with
  | zero => exact SafeNormalProgram.func_mem_herbrandUniverse_iff.mpr ⟨prog_uses_c, fun i ↦ i.elim0⟩
  | succ n ih => exact SafeNormalProgram.func_mem_herbrandUniverse_iff.mpr ⟨prog_uses_f, fun _ ↦ ih⟩

private theorem prog_answerSet_iff (I : Set (Atom Empty)) :
    prog.IsAnswerSet I ↔ I = Set.range atomAt := by
  rw [SafeNormalProgram.isAnswerSet_iff, groundIsModel_iff]
  have hseed : fact (p (c : sig.Term Empty)) ∈ prog.ground := prog_mem_ground_iff.mpr (Or.inl rfl)
  have hstep (n : ℕ) : instanceAt (chainTerm n) ∈ prog.ground :=
    prog_mem_ground_iff.mpr (Or.inr ⟨_, chainTerm_mem n, rfl⟩)
  have hnotq (t : sig.Term Empty) : q t ∉ Set.range atomAt := by
    rintro ⟨n, h⟩
    simp [atomAt, p, q] at h
  constructor
  · rintro ⟨hm, φ, hφ⟩
    apply Set.Subset.antisymm
    · intro a ha
      induction he : φ a using Nat.strong_induction_on generalizing a with
      | ind n ih =>
        obtain ⟨r, hr, hh, -, hp⟩ := hφ a ha
        rcases prog_mem_ground_iff.mp hr with rfl | ⟨t, -, rfl⟩
        · refine ⟨0, ?_⟩
          simpa [atomAt, chainTerm, fact] using hh
        · obtain ⟨hb, hlt⟩ := hp (p t) (by simp [instanceAt])
          obtain ⟨m, hm'⟩ := ih (φ (p t)) (he ▸ hlt) hb rfl
          refine ⟨m + 1, ?_⟩
          have ht : chainTerm m = t := by simpa [atomAt, p, funext_iff] using hm'
          simpa [atomAt, chainTerm, instanceAt, ht] using hh
    · rintro a ⟨n, rfl⟩
      induction n with
      | zero => simpa [atomAt, chainTerm, fact] using hm _ hseed
      | succ n ih =>
        rcases hm _ (hstep n) with hhead | hneg | hpos
        · simpa [atomAt, chainTerm, instanceAt] using hhead
        · -- A supported q atom would need a q-headed rule, but there are none.
          have hqI : q (chainTerm n) ∈ I := by simpa [instanceAt] using hneg
          obtain ⟨r, hr, hh, -, -⟩ := hφ _ hqI
          rcases prog_mem_ground_iff.mp hr with rfl | ⟨t, -, rfl⟩ <;>
            simp [fact, instanceAt, p, q] at hh
        · exact (by simpa [instanceAt, atomAt] using hpos : p (chainTerm n) ∉ I) ih |>.elim
  · rintro rfl
    obtain ⟨rank, hrank⟩ := atomAt_injective.hasLeftInverse
    refine ⟨?_, rank, ?_⟩
    · intro r hr
      rcases prog_mem_ground_iff.mp hr with rfl | ⟨t, -, rfl⟩
      · exact Or.inl ⟨atomAt 0, ⟨0, rfl⟩, rfl⟩
      · by_cases ht : p t ∈ Set.range atomAt
        · obtain ⟨n, hn⟩ := ht
          have he : chainTerm n = t := by simpa [atomAt, p, funext_iff] using hn
          exact Or.inl ⟨atomAt (n + 1), ⟨n + 1, rfl⟩, by simp [atomAt, chainTerm, instanceAt, he]⟩
        · exact Or.inr (Or.inr ⟨p t, by simp [instanceAt], ht⟩)
    · rintro a ⟨n, rfl⟩
      cases n with
      | zero => exact ⟨_, hseed, rfl, by simp [fact], by simp [fact]⟩
      | succ n =>
        refine ⟨_, hstep n, rfl, by simpa [instanceAt] using hnotq (chainTerm n), ?_⟩
        intro b hb
        have he : b = atomAt n := by simpa [instanceAt, atomAt] using hb
        subst b
        refine ⟨⟨n, rfl⟩, ?_⟩
        rw [hrank n, hrank (n + 1)]
        exact Nat.lt_succ_self n

example : prog.IsConsistent ∧ ¬ prog.IsFrugal ∧ prog.IsNonProliferous := by
  have hI := (prog_answerSet_iff _).mpr rfl
  have h := prog.finiteness_iff_of_answerSets (S := {Set.range atomAt}) prog_answerSet_iff
  have hinf := Set.infinite_range_of_injective atomAt_injective
  refine ⟨hI.isConsistent, fun hf ↦ hinf (h.1.mp hf _ rfl), h.2.mpr ?_⟩
  have he : ({Set.range atomAt} : Set (Set (Atom Empty))) ∩ {I | I.Finite} = ∅ := by
    ext I
    simp [hinf]
  rw [he]
  exact Set.finite_empty

/- The same independent choice at every reachable p(t) marks it with q(t) or s(t).
   With `stop = true`, a q marker stops the chain; with `stop = false`, it does not. -/
private inductive Branch where
  | advance | mark | skip
  deriving DecidableEq

private abbrev unary {V : Type} (label : ℕ) (t : sig.Term V) : Atom V :=
  ⟨1, label, fun _ ↦ t⟩

private def choiceRule {V : Type} (stop : Bool) (branch : Branch) (t : sig.Term V) :
    NormalRule (Atom V) :=
  match branch with
  | .advance => ⟨some (p (f t)), {p t}, if stop then {q t} else ∅⟩
  | .mark => ⟨some (q t), {p t}, {unary 2 t}⟩
  | .skip => ⟨some (unary 2 t), {p t}, {q t}⟩

private def choiceSource (stop : Bool) (branch : Branch) : NormalRule (Atom ℕ) :=
  choiceRule stop branch (.var 0)

private theorem choiceRule_pos {V : Type} (stop : Bool) (branch : Branch) (t : sig.Term V) :
    (choiceRule stop branch t).pos = {p t} := by
  cases branch <;> rfl

private theorem choiceSource_safe (stop : Bool) (branch : Branch) :
    (choiceSource stop branch).IsSafe := by
  rw [NormalRule.isSafe_iff]
  intro a ha i x hx
  have he : x = 0 := by
    cases branch <;> cases stop <;>
      simp only [choiceSource, choiceRule, Option.some.injEq, Finset.mem_singleton,
        Bool.false_eq_true, ite_false, ite_true, Finset.notMem_empty, or_false] at ha <;>
      rcases ha with rfl | rfl <;> simpa [f] using hx
  subst x
  exact ⟨p (.var 0), by simp [choiceSource, choiceRule_pos], 0, by simp⟩

private def choiceInputs (stop : Bool) : Finset (NormalRule (Atom ℕ)) :=
  insert seed (({Branch.advance, .mark, .skip} : Finset Branch).image (choiceSource stop))

private theorem mem_choiceInputs {stop : Bool} {r : NormalRule (Atom ℕ)} :
    r ∈ choiceInputs stop ↔ r = seed ∨ ∃ branch, r = choiceSource stop branch := by
  have h (b : Branch) : b ∈ ({Branch.advance, .mark, .skip} : Finset Branch) := by
    cases b <;> simp
  rw [choiceInputs, Finset.mem_insert]
  apply or_congr_right
  constructor
  · intro hr
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨b, rfl⟩
  · rintro ⟨b, rfl⟩
    exact Finset.mem_image.mpr ⟨b, h b, rfl⟩

private def choiceProg (stop : Bool) : SafeNormalProgram sig ℕ :=
  ⟨choiceInputs stop, fun r hr ↦ by
    rcases mem_choiceInputs.mp hr with rfl | ⟨branch, rfl⟩
    · exact seed_safe
    · exact choiceSource_safe stop branch⟩

private theorem choiceProg_mem_iff {stop : Bool} {r : NormalRule (Atom ℕ)} :
    r ∈ (choiceProg stop).rules ↔ r = seed ∨ ∃ branch, r = choiceSource stop branch :=
  mem_choiceInputs

private theorem choiceSource_ground {stop : Bool} (branch : Branch)
    (σ : ℕ → sig.Term Empty) :
    (choiceSource stop branch).groundInstance (σ ∘ Subtype.val) =
      choiceRule stop branch (σ 0) := by
  have h := (choiceSource stop branch).groundInstance_of_total σ
  cases stop <;> cases branch <;> simpa [choiceSource, choiceRule, f] using h

private theorem choiceGround_iff {stop : Bool} {r : NormalRule (Atom Empty)} :
    r ∈ (choiceProg stop).ground ↔
      r = fact (p c) ∨ ∃ branch t, t ∈ (choiceProg stop).herbrandUniverse ∧
        r = choiceRule stop branch t := by
  have hUsesC : (choiceProg stop).UsesFunction (0 : sig.Functions 0) :=
    SafeNormalProgram.usesFunction_iff.mpr
      ⟨seed, choiceProg_mem_iff.mpr (Or.inl rfl), p c, Or.inl rfl, 0, by
        simp [c, mem_termSymbols_func_iff (L := sig) (α := ℕ) (n := 0)]⟩
  have hc : (c : sig.Term Empty) ∈ (choiceProg stop).herbrandUniverse :=
    SafeNormalProgram.func_mem_herbrandUniverse_iff.mpr ⟨hUsesC, fun i ↦ i.elim0⟩
  rw [SafeNormalProgram.mem_ground_iff]
  constructor
  · rintro ⟨s, hs, σ, rfl⟩
    rcases choiceProg_mem_iff.mp hs with rfl | ⟨branch, rfl⟩
    · exact Or.inl (seed_ground _)
    · let r := choiceSource stop branch
      let τ (x : ℕ) : sig.Term Empty := if hx : x ∈ r.variables then (σ ⟨x, hx⟩).val else c
      have ht : (Subtype.val ∘ σ) = τ ∘ Subtype.val := by
        funext x
        simp [τ]
      have h0 : 0 ∈ r.variables := NormalRule.mem_variables_iff.mpr
        ⟨p (.var 0), Or.inr (Or.inl (by simp [r, choiceSource, choiceRule_pos])), 0, by simp⟩
      have hu : τ 0 ∈ (choiceProg stop).herbrandUniverse :=
        by simp [τ, h0, (σ ⟨0, h0⟩).property]
      exact Or.inr ⟨branch, τ 0, hu, ht ▸ choiceSource_ground branch τ⟩
  · rintro (rfl | ⟨branch, t, ht, rfl⟩)
    · exact ⟨seed, choiceProg_mem_iff.mpr (Or.inl rfl), fun _ ↦ ⟨c, hc⟩, seed_ground _⟩
    · refine ⟨choiceSource stop branch, choiceProg_mem_iff.mpr (Or.inr ⟨branch, rfl⟩),
        fun _ ↦ ⟨t, ht⟩, choiceSource_ground branch (fun _ ↦ t)⟩

private theorem choiceTerm_mem (stop : Bool) (n : ℕ) :
    chainTerm n ∈ (choiceProg stop).herbrandUniverse := by
  induction n with
  | zero =>
    refine SafeNormalProgram.func_mem_herbrandUniverse_iff.mpr ⟨?_, fun i ↦ i.elim0⟩
    exact SafeNormalProgram.usesFunction_iff.mpr
      ⟨seed, choiceProg_mem_iff.mpr (Or.inl rfl), p c, Or.inl rfl, 0, by
        simp [c, mem_termSymbols_func_iff (L := sig) (α := ℕ) (n := 0)]⟩
  | succ n ih =>
    refine SafeNormalProgram.func_mem_herbrandUniverse_iff.mpr ⟨?_, fun _ ↦ ih⟩
    exact SafeNormalProgram.usesFunction_iff.mpr
      ⟨choiceSource stop .advance, choiceProg_mem_iff.mpr (Or.inr ⟨.advance, rfl⟩),
        p (f (.var 0)), Or.inl rfl, 0, by
          simp [f, mem_termSymbols_func_iff (L := sig) (α := ℕ) (n := 0)]⟩

private def choiceAtom (label n : ℕ) : Atom Empty := unary label (chainTerm n)

private theorem choiceAtom_eq_iff {i j m n : ℕ} :
    choiceAtom i m = choiceAtom j n ↔ i = j ∧ m = n := by
  simp [choiceAtom, unary, funext_iff, chainTerm_injective.eq_iff]

private def live (stop : Bool) (k n : ℕ) : Prop := stop = false ∨ n ≤ k

private def picked (stop : Bool) (k label n : ℕ) : Prop :=
  (label = 0 ∧ live stop k n) ∨ (label = 1 ∧ n = k) ∨ (label = 2 ∧ live stop k n ∧ n ≠ k)

-- Exactly one marker, at k, and the alternate marker at every other visited position.
private def choiceI (stop : Bool) (k : ℕ) : Set (Atom Empty) :=
  {a | ∃ label n, choiceAtom label n = a ∧ picked stop k label n}

private theorem mem_choiceI {stop : Bool} {k i n : ℕ} :
    choiceAtom i n ∈ choiceI stop k ↔ picked stop k i n := by
  simp [choiceI, choiceAtom_eq_iff]

private theorem choiceI_p {stop : Bool} {k n : ℕ} :
    p (chainTerm n) ∈ choiceI stop k ↔ live stop k n := by
  change choiceAtom 0 n ∈ choiceI stop k ↔ _
  simp [mem_choiceI, picked]

private theorem choiceI_q {stop : Bool} {k n : ℕ} :
    q (chainTerm n) ∈ choiceI stop k ↔ n = k := by
  change choiceAtom 1 n ∈ choiceI stop k ↔ _
  simp [mem_choiceI, picked]

private theorem choiceI_s {stop : Bool} {k n : ℕ} :
    unary 2 (chainTerm n) ∈ choiceI stop k ↔ live stop k n ∧ n ≠ k := by
  change choiceAtom 2 n ∈ choiceI stop k ↔ _
  simp [mem_choiceI, picked]

private theorem choiceSeed_mem (stop : Bool) :
    fact (p (c : sig.Term Empty)) ∈ (choiceProg stop).ground := choiceGround_iff.mpr (Or.inl rfl)

private theorem choiceRule_mem (stop : Bool) (branch : Branch) (n : ℕ) :
    choiceRule stop branch (chainTerm n) ∈ (choiceProg stop).ground :=
  choiceGround_iff.mpr (Or.inr ⟨branch, _, choiceTerm_mem stop n, rfl⟩)

private theorem choiceI_model (stop : Bool) (k : ℕ) :
    GroundIsModel (choiceProg stop).ground (choiceI stop k) := by
  apply groundIsModel_iff.mpr
  intro r hr
  rcases choiceGround_iff.mp hr with rfl | ⟨branch, t, -, rfl⟩
  · exact Or.inl ⟨p c, choiceI_p.mpr (Or.inr (Nat.zero_le k)), rfl⟩
  by_cases ht : p t ∈ choiceI stop k
  · obtain ⟨label, n, he, hw⟩ := ht
    have htn : label = 0 ∧ chainTerm n = t := by
      simpa [choiceAtom, unary, p, funext_iff] using he
    rcases htn with ⟨rfl, rfl⟩
    have hl : live stop k n := by simpa [picked] using hw
    cases branch with
    | advance =>
      by_cases hs : live stop k (n + 1)
      · exact Or.inl ⟨choiceAtom 0 (n + 1), choiceI_p.mpr hs, rfl⟩
      · have hstop : stop = true := by cases stop <;> simp_all [live]
        have he : n = k := by simp [live, hstop] at hl hs; omega
        exact Or.inr (Or.inl ⟨q (chainTerm n), by simp [choiceRule, hstop], choiceI_q.mpr he⟩)
    | mark =>
      by_cases hn : n = k
      · exact Or.inl ⟨choiceAtom 1 n, choiceI_q.mpr hn, rfl⟩
      · exact Or.inr (Or.inl ⟨choiceAtom 2 n, by simp [choiceRule, choiceAtom], choiceI_s.mpr ⟨hl, hn⟩⟩)
    | skip =>
      by_cases hn : n = k
      · exact Or.inr (Or.inl ⟨choiceAtom 1 n, by simp [choiceRule, choiceAtom], choiceI_q.mpr hn⟩)
      · exact Or.inl ⟨choiceAtom 2 n, choiceI_s.mpr ⟨hl, hn⟩, rfl⟩
  · exact Or.inr (Or.inr ⟨p t, by simp [choiceRule_pos], ht⟩)

private theorem choiceI_answer (stop : Bool) (k : ℕ) :
    (choiceProg stop).IsAnswerSet (choiceI stop k) := by
  have hinj : Function.Injective (fun a : ℕ × ℕ ↦ choiceAtom a.1 a.2) := by
    intro a b h
    exact Prod.ext (choiceAtom_eq_iff.mp h).1 (choiceAtom_eq_iff.mp h).2
  obtain ⟨decode, hdecode⟩ := hinj.hasLeftInverse
  let rank (a : Atom Empty) : ℕ := 2 * (decode a).2 + (if (decode a).1 = 0 then 0 else 1)
  have hrank (label n : ℕ) : rank (choiceAtom label n) = 2 * n + (if label = 0 then 0 else 1) := by
    have he : decode (choiceAtom label n) = (label, n) := hdecode (label, n)
    simp [rank, he]
  apply SafeNormalProgram.isAnswerSet_iff.mpr
  refine ⟨choiceI_model stop k, rank, ?_⟩
  have support (branch : Branch) (n i m : ℕ)
      (hh : (choiceRule stop branch (chainTerm n)).head = some (choiceAtom i m))
      (hp : live stop k n)
      (hn : ∀ b ∈ (choiceRule stop branch (chainTerm n)).neg, b ∉ choiceI stop k)
      (hlt : 2 * n < 2 * m + (if i = 0 then 0 else 1)) :
      ∃ r ∈ (choiceProg stop).ground, r.head = some (choiceAtom i m) ∧
        (∀ b ∈ r.neg, b ∉ choiceI stop k) ∧
          ∀ b ∈ r.pos, b ∈ choiceI stop k ∧ rank b < rank (choiceAtom i m) := by
    refine ⟨_, choiceRule_mem stop branch n, hh, hn, ?_⟩
    simp only [choiceRule_pos, Finset.mem_singleton]
    rintro _ rfl
    refine ⟨choiceI_p.mpr hp, ?_⟩
    change rank (choiceAtom 0 n) < _
    simpa only [hrank, ite_true, Nat.add_zero] using hlt
  rintro a ⟨i, n, rfl, hi⟩
  rcases hi with ⟨rfl, hl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, hl, hn⟩
  · cases n with
    | zero => exact ⟨_, choiceSeed_mem stop, rfl, by simp [fact], by simp [fact]⟩
    | succ n =>
      refine support .advance n 0 (n + 1) rfl ?_ ?_ (by simp)
      · exact hl.imp_right (Nat.le_of_succ_le)
      · cases stop <;> simp [choiceRule, choiceI_q]
        simp [live] at hl
        omega
  · apply support .mark n 1 n rfl (Or.inr le_rfl)
    · simp [choiceRule, choiceI_s]
    · simp
  · apply support .skip n 2 n rfl hl
    · simpa [choiceRule, choiceI_q] using hn
    · simp

private theorem choiceI_injective (stop : Bool) : Function.Injective (choiceI stop) := by
  intro k l h
  have ha : q (chainTerm k) ∈ choiceI stop k := choiceI_q.mpr rfl
  rw [h] at ha
  exact choiceI_q.mp ha

private theorem choiceI_finite (k : ℕ) : (choiceI true k).Finite := by
  have hfin : (Set.range (fun a : Fin 3 × Fin (k + 1) ↦ choiceAtom a.1 a.2)).Finite := by
    rw [← Set.image_univ]
    exact Set.finite_univ.image _
  apply hfin.subset
  rintro a ⟨label, n, rfl, hi⟩
  have hn : n < k + 1 := by
    rcases hi with ⟨-, hn⟩ | ⟨-, rfl⟩ | ⟨-, hn, -⟩ <;> simp [live] at * <;> omega
  have hlabel : label < 3 := by rcases hi with ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -, -⟩ <;> decide
  exact ⟨(⟨label, hlabel⟩, ⟨n, hn⟩), rfl⟩

private theorem continuing_answers_infinite {I : Set (Atom Empty)}
    (h : (choiceProg false).IsAnswerSet I) : I.Infinite := by
  have hm := groundIsModel_iff.mp (SafeNormalProgram.isAnswerSet_iff.mp h).1
  have ha (n : ℕ) : atomAt n ∈ I := by
    induction n with
    | zero => simpa [atomAt, chainTerm, fact] using hm _ (choiceSeed_mem false)
    | succ n ih =>
      have hi : p (chainTerm n) ∈ I := ih
      simpa [atomAt, chainTerm, choiceRule, hi] using hm _ (choiceRule_mem false .advance n)
  exact (Set.infinite_range_of_injective atomAt_injective).mono (Set.range_subset_iff.mpr ha)

private theorem nonProliferous_iff_finite_fixture_family (P : SafeNormalProgram sig ℕ) :
    P.IsNonProliferous ↔ {I | P.IsAnswerSet I ∧ I.Finite}.Finite :=
  (P.finiteness_iff_of_answerSets (S := {I | P.IsAnswerSet I}) (fun _ ↦ Iff.rfl)).2

-- Infinitely many distinct answer sets, but every one is infinite.
example : {I | (choiceProg false).IsAnswerSet I}.Infinite ∧ (choiceProg false).IsNonProliferous := by
  constructor
  · exact (Set.infinite_range_of_injective (choiceI_injective false)).mono
      (Set.range_subset_iff.mpr (choiceI_answer false))
  · apply (nonProliferous_iff_finite_fixture_family _).mpr
    have he : {I | (choiceProg false).IsAnswerSet I ∧ I.Finite} = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      rintro I ⟨hI, hfin⟩
      exact continuing_answers_infinite hI hfin
    rw [he]
    exact Set.finite_empty

-- Stopping at each k gives a distinct finite answer set, so this program proliferates.
example : ¬ (choiceProg true).IsNonProliferous := by
  rw [nonProliferous_iff_finite_fixture_family]
  exact (Set.infinite_range_of_injective (choiceI_injective true)).mono
    (Set.range_subset_iff.mpr fun k ↦ ⟨choiceI_answer true k, choiceI_finite k⟩)

private abbrev nullAtom (V : Type) : Atom V := ⟨0, 0, Fin.elim0⟩
private def nullFact : NormalRule (Atom ℕ) := fact (nullAtom ℕ)
private def nullProg : SafeNormalProgram sig ℕ :=
  ⟨{nullFact}, by
    intro r hr
    have he : r = nullFact := by simpa using hr
    subst r
    rw [NormalRule.isSafe_iff]
    simp [nullFact, nullAtom, fact]⟩

example : nullProg.herbrandUniverse = ∅ := by
  have hu {n : ℕ} (g : sig.Functions n) : ¬ nullProg.UsesFunction g := by
    rw [SafeNormalProgram.usesFunction_iff]
    simp [nullProg, nullFact, nullAtom, fact]
  ext t
  cases t with
  | var x => exact x.elim
  | func g ts => simp [SafeNormalProgram.func_mem_herbrandUniverse_iff, hu]

-- With no ground terms, a nullary fact still has its instance from the empty assignment.
private theorem nullProg_ground : nullProg.ground = {fact (nullAtom Empty)} := by
  have hv (x : nullFact.variables) : False := by
    simpa [NormalRule.mem_variables_iff, nullFact, nullAtom, fact] using x.property
  have hi (σ : nullFact.variables → sig.Term Empty) :
      nullFact.groundInstance σ = fact (nullAtom Empty) := by
    have hσ : σ = (fun _ : ℕ ↦ (c : sig.Term Empty)) ∘ Subtype.val :=
      funext fun x ↦ (hv x).elim
    rw [hσ]
    simpa [nullFact, fact, nullAtom, subst_elim0] using nullFact.groundInstance_of_total (fun _ ↦ c)
  ext r
  rw [SafeNormalProgram.mem_ground_iff]
  constructor
  · rintro ⟨s, hs, σ, rfl⟩
    have he : s = nullFact := by simpa [nullProg] using hs
    subst s
    exact hi _
  · intro hr
    have he : r = fact (nullAtom Empty) := by simpa using hr
    subst r
    exact ⟨nullFact, by simp [nullProg], fun x ↦ (hv x).elim, hi _⟩

private theorem nullProg_answerSet_iff (I : Set (Atom Empty)) :
    nullProg.IsAnswerSet I ↔ I = {nullAtom Empty} := by
  rw [SafeNormalProgram.isAnswerSet_iff, nullProg_ground, ← groundIsAnswerSet_iff]
  exact fact_answerSet_iff _ _

example : nullProg.IsConsistent ∧ nullProg.IsFrugal ∧ nullProg.IsNonProliferous := by
  have hI := (nullProg_answerSet_iff {nullAtom Empty}).mpr rfl
  have h := nullProg.finiteness_iff_of_answerSets (S := {{nullAtom Empty}}) nullProg_answerSet_iff
  refine ⟨hI.isConsistent, h.1.mpr ?_, h.2.mpr ?_⟩
  · intro I hI
    have he : I = {nullAtom Empty} := hI
    rw [he]
    exact Set.finite_singleton _
  · exact (Set.finite_singleton _).subset Set.inter_subset_left

end

end Cslib.LogicProgramming
