/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Computability.Machines.AndBranchingCounterMachine
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Tests for and-branching counter machines

Checks of `Cslib.AndBranchingCounterMachine`, through its public equations and characterizations
with an ordinary import:

* there is no machine with no registers;
* the source state of a fork is its first state;
* each instruction has the form $\mathtt{C} \le \mathtt{u}$ with $\mathtt{C}$ a configuration and
  $\mathtt{u}$ an instantaneous description;
* the one-step relation of an instruction is the smallest relation containing
  $(\mathtt{C}, \mathtt{u})$ that is closed under products and joins;
* the computation relation is the smallest preorder containing the instructions that is
  compatible with products and joins;
* with the fork $q_0 \le q_1 \vee q_1$, the state $q_0$ is accepted through the final
  instantaneous description $q_1 \vee q_1$, with computation length $1$;
* in a machine without instructions, the computation length from $q_0$ to $q_1$ is $\infty$;
* with the decrement $q_0 \mathtt{r}_1 \le q_1$, the configuration $q_0 \mathtt{r}_1$ is accepted;
* a machine without instructions accepts no non-final state.
-/

open Cslib Cslib.AndBranchingCounterMachine MvPolynomial

/-- There is no and-branching counter machine with no registers. -/
example {Q : Type*} [Finite Q] : IsEmpty (AndBranchingCounterMachine Q 0) :=
  ⟨fun M => Nat.lt_irrefl 0 M.registers_pos⟩

/-- The source state of the fork $q_0 \le q_1 \vee q_1$ is $q_0$. -/
example : (Instr.fork 0 1 1 : Instr (Fin 2) 1).source = 0 := by simp

/-- Each instruction has the form $\mathtt{C} \le \mathtt{u}$ with $\mathtt{C}$ a configuration and
$\mathtt{u}$ an instantaneous description. -/
example {Q : Type*} {k : ℕ} (p : Instr Q k) :
    p.lhs ∈ configurations Q k ∧ p.rhs ∈ instantaneousDescriptions Q k := by
  have hsingle : ∀ i : Fin k,
      (∏ j, (X (Sum.inr j) : Term Q k) ^ (Pi.single i 1 : Fin k → ℕ) j) = X (Sum.inr i) := by
    intro i
    simp [Pi.single_apply, pow_ite]
  cases p with
  | inc q q' i =>
    refine ⟨mem_configurations.2 ⟨q, 0, by simp [config_def]⟩,
      mem_instantaneousDescriptions.2 ⟨{(q', Pi.single i 1)}, by simp, ?_⟩⟩
    simp [config_def, hsingle]
  | dec q i q' =>
    refine ⟨mem_configurations.2 ⟨q, Pi.single i 1, by simp [config_def, hsingle]⟩,
      mem_instantaneousDescriptions.2 ⟨{(q', 0)}, by simp, ?_⟩⟩
    simp [config_def]
  | fork q q' q'' =>
    refine ⟨mem_configurations.2 ⟨q, 0, by simp [config_def]⟩,
      mem_instantaneousDescriptions.2 ⟨{(q', 0), (q'', 0)}, by simp, ?_⟩⟩
    simp [config_def]

/-- The one-step relation of an instruction $\mathtt{C} \le \mathtt{u}$ is the smallest relation
containing $(\mathtt{C}, \mathtt{u})$ that is closed under products and joins. -/
example {Q : Type*} {k : ℕ} (p : Instr Q k) :
    p.Step p.lhs p.rhs ∧
    (∀ v w y : Term Q k, p.Step v w → p.Step (v * y) (w * y)) ∧
    (∀ v w s : Term Q k, p.Step v w → p.Step (v + s) (w + s)) ∧
    ∀ R : Term Q k → Term Q k → Prop, R p.lhs p.rhs →
      (∀ v w y, R v w → R (v * y) (w * y)) → (∀ v w s, R v w → R (v + s) (w + s)) →
      ∀ v w, p.Step v w → R v w := by
  refine ⟨Instr.step_iff.2 ⟨1, 0, by simp, by simp⟩, ?_, ?_, ?_⟩
  · intro v w y h
    obtain ⟨x, t, rfl, rfl⟩ := Instr.step_iff.1 h
    exact Instr.step_iff.2 ⟨x * y, t * y, by ring, by ring⟩
  · intro v w s h
    obtain ⟨x, t, rfl, rfl⟩ := Instr.step_iff.1 h
    exact Instr.step_iff.2 ⟨x, t + s, by ring, by ring⟩
  · intro R h0 hmul hadd v w h
    obtain ⟨x, t, rfl, rfl⟩ := Instr.step_iff.1 h
    exact hadd _ _ t (hmul _ _ x h0)

/-- The computation relation is the smallest preorder containing the instructions that is
compatible with products and joins. -/
example {Q : Type*} [Finite Q] {k : ℕ} (M : AndBranchingCounterMachine Q k) :
    (∀ v, M.Computes v v) ∧ (∀ u v w, M.Computes u v → M.Computes v w → M.Computes u w) ∧
    (∀ v w y, M.Computes v w → M.Computes (v * y) (w * y)) ∧
    (∀ v w s, M.Computes v w → M.Computes (v + s) (w + s)) ∧
    (∀ p ∈ M.instructions, M.Computes p.lhs p.rhs) ∧
    ∀ R : Term Q k → Term Q k → Prop, (∀ v, R v v) → (∀ u v w, R u v → R v w → R u w) →
      (∀ v w y, R v w → R (v * y) (w * y)) → (∀ v w s, R v w → R (v + s) (w + s)) →
      (∀ p ∈ M.instructions, R p.lhs p.rhs) → ∀ v w, M.Computes v w → R v w := by
  simp only [computes_iff, Instr.step_iff]
  refine ⟨fun v => Relation.ReflTransGen.refl, fun u v w h₁ h₂ => h₁.trans h₂, ?_, ?_, ?_, ?_⟩
  · intro v w y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      obtain ⟨p, hp, x, t, rfl, rfl⟩ := hstep
      exact ih.tail ⟨p, hp, x * y, t * y, by ring, by ring⟩
  · intro v w s h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih =>
      obtain ⟨p, hp, x, t, rfl, rfl⟩ := hstep
      exact ih.tail ⟨p, hp, x, t + s, by ring, by ring⟩
  · intro p hp
    exact Relation.ReflTransGen.single ⟨p, hp, 1, 0, by simp, by simp⟩
  · intro R hrefl htrans hmul hadd hP v w h
    induction h with
    | refl => exact hrefl _
    | tail _ hstep ih =>
      obtain ⟨p, hp, x, t, rfl, rfl⟩ := hstep
      exact htrans _ _ _ ih (hadd _ _ t (hmul _ _ x (hP p hp)))

/-- With the single fork $q_0 \le q_1 \vee q_1$ and final state $q_1$, the state $q_0$ is accepted
through the final instantaneous description $q_1 \vee q_1$, and the computation length of
$q_0 \le_{\mathtt{M}} q_1 \vee q_1$ is $1$. -/
example :
    let M : AndBranchingCounterMachine (Fin 2) 1 :=
      ⟨1, {.fork 0 1 1}, by simp, Nat.one_pos⟩
    (X (Sum.inl 0) : Term (Fin 2) 1) ∈ M.accepted ∧
      M.computationLength (X (Sum.inl 0)) (2 • config 1 0) = 1 := by
  intro M
  have hstep : (Instr.fork 0 1 1 : Instr (Fin 2) 1).Step (X (Sum.inl 0)) (2 • config 1 0) :=
    Instr.step_iff.2 ⟨1, 0, by simp, by simp [config_def, two_smul]⟩
  have hmem : (Instr.fork 0 1 1 : Instr (Fin 2) 1) ∈ M.instructions := Finset.mem_singleton_self _
  have hne : (X (Sum.inl 0) : Term (Fin 2) 1) ≠ 2 • config 1 0 := by
    intro h
    have := congrArg (eval fun v => if v = Sum.inl 0 then 1 else 0) h
    simp [config_def] at this
  refine ⟨(mem_accepted M).2 ⟨2 • config 1 0, (mem_finalIDs M).2 ⟨2, by norm_num, rfl⟩,
    (computes_iff M).2 (Relation.ReflTransGen.single ⟨_, hmem, hstep⟩)⟩, ?_⟩
  have h1 : M.ComputesIn 1 (X (Sum.inl 0)) (2 • config 1 0) :=
    (computesIn_iff M).2 ⟨![X (Sum.inl 0), 2 • config 1 0], rfl, rfl, fun j => by
      fin_cases j
      exact ⟨_, hmem, hstep⟩⟩
  have h0 : ¬ M.ComputesIn 0 (X (Sum.inl 0)) (2 • config 1 0) := by
    intro h
    obtain ⟨f, hf0, hf1, -⟩ := (computesIn_iff M).1 h
    exact hne (hf0.symm.trans hf1)
  rw [computationLength_def]
  apply le_antisymm
  · exact_mod_cast iInf₂_le (κ := fun n : ℕ => M.ComputesIn n (X (Sum.inl 0)) (2 • config 1 0))
      (f := fun n _ => (n : ℕ∞)) 1 h1
  · refine le_iInf₂ fun n hn => ?_
    have hn0 : n ≠ 0 := by
      rintro rfl
      exact h0 hn
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn0

/-- In a machine without instructions, there is no computation from $q_0$ to $q_1$, so the
computation length from $q_0$ to $q_1$ is $\infty$. -/
example :
    let M : AndBranchingCounterMachine (Fin 2) 1 := ⟨1, ∅, by simp, Nat.one_pos⟩
    M.computationLength (X (Sum.inl 0)) (X (Sum.inl 1)) = ⊤ := by
  intro M
  have hnone : ∀ n, ¬ M.ComputesIn n (X (Sum.inl 0)) (X (Sum.inl 1)) := by
    intro n h
    obtain ⟨f, hf0, hf1, hstep⟩ := (computesIn_iff M).1 h
    rcases n with _ | n
    · have h01 : (X (Sum.inl 0) : Term (Fin 2) 1) = X (Sum.inl 1) := hf0.symm.trans hf1
      have := congrArg (eval fun v => if v = Sum.inl 0 then 1 else 0) h01
      simp at this
    · obtain ⟨p, hp, -⟩ := hstep 0
      simp [M] at hp
  simp [computationLength_def, hnone]

/-- With the single decrement $q_0 \mathtt{r}_1 \le q_1$ and final state $q_1$, the configuration
$q_0 \mathtt{r}_1$ is accepted. -/
example :
    let M : AndBranchingCounterMachine (Fin 2) 1 :=
      ⟨1, {.dec 0 0 1}, by simp, Nat.one_pos⟩
    config 0 (fun _ => 1) ∈ M.accepted := by
  intro M
  refine (mem_accepted M).2 ⟨1 • config 1 0, (mem_finalIDs M).2 ⟨1, le_rfl, rfl⟩,
    (computes_iff M).2 (Relation.ReflTransGen.single
      ⟨.dec 0 0 1, Finset.mem_singleton_self _, Instr.step_iff.2 ⟨1, 0, ?_, ?_⟩⟩)⟩
  · simp [config_def]
  · simp [config_def]

/-- A machine without instructions accepts no state other than the final one. -/
example (q : Fin 2) (hq : q ≠ 1) :
    let M : AndBranchingCounterMachine (Fin 2) 1 := ⟨1, ∅, by simp, Nat.one_pos⟩
    (X (Sum.inl q) : Term (Fin 2) 1) ∉ M.accepted := by
  intro M
  have key : ∀ w, M.Computes (X (Sum.inl q)) w → (X (Sum.inl q) : Term (Fin 2) 1) = w := by
    intro w h
    rw [computes_iff] at h
    induction h with
    | refl => rfl
    | tail _ hstep _ =>
      obtain ⟨p, hp, -⟩ := hstep
      simp [M] at hp
  intro hacc
  obtain ⟨u, hu, h⟩ := (mem_accepted M).1 hacc
  obtain ⟨n, -, rfl⟩ := (mem_finalIDs M).1 hu
  have := congrArg (eval fun v => if v = Sum.inl q then 1 else 0) (key _ h)
  simp [M, config_def, Ne.symm hq] at this
