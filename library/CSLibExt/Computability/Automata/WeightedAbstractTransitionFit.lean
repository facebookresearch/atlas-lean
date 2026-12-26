/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.DFA
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic

/-! # Weighted transition fit on a fixed partition of states -/

@[expose] public section
namespace AbstractStep
open Finset

/-- **The cell mass is the weight of observed transitions having all three specified labels.**
Fix finite concrete states and a map to abstract states. For a source class, letter and
successor class, sum the nonnegative integer weights of precisely the matching concrete
transitions. Zero weight means no observation at that state and letter.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.2, deterministic transition tables, pp. 23–25,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text defines
deterministic transitions. Defined here. -/
def cell {Q A C : Type*} [Fintype Q] [DecidableEq C] (M : DFA A Q) (label : Q → C)
    (w : Q → A → Nat) (c : C) (a : A) (d : C) :=
  ∑ q, if label q=c ∧ label (M.step q a)=d then w q a else 0

/-- **Local successor majorities give the maximum transition agreement and the exact-fit test.**
Concrete states and letters are finite. The abstract label type is finite and nonempty;
some labels may be unused. A table predicts one successor class per class-letter pair.
Its score is the
weight of all concrete transitions where this prediction is right. The maximum is the
sum of the strongest successor masses. It equals the total weight exactly when any two
positive observations with the same source class and letter agree on the successor class.
This concerns a fixed labelling, not the language of a minimized automaton.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§2.2, deterministic transition tables, pp. 23–25,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The text defines
deterministic transitions. Proved here. -/
theorem fit {Q A C : Type*} [Fintype Q] [Fintype A] [Fintype C] [DecidableEq C] [Nonempty C]
    (M : DFA A Q) (label : Q → C) (w : Q → A → Nat) :
    let score := fun f : C → A → C => ∑ a, ∑ q,
      if f (label q) a=label (M.step q a) then w q a else 0
    let peak := ∑ a, ∑ c, univ.sup (cell M label w c a)
    IsGreatest (Set.range score) peak ∧
      (peak=(∑ a, ∑ q, w q a) ↔ ∀ a q r, 0<w q a → 0<w r a → label q=label r →
        label (M.step q a)=label (M.step r a)) := by
  classical
  intro score peak
  have splitScore (f : C → A → C) : score f=∑ a, ∑ c, cell M label w c a (f c a) := by
    dsimp [score,cell]; apply sum_congr rfl; intro a _; rw [sum_comm]
    apply sum_congr rfl; intro q _
    symm; rw [sum_eq_single (label q)] <;> simp_all [eq_comm]
  choose opt _ optEq using fun c a =>
    exists_mem_eq_sup (univ : Finset C) univ_nonempty (cell M label w c a)
  have att : score opt=peak := by rw [splitScore]; simp [peak,optEq]
  have bound (f : C → A → C) : score f≤peak := by
    rw [splitScore]; exact sum_le_sum (fun a _ => sum_le_sum (fun c _ => le_sup (mem_univ (f c a))))
  have gap (f : C → A → C) : score f+(∑ a, ∑ q,
      if f (label q) a=label (M.step q a) then 0 else w q a)=∑ a, ∑ q, w q a := by
    dsimp [score]; rw [←sum_add_distrib]; apply sum_congr rfl; intro a _
    rw [←sum_add_distrib]; apply sum_congr rfl; intro q _; split <;> simp_all
  refine ⟨⟨⟨opt,att⟩,fun _ ⟨f,e⟩ => e ▸ bound f⟩,?_⟩; constructor
  · intro full; have zero : (∑ a, ∑ q,
        if opt (label q) a=label (M.step q a) then 0 else w q a)=0 := by have := gap opt; omega
    simp only [sum_eq_zero_iff,mem_univ,true_implies,ite_eq_left_iff] at zero
    intro a q r hq hr same
    have ok (s : Q) (pos : 0<w s a) : opt (label s) a=label (M.step s a) := by
      by_contra no; have := zero a s; simp [no] at this; omega
    rw [←ok q hq,←ok r hr,same]
  · intro consistent
    let f (c : C) (a : A) := if h : ∃ q, label q=c ∧ 0<w q a then
      label (M.step h.choose a) else Classical.choice ‹Nonempty C›
    have ok (q : Q) (a : A) (pos : 0<w q a) : f (label q) a=label (M.step q a) := by
      have ex : ∃ r, label r=label q ∧ 0<w r a := ⟨q,rfl,pos⟩
      simp only [f,dite_eq_left ex]; exact consistent a _ _ ex.choose_spec.2 pos ex.choose_spec.1
    have full : score f=∑ a, ∑ q, w q a := by
      apply sum_congr rfl; intro a _; apply sum_congr rfl; intro q _
      by_cases p : 0<w q a
      · simp [ok q a p]
      · have e : w q a=0 := by omega
        simp [e]
    have h := gap opt; have := bound f; omega

end AbstractStep
