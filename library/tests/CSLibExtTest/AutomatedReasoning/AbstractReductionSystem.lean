/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.AutomatedReasoning.AbstractReductionSystem

/-!
# Tests for abstract reduction systems

`CSLibExtTest.AutomatedReasoning.AbstractReductionSystem.down` reduces natural numbers to
smaller numbers; `CSLibExtTest.AutomatedReasoning.AbstractReductionSystem.up` reduces them to
larger numbers.
The examples apply
`MathlibExt.Logic.AbstractReductionSystemWanted.abstract_reduction_system_characterizations`
to exact steps, both directions of symmetric closure, equivalence closure and its
minimality, reducibility, normal forms, termination and normalization.

## References

* U. Waldmann, *Automated Reasoning*, winter semester 2019/20, Section 1.2, p. 3,
  https://rg1-teaching.mpi-inf.mpg.de/autrea-ws19/script.pdf.
-/

namespace CSLibExtTest.AutomatedReasoning.AbstractReductionSystem

open Relation MathlibExt.Logic.AbstractReductionSystemWanted

private abbrev down (a b : ℕ) : Prop := b < a

private abbrev up (a b : ℕ) : Prop := a < b

example : RelatesInSteps down 3 3 0 ∧ ¬ RelatesInSteps down 3 2 0 ∧
    RelatesInSteps down 3 1 2 ∧ ¬ RelatesInSteps down 3 3 1 ∧
    TransGen down 3 1 ∧ ¬ TransGen down 0 0 ∧
    ReflTransGen down 3 1 ∧ ReflTransGen down 3 3 := by
  obtain ⟨hz, hs, ht, hr, _⟩ := abstract_reduction_system_characterizations ℕ down
  have hsteps : RelatesInSteps down 3 1 2 :=
    (hs 1 3 1).mpr ⟨2, by decide, .single (by decide)⟩
  refine ⟨(hz 3 3).mpr rfl, (hz 3 2).not.mpr (by decide), hsteps,
    (hs 0 3 3).not.mpr ?_, (ht 3 1).mpr ⟨2, by decide, hsteps⟩, ?_,
    (hr 3 1).mpr (.inl ((ht 3 1).mpr ⟨2, by decide, hsteps⟩)),
    (hr 3 3).mpr (.inr rfl)⟩
  · simp [Comp, down, RelatesInSteps.zero_iff]
  · intro h
    obtain ⟨n, hn, hsteps⟩ := (ht 0 0).mp h
    cases n with
    | zero => exact (Nat.lt_irrefl 0 hn).elim
    | succ n =>
      obtain ⟨c, hc, _⟩ := (hs n 0 0).mp hsteps
      exact Nat.not_lt_zero c hc

example : Function.swap down 1 2 ∧ ¬ Function.swap down 2 1 ∧
    SymmGen down 2 1 ∧ SymmGen down 1 2 ∧ EqvGen down 1 3 ∧
    Equivalence (EqvGen down) := by
  obtain ⟨_, _, _, _, hi, hs, he, ⟨hequiv, _⟩, _⟩ :=
    abstract_reduction_system_characterizations ℕ down
  have h12 : SymmGen down 1 2 := (hs 1 2).mpr (.inr ((hi 1 2).mpr (by decide)))
  have h23 : SymmGen down 2 3 := (hs 2 3).mpr (.inr ((hi 2 3).mpr (by decide)))
  exact ⟨(hi 1 2).mpr (by decide), (hi 2 1).not.mpr (by decide),
    (hs 2 1).mpr (.inl (by decide)), h12,
    (he 1 3).mpr ((ReflTransGen.single h12).tail h23), hequiv⟩

example (s : ℕ → ℕ → Prop) (hs : Equivalence s)
    (hedge : ∀ a b : ℕ, b < a → s a b) : s 1 3 := by
  obtain ⟨_, _, _, _, _, hsymm, heqv, ⟨_, hminimal⟩, _⟩ :=
    abstract_reduction_system_characterizations ℕ down
  apply hminimal s hs hedge 1 3
  apply (heqv 1 3).mpr
  exact (ReflTransGen.single ((hsymm 1 2).mpr (.inr (by decide)))).tail
    ((hsymm 2 3).mpr (.inr (by decide)))

example : Reducible down 3 ∧ ¬ Reducible down 0 ∧ Normal down 0 ∧
    ¬ Normal down 3 ∧ (ReflTransGen down 3 0 ∧ Normal down 0) ∧
    ¬ (ReflTransGen down 3 1 ∧ Normal down 1) ∧
    (¬ ∃ f : ℕ → ℕ, ∀ n : ℕ, down (f n) (f (n + 1))) ∧ Normalizing down := by
  obtain ⟨_, _, _, _, _, _, _, _, hred, hnorm, hform, hterm, hnormalize⟩ :=
    abstract_reduction_system_characterizations ℕ down
  have hred3 : Reducible down 3 := (hred 3).mpr ⟨2, by decide⟩
  have hred0 : ¬ Reducible down 0 := (hred 0).not.mpr (by simp [down])
  refine ⟨hred3, hred0, (hnorm 0).mpr hred0, (hnorm 3).not.mpr ?_,
    (hform 3 0).mpr ⟨⟨2, .head 3 1 0 1 (by decide) (.single (by decide))⟩,
      fun d => Nat.not_lt_zero d⟩, ?_, ?_, ?_⟩
  · exact not_not.mpr hred3
  · intro h
    exact ((hform 3 1).mp h).2 0 (by decide)
  · exact hterm.mp Nat.lt_wfRel.wf
  · apply hnormalize.mpr
    intro b
    cases b with
    | zero => exact ⟨0, .refl, (hnorm 0).mpr hred0⟩
    | succ b => exact ⟨0, .single (Nat.zero_lt_succ b), (hnorm 0).mpr hred0⟩

example : ¬ Terminating up ∧ ¬ Normalizing up := by
  obtain ⟨_, _, _, _, _, _, _, _, hred, hnorm, _, hterm, hnormalize⟩ :=
    abstract_reduction_system_characterizations ℕ up
  constructor
  · intro h
    exact hterm.mp h ⟨id, fun n => Nat.lt_succ_self n⟩
  · intro h
    obtain ⟨c, _, hc⟩ := hnormalize.mp h 0
    exact (hnorm c).mp hc ((hred c).mpr ⟨c + 1, Nat.lt_succ_self c⟩)

end CSLibExtTest.AutomatedReasoning.AbstractReductionSystem
