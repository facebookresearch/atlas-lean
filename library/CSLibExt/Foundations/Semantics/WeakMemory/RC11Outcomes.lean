/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.WeakMemory.RC11
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.WellFounded

/-! # Program outcomes under RC11 -/

@[expose] public section

namespace Cslib.Semantics.WeakMemory.RC11

variable {L V : Type*} [Finite L] [Finite V] {zero : V} {n : ℕ}

namespace Execution

variable (G : Execution L V zero n)

/-- Distinct events conflict when they access the same location and at least one writes. -/
def Conflicts (a b : Fin n) : Prop :=
  a ≠ b ∧ (G.lab a).SameLoc (G.lab b) ∧ ((G.lab a).isWrite ∨ (G.lab b).isWrite)

/-- A race is a conflict unordered in both directions by happens-before. -/
def Race (a b : Fin n) : Prop :=
  G.Conflicts a b ∧ ¬ G.hb a b ∧ ¬ G.hb b a

/-- The execution has a race involving at least one non-atomic access. -/
def Racy : Prop :=
  ∃ a b, G.Race a b ∧ ((G.lab a).mode = .na ∨ (G.lab b).mode = .na)

/-- At every location, the outcome gives the value of a write with no later write
in modification order. -/
def IsOutcome (O : L → V) : Prop :=
  ∀ x, ∃ a m, G.lab a = .write m x (O x) ∧ ∀ b, ¬ G.mo a b

/-- Every execution determines exactly one outcome, independently of consistency. -/
theorem existsUnique_isOutcome : ∃! O, G.IsOutcome O := by
  let instMoTrans : IsTrans (Fin n) (Function.swap G.mo) :=
    ⟨fun a b c h k => G.mo_trans c b a k h⟩
  let instMoIrrefl : Std.Irrefl (Function.swap G.mo) := ⟨G.mo_irrefl⟩
  have wf := Finite.wellFounded_of_trans_of_irrefl (Function.swap G.mo)
  have last (x : L) : ∃ v a m, G.lab a = .write m x v ∧ ∀ b, ¬ G.mo a b := by
    let writes := {a | ∃ m v, G.lab a = .write m x v}
    obtain ⟨a, ⟨m, v, ha⟩, max⟩ := wf.has_min writes ⟨G.init x, .na, zero, G.init_lab x⟩
    refine ⟨v, a, m, ha, fun b hab => max b ?_ hab⟩
    obtain ⟨_, hw, loc⟩ := G.mo_spec a b hab
    cases hb : G.lab b with
    | write k y w =>
      have eq : y = x := by simpa [Label.SameLoc, Label.access, ha, hb] using loc
      exact ⟨k, w, by rw [hb, eq]⟩
    | _ => simp [hb, Label.isWrite] at hw
  choose O hO using last
  refine ⟨O, hO, ?_⟩
  intro Q hQ
  funext x
  obtain ⟨a, m, ha, maxA⟩ := hQ x
  obtain ⟨b, k, hb, maxB⟩ := hO x
  have eq : a = b := by
    by_contra ne
    have ordered := G.mo_total a b (by simp [ha, Label.isWrite]) (by simp [hb, Label.isWrite])
      (by simp [ha, hb, Label.SameLoc, Label.access]) ne
    exact ordered.elim (maxA b) (maxB a)
  subst b
  exact (Label.write.inj (ha.symm.trans hb)).2.2

end Execution

namespace ProgramTraces

variable (P : ProgramTraces L V zero)

/-- A generated, RC11-consistent racy execution suffices for undefined behavior,
even when its trace is not full. -/
def HasUndefinedBehavior : Prop :=
  ∃ (k : ℕ) (G : Execution L V zero k), P.generated G.toTrace ∧ G.Consistent ∧ G.Racy

/-- An RC11 program outcome gives the values of the last writes in modification order
in some full, generated, consistent execution. Generation and fullness test the trace
before the choice of reads-from and modification order.

If any generated consistent execution has a race involving a non-atomic access, the program
has undefined behavior and every function from locations to values is an outcome.
The racy execution need not be full.

Source: O. Lahav, V. Vafeiadis, J. Kang, C.-K. Hur and D. Dreyer, "Repairing sequential
consistency in C/C++11", *Proceedings of the 38th ACM SIGPLAN Conference on Programming
Language Design and Implementation (PLDI 2017)*, 2017, <https://plv.mpi-sws.org/scfix/paper.pdf>,
Section 3.1 ("From programs to executions": the executions of a program and its full
executions), Section 3.3 ("Program outcomes"): Definitions 2, 3 and 4 (not read; unverified)
-/
def IsOutcome (O : L → V) : Prop :=
  (∃ (k : ℕ) (G : Execution L V zero k),
    P.generated G.toTrace ∧ P.full G.toTrace ∧ G.Consistent ∧ G.IsOutcome O) ∨
  P.HasUndefinedBehavior

/-- A consistent racy execution of the program permits every outcome function. -/
theorem isOutcome_of_racy {G : Execution L V zero n} (gen : P.generated G.toTrace)
    (hc : G.Consistent) (hr : G.Racy) (O : L → V) : P.IsOutcome O :=
  Or.inr ⟨n, G, gen, hc, hr⟩

end ProgramTraces

end Cslib.Semantics.WeakMemory.RC11
