/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Computability.Automata.EpsilonNA.Basic
public import Mathlib.Data.Finset.Option
import Lean.Elab.Tactic.Omega
import Mathlib.Data.List.ReduceOption

/-!
# One-counter automata and one-counter nets

The control and alphabet are finite; configurations have an unbounded natural counter.
We use CSLib's ε-automata for runs and exact-configuration acceptance. A fresh
silent drain converts final-state acceptance into exact-configuration acceptance
without introducing any zero tests.

## References

* Wojciech Czerwiński and Sławomir Lasota, *Regular separability of one counter automata*,
  Logical Methods in Computer Science 15(2):20 (2019), §2, pp. 20:4–20:5.
  https://doi.org/10.23638/LMCS-15(2:20)2019
-/

@[expose] public section

namespace Cslib.Decidability

open Automata

/-- **One-counter automaton.** Over a finite alphabet `A` and a finite control `Q`, an OCA
has designated initial and final configurations in `Q × ℕ`, a finite table of signed
integer updates and a finite table of zero tests. In both tables `none` is ε and `some a`
is the input letter `a`. From counter `n`, an update by `z` is enabled exactly when
`n + z ≥ 0` and leaves counter `n + z`. A zero test is enabled only at zero and leaves
it unchanged. Runs erase ε labels and accept only at the exact final configuration.

Source: Czerwiński and Lasota, *Regular separability of one counter automata*, §2, p. 20:4. -/
structure OneCounterAutomaton (A Q : Type*) [Finite A] [Finite Q] where
  /-- Initial control state and counter. -/
  initial : Q × ℕ
  /-- Final control state and exact final counter. -/
  final : Q × ℕ
  /-- Finite table of source, label, target and signed update. -/
  updates : Finset (Q × Option A × Q × ℤ)
  /-- Finite table of source, label and target for counter-zero steps. -/
  zeroTests : Finset (Q × Option A × Q)

namespace OneCounterAutomaton

variable {A Q : Type*} [Finite A] [Finite Q] (M : OneCounterAutomaton A Q)

/-- **Configuration automaton.** The states of this ε-automaton are configurations (not
just control states). The transitions are exactly the permitted signed updates and zero tests.
Both the initial and accepting state sets are singletons, given by `M.initial` and `M.final`. -/
def toEpsilonNA : εNA.FinAcc (Q × ℕ) A where
  Tr c a d := (c.1, a, d.1, (d.2 : ℤ) - c.2) ∈ M.updates ∨
    (c.1, a, d.1) ∈ M.zeroTests ∧ c.2 = 0 ∧ d.2 = 0
  start := {M.initial}
  accept := {M.final}

/-- **One-counter net.** A one-counter automaton with an empty zero-test table is a net,
i.e. a one-dimensional vector addition system with states. Its signed updates still
cannot make the counter negative, and acceptance still checks the final counter exactly.

Source: Czerwiński and Lasota, *Regular separability of one counter automata*, §2, p. 20:4. -/
def IsNet : Prop := M.zeroTests = ∅

/-- **Enabled steps.** An update from `(q, n)` to `(r, m)` must be listed and have
`m = n + z` as integers; since `m` is natural this also enforces the nonnegativity guard.
Alternatively, a listed zero test can go from `(q, 0)` to `(r, 0)`. -/
theorem tr_iff {q r : Q} {a : Option A} {n m : ℕ} :
    M.toEpsilonNA.Tr (q, n) a (r, m) ↔
      (∃ z : ℤ, (q, a, r, z) ∈ M.updates ∧ (m : ℤ) = (n : ℤ) + z) ∨
        (q, a, r) ∈ M.zeroTests ∧ n = 0 ∧ m = 0 := by
  change (_ ∨ _) ↔ (_ ∨ _)
  refine or_congr ?_ Iff.rfl
  constructor
  · intro h
    exact ⟨_, h, by omega⟩
  · rintro ⟨z, hz, he⟩
    rwa [show (m : ℤ) - n = z by omega]

/-- **Exact-configuration acceptance.** A word is accepted iff a finite run from
`M.initial` to `M.final` reads it after erasing ε labels. The empty run is allowed. -/
theorem mem_language_iff {w : List A} :
    w ∈ Acceptor.language M.toEpsilonNA ↔
      ∃ as : List (Option A), as.reduceOption = w ∧ M.toEpsilonNA.MTr M.initial as M.final := by
  rw [εNA.FinAcc.mem_language_iff]
  simp [toEpsilonNA]

/- The zero-test table is empty exactly for nets. -/
theorem isNet_iff : M.IsNet ↔ M.zeroTests = ∅ := Iff.rfl

open Classical in
/-- **A fresh silent drain.** Keep the old transitions on states `some q`. Add a silent
zero update from each designated final control state into `none`, and a silent decrement
by one at `none`. The new exact final configuration is `(none, 0)`. -/
noncomputable def withFinalStates (F : Finset Q) : OneCounterAutomaton A (Option Q) where
  initial := (some M.initial.1, M.initial.2)
  final := (none, 0)
  updates := (M.updates.image fun (q, a, r, z) => (some q, a, some r, z)) ∪
    (F.image fun q => (some q, none, none, 0)) ∪ {(none, none, none, -1)}
  zeroTests := M.zeroTests.image fun (q, a, r) => (some q, a, some r)

private theorem lift_tr_iff (F : Finset Q) {q r : Q} {a : Option A} {n m : ℕ} :
    (M.withFinalStates F).toEpsilonNA.Tr (some q, n) a (some r, m) ↔
      M.toEpsilonNA.Tr (q, n) a (r, m) := by
  classical
  simp [toEpsilonNA, withFinalStates, Finset.mem_image, Prod.mk.injEq, eq_comm (b := q),
    eq_comm (b := r), eq_comm (b := a), eq_comm (b := (m : ℤ) - n)]

private theorem enter_drain_iff (F : Finset Q) {q : Q} {a : Option A} {n m : ℕ} :
    (M.withFinalStates F).toEpsilonNA.Tr (some q, n) a (none, m) ↔
      q ∈ F ∧ a = none ∧ m = n := by
  classical
  simp [toEpsilonNA, withFinalStates, Finset.mem_image, Prod.mk.injEq, eq_comm (b := q),
    eq_comm (a := (none : Option A)), eq_comm (a := (0 : ℤ)), and_left_comm, sub_eq_zero]

private theorem drain_tr_iff (F : Finset Q) {a : Option A} {n : ℕ} {d : Option Q × ℕ} :
    (M.withFinalStates F).toEpsilonNA.Tr (none, n) a d ↔
      a = none ∧ d.1 = none ∧ n = d.2 + 1 := by
  classical
  rcases d with ⟨r, m⟩
  simp [toEpsilonNA, withFinalStates, Finset.mem_image, Prod.mk.injEq]
  omega

private theorem drain_traces (F : Finset Q) {c d : Option Q × ℕ} {as : List (Option A)}
    (h : (M.withFinalStates F).toEpsilonNA.MTr c as d) (hc : c.1 = none) :
    as.reduceOption = [] := by
  induction h with
  | refl => rfl
  | @stepL c a c' as d hstep _ ih =>
    rcases c with ⟨q, n⟩
    change q = none at hc
    subst q
    obtain ⟨rfl, hc', -⟩ := (M.drain_tr_iff F).mp hstep
    simpa using ih hc'

private theorem drain_run (F : Finset Q) (n : ℕ) :
    (M.withFinalStates F).toEpsilonNA.MTr (none, n) (List.replicate n none) (none, 0) := by
  induction n with
  | zero => exact .refl
  | succ n ih => exact .stepL ((M.drain_tr_iff F).mpr ⟨rfl, rfl, rfl⟩) ih

private theorem lift_run (F : Finset Q) {c d : Q × ℕ} {as : List (Option A)}
    (h : M.toEpsilonNA.MTr c as d) :
    (M.withFinalStates F).toEpsilonNA.MTr (some c.1, c.2) as (some d.1, d.2) := by
  induction h with
  | refl => exact .refl
  | stepL hstep _ ih =>
    exact .stepL ((M.lift_tr_iff F).mpr hstep) ih

private theorem run_of_drained (F : Finset Q) {as : List (Option A)} {q : Q} {n : ℕ}
    (h : (M.withFinalStates F).toEpsilonNA.MTr (some q, n) as (none, 0)) :
    ∃ r ∈ F, ∃ m bs, bs.reduceOption = as.reduceOption ∧
      M.toEpsilonNA.MTr (q, n) bs (r, m) := by
  induction as generalizing q n with
  | nil => simp at h
  | cons a as ih =>
    obtain ⟨⟨r, m⟩, htr, hr⟩ := LTS.MTr.cons_iff.mp h
    cases r with
    | none =>
      obtain ⟨hf, rfl, rfl⟩ := (M.enter_drain_iff F).mp htr
      have he := M.drain_traces F hr rfl
      exact ⟨q, hf, m, [], he.symm, .refl⟩
    | some r =>
      obtain ⟨t, hf, k, bs, he, hb⟩ := ih hr
      refine ⟨t, hf, k, a :: bs, ?_, .stepL ((M.lift_tr_iff F).mp htr) hb⟩
      cases a <;> simp [he]

/-- **Simulation of final-state acceptance.** The fresh-drain machine accepts exactly those
words accepted by runs of `M` ending in a state in `F`, regardless of the old counter.
This also works for no final states (`F = ∅`). The simulation adds no zero tests.

Source: Czerwiński and Lasota, *Regular separability of one counter automata*, §2,
“Other modes of acceptance,” p. 20:5. -/
theorem mem_language_withFinalStates_iff (F : Finset Q) {w : List A} :
    w ∈ Acceptor.language (M.withFinalStates F).toEpsilonNA ↔
      ∃ r ∈ F, ∃ n as, as.reduceOption = w ∧ M.toEpsilonNA.MTr M.initial as (r, n) := by
  rw [mem_language_iff]
  constructor
  · rintro ⟨as, rfl, h⟩
    exact M.run_of_drained F h
  · rintro ⟨r, hr, n, as, rfl, h⟩
    have he : (List.replicate n (none : Option A)).reduceOption = [] := by simp
    refine ⟨as ++ none :: List.replicate n none, ?_, ?_⟩
    · rw [List.reduceOption_append]
      change as.reduceOption ++ (List.replicate n (none : Option A)).reduceOption = as.reduceOption
      rw [he, List.append_nil]
    · exact LTS.MTr.comp _ (M.lift_run F h) <|
        .stepL ((M.enter_drain_iff F).mpr ⟨hr, rfl, rfl⟩) (M.drain_run F n)

/-- **The fresh drain preserves the net condition.** Every zero test in the enlarged
machine is the image of an old zero test, so the enlarged machine is a net exactly when
`M` is. -/
theorem withFinalStates_isNet_iff (F : Finset Q) :
    (M.withFinalStates F).IsNet ↔ M.IsNet := by
  classical
  simp [IsNet, withFinalStates]

end OneCounterAutomaton
end Cslib.Decidability
