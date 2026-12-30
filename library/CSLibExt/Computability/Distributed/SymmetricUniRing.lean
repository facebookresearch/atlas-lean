/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.TokenRing
public import Cslib.Foundations.Semantics.LTS.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Symmetric unidirectional ring protocols

Every process uses the same action table at every ring size. A transition is labelled by
the one process that moves. Thus `LTS.UnlabelledTr` describes an interleaving step,
`LTS.IsTerminal` describes deadlock, and `LTS.Deterministic` concerns a fixed choice of
process. Several processes can be enabled in the same state.
-/

@[expose] public section

namespace Cslib.Distributed

/-- A symmetric unidirectional ring protocol has a fixed positive number `m` of values
and one action table, independent of the ring size and the process index. The `NeZero`
assumption restricts the template to nonempty value domains, as the model requires.

Source: [Ali Ebnenasir, *Verification and Synthesis of Symmetric Uni-Rings for Leads-To
Properties* (FMCAD 2019, §I, p. 78 and §II, pp. 79–80)][ebnenasir2019unirings]
(not read; unverified).

Source: [Ali Ebnenasir, *Verification and Synthesis of Symmetric Uni-Rings for Leads-To
Properties* (arXiv v1, §2, pp. 3–4)][ebnenasir2019uniringsv1] (not read; unverified). -/
structure SymmetricUniRing (m : ℕ) [_hm : NeZero m] where
  /-- Triples of predecessor value, current value and new value. -/
  table : Set (Fin m × Fin m × Fin m)

namespace SymmetricUniRing

/-- A state assigns values from `0` through `m - 1` to the processes of a ring of
size `n + 2`. This includes the two-process ring and excludes singleton rings.
The `NeZero` assumption keeps the value domain nonempty as required by the protocol.

Source: [Ali Ebnenasir, *Verification and Synthesis of Symmetric Uni-Rings for Leads-To
Properties* (FMCAD 2019, §I, p. 78 and §II, pp. 79–80)][ebnenasir2019unirings]
(not read; unverified).

Source: [Ali Ebnenasir, *Verification and Synthesis of Symmetric Uni-Rings for Leads-To
Properties* (arXiv v1, §2, pp. 3–4)][ebnenasir2019uniringsv1] (not read; unverified). -/
abbrev State (m n : ℕ) [_hm : NeZero m] := Fin (n + 2) → Fin m

variable {m n : ℕ} [NeZero m] (P : SymmetricUniRing m)

/-- An action is enabled when it occurs in the table and matches the cyclic predecessor
and the process itself, in that order. With two processes the predecessor is the other one.

Source: [Ali Ebnenasir, *Verification and Synthesis of Symmetric Uni-Rings for Leads-To
Properties* (FMCAD 2019, §I, p. 78 and §II, pp. 79–80)][ebnenasir2019unirings]
(not read; unverified).

Source: [Ali Ebnenasir, *Verification and Synthesis of Symmetric Uni-Rings for Leads-To
Properties* (arXiv v1, §2, pp. 3–4)][ebnenasir2019uniringsv1] (not read; unverified). -/
def Enabled (x : State m n) (i : Fin (n + 2)) (a b c : Fin m) : Prop :=
  (a, b, c) ∈ P.table ∧ x (i - 1) = a ∧ x i = b

/-- The transition labelled by process `i` chooses an output for its current input pair,
writes that value at `i` and leaves every other coordinate unchanged.

Source: [Ali Ebnenasir, *Verification and Synthesis of Symmetric Uni-Rings for Leads-To
Properties* (FMCAD 2019, §I, p. 78 and §II, pp. 79–80)][ebnenasir2019unirings]
(not read; unverified).

Source: [Ali Ebnenasir, *Verification and Synthesis of Symmetric Uni-Rings for Leads-To
Properties* (arXiv v1, §2, pp. 3–4)][ebnenasir2019uniringsv1] (not read; unverified). -/
def lts (n : ℕ) : LTS (State m n) (Fin (n + 2)) where
  Tr x i y := ∃ c, (x (i - 1), x i, c) ∈ P.table ∧ y = Function.update x i c

/-- Each input pair allows at most one output. The table need not supply an output for
every pair.

Source: [Ali Ebnenasir, *Verification and Synthesis of Symmetric Uni-Rings for Leads-To
Properties* (FMCAD 2019, §I, p. 78 and §II, pp. 79–80)][ebnenasir2019unirings]
(not read; unverified).

Source: [Ali Ebnenasir, *Verification and Synthesis of Symmetric Uni-Rings for Leads-To
Properties* (arXiv v1, §2, pp. 3–4)][ebnenasir2019uniringsv1] (not read; unverified). -/
def IsDeterministic : Prop :=
  ∀ a b, {c | (a, b, c) ∈ P.table}.Subsingleton

/-- For every table entry `(a, b, c)`, no output is available
for the resulting pair `(a, c)` with the same predecessor value `a`.

Source: [Ali Ebnenasir, *Verification and Synthesis of Symmetric Uni-Rings for Leads-To
Properties* (FMCAD 2019, §I, p. 78 and §II, pp. 79–80)][ebnenasir2019unirings]
(not read; unverified).

Source: [Ali Ebnenasir, *Verification and Synthesis of Symmetric Uni-Rings for Leads-To
Properties* (arXiv v1, §2, pp. 3–4)][ebnenasir2019uniringsv1] (not read; unverified). -/
def IsSelfDisabling : Prop :=
  ∀ a b c, (a, b, c) ∈ P.table → ∀ d, (a, c, d) ∉ P.table

/-- One step selects a single process and an enabled action there. Only its output is
written, even when the output equals the old value. -/
theorem unlabelledTr_iff (x y : State m n) :
    (P.lts n).UnlabelledTr x y ↔
      ∃ i a b c, P.Enabled x i a b c ∧ y = Function.update x i c := by
  constructor
  · rintro ⟨i, c, h, rfl⟩
    exact ⟨i, _, _, c, ⟨h, rfl, rfl⟩, rfl⟩
  · rintro ⟨i, a, b, c, ⟨h, rfl, rfl⟩, rfl⟩
    exact ⟨i, c, h, rfl⟩

/-- A state is a deadlock exactly when no process has an enabled action. -/
theorem isTerminal_iff (x : State m n) :
    (P.lts n).IsTerminal x ↔ ¬ ∃ i a b c, P.Enabled x i a b c := by
  constructor
  · rintro ht ⟨i, a, b, c, h, rfl, rfl⟩
    exact ht i _ ⟨c, h, rfl⟩
  · rintro h i y ⟨c, ht, _⟩
    exact h ⟨i, _, _, c, ht, rfl, rfl⟩

/-- At any ring size `n + 2`, determinism of the table is equivalent to uniqueness
of the resulting state for each fixed choice of process and starting state. -/
theorem isDeterministic_iff (n : ℕ) :
    P.IsDeterministic ↔ (P.lts n).Deterministic := by
  constructor
  · intro h
    constructor
    rintro x i y z ⟨c, hc, rfl⟩ ⟨d, hd, rfl⟩
    rw [h _ _ hc hd]
  · intro h a b c hc d hd
    let x : State m n := Function.update (fun _ => a) 1 b
    have hx : x (1 - 1) = a := by simp [x]
    have hx' : x 1 = b := Function.update_self ..
    have tr (v) (hv : (a, b, v) ∈ P.table) :
        (P.lts n).Tr x 1 (Function.update x 1 v) :=
      ⟨v, by rwa [hx, hx'], rfl⟩
    have he := h.deterministic x 1 _ _ (tr c hc) (tr d hd)
    simpa only [Function.update_self] using congrFun he 1

/-- At any ring size `n + 2`, a table is self-disabling exactly when no two consecutive
transitions can be made by the same process. -/
theorem isSelfDisabling_iff (n : ℕ) :
    P.IsSelfDisabling ↔
      ∀ x i y z, (P.lts n).Tr x i y → ¬ (P.lts n).Tr y i z := by
  constructor
  · rintro h x i y z ⟨c, hc, rfl⟩ ⟨d, hd, _⟩
    have hne : i - 1 ≠ i := fun e => one_ne_zero (sub_eq_self.mp e)
    rw [Function.update_of_ne hne, Function.update_self] at hd
    exact h _ _ _ hc d hd
  · intro h a b c hc d hd
    let x : State m n := Function.update (fun _ => a) 1 b
    let y := Function.update x 1 c
    apply h x 1 y (Function.update y 1 d)
    · exact ⟨c, by simpa [x] using hc, rfl⟩
    · exact ⟨d, by simpa [y, x] using hd, rfl⟩

/-- Dijkstra's `TokenRing.Step` on at least two sites with a positive number of values
uses two different tables in this transition model. Site zero increments on equality,
and each other site copies its predecessor on inequality. -/
theorem tokenRing_step_iff {k : ℕ} (x y : State (k + 1) n) :
    TokenRing.Step (n := n + 1) (K := k + 1) x y ↔
      ∃ i : ZMod (n + 1 + 1), (lts (m := k + 1)
        ⟨{t | if i = 0 then t.2.1 = t.1 ∧ t.2.2 = t.2.1 + 1
              else t.2.1 ≠ t.1 ∧ t.2.2 = t.1}⟩ n).Tr x i y := by
  unfold TokenRing.Step
  apply exists_congr
  intro i
  by_cases hi : i = 0
  · subst i
    simp only [TokenRing.privileged, TokenRing.moveVal, lts, Set.mem_ofPred_eq, ↓reduceIte,
      and_assoc, exists_and_left, exists_eq_left]
    rw [← zero_sub (1 : ZMod (n + 1 + 1))]
    rfl
  · simp [TokenRing.privileged, TokenRing.moveVal, lts, hi, and_assoc]
    rfl

end SymmetricUniRing

end Cslib.Distributed
