/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.OperationalSemantics
public import Mathlib.ModelTheory.Syntax

/-!
# Stateful SOS specifications

A symbol and a trigger determine the premises and the source of the conclusion.
The rule table supplies the output state and an optional target term. Its variable type
records exactly which arguments and continuations are available for substitution.
-/

@[expose] public section

set_option autoImplicit false

open FirstOrder

namespace Cslib.Languages.StatefulSOS

variable {L : Language} {S : Type*} {n : ℕ}

/-- The variables `xⱼ` and `yⱼ` for `j ≥ 1` have index `j - 1` in the left and right copies.

Source: S. Goncharov, S. Milius, L. Schröder, S. Tsampas and H. Urbat,
[*Stateful Structural Operational Semantics*](https://doi.org/10.4230/LIPIcs.FSCD.2022.30),
FSCD 2022, LIPIcs 228, article 30, §2 (signatures and terms, p. 30:4), Definitions 3.1–3.3
(rules and specifications), Remark 3.8(1) and Definition 4.3 (substitution and transitions)
(not read; unverified) -/
abbrev Var := ℕ ⊕ ℕ

/-- A program is a closed term over the function symbols of `L`.

Source: S. Goncharov, S. Milius, L. Schröder, S. Tsampas and H. Urbat,
[*Stateful Structural Operational Semantics*](https://doi.org/10.4230/LIPIcs.FSCD.2022.30),
FSCD 2022, LIPIcs 228, article 30, §2 (signatures and terms, p. 30:4), Definitions 3.1–3.3
(rules and specifications), Remark 3.8(1) and Definition 4.3 (substitution and transitions)
(not read; unverified) -/
abbrev Program (L : Language) := L.Term Empty

/-- A literal gives an input state and term, an output state, and either a continuation
term or `none` for a stop.

Source: S. Goncharov, S. Milius, L. Schröder, S. Tsampas and H. Urbat,
[*Stateful Structural Operational Semantics*](https://doi.org/10.4230/LIPIcs.FSCD.2022.30),
FSCD 2022, LIPIcs 228, article 30, §2 (signatures and terms, p. 30:4), Definitions 3.1–3.3
(rules and specifications), Remark 3.8(1) and Definition 4.3 (substitution and transitions)
(not read; unverified) -/
abbrev Literal (L : Language) (S : Type*) := S × L.Term Var × S × Option (L.Term Var)

/-- A trigger records the input state and, in argument order, each output state and
a flag that is true for a continuing premise.

Source: S. Goncharov, S. Milius, L. Schröder, S. Tsampas and H. Urbat,
[*Stateful Structural Operational Semantics*](https://doi.org/10.4230/LIPIcs.FSCD.2022.30),
FSCD 2022, LIPIcs 228, article 30, §2 (signatures and terms, p. 30:4), Definitions 3.1–3.3
(rules and specifications), Remark 3.8(1) and Definition 4.3 (substitution and transitions)
(not read; unverified) -/
abbrev Trigger (S : Type*) (n : ℕ) := S × (Fin n → S × Bool)

/-- The conclusion may use every argument and just the continuations present in the trigger.

Source: S. Goncharov, S. Milius, L. Schröder, S. Tsampas and H. Urbat,
[*Stateful Structural Operational Semantics*](https://doi.org/10.4230/LIPIcs.FSCD.2022.30),
FSCD 2022, LIPIcs 228, article 30, §2 (signatures and terms, p. 30:4), Definitions 3.1–3.3
(rules and specifications), Remark 3.8(1) and Definition 4.3 (substitution and transitions)
(not read; unverified) -/
abbrev Trigger.Variable (t : Trigger S n) := Fin n ⊕ {i : Fin n // (t.2 i).2 = true}

/-- The premise at position `i` starts at the shared state with the corresponding `x`.
It produces the corresponding `y` precisely when the flag is true.

Source: S. Goncharov, S. Milius, L. Schröder, S. Tsampas and H. Urbat,
[*Stateful Structural Operational Semantics*](https://doi.org/10.4230/LIPIcs.FSCD.2022.30),
FSCD 2022, LIPIcs 228, article 30, §2 (signatures and terms, p. 30:4), Definitions 3.1–3.3
(rules and specifications), Remark 3.8(1) and Definition 4.3 (substitution and transitions)
(not read; unverified) -/
def Trigger.premise (L : Language) (t : Trigger S n) (i : Fin n) : Literal L S :=
  (t.1, .var (.inl i.val), (t.2 i).1, if (t.2 i).2 then some (.var (.inr i.val)) else none)

/-- For fixed symbol and trigger, a rule chooses the conclusion's output state and
an optional target term over the permitted variables.

Source: S. Goncharov, S. Milius, L. Schröder, S. Tsampas and H. Urbat,
[*Stateful Structural Operational Semantics*](https://doi.org/10.4230/LIPIcs.FSCD.2022.30),
FSCD 2022, LIPIcs 228, article 30, §2 (signatures and terms, p. 30:4), Definitions 3.1–3.3
(rules and specifications), Remark 3.8(1) and Definition 4.3 (substitution and transitions)
(not read; unverified) -/
abbrev Rule (L : Language) (t : Trigger S n) := S × Option (L.Term t.Variable)

/-- A stateful SOS specification gives one rule for every symbol and trigger of matching
arity, including triggers that no programs realize. Countability restricts the state space
as in the definition, although the table itself needs no enumeration.

Source: S. Goncharov, S. Milius, L. Schröder, S. Tsampas and H. Urbat,
[*Stateful Structural Operational Semantics*](https://doi.org/10.4230/LIPIcs.FSCD.2022.30),
FSCD 2022, LIPIcs 228, article 30, §2 (signatures and terms, p. 30:4), Definitions 3.1–3.3
(rules and specifications), Remark 3.8(1) and Definition 4.3 (substitution and transitions)
(not read; unverified) -/
structure Specification (L : Language) (S : Type*) [_states : Countable S] where
  /-- The complete rule table, with an empty family of premises for constants. -/
  rule : ∀ {n : ℕ}, L.Functions n → (t : Trigger S n) → Rule L t

/-- Project each child's result to its output state and continuation flag.

Source: S. Goncharov, S. Milius, L. Schröder, S. Tsampas and H. Urbat,
[*Stateful Structural Operational Semantics*](https://doi.org/10.4230/LIPIcs.FSCD.2022.30),
FSCD 2022, LIPIcs 228, article 30, §2 (signatures and terms, p. 30:4), Definitions 3.1–3.3
(rules and specifications), Remark 3.8(1) and Definition 4.3 (substitution and transitions)
(not read; unverified) -/
def triggerOfResults (s : S) (v : Fin n → S × Option (Program L)) : Trigger S n :=
  (s, fun i ↦ ((v i).1, (v i).2.isSome))

namespace Specification

variable [Countable S] (P : Specification L S)

/-- The conclusion starts from the trigger's input state and the symbol applied to the
argument variables. Its optional target uses the same variable names as the premises.

Source: S. Goncharov, S. Milius, L. Schröder, S. Tsampas and H. Urbat,
[*Stateful Structural Operational Semantics*](https://doi.org/10.4230/LIPIcs.FSCD.2022.30),
FSCD 2022, LIPIcs 228, article 30, §2 (signatures and terms, p. 30:4), Definitions 3.1–3.3
(rules and specifications), Remark 3.8(1) and Definition 4.3 (substitution and transitions)
(not read; unverified) -/
def conclusion (f : L.Functions n) (t : Trigger S n) : Literal L S :=
  let r := P.rule f t
  (t.1, .func f (fun i ↦ .var (.inl i.val)), r.1,
    r.2.map fun q ↦ q.relabel (Sum.elim (fun i ↦ .inl i.val) (fun i ↦ .inr i.val.val)))

/-- Keep the selected rule's state and substitute the arguments and their available
continuations simultaneously into its target, if any.

Source: S. Goncharov, S. Milius, L. Schröder, S. Tsampas and H. Urbat,
[*Stateful Structural Operational Semantics*](https://doi.org/10.4230/LIPIcs.FSCD.2022.30),
FSCD 2022, LIPIcs 228, article 30, §2 (signatures and terms, p. 30:4), Definitions 3.1–3.3
(rules and specifications), Remark 3.8(1) and Definition 4.3 (substitution and transitions)
(not read; unverified) -/
def applyRule (f : L.Functions n) (s : S) (p : Fin n → Program L)
    (v : Fin n → S × Option (Program L)) : S × Option (Program L) :=
  let t := triggerOfResults s v
  let r := P.rule f t
  let σ : t.Variable → Program L := Sum.elim p (fun i ↦ (v i.val).2.get i.property)
  (r.1, r.2.map fun q ↦ q.subst σ)

/-- One step of a closed program. Each argument steps from the original state `s`.
The resulting trigger selects the rule for the outermost symbol.

Source: S. Goncharov, S. Milius, L. Schröder, S. Tsampas and H. Urbat,
[*Stateful Structural Operational Semantics*](https://doi.org/10.4230/LIPIcs.FSCD.2022.30),
FSCD 2022, LIPIcs 228, article 30, §2 (signatures and terms, p. 30:4), Definitions 3.1–3.3
(rules and specifications), Remark 3.8(1) and Definition 4.3 (substitution and transitions)
(not read; unverified) -/
def step (s : S) : Program L → S × Option (Program L)
  | .var x => nomatch x
  | .func f p => P.applyRule f s p (fun i ↦ step s (p i))

/-- A constant takes a step with no child results. -/
theorem step_constant (s : S) (f : L.Functions 0) (p : Fin 0 → Program L) :
    P.step s (.func f p) = P.applyRule f s p Fin.elim0 := by
  rw [step]
  congr 1
  funext i
  exact i.elim0

/-- The program stops on this step exactly when the selected rule stops, the
`Option.map_eq_none_iff` criterion for the substituted target. -/
theorem step_stops_iff (s : S) (f : L.Functions n) (p : Fin n → Program L) :
    (P.step s (.func f p)).2 = none ↔
      (P.rule f (triggerOfResults s (fun i ↦ P.step s (p i)))).2 = none := by
  rw [step]
  exact Option.map_eq_none_iff

/-- The operational semantics has a final configuration for each output state with
no remaining program. A running configuration has the transition computed by `step`. -/
def opSem : OperationalSemantics.OpSem (S × Option (Program L)) Unit where
  lts := ⟨fun x _ y ↦ ∃ p, x.2 = some p ∧ P.step x.1 p = y⟩
  Final x := x.2 = none
  final_terminal := by
    rintro x hx _ _ ⟨p, hp, _⟩
    cases hx.symm.trans hp

/-- Forgetting the unit label gives exactly the one-step function's graph. -/
theorem opSem_step_iff (s : S) (p : Program L) (y : S × Option (Program L)) :
    P.opSem.Step (s, some p) y ↔ P.step s p = y := by
  constructor
  · rintro ⟨_, q, h, hq⟩
    obtain rfl := Option.some.inj h
    exact hq
  · exact fun h ↦ ⟨(), p, rfl, h⟩

end Specification

end Cslib.Languages.StatefulSOS
