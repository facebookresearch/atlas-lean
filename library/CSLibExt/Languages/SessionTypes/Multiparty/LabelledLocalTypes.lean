/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.SessionTypes.Multiparty.RecursiveTypes
public import Mathlib.Data.Set.Insert

/-!
# Local types for labelled multiparty messages

A choice assigns a payload and a continuation to every label it offers. Either can contain
recursion variables referring to an enclosing binder. `LabelledLocalType.WellFormed` checks
the whole type. On recursive actions with one label and a basic payload these checks agree
with the corresponding checks on `RecType`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SessionTypes

mutual
/-- The local type of one role, with peers in `P`, basic value types in `B` and labels in
`L`. Termination is `end`. A binder `mu` binds de Bruijn index zero in its body, with larger
indices referring to successively more distant binders. Open terms are allowed as subterms.

In an internal choice (`send = true`) the role selects a label and sends its message to
`peer`. In an external choice (`send = false`) it receives the message from `peer`.
Indexing by the nonempty set of labels ensures distinct labels within a choice, with
one payload type and one continuation per label. The set may be infinite.

Source: [N. Yoshida and P. Hou, *Less is More Revisited: Association with Global Multiparty
Session Types* (The Practice of Formal Methods, Part II, LNCS 14781,
2024)][yoshida2024less] (not read; unverified).

Source: [N. Yoshida and P. Hou, *Less is More Revisited: Association with Global Multiparty
Session Types* (arXiv:2402.16741v3, §3.1, Figure 4 and the discussion of basic and local types,
pp. 6–7, and Appendix A, opening paragraph and §A.1, Lemma 1,
p. 24)][yoshida2024lessv3] (not read; unverified). -/
inductive LabelledLocalType (P B L : Type) where
  | end
  | var (index : ℕ)
  | mu (body : LabelledLocalType P B L)
  | choice (send : Bool) (peer : P) (labels : Set L) (nonempty : labels.Nonempty)
      (payload : labels → LabelledLocalType.Payload P B L) (next : labels → LabelledLocalType P B L)

/-- A labelled message carries a basic value type or a local session type. The latter
shares the enclosing recursion binders with the continuation.

Source: [N. Yoshida and P. Hou, *Less is More Revisited: Association with Global Multiparty
Session Types* (The Practice of Formal Methods, Part II, LNCS 14781,
2024)][yoshida2024less] (not read; unverified).

Source: [N. Yoshida and P. Hou, *Less is More Revisited: Association with Global Multiparty
Session Types* (arXiv:2402.16741v3, §3.1, Figure 4 and the discussion of basic and local types,
pp. 6–7, and Appendix A, opening paragraph and §A.1, Lemma 1,
p. 24)][yoshida2024lessv3] (not read; unverified). -/
inductive LabelledLocalType.Payload (P B L : Type) where
  | basic (sort : B)
  | session (type : LabelledLocalType P B L)
end

namespace LabelledLocalType

variable {P B L : Type}

mutual
/-- Every variable in a local type is bound given `d` enclosing recursion binders.
Each choice checks both the payload and the continuation of every branch. -/
def ClosedAt : ℕ → LabelledLocalType P B L → Prop
  | _, .end => True
  | d, .var i => i < d
  | d, .mu t => ClosedAt (d + 1) t
  | d, .choice _ _ _ _ u t => ∀ i, Payload.ClosedAt d (u i) ∧ ClosedAt d (t i)

/-- A basic payload is closed at any depth. A session payload uses the surrounding depth. -/
def Payload.ClosedAt : ℕ → Payload P B L → Prop
  | _, .basic _ => True
  | d, .session t => LabelledLocalType.ClosedAt d t
end

mutual
/-- Every bound occurrence has a choice strictly between it and its own binder.
The argument counts the enclosing binders entered since the last choice. Free occurrences
pass this check at initial count zero and are excluded separately by `ClosedAt`. -/
def GuardedAt : ℕ → LabelledLocalType P B L → Prop
  | _, .end => True
  | d, .var i => d ≤ i
  | d, .mu t => GuardedAt (d + 1) t
  | _, .choice _ _ _ _ u t => ∀ i, Payload.GuardedAt 0 (u i) ∧ GuardedAt 0 (t i)

/-- A basic payload has no recursion variables. A session payload uses the guard count
passed to it, which is zero immediately under either kind of choice. -/
def Payload.GuardedAt : ℕ → Payload P B L → Prop
  | _, .basic _ => True
  | d, .session t => LabelledLocalType.GuardedAt d t
end

/-- A complete local type must be closed and guarded. Every recursion variable is bound
and separated from its binder by an internal or external choice, including occurrences
in session payloads. These conditions apply at the root, allowing open subterms.

Source: [N. Yoshida and P. Hou, *Less is More Revisited: Association with Global Multiparty
Session Types* (The Practice of Formal Methods, Part II, LNCS 14781,
2024)][yoshida2024less] (not read; unverified).

Source: [N. Yoshida and P. Hou, *Less is More Revisited: Association with Global Multiparty
Session Types* (arXiv:2402.16741v3, §3.1, Figure 4 and the discussion of basic and local types,
pp. 6–7, and Appendix A, opening paragraph and §A.1, Lemma 1,
p. 24)][yoshida2024lessv3] (not read; unverified). -/
def WellFormed (t : LabelledLocalType P B L) : Prop :=
  t.ClosedAt 0 ∧ t.GuardedAt 0

/-- Interpret a recursive sequence of labelled actions as singleton choices. Each action
specifies the direction, peer, label and basic payload. The empty choice-head type excludes
additional branching in the input. -/
def ofActions : RecType (Bool × P × L × B) Empty L → LabelledLocalType P B L
  | .end => .end
  | .var i => .var i
  | .mu t => .mu (ofActions t)
  | .act (send, p, label, b) t =>
    .choice send p {label} (Set.singleton_nonempty label) (fun _ => .basic b) (fun _ => ofActions t)
  | .choice e _ => nomatch e

/-- At any initial binder depth, interpreting actions as singleton choices preserves
and reflects `RecType.closedAt`. -/
theorem closedAt_ofActions_iff : ∀ (t : RecType (Bool × P × L × B) Empty L) (d : ℕ),
    (ofActions t).ClosedAt d ↔ t.closedAt d = true
  | .end, _ => by simp [ofActions, ClosedAt, RecType.closedAt]
  | .var i, _ => by simp [ofActions, ClosedAt, RecType.closedAt]
  | .mu t, d => by
    rw [ofActions, ClosedAt, RecType.closedAt, closedAt_ofActions_iff t (d + 1)]
  | .act (send, p, label, b) t, d => by
    simp [ofActions, ClosedAt, RecType.closedAt, Payload.ClosedAt, closedAt_ofActions_iff t d]
  | .choice e _, _ => nomatch e

/-- At any initial count of binders since the last prefix, interpreting actions as
singleton choices preserves and reflects `RecType.guardedAt`. -/
theorem guardedAt_ofActions_iff : ∀ (t : RecType (Bool × P × L × B) Empty L) (d : ℕ),
    (ofActions t).GuardedAt d ↔ t.guardedAt d = true
  | .end, _ => by simp [ofActions, GuardedAt, RecType.guardedAt]
  | .var i, _ => by simp [ofActions, GuardedAt, RecType.guardedAt]
  | .mu t, d => by
    rw [ofActions, GuardedAt, RecType.guardedAt, guardedAt_ofActions_iff t (d + 1)]
  | .act (send, p, label, b) t, _ => by
    simp [ofActions, GuardedAt, RecType.guardedAt, Payload.GuardedAt, guardedAt_ofActions_iff t 0]
  | .choice e _, _ => nomatch e

/-- A sequence of recursive actions yields a well-formed local type exactly when it
satisfies both `RecType.Closed` and `RecType.Guarded`. -/
theorem wellFormed_ofActions_iff (t : RecType (Bool × P × L × B) Empty L) :
    (ofActions t).WellFormed ↔ t.Closed ∧ t.Guarded :=
  and_congr (closedAt_ofActions_iff t 0) (guardedAt_ofActions_iff t 0)

end LabelledLocalType

end Cslib.SessionTypes
