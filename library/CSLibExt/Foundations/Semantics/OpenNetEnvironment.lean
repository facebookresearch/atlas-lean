/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Foundations.Semantics.PlaceTransitionNet
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Logic.Equiv.Sum

/-!
# Labeled environment of an open net

A fresh transition at each interface place exchanges one token with its buffer.
Original transitions keep their arcs under the place renaming and are invisible.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib

open PlaceTransitionNet

/-- The three parts of the place partition of an open net.

Source: Richard Müller, Christian Stahl and Walter Vogler, "Undecidability of accordance
for open systems with unbounded message queues", Information Processing Letters 114(12),
663–669 (2014), doi:10.1016/j.ipl.2014.07.010; September 8, 2013 preprint, Section 2,
Definition 5, p. 2 (input hypotheses from Definition 3) (not read; unverified) -/
inductive OpenPlaceTransitionNet.PlaceKind
  | internal
  | input
  | output
  deriving DecidableEq

/-- Decoding the constructor index recovers the place kind. -/
add_decl_doc OpenPlaceTransitionNet.PlaceKind.ofNat_ctorIdx

/-- A finite ordinary marked net with a set of final markings. Inputs have no incoming
arcs and outputs have no outgoing arcs. Both parts of the interface are empty together
or nonempty together, and carry no tokens initially or in any final marking.

Source: Richard Müller, Christian Stahl and Walter Vogler, "Undecidability of accordance
for open systems with unbounded message queues", Information Processing Letters 114(12),
663–669 (2014), doi:10.1016/j.ipl.2014.07.010; September 8, 2013 preprint, Section 2,
Definition 5, p. 2 (input hypotheses from Definition 3) (not read; unverified) -/
structure OpenPlaceTransitionNet (P T : Type*) [Fintype P] [Fintype T] where
  /-- The underlying marked net, including the initial marking. -/
  net : MarkedPlaceTransitionNet P T
  /-- Every present arc has unit weight. -/
  ordinary : net.toPlaceTransitionNet.IsOrdinary
  /-- Each place belongs to exactly one part. -/
  kind : P → OpenPlaceTransitionNet.PlaceKind
  /-- The designated final markings. -/
  finals : Set (Marking P)
  /-- No original transition produces tokens at an input. -/
  noIncoming : ∀ p, kind p = .input → ∀ t, net.output t p = 0
  /-- No original transition consumes tokens at an output. -/
  noOutgoing : ∀ p, kind p = .output → ∀ t, net.input p t = 0
  /-- The interface is initially empty of tokens. -/
  initial_zero : ∀ p, kind p ≠ .internal → net.initial p = 0
  /-- Every final marking is empty on the interface. -/
  final_zero : ∀ m ∈ finals, ∀ p, kind p ≠ .internal → m p = 0
  /-- An input exists exactly when an output exists. -/
  paired : (∃ p, kind p = .input) ↔ ∃ p, kind p = .output

namespace OpenPlaceTransitionNet

variable {P T : Type*} [Fintype P] [Fintype T] (N : OpenPlaceTransitionNet P T)

/-- An interface place is either an input or an output.

Source: Richard Müller, Christian Stahl and Walter Vogler, "Undecidability of accordance
for open systems with unbounded message queues", Information Processing Letters 114(12),
663–669 (2014), doi:10.1016/j.ipl.2014.07.010; September 8, 2013 preprint, Section 2,
Definition 5, p. 2 (input hypotheses from Definition 3) (not read; unverified) -/
abbrev Port := {p : P // N.kind p ≠ .internal}

/-- The environment has the internal places and a separate buffer for each port.

Source: Richard Müller, Christian Stahl and Walter Vogler, "Undecidability of accordance
for open systems with unbounded message queues", Information Processing Letters 114(12),
663–669 (2014), doi:10.1016/j.ipl.2014.07.010; September 8, 2013 preprint, Section 2,
Definition 5, p. 2 (input hypotheses from Definition 3) (not read; unverified) -/
abbrev Place := {p : P // N.kind p = .internal} ⊕ N.Port

/-- The right summand gives each port its own transition, distinct from all old ones.

Source: Richard Müller, Christian Stahl and Walter Vogler, "Undecidability of accordance
for open systems with unbounded message queues", Information Processing Letters 114(12),
663–669 (2014), doi:10.1016/j.ipl.2014.07.010; September 8, 2013 preprint, Section 2,
Definition 5, p. 2 (input hypotheses from Definition 3) (not read; unverified) -/
abbrev Transition := T ⊕ N.Port

/-- The place renaming sends each internal place to the left summand and each port to
its buffer in the right summand.

Source: Richard Müller, Christian Stahl and Walter Vogler, "Undecidability of accordance
for open systems with unbounded message queues", Information Processing Letters 114(12),
663–669 (2014), doi:10.1016/j.ipl.2014.07.010; September 8, 2013 preprint, Section 2,
Definition 5, p. 2 (input hypotheses from Definition 3) (not read; unverified) -/
def rename : P ≃ N.Place := (Equiv.sumCompl (fun p ↦ N.kind p = .internal)).symm

/-- Transport a marking by keeping the token count at each renamed place.

Source: Richard Müller, Christian Stahl and Walter Vogler, "Undecidability of accordance
for open systems with unbounded message queues", Information Processing Letters 114(12),
663–669 (2014), doi:10.1016/j.ipl.2014.07.010; September 8, 2013 preprint, Section 2,
Definition 5, p. 2 (input hypotheses from Definition 3) (not read; unverified) -/
def renameMarking (m : Marking P) : Marking N.Place := m ∘ N.rename.symm

/-- Data for a labeled net on the environment's places and transitions.

Source: Richard Müller, Christian Stahl and Walter Vogler, "Undecidability of accordance
for open systems with unbounded message queues", Information Processing Letters 114(12),
663–669 (2014), doi:10.1016/j.ipl.2014.07.010; September 8, 2013 preprint, Section 2,
Definition 5, p. 2 (input hypotheses from Definition 3) (not read; unverified) -/
structure Environment where
  /-- Underlying marked net on the renamed places. -/
  net : MarkedPlaceTransitionNet N.Place N.Transition
  /-- Final markings on the renamed places. -/
  finals : Set (Marking N.Place)
  /-- A visible port name or the invisible label `none`. -/
  label : N.Transition → Option N.Port
  /-- The input alphabet. -/
  inputs : Set N.Port
  /-- The output alphabet. -/
  outputs : Set N.Port

/-- The labeled environment of an open net. Old transitions are invisible. Each input
transition deposits one token in its own buffer and each output transition takes one
from its own buffer. The visible alphabets consist of the input and output ports.

Source: Richard Müller, Christian Stahl and Walter Vogler, "Undecidability of accordance
for open systems with unbounded message queues", Information Processing Letters 114(12),
663–669 (2014), doi:10.1016/j.ipl.2014.07.010; September 8, 2013 preprint, Section 2,
Definition 5, p. 2 (input hypotheses from Definition 3) (not read; unverified) -/
noncomputable def env : N.Environment := by
  classical
  exact {
    net := {
      nonempty := N.net.nonempty.map (Sum.map N.rename Sum.inl)
      initial := N.renameMarking N.net.initial
      input := fun p e ↦ match e with
        | .inl t => N.net.input (N.rename.symm p) t
        | .inr q => if p = .inr q ∧ N.kind q.val = .output then 1 else 0
      output := fun e p ↦ match e with
        | .inl t => N.net.output t (N.rename.symm p)
        | .inr q => if p = .inr q ∧ N.kind q.val = .input then 1 else 0 }
    finals := N.renameMarking '' N.finals
    label := Sum.getRight?
    inputs := {q | N.kind q.val = .input}
    outputs := {q | N.kind q.val = .output} }

/-- Transporting both markings preserves and reflects a firing of an original transition.
This is `Equiv.forall_congr_left` for the enabling and token update conditions. -/
theorem env_tr_iff (m m' : Marking P) (t : T) :
    N.env.net.toLTS.Tr (N.renameMarking m) (.inl t) (N.renameMarking m') ↔
      N.net.toLTS.Tr m t m' := by
  simp only [toLTS, Enabled]
  symm
  apply and_congr <;> exact N.rename.forall_congr_left

/-- Both arc weights at an old transition agree with the original weights. -/
theorem old_weights (p : P) (t : T) :
    N.env.net.input (N.rename p) (.inl t) = N.net.input p t ∧
    N.env.net.output (.inl t) (N.rename p) = N.net.output t p := by
  simp [env]

open scoped Classical in
/-- A fresh transition has one incident unit arc at its buffer and no arc elsewhere. -/
theorem single_incident (q : N.Port) (p : N.Place) :
    N.env.net.input p (.inr q) + N.env.net.output (.inr q) p =
      if p = .inr q then 1 else 0 := by
  have h := q.property
  cases k : N.kind q.val <;> simp [env, k] at h ⊢

/-- All arcs of the environment have unit weight. -/
theorem env_ordinary : N.env.net.toPlaceTransitionNet.IsOrdinary := by
  rintro (p | (t | q)) (r | (u | w)) h <;> try exact (Nat.lt_irrefl 0 h).elim
  · exact N.ordinary (.inl (N.rename.symm p)) (.inr u) h
  · simp only [postset, Set.mem_ofPred_eq, weight, env] at h ⊢
    split <;> simp_all
  · exact N.ordinary (.inr t) (.inl (N.rename.symm r)) h
  · simp only [postset, Set.mem_ofPred_eq, weight, env] at h ⊢
    split <;> simp_all

end OpenPlaceTransitionNet

end Cslib
