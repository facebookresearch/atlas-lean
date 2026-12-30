/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.List.Nodup

/-!
# External writes in universal composability

In the universal composability (UC) framework, machine instances talk to each other by external
writes: requests to append a message to a communication tape of another instance. This module
records one step of a run at the level of these writes. A configuration (`Configuration`) lists
the instances of the run in the order of their creation, each named by its extended identity
(`ExtendedIdentity`), with the contents of its three communication tapes (`Tape`), and says which
instance is active and which one is the initial instance. An external write request
(`WriteRequest`) is issued by the active instance, its sender; it says whether the sender discloses
its extended identity, and names the tape, the message and how the recipient is addressed
(`Addressing`): by its full extended identity (forced) or by a predicate (non-forced).
`Configuration.externalWrite` carries out a request, `Configuration.controlledWrite` first lets a
control function change or forbid it, and `IsUCDisclosure` states the disclosure rule of the UC
security experiment.

The code of a machine is an element of an arbitrary type: the model keeps the instances, their
tape contents and the active instance, not the computation of the machines.

## References

* [D. Rausch, R. Küsters and C. Chevalier, *Embedding the UC Model into the IITM
  Model*][rausch2022embedding] (not read; unverified)
-/

@[expose] public section

namespace Cslib.Crypto.Framework.UCExternalWrites

/-- **Extended identity.** In a run of the UC framework, each copy of a machine is an instance,
and its extended identity is the pair of its code and its identifier. The identifier of the
environment is $0$, here `none`; the identifier of any other instance is a pair $(p, s)$ of a party
identifier $p \in P$ and a session identifier $s \in S$, here `some (p, s)`. Codes are elements of
a type $C$. Allowing codes of any type is introduced here; the intended codes are those of
probabilistic Turing machines.

Source: as defined on the repository page `uc-external-writes.md` in the folder
`uc-writes-sessions-and-compliance/` of
`graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/`
`secure-multiparty-computation/`, which credits [D. Rausch, R. Küsters and C. Chevalier,
*Embedding the UC Model into the IITM Model*][rausch2022embedding] (§2.1, pp. 5 to 7 of the
authors' Stuttgart copy (machines, external writes and the security experiment, including p. 7,
n. 5 on the adversary)) (not read; unverified). -/
structure ExtendedIdentity (C P S : Type*) where
  /-- The code the instance runs. -/
  code : C
  /-- The identifier: `none` for the environment, `some (p, s)` for party `p` and session `s`. -/
  id : Option (P × S)
  deriving DecidableEq

/-- **Communication tapes.** Each instance in a run of the UC framework has three communication
tapes that other instances can write to: the input tape, for calls; the subroutine output tape,
for replies; and the backdoor tape, for traffic with the adversary.

Source: as defined on the repository page `uc-external-writes.md` in the folder
`uc-writes-sessions-and-compliance/` of
`graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/`
`secure-multiparty-computation/`, which credits [D. Rausch, R. Küsters and C. Chevalier,
*Embedding the UC Model into the IITM Model*][rausch2022embedding] (§2.1, pp. 5 to 7 of the
authors' Stuttgart copy (machines, external writes and the security experiment, including p. 7,
n. 5 on the adversary)) (not read; unverified). -/
inductive Tape where
  /-- The input tape, written by calls. -/
  | input
  /-- The subroutine output tape, written by replies. -/
  | subroutineOutput
  /-- The backdoor tape, written in traffic with the adversary. -/
  | backdoor
  deriving DecidableEq

/-- **Forced and non-forced writes.** An external write addresses its recipient in one of two
ways. A forced write names the recipient's full extended identity. A non-forced write gives a
predicate on extended identities, here a Boolean-valued function.

Source: as defined on the repository page `uc-external-writes.md` in the folder
`uc-writes-sessions-and-compliance/` of
`graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/`
`secure-multiparty-computation/`, which credits [D. Rausch, R. Küsters and C. Chevalier,
*Embedding the UC Model into the IITM Model*][rausch2022embedding] (§2.1, pp. 5 to 7 of the
authors' Stuttgart copy (machines, external writes and the security experiment, including p. 7,
n. 5 on the adversary)) (not read; unverified). -/
inductive Addressing (C P S : Type*) where
  /-- A forced write, naming the recipient's full extended identity. -/
  | forced (recipient : ExtendedIdentity C P S)
  /-- A non-forced write, giving a predicate on extended identities. -/
  | nonForced (accepts : ExtendedIdentity C P S → Bool)

/-- **External write requests.** An external write request, issued by the active instance, its
sender, asks that a message $m \in M$ be appended to one of the three communication tapes of
another instance. It records whether the sender discloses its extended identity to the recipient,
as the sender specifies in its request, the tape, the message and how the recipient is
addressed.

Source: as defined on the repository page `uc-external-writes.md` in the folder
`uc-writes-sessions-and-compliance/` of
`graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/`
`secure-multiparty-computation/`, which credits [D. Rausch, R. Küsters and C. Chevalier,
*Embedding the UC Model into the IITM Model*][rausch2022embedding] (§2.1, pp. 5 to 7 of the
authors' Stuttgart copy (machines, external writes and the security experiment, including p. 7,
n. 5 on the adversary)) (not read; unverified). -/
structure WriteRequest (C P S M : Type*) where
  /-- Whether the sender discloses its extended identity. -/
  disclose : Bool
  /-- How the recipient is addressed. -/
  addressing : Addressing C P S
  /-- The tape of the recipient that the message is appended to. -/
  tape : Tape
  /-- The message. -/
  message : M

/-- **Configurations of a run.** A configuration of a run of the UC framework at the level of
external writes lists the instances that exist, by their extended identities, in the order in
which they were created, with no extended identity listed twice, since extended identities
distinguish instances uniquely. Each instance's tape holds the messages appended to it so far,
oldest first, each paired with the sender's extended identity when the sender disclosed it and
`none` otherwise; an extended identity that no instance has comes with empty tapes. Exactly one
instance is active, and one instance is the initial instance, the environment in the UC security
experiment. Allowing instances other than the environment to have identifier $0$ (`none`) is
introduced here; in the intended runs the environment alone has identifier $0$.

Source: as defined on the repository page `uc-external-writes.md` in the folder
`uc-writes-sessions-and-compliance/` of
`graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/`
`secure-multiparty-computation/`, which credits [D. Rausch, R. Küsters and C. Chevalier,
*Embedding the UC Model into the IITM Model*][rausch2022embedding] (§2.1, pp. 5 to 7 of the
authors' Stuttgart copy (machines, external writes and the security experiment, including p. 7,
n. 5 on the adversary)) (not read; unverified). -/
structure Configuration (C P S M : Type*) where
  /-- The instances, by their extended identities, in the order of their creation. -/
  instances : List (ExtendedIdentity C P S)
  /-- No extended identity is listed twice. -/
  nodup : instances.Nodup
  /-- The contents of each tape of each instance, oldest message first, with the sender's
  extended identity if it was disclosed. -/
  contents : ExtendedIdentity C P S → Tape → List (Option (ExtendedIdentity C P S) × M)
  /-- An extended identity that no instance has comes with empty tapes. -/
  contents_eq_nil : ∀ e ∉ instances, ∀ t, contents e t = []
  /-- The active instance. -/
  active : ExtendedIdentity C P S
  /-- The active instance is an instance of the run. -/
  active_mem : active ∈ instances
  /-- The initial instance, which receives control after a failed write. -/
  initial : ExtendedIdentity C P S
  /-- The initial instance is an instance of the run. -/
  initial_mem : initial ∈ instances

variable {C P S M : Type*} [DecidableEq C] [DecidableEq P] [DecidableEq S]

/-- **Delivering an external write.** Delivering a request $r$ of the active instance, its sender,
to the instance with extended identity $e$ appends $r$'s message, paired with the sender's extended
identity if $r$ discloses it and with `none` otherwise, to the tape of $e$ that $r$ names. If no
instance has extended identity $e$, a new instance with that identity, running the code that $e$
specifies, is created first, as the latest instance. Control then passes to $e$.

Source: as defined on the repository page `uc-external-writes.md` in the folder
`uc-writes-sessions-and-compliance/` of
`graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/`
`secure-multiparty-computation/`, which credits [D. Rausch, R. Küsters and C. Chevalier,
*Embedding the UC Model into the IITM Model*][rausch2022embedding] (§2.1, pp. 5 to 7 of the
authors' Stuttgart copy (machines, external writes and the security experiment, including p. 7,
n. 5 on the adversary)) (not read; unverified). -/
def Configuration.deliver (c : Configuration C P S M) (r : WriteRequest C P S M)
    (e : ExtendedIdentity C P S) : Configuration C P S M where
  instances := if e ∈ c.instances then c.instances else c.instances ++ [e]
  nodup := by
    split_ifs with h
    · exact c.nodup
    · exact c.nodup.append (List.nodup_singleton e) (List.disjoint_singleton.mpr h)
  contents e' t :=
    if e' = e ∧ t = r.tape then
      c.contents e' t ++ [(if r.disclose then some c.active else none, r.message)]
    else c.contents e' t
  contents_eq_nil e' he' t := by
    have hmem : e ∈ (if e ∈ c.instances then c.instances else c.instances ++ [e]) := by
      split_ifs with h
      · exact h
      · exact List.mem_append_right _ (List.mem_singleton_self _)
    have hsub : c.instances ⊆ (if e ∈ c.instances then c.instances else c.instances ++ [e]) := by
      split_ifs
      · exact List.Subset.refl _
      · exact List.subset_append_left _ _
    have hne : e' ≠ e := by
      rintro rfl
      exact he' hmem
    simp [hne, c.contents_eq_nil e' (fun h => he' (hsub h)) t]
  active := e
  active_mem := by
    split_ifs with h
    · exact h
    · exact List.mem_append_right _ (List.mem_singleton_self _)
  initial := c.initial
  initial_mem := by
    split_ifs
    · exact c.initial_mem
    · exact List.mem_append_left _ c.initial_mem

/-- **Carrying out an external write.** In a configuration, an external write request $r$ is
carried out as follows. A forced write naming the extended identity $e$ is delivered to $e$ (see
`Configuration.deliver`), which creates the instance $e$ if it does not exist. A non-forced write
with predicate $q$ is delivered to the earliest created instance whose extended identity
satisfies $q$; if no existing instance does, the write fails, nothing is appended, and control
returns to the initial instance. A successful write passes control to its recipient. Allowing a
write to reach its own sender, through a forced write naming it or a non-forced write whose earliest
match it is, is introduced here; the intended writes go to another instance.

Source: as defined on the repository page `uc-external-writes.md` in the folder
`uc-writes-sessions-and-compliance/` of
`graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/`
`secure-multiparty-computation/`, which credits [D. Rausch, R. Küsters and C. Chevalier,
*Embedding the UC Model into the IITM Model*][rausch2022embedding] (§2.1, pp. 5 to 7 of the
authors' Stuttgart copy (machines, external writes and the security experiment, including p. 7,
n. 5 on the adversary)) (not read; unverified). -/
def Configuration.externalWrite (c : Configuration C P S M) (r : WriteRequest C P S M) :
    Configuration C P S M :=
  match r.addressing with
  | .forced e => c.deliver r e
  | .nonForced q =>
    match c.instances.find? q with
    | some e => c.deliver r e
    | none => { c with active := c.initial, active_mem := c.initial_mem }

/-- **External writes under a control function.** A control function $f$ can change or forbid an
external write request, given its sender $s$, the active instance: $f(s, r) = \mathrm{some}\ r'$
replaces the request $r$ by $r'$, which is then carried out (see `Configuration.externalWrite`), and
$f(s, r) = \mathrm{none}$ forbids it, in which case no next configuration is given.

Source: as defined on the repository page `uc-external-writes.md` in the folder
`uc-writes-sessions-and-compliance/` of
`graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/`
`secure-multiparty-computation/`, which credits [D. Rausch, R. Küsters and C. Chevalier,
*Embedding the UC Model into the IITM Model*][rausch2022embedding] (§2.1, pp. 5 to 7 of the
authors' Stuttgart copy (machines, external writes and the security experiment, including p. 7,
n. 5 on the adversary)) (not read; unverified). -/
def Configuration.controlledWrite
    (f : ExtendedIdentity C P S → WriteRequest C P S M → Option (WriteRequest C P S M))
    (c : Configuration C P S M) (r : WriteRequest C P S M) : Option (Configuration C P S M) :=
  (f c.active r).map c.externalWrite

omit [DecidableEq C] [DecidableEq P] [DecidableEq S] in
/-- **Disclosure rule of the UC security experiment.** In the UC security experiment, protocol
instances, including subroutines, give their own extended identities when they send, while the
adversary hides its own. For the adversary's extended identity $a$, a request $r$ sent by the
instance with extended identity $s$ follows this rule when $r$ is undisclosed if $s$ is $a$, and
disclosed if $s$ is neither $a$ nor the environment, whose identifier is $0$ (`none`).

Source: as defined on the repository page `uc-external-writes.md` in the folder
`uc-writes-sessions-and-compliance/` of
`graph/roadmap/ComputerScience/cryptography/signatures-and-protocols/`
`secure-multiparty-computation/`, which credits [D. Rausch, R. Küsters and C. Chevalier,
*Embedding the UC Model into the IITM Model*][rausch2022embedding] (§2.1, pp. 5 to 7 of the
authors' Stuttgart copy (machines, external writes and the security experiment, including p. 7,
n. 5 on the adversary)) (not read; unverified). -/
def IsUCDisclosure (a s : ExtendedIdentity C P S) (r : WriteRequest C P S M) : Prop :=
  (s = a → r.disclose = false) ∧ (s ≠ a → s.id ≠ none → r.disclose = true)

end Cslib.Crypto.Framework.UCExternalWrites
