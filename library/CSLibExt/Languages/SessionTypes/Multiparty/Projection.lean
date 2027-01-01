/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Languages.SessionTypes.Branching
public import Mathlib.Data.Finset.Basic

/-!
# Multiparty session types: finite global types and projection

Finite, synchronous, participant-addressed fragment of the global and local
types of Honda, Yoshida and Carbone, *Multiparty Asynchronous Session Types*,
JACM 63(1), 2016: the global-type grammar (Fig. 4) and local-type grammar
(Fig. 6) without parallel composition, recursion, channel indices, delegation
and shared-name sorts, with participants in place of channel indices, and
projection (Definition 4.1) with plain merging. Coherence (Definition 4.2)
specializes to projectability at every participant in this fragment, and
well-formedness is decidable (Theorem 4.3, specialized).

Project-specific, not from the source: the structural brace equality used by
plain merging, and the bridge (`LocalType.erase`) from local types to binary
`BranchingType`s with its two-party duality statement.

No LTS, subject reduction or session fidelity (separate units); no
asynchrony or queues; no linearity predicate (a channel-race condition that
does not arise for participant-addressed finite global types); no subtyping;
no process typing. Branch lists are ordered association lists, as in
`Branching`; choices communicated to a third party are compared by
`LocalType.braceEq`, not by syntactic `=`.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.SessionTypes

mutual
/-- Finite global type over participants `P`, payload sorts `S` and choice
labels `L`: inaction, one message from sender to receiver, or a labelled
choice from sender to receiver. -/
inductive GlobalType (P S L : Type) where
  | end : GlobalType P S L
  | msg (sender receiver : P) (payload : S) (next : GlobalType P S L) :
    GlobalType P S L
  | choice (sender receiver : P) (branches : GlobalType.Branches P S L) :
    GlobalType P S L
deriving DecidableEq

/-- Ordered association list of labelled global continuations. -/
inductive GlobalType.Branches (P S L : Type) where
  | nil : GlobalType.Branches P S L
  | cons (label : L) (head : GlobalType P S L)
    (tail : GlobalType.Branches P S L) : GlobalType.Branches P S L
deriving DecidableEq
end

/-- Association-list entries of a global branch list, in order. -/
def GlobalType.Branches.entries {P S L : Type}
    (branches : GlobalType.Branches P S L) : List (L × GlobalType P S L) :=
  match branches with
  | .nil => ([] : List (L × GlobalType P S L))
  | .cons label head tail => (label, head) :: tail.entries

/-- Labels of a global branch list, in order. -/
def GlobalType.Branches.labels {P S L : Type}
    (branches : GlobalType.Branches P S L) : List L :=
  branches.entries.map Prod.fst

/-- First match on the raw ordered list, or `none` if absent. -/
def GlobalType.Branches.lookup {P S L : Type} [DecidableEq L]
    (branches : GlobalType.Branches P S L) (label : L) :
    Option (GlobalType P S L) :=
  match branches with
  | .nil => (none : Option (GlobalType P S L))
  | .cons entryLabel head tail =>
    if label = entryLabel then some head else tail.lookup label

mutual
/-- Participants occurring in a global type. -/
def GlobalType.participants {P S L : Type} [DecidableEq P] :
    GlobalType P S L → Finset P
  | .end => ∅
  | .msg sender receiver _ next =>
    insert sender (insert receiver next.participants)
  | .choice sender receiver branches =>
    insert sender (insert receiver branches.participants)

/-- Participants occurring in a global branch list. -/
def GlobalType.Branches.participants {P S L : Type} [DecidableEq P] :
    GlobalType.Branches P S L → Finset P
  | .nil => ∅
  | .cons _ head tail => head.participants ∪ tail.participants
end

mutual
/-- Finite local (end-point) type: inaction, send/receive one payload to or
from a peer, or select/branch over labelled continuations with one peer. -/
inductive LocalType (P S L : Type) where
  | end : LocalType P S L
  | send (peer : P) (payload : S) (next : LocalType P S L) : LocalType P S L
  | recv (peer : P) (payload : S) (next : LocalType P S L) : LocalType P S L
  | select (peer : P) (branches : LocalType.Branches P S L) : LocalType P S L
  | branch (peer : P) (branches : LocalType.Branches P S L) : LocalType P S L
deriving DecidableEq

/-- Ordered association list of labelled local continuations. -/
inductive LocalType.Branches (P S L : Type) where
  | nil : LocalType.Branches P S L
  | cons (label : L) (head : LocalType P S L)
    (tail : LocalType.Branches P S L) : LocalType.Branches P S L
deriving DecidableEq
end

/-- Association-list entries of a local branch list, in order. -/
def LocalType.Branches.entries {P S L : Type}
    (branches : LocalType.Branches P S L) : List (L × LocalType P S L) :=
  match branches with
  | .nil => ([] : List (L × LocalType P S L))
  | .cons label head tail => (label, head) :: tail.entries

/-- Labels of a local branch list, in order. -/
def LocalType.Branches.labels {P S L : Type}
    (branches : LocalType.Branches P S L) : List L :=
  branches.entries.map Prod.fst

/-- First match on the raw ordered list, or `none` if absent. -/
def LocalType.Branches.lookup {P S L : Type} [DecidableEq L]
    (branches : LocalType.Branches P S L) (label : L) :
    Option (LocalType P S L) :=
  match branches with
  | .nil => (none : Option (LocalType P S L))
  | .cons entryLabel head tail =>
    if label = entryLabel then some head else tail.lookup label

/-- Remove the first entry with the given label, if present. -/
def LocalType.Branches.eraseLabel {P S L : Type} [DecidableEq L] :
    LocalType.Branches P S L → L → LocalType.Branches P S L
  | .nil, _ => .nil
  | .cons entryLabel head tail, label =>
    if label = entryLabel then tail else .cons entryLabel head (tail.eraseLabel label)

mutual
/-- Well-formed local types: continuations and branch lists are well formed. -/
inductive LocalType.WellFormed {P S L : Type} : LocalType P S L → Prop where
  | end : LocalType.WellFormed .end
  | send {peer : P} {payload : S} {next : LocalType P S L} :
    LocalType.WellFormed next →
      LocalType.WellFormed (.send peer payload next)
  | recv {peer : P} {payload : S} {next : LocalType P S L} :
    LocalType.WellFormed next →
      LocalType.WellFormed (.recv peer payload next)
  | select {peer : P} {branches : LocalType.Branches P S L} :
    LocalType.Branches.WellFormed branches →
      LocalType.WellFormed (.select peer branches)
  | branch {peer : P} {branches : LocalType.Branches P S L} :
    LocalType.Branches.WellFormed branches →
      LocalType.WellFormed (.branch peer branches)

/-- Well-formed local branch lists: distinct labels, well-formed heads. -/
inductive LocalType.Branches.WellFormed {P S L : Type} :
    LocalType.Branches P S L → Prop where
  | nil : LocalType.Branches.WellFormed .nil
  | cons {label : L} {head : LocalType P S L}
    {tail : LocalType.Branches P S L} : label ∉ tail.labels →
    LocalType.WellFormed head →
    LocalType.Branches.WellFormed tail →
    LocalType.Branches.WellFormed (.cons label head tail)
end

mutual
/-- Brace equality of local types: same constructors, peers and payloads,
with choice branches compared up to order. This reads the source's
"identical end-point type" side condition of plain merging over brace
families; it is project-specific. The order-insensitive reading is the
semantics on distinct-label branch lists; on lists with repeated labels the
function is a greedy first-match comparison and carries no source meaning. -/
def LocalType.braceEq {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] : LocalType P S L → LocalType P S L → Bool
  | .end, .end => true
  | .send peer payload next, .send peer' payload' next' =>
    peer == peer' && payload == payload' && next.braceEq next'
  | .recv peer payload next, .recv peer' payload' next' =>
    peer == peer' && payload == payload' && next.braceEq next'
  | .select peer branches, .select peer' branches' =>
    peer == peer' && branches.braceEq branches'
  | .branch peer branches, .branch peer' branches' =>
    peer == peer' && branches.braceEq branches'
  | _, _ => false

/-- Brace equality of local branch lists: every entry of the first list has
a brace-equal entry with the same label in the second, consumed once. -/
def LocalType.Branches.braceEq {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] : LocalType.Branches P S L → LocalType.Branches P S L → Bool
  | .nil, .nil => true
  | .nil, .cons _ _ _ => false
  | .cons label head tail, branches' =>
    match branches'.lookup label with
    | some head' => head.braceEq head' && tail.braceEq (branches'.eraseLabel label)
    | none => false
end

mutual
/-- Projection of a global type onto one participant (Def. 4.1, finite
fragment): principals send, receive, select or branch; a third party follows
messages and needs every choice branch to project to brace-equal types
(plain merging). A reflexive interaction has no projection onto its
principal; a third party still projects it as above. -/
def GlobalType.project {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] : GlobalType P S L → P → Option (LocalType P S L)
  | .end, _ => some .end
  | .msg sender receiver payload next, peer =>
    if peer = sender then
      if sender = receiver then none
      else (next.project peer).map (.send receiver payload)
    else if peer = receiver then
      (next.project peer).map (.recv sender payload)
    else next.project peer
  | .choice sender receiver branches, peer =>
    if peer = sender then
      if sender = receiver then none
      else (branches.projectBranches peer).map (.select receiver)
    else if peer = receiver then
      (branches.projectBranches peer).map (.branch sender)
    else branches.projectThirdParty peer

/-- Project every branch of a choice for a principal, rebuilding the list. -/
def GlobalType.Branches.projectBranches {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] :
    GlobalType.Branches P S L → P → Option (LocalType.Branches P S L)
  | .nil, _ => some .nil
  | .cons label head tail, peer =>
    match head.project peer, tail.projectBranches peer with
    | some head', some tail' => some (.cons label head' tail')
    | _, _ => none

/-- Project every branch of a choice onto a list of local types. -/
def GlobalType.Branches.projectList {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] :
    GlobalType.Branches P S L → P → Option (List (LocalType P S L))
  | .nil, _ => some []
  | .cons _ head tail, peer =>
    match head.project peer, tail.projectList peer with
    | some head', some tail' => some (head' :: tail')
    | _, _ => none

/-- Third-party projection of a choice: defined when the branch list is
nonempty and every pair of branch projections is brace-equal; the first
projection is returned (plain merging). -/
def GlobalType.Branches.projectThirdParty {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] :
    GlobalType.Branches P S L → P → Option (LocalType P S L)
  | .nil, _ => none
  | .cons _ head tail, peer =>
    match head.project peer, tail.projectList peer with
    | some head', some rest =>
      if (head' :: rest).all (fun t => (head' :: rest).all (LocalType.braceEq t))
      then some head' else none
    | _, _ => none
end

mutual
/-- Label well-formedness of global types: every choice has a nonempty
branch list with distinct labels and label-well-formed continuations. -/
inductive GlobalType.LabelsWellFormed {P S L : Type} :
    GlobalType P S L → Prop where
  | end : GlobalType.LabelsWellFormed .end
  | msg {sender receiver : P} {payload : S} {next : GlobalType P S L} :
    GlobalType.LabelsWellFormed next →
      GlobalType.LabelsWellFormed (.msg sender receiver payload next)
  | choice {sender receiver : P} {branches : GlobalType.Branches P S L} :
    branches ≠ .nil →
    GlobalType.Branches.LabelsWellFormed branches →
      GlobalType.LabelsWellFormed (.choice sender receiver branches)

/-- Label well-formedness of global branch lists. -/
inductive GlobalType.Branches.LabelsWellFormed {P S L : Type} :
    GlobalType.Branches P S L → Prop where
  | nil : GlobalType.Branches.LabelsWellFormed .nil
  | cons {label : L} {head : GlobalType P S L}
    {tail : GlobalType.Branches P S L} : label ∉ tail.labels →
    GlobalType.LabelsWellFormed head →
    GlobalType.Branches.LabelsWellFormed tail →
    GlobalType.Branches.LabelsWellFormed (.cons label head tail)
end

mutual
/-- Boolean label-well-formedness checker for global types. -/
def GlobalType.labelsCheck {P S L : Type} [DecidableEq L] :
    GlobalType P S L → Bool
  | .end => true
  | .msg _ _ _ next => next.labelsCheck
  | .choice _ _ branches =>
    !(branches.labels.isEmpty) && decide branches.labels.Nodup && branches.labelsCheck

/-- Boolean label-well-formedness checker for global branch lists. -/
def GlobalType.Branches.labelsCheck {P S L : Type} [DecidableEq L] :
    GlobalType.Branches P S L → Bool
  | .nil => true
  | .cons label head tail =>
    decide (label ∉ tail.labels) && head.labelsCheck && tail.labelsCheck
end

/-- Assuming decidable equality on labels, the Boolean checkers decide label
well-formedness of global types and of global branch lists, and
label-well-formed branch lists have duplicate-free labels. -/
private theorem GlobalType.labelsCheck_iff_and_branches_nodup {P S L : Type}
    [DecidableEq L] :
    (∀ G : GlobalType P S L, G.labelsCheck = true ↔ G.LabelsWellFormed) ∧
    (∀ bs : GlobalType.Branches P S L,
      (bs.labelsCheck = true ↔ bs.LabelsWellFormed) ∧
        (bs.LabelsWellFormed → bs.labels.Nodup)) := by
  let globalMotive : GlobalType P S L → Prop :=
    fun G => G.labelsCheck = true ↔ G.LabelsWellFormed
  let branchesMotive : GlobalType.Branches P S L → Prop :=
    fun bs => (bs.labelsCheck = true ↔ bs.LabelsWellFormed) ∧
      (bs.LabelsWellFormed → bs.labels.Nodup)
  refine ⟨@GlobalType.rec P S L globalMotive branchesMotive
      ?hend ?hmsg ?hchoice ?hnil ?hcons,
    @GlobalType.Branches.rec P S L globalMotive branchesMotive
      ?hend ?hmsg ?hchoice ?hnil ?hcons⟩
  case hend => exact ⟨fun _ => .end, fun _ => rfl⟩
  case hmsg =>
    intro sender receiver payload next ih
    exact ⟨fun h => .msg (ih.mp h), fun h => by cases h with | msg h => exact ih.mpr h⟩
  case hchoice =>
    intro sender receiver branches ih
    have hne : (!branches.labels.isEmpty) = true ↔ branches ≠ .nil := by
      cases branches <;> simp [GlobalType.Branches.labels, GlobalType.Branches.entries]
    change ((!branches.labels.isEmpty && decide branches.labels.Nodup &&
      branches.labelsCheck) = true) ↔ _
    rw [Bool.and_eq_true, Bool.and_eq_true, hne, decide_eq_true_eq, ih.1]
    constructor
    · rintro ⟨⟨hne, -⟩, hwf⟩
      exact .choice hne hwf
    · intro h
      cases h with
      | choice ne hwf => exact ⟨⟨ne, ih.2 hwf⟩, hwf⟩
  case hnil => exact ⟨⟨fun _ => .nil, fun _ => rfl⟩, fun _ => List.nodup_nil⟩
  case hcons =>
    intro label head tail ih_head ih_tail
    change head.labelsCheck = true ↔ head.LabelsWellFormed at ih_head
    constructor
    · change ((decide (label ∉ tail.labels) && head.labelsCheck && tail.labelsCheck) = true) ↔ _
      rw [Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih_head, ih_tail.1]
      constructor
      · rintro ⟨⟨hmem, hh⟩, ht⟩
        exact .cons hmem hh ht
      · intro h
        cases h with
        | cons hmem hh ht => exact ⟨⟨hmem, hh⟩, ht⟩
    · intro h
      cases h with
      | cons hmem _ ht => exact List.nodup_cons.mpr ⟨hmem, ih_tail.2 ht⟩

/-- The Boolean checker decides label well-formedness of global types. -/
theorem GlobalType.labelsCheck_iff {P S L : Type} [DecidableEq L]
    (G : GlobalType P S L) :
    G.labelsCheck = true ↔ G.LabelsWellFormed :=
  GlobalType.labelsCheck_iff_and_branches_nodup.1 G

/-- The Boolean checker decides label well-formedness of branch lists. -/
theorem GlobalType.Branches.labelsCheck_iff {P S L : Type} [DecidableEq L]
    (branches : GlobalType.Branches P S L) :
    branches.labelsCheck = true ↔ branches.LabelsWellFormed :=
  (GlobalType.labelsCheck_iff_and_branches_nodup.2 branches).1

/-- Well-formed global types: label-well-formed and projectable at every
participant (coherence specialized to the finite participant-addressed
fragment). -/
def GlobalType.WellFormed {P S L : Type} [DecidableEq P] [DecidableEq S]
    [DecidableEq L] (G : GlobalType P S L) : Prop :=
  G.LabelsWellFormed ∧ ∀ peer ∈ G.participants, (G.project peer).isSome

/-- Well-formedness of finite global types is decidable. -/
instance GlobalType.decidableWellFormed {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] :
    DecidablePred (GlobalType.WellFormed (P := P) (S := S) (L := L)) := by
  intro G
  have hdec1 : Decidable (G.LabelsWellFormed) :=
    decidable_of_iff (G.labelsCheck = true)
      (GlobalType.labelsCheck_iff G)
  have hdec2 : Decidable (∀ peer ∈ G.participants,
    (G.project peer).isSome) :=
    Finset.decidableDforallFinset
  change Decidable (G.LabelsWellFormed ∧
    ∀ peer ∈ G.participants, (G.project peer).isSome)
  exact @instDecidableAnd _ _ hdec1 hdec2

mutual
/-- Forget peers: erase a local type to a binary branching type. -/
def LocalType.erase {P S L : Type} : LocalType P S L → BranchingType S L
  | .end => .end
  | .send _ payload next => .send payload next.erase
  | .recv _ payload next => .recv payload next.erase
  | .select _ branches => .select branches.erase
  | .branch _ branches => .branch branches.erase

/-- Forget peers in a local branch list. -/
def LocalType.Branches.erase {P S L : Type} :
    LocalType.Branches P S L → BranchingType.Branches S L
  | .nil => .nil
  | .cons label head tail => .cons label head.erase tail.erase
end

/-- Erasure preserves local well-formedness. -/
theorem LocalType.WellFormed.erase {P S L : Type} {t : LocalType P S L} :
    t.WellFormed → t.erase.WellFormed := by
  intro h
  induction h using LocalType.WellFormed.rec
    (motive_2 := fun bs _ => bs.erase.WellFormed ∧ bs.erase.labels = bs.labels) with
  | «end» => exact .end
  | send _ ih => exact .send ih
  | recv _ ih => exact .recv ih
  | select _ ih => exact .select ih.1
  | branch _ ih => exact .branch ih.1
  | nil => exact ⟨.nil, rfl⟩
  | @cons label head tail hmem _ _ ih_head ih_tail =>
    exact ⟨.cons (by rwa [ih_tail.2]) ih_head ih_tail.1, congrArg (List.cons label) ih_tail.2⟩

mutual
/-- Every interaction of the global type is between the two named peers. -/
inductive GlobalType.TwoParty {P S L : Type} (p q : P) :
    GlobalType P S L → Prop where
  | end : GlobalType.TwoParty p q .end
  | msg {sender receiver : P} {payload : S} {next : GlobalType P S L} :
    (sender = p ∧ receiver = q) ∨ (sender = q ∧ receiver = p) →
    GlobalType.TwoParty p q next →
      GlobalType.TwoParty p q (.msg sender receiver payload next)
  | choice {sender receiver : P} {branches : GlobalType.Branches P S L} :
    (sender = p ∧ receiver = q) ∨ (sender = q ∧ receiver = p) →
    GlobalType.Branches.TwoParty p q branches →
      GlobalType.TwoParty p q (.choice sender receiver branches)

/-- Every interaction in the branch list is between the two named peers. -/
inductive GlobalType.Branches.TwoParty {P S L : Type} (p q : P) :
    GlobalType.Branches P S L → Prop where
  | nil : GlobalType.Branches.TwoParty p q .nil
  | cons {label : L} {head : GlobalType P S L}
    {tail : GlobalType.Branches P S L} :
    GlobalType.TwoParty p q head →
    GlobalType.Branches.TwoParty p q tail →
    GlobalType.Branches.TwoParty p q (.cons label head tail)
end

/-- Two-party projections erase to dual binary types (project-specific
bridge statement; no source theorem states it). -/
theorem GlobalType.project_erase_dual {P S L : Type} [DecidableEq P]
    [DecidableEq S] [DecidableEq L] {p q : P} (hne : p ≠ q)
    {G : GlobalType P S L} (hG : G.TwoParty p q) :
    ∃ tp tq : LocalType P S L, G.project p = some tp ∧ G.project q = some tq ∧
      tp.erase = tq.erase.dual := by
  induction hG using GlobalType.TwoParty.rec
    (motive_2 := fun bs _ => ∃ bsp bsq : LocalType.Branches P S L,
      bs.projectBranches p = some bsp ∧ bs.projectBranches q = some bsq ∧
        bsp.erase = bsq.erase.dual)
  case «end» => exact ⟨LocalType.end, LocalType.end, rfl, rfl, rfl⟩
  case msg hside _ ih | choice hside _ ih =>
    obtain ⟨tp, tq, hp, hq, he⟩ := ih
    rcases hside with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [GlobalType.project, LocalType.erase, BranchingType.dual, hne, hne.symm, hp, hq, he]
  case nil => exact ⟨LocalType.Branches.nil, LocalType.Branches.nil, rfl, rfl, rfl⟩
  case cons ih_head ih_tail =>
    obtain ⟨tp, tq, hp, hq, he⟩ := ih_head
    obtain ⟨bp, bq, hp', hq', he'⟩ := ih_tail
    simp [GlobalType.Branches.projectBranches, LocalType.Branches.erase,
      BranchingType.Branches.dual, hp, hq, hp', hq', he, he']

end Cslib.SessionTypes
