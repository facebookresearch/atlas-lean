/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Distributed.AsyncMessagePassing
public import Mathlib.Data.Multiset.Filter
public import Mathlib.Logic.Relation
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Dijkstra–Scholten termination detection

Basic messages use the directed computation network; acknowledgements may use its reverse
edges. Batched delivery engages a disengaged nonroot process through one of the batch's basic
messages. Passivity and disengagement are distinct: a passive process can still owe its parent
an acknowledgement while waiting for its own deficit to vanish.

## Main results

* `terminationDetection_safety`: on every reachable configuration of the overlay, deficit
  accounting is exact, the engaged processes form a tree rooted at the root, the overlay's
  restriction to network neighbours discards no message, and the root's passive, zero-deficit
  test implies global quiescence. The liveness part of the termination detection guarantee,
  `terminationDetection_guarantee`, stays a wanted statement in
  `WantedExt.ComputerScience.DijkstraScholtenWanted`.

## References

* E. W. Dijkstra and C. S. Scholten, *Termination detection for diffusing computations*,
  EWD687a, 1979; Information Processing Letters 11 (1980), 1–4.
-/

@[expose] public section

namespace Cslib.Distributed.AsyncMessagePassing.DijkstraScholten

open scoped BigOperators

/-- Basic computation messages and control acknowledgements. -/
inductive Message (M : Type*) where
  | basic (value : M)
  | ack
  deriving DecidableEq

/-- The underlying process state, outgoing deficit, and retained engagement obligation. -/
structure State (P Q : Type*) where
  localState : Q
  deficit : ℕ
  parent : Option P

-- The fields of `State` stay undocumented, as in the wanted module.
attribute [nolint docBlame] State.localState State.deficit State.parent

/-- Basic messages in a channel, excluding acknowledgements. -/
def basicMessages {M : Type*} (A : Multiset (Message M)) : Multiset M :=
  A.filterMap fun m => match m with
    | .basic value => some value
    | .ack => none

/-- Delivered basic messages, retaining their senders. -/
def basicDelivery {P M : Type*} (A : Multiset (P × Message M)) : Multiset (P × M) :=
  A.filterMap fun (p, m) => match m with
    | .basic value => some (p, value)
    | .ack => none

/-- The underlying step of process `i` on input `A`: on a computation event (`A = 0`) or an event
delivering a basic message, the underlying transition runs on the delivered basic messages with
their senders; an event delivering only acknowledgements leaves the underlying state unchanged and
sends nothing. -/
noncomputable def basicStep {P Q M : Type*} {G : Digraph P} (π : Protocol G Q M)
    (i : P) (s : State P Q) (A : Multiset (P × Message M)) : Q × Multiset (P × M) := by
  classical
  exact if A = 0 ∨ basicDelivery A ≠ 0 then π.trans i s.localState (basicDelivery A)
    else (s.localState, 0)

/-- One overlay step of process `i`. The underlying step runs and its basic messages are sent. A
disengaged process other than the root engages through the first delivered basic message, taking
its sender as parent; every other delivered basic message is acknowledged at once (the root and
an engaged process acknowledge all of them). The deficit decreases by the acknowledgements
received and increases by the basic messages sent. When the process is then passive with zero
deficit, it acknowledges its parent and releases it. -/
noncomputable def step {P Q M : Type*} [DecidableEq P] {G : Digraph P}
    (π : Protocol G Q M) (active : Q → Prop) (root i : P) (s : State P Q)
    (A : Multiset (P × Message M)) : State P Q × Multiset (P × Message M) := by
  classical
  let incoming := (basicDelivery A).map Prod.fst
  let engagement := if i ≠ root ∧ s.parent = none then incoming.toList.head? else none
  let parent := s.parent.or engagement
  let result := basicStep π i s A
  let deficit := s.deficit - (A.filter (fun x => x.2 = .ack)).card + result.2.card
  let replies := (incoming - (engagement.toList : Multiset P)).map
    (fun p => (p, (Message.ack : Message M)))
  let outgoing := result.2.map (fun (p, m) => (p, Message.basic m)) + replies
  exact if ¬active result.1 ∧ deficit = 0 then
    (⟨result.1, deficit, none⟩,
      outgoing + (parent.toList : Multiset P).map (fun p => (p, Message.ack)))
    else (⟨result.1, deficit, parent⟩, outgoing)

/-- The basic network with reverse edges available for acknowledgements. -/
def network {P : Type*} (G : Digraph P) : Digraph P :=
  ⟨fun i j => G.Adj i j ∨ G.Adj j i⟩

/-- The overlay protocol on the network with reverse edges: each process starts in an initial
underlying state with zero deficit and no parent, and its transition is `step`, keeping only the
messages addressed to network neighbours. The filter totalizes the transition on arbitrary local
states and inputs; `terminationDetection_guarantee` states that on reachable configurations it
discards nothing. -/
noncomputable def overlay {P Q M : Type*} [DecidableEq P] {G : Digraph P}
    (π : Protocol G Q M) (active : Q → Prop) (root : P) :
    Protocol (network G) (State P Q) (Message M) := by
  classical
  exact {
    init := fun i => {s | s.localState ∈ π.init i ∧ s.deficit = 0 ∧ s.parent = none}
    trans := fun i s A =>
      let result := step π active root i s A
      (result.1, result.2.filter (fun x => (network G).Adj i x.1))
    adj_of_mem_trans := fun _ _ _ _ h => (Multiset.mem_filter.mp h).2 }

/-- Deficit accounting: the deficit of each process `i` equals the number of basic messages in
transit from `i`, plus the acknowledgements in transit to `i`, plus the processes whose parent is
`i`. -/
def Accounting {P Q M : Type*} [Fintype P] [DecidableEq P] [DecidableEq M]
    (C : Config P (State P Q) (Message M)) : Prop :=
  ∀ i, (C.state i).deficit = ∑ j,
    ((basicMessages (C.chan i j)).card + (C.chan j i).count .ack +
      if (C.state j).parent = some i then 1 else 0)

/-- The parent tree: the root has no parent; whenever `j` is the parent of `i`, `j` is an
in-neighbour of `i` in `G` (`G.Adj j i`) and the parent chain from `i` reaches the root; and every
disengaged process other than the root is passive with zero deficit. -/
def ParentTree {P Q M : Type*} (G : Digraph P) (active : Q → Prop) (root : P)
    (C : Config P (State P Q) (Message M)) : Prop :=
  (C.state root).parent = none ∧
  (∀ i j, (C.state i).parent = some j → G.Adj j i ∧
    Relation.ReflTransGen (fun p q => (C.state p).parent = some q) i root) ∧
  ∀ i, i ≠ root → (C.state i).parent = none →
    ¬active (C.state i).localState ∧ (C.state i).deficit = 0

/-- The root's local termination test: the root is passive and its deficit is zero. -/
def Detected {P Q M : Type*} (active : Q → Prop) (root : P)
    (C : Config P (State P Q) (Message M)) : Prop :=
  ¬active (C.state root).localState ∧ (C.state root).deficit = 0

/-- All processes are passive and all channels, including control channels, are empty. -/
def Quiescent {P Q M : Type*} (active : Q → Prop)
    (C : Config P (State P Q) (Message M)) : Prop :=
  (∀ i, ¬active (C.state i).localState) ∧ ∀ i j, C.chan i j = 0

/-- From time `N`, every underlying process is passive and no further basic message is sent.
Basic messages already in transit may still be delivered; control messages may still be sent. -/
def Stopped {P Q M : Type*} {G : Digraph P} (π : Protocol G Q M) (active : Q → Prop)
    (Cs : ωSequence (Config P (State P Q) (Message M)))
    (es : ωSequence (Event P (Message M))) (N : ℕ) : Prop :=
  ∀ n, N ≤ n → (∀ i, ¬active ((Cs n).state i).localState) ∧
    (basicStep π (es n).proc ((Cs n).state (es n).proc) (es n).delivered).2 = 0

section Counting

variable {P M : Type*} [DecidableEq P]

-- Over all recipients, the basic messages of a batch are those `basicDelivery` keeps.
private theorem sum_card_basicMessages [Fintype P] (S : Multiset (P × Message M)) :
    ∑ j, (basicMessages ((S.filter (·.1 = j)).map Prod.snd)).card = (basicDelivery S).card := by
  induction S using Multiset.induction_on with
  | empty => simp [basicMessages, basicDelivery]
  | cons a S ih =>
    obtain ⟨q, m⟩ := a
    cases m with
    | basic v =>
      have key : ∀ j, (basicMessages ((((q, .basic v) ::ₘ S).filter (·.1 = j)).map Prod.snd)).card
          = (basicMessages ((S.filter (·.1 = j)).map Prod.snd)).card + if q = j then 1 else 0 := by
        intro j
        by_cases h : q = j <;> simp [h, basicMessages]
      rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, ih, Finset.sum_ite_eq]
      simp [basicDelivery]
    | ack =>
      have key : ∀ j, (basicMessages ((((q, .ack) ::ₘ S).filter (·.1 = j)).map Prod.snd)).card
          = (basicMessages ((S.filter (·.1 = j)).map Prod.snd)).card := by
        intro j
        by_cases h : q = j <;> simp [h, basicMessages]
      rw [Finset.sum_congr rfl fun j _ => key j, ih]
      simp [basicDelivery]

-- Over all senders, the acknowledgements of a batch.
private theorem sum_count_ack [Fintype P] [DecidableEq M] (S : Multiset (P × Message M))
    {inst : DecidablePred fun x : P × Message M => x.2 = .ack} :
    ∑ j, ((S.filter (·.1 = j)).map Prod.snd).count .ack =
      (@Multiset.filter _ (fun x => x.2 = .ack) inst S).card := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons a S ih =>
    obtain ⟨q, m⟩ := a
    cases m with
    | basic v =>
      have key : ∀ j, ((((q, .basic v) ::ₘ S).filter (·.1 = j)).map Prod.snd).count .ack
          = ((S.filter (·.1 = j)).map Prod.snd).count .ack := by
        intro j
        by_cases h : q = j <;> simp [h]
      rw [Finset.sum_congr rfl fun j _ => key j, ih]
      simp
    | ack =>
      have key : ∀ j, ((((q, .ack) ::ₘ S).filter (·.1 = j)).map Prod.snd).count .ack
          = ((S.filter (·.1 = j)).map Prod.snd).count .ack + if q = j then 1 else 0 := by
        intro j
        by_cases h : q = j <;> simp [h]
      rw [Finset.sum_congr rfl fun j _ => key j, Finset.sum_add_distrib, ih, Finset.sum_ite_eq]
      simp

-- The basic messages a batch delivers from `i` are counted by the senders `basicDelivery` keeps.
private theorem card_basicMessages_filter (S : Multiset (P × Message M)) (i : P) :
    (basicMessages ((S.filter (·.1 = i)).map Prod.snd)).card =
      ((basicDelivery S).map Prod.fst).count i := by
  induction S using Multiset.induction_on with
  | empty => simp [basicMessages, basicDelivery]
  | cons a S ih =>
    obtain ⟨q, m⟩ := a
    cases m with
    | basic v =>
      simp only [basicMessages, basicDelivery] at ih ⊢
      by_cases h : q = i
      · subst h
        simp [ih]
      · simp [h, Ne.symm h, ih]
    | ack =>
      simp only [basicMessages, basicDelivery] at ih ⊢
      by_cases h : q = i <;> simp [h, ih]

end Counting


section Safety

variable {P Q M : Type*} [DecidableEq P] {G : Digraph P}

-- A multiset of messages with no basic message and no acknowledgement is empty.
private theorem eq_zero_of_basicMessages_eq_zero [DecidableEq M] {A : Multiset (Message M)}
    (hb : basicMessages A = 0) (ha : A.count .ack = 0) : A = 0 :=
  Multiset.eq_zero_of_forall_notMem fun m hm => by
    cases m with
    | basic v =>
      have hv : v ∈ basicMessages A := (Multiset.mem_filterMap _ _).mpr ⟨.basic v, hm, rfl⟩
      rw [hb] at hv
      exact Multiset.notMem_zero v hv
    | ack => exact Multiset.count_eq_zero.mp ha hm

open Classical in
-- The new state of a step: its underlying state, its deficit, and its parent.
private theorem step_fst (π : Protocol G Q M) (active : Q → Prop) (root i : P) (s : State P Q)
    (A : Multiset (P × Message M)) :
    (step π active root i s A).1 =
      ⟨(basicStep π i s A).1,
        s.deficit - (A.filter (fun x => x.2 = .ack)).card + (basicStep π i s A).2.card,
        if ¬active (basicStep π i s A).1 ∧
            s.deficit - (A.filter (fun x => x.2 = .ack)).card + (basicStep π i s A).2.card = 0
          then none
          else s.parent.or (if i ≠ root ∧ s.parent = none
            then ((basicDelivery A).map Prod.fst).toList.head? else none)⟩ := by
  unfold step
  dsimp only
  split_ifs <;> rfl

open Classical in
-- The messages a step sends: its basic messages, the immediate acknowledgements, and the
-- acknowledgement to its parent when it detaches.
private theorem step_snd (π : Protocol G Q M) (active : Q → Prop) (root i : P) (s : State P Q)
    (A : Multiset (P × Message M)) :
    (step π active root i s A).2 =
      (basicStep π i s A).2.map (fun (p, m) => (p, Message.basic m)) +
        ((basicDelivery A).map Prod.fst -
            ((if i ≠ root ∧ s.parent = none
              then ((basicDelivery A).map Prod.fst).toList.head? else none).toList :
                Multiset P)).map
          (fun p => (p, (Message.ack : Message M))) +
        if ¬active (basicStep π i s A).1 ∧
            s.deficit - (A.filter (fun x => x.2 = .ack)).card + (basicStep π i s A).2.card = 0
          then ((s.parent.or (if i ≠ root ∧ s.parent = none
            then ((basicDelivery A).map Prod.fst).toList.head? else none)).toList : Multiset P).map
              (fun p => (p, Message.ack))
          else 0 := by
  unfold step
  dsimp only
  split_ifs <;> simp

open Classical in
-- `step_fst` with the number of acknowledgements delivered abstracted.
private theorem step_fst' (π : Protocol G Q M) (active : Q → Prop) (root i : P) (s : State P Q)
    (A : Multiset (P × Message M)) (c : ℕ)
    (hc : ∀ inst, (@Multiset.filter _ (fun x : P × Message M => x.2 = .ack) inst A).card = c) :
    (step π active root i s A).1 =
      ⟨(basicStep π i s A).1, s.deficit - c + (basicStep π i s A).2.card,
        if ¬active (basicStep π i s A).1 ∧ s.deficit - c + (basicStep π i s A).2.card = 0
          then none
          else s.parent.or (if i ≠ root ∧ s.parent = none
            then ((basicDelivery A).map Prod.fst).toList.head? else none)⟩ := by
  rw [step_fst, hc]

open Classical in
-- `step_snd` with the number of acknowledgements delivered abstracted.
private theorem step_snd' (π : Protocol G Q M) (active : Q → Prop) (root i : P) (s : State P Q)
    (A : Multiset (P × Message M)) (c : ℕ)
    (hc : ∀ inst, (@Multiset.filter _ (fun x : P × Message M => x.2 = .ack) inst A).card = c) :
    (step π active root i s A).2 =
      (basicStep π i s A).2.map (fun (p, m) => (p, Message.basic m)) +
        ((basicDelivery A).map Prod.fst -
            ((if i ≠ root ∧ s.parent = none
              then ((basicDelivery A).map Prod.fst).toList.head? else none).toList :
                Multiset P)).map
          (fun p => (p, (Message.ack : Message M))) +
        if ¬active (basicStep π i s A).1 ∧ s.deficit - c + (basicStep π i s A).2.card = 0
          then ((s.parent.or (if i ≠ root ∧ s.parent = none
            then ((basicDelivery A).map Prod.fst).toList.head? else none)).toList : Multiset P).map
              (fun p => (p, Message.ack))
          else 0 := by
  rw [step_snd, hc]


-- A transition whose filter discards nothing changes the channels by the batch it delivers and
-- the messages that `step` sends.
private theorem chan_add_of_tr [DecidableEq M] {π : Protocol G Q M} {active : Q → Prop}
    {root : P} {C D : Config P (State P Q) (Message M)} {e : Event P (Message M)}
    (htr : (overlay π active root).lts.Tr C e D)
    (hf : (overlay π active root).trans e.proc (C.state e.proc) e.delivered =
      step π active root e.proc (C.state e.proc) e.delivered) (i j : P) :
    D.chan i j + (if j = e.proc then (e.delivered.filter (·.1 = i)).map Prod.snd else 0) =
      C.chan i j + if i = e.proc then
        ((step π active root e.proc (C.state e.proc) e.delivered).2.filter (·.1 = j)).map
          Prod.snd
        else 0 := by
  obtain ⟨hle, rfl⟩ := htr
  simp only [Protocol.applyEvent, hf]
  by_cases hj : j = e.proc
  · subst hj
    rw [ite_eq_left rfl, add_right_comm, tsub_add_cancel_of_le (hle i)]
  · simp [hj]

-- The state of the stepping process changes to that of `step`.
private theorem state_of_tr [DecidableEq M] {π : Protocol G Q M} {active : Q → Prop}
    {root : P} {C D : Config P (State P Q) (Message M)} {e : Event P (Message M)}
    (htr : (overlay π active root).lts.Tr C e D)
    (hf : (overlay π active root).trans e.proc (C.state e.proc) e.delivered =
      step π active root e.proc (C.state e.proc) e.delivered) :
    D.state = Function.update C.state e.proc
      (step π active root e.proc (C.state e.proc) e.delivered).1 := by
  obtain ⟨-, rfl⟩ := htr
  simp only [Protocol.applyEvent, hf]

private theorem card_basicMessages_add {M : Type*} (X Y : Multiset (Message M)) :
    (basicMessages (X + Y)).card = (basicMessages X).card + (basicMessages Y).card := by
  simp [basicMessages, Multiset.filterMap_add]

private theorem card_basicMessages_ite {M : Type*} (c : Prop) [Decidable c]
    (X : Multiset (Message M)) :
    (basicMessages (if c then X else 0)).card = if c then (basicMessages X).card else 0 := by
  split_ifs <;> simp [basicMessages]


private theorem sum_update_add [Fintype P] {X : Type*} (f : P → X) (p : P) (x : X) (g : X → ℕ) :
    ∑ j, g (Function.update f p x j) + g (f p) = ∑ j, g (f j) + g x := by
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ p), Function.update_self,
    Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]]
  omega

private theorem count_toList_option (o : Option P) (i : P) :
    ((o.toList : List P) : Multiset P).count i = if o = some i then 1 else 0 := by
  cases o with
  | none => simp
  | some x => by_cases h : x = i <;> simp [h, Ne.symm]

omit [DecidableEq P] in
private theorem head?_toList_le (l : Multiset P) :
    ((l.toList.head?.toList : List P) : Multiset P) ≤ l := by
  cases h : l.toList.head? with
  | none => exact Multiset.zero_le l
  | some x =>
    simpa using Multiset.mem_toList.mp (List.mem_of_mem_head? h)

private theorem count_ack_map_ack [DecidableEq M] (R : Multiset P) (i : P) :
    ((((R.map fun p => (p, (Message.ack : Message M))).filter (·.1 = i)).map Prod.snd)).count
      .ack = R.count i := by
  induction R using Multiset.induction_on with
  | empty => simp
  | cons a R ih => by_cases h : a = i <;> simp [h, ih, Ne.symm]

private theorem count_ack_map_basic [DecidableEq M] (B : Multiset (P × M)) (i : P) :
    ((((B.map fun (p, m) => (p, Message.basic m)).filter (·.1 = i)).map Prod.snd)).count
      (.ack : Message M) = 0 := by
  induction B using Multiset.induction_on with
  | empty => simp
  | cons a B ih => by_cases h : a.1 = i <;> simp [h]

omit [DecidableEq P] in
private theorem basicDelivery_map_basic (B : Multiset (P × M)) :
    basicDelivery (B.map fun (p, m) => (p, Message.basic m)) = B := by
  induction B using Multiset.induction_on with
  | empty => simp [basicDelivery]
  | cons a B ih => simpa [basicDelivery] using ih

omit [DecidableEq P] in
private theorem basicDelivery_map_ack (R : Multiset P) :
    basicDelivery (R.map fun p => (p, (Message.ack : Message M))) = 0 := by
  induction R using Multiset.induction_on with
  | empty => simp [basicDelivery]
  | cons a R ih => simpa [basicDelivery] using ih


omit [DecidableEq P] in
private theorem basicDelivery_add (X Y : Multiset (P × Message M)) :
    basicDelivery (X + Y) = basicDelivery X + basicDelivery Y :=
  Multiset.filterMap_add _ _ _

open Classical in
-- Deficit accounting survives a transition whose filter discards nothing.
private theorem accounting_of_tr [Fintype P] [DecidableEq M] {π : Protocol G Q M}
    {active : Q → Prop} {root : P} {C D : Config P (State P Q) (Message M)}
    {e : Event P (Message M)} (hC : Accounting C) (htr : (overlay π active root).lts.Tr C e D)
    (hf : (overlay π active root).trans e.proc (C.state e.proc) e.delivered =
      step π active root e.proc (C.state e.proc) e.delivered) : Accounting D := by
  have hchan := chan_add_of_tr htr hf
  have hstate := state_of_tr htr hf
  have hle := htr.1
  obtain ⟨p, A⟩ := e
  dsimp only at hchan hstate hle
  set c := ∑ j, ((A.filter (·.1 = j)).map Prod.snd).count (Message.ack : Message M) with hc
  have hcA : ∀ inst, (@Multiset.filter _ (fun x : P × Message M => x.2 = .ack) inst A).card = c :=
    fun inst => (sum_count_ack A).symm
  have hnew := step_fst' π active root p (C.state p) A c hcA
  have hout := step_snd' π active root p (C.state p) A c hcA
  set out := (step π active root p (C.state p) A).2 with hout_def
  set new := (step π active root p (C.state p) A).1 with hnew_def
  set bout := (basicStep π p (C.state p) A).2 with hbout
  set inc := (basicDelivery A).map Prod.fst with hinc
  set eng := (if p ≠ root ∧ (C.state p).parent = none then inc.toList.head? else none) with heng
  set pp := (C.state p).parent.or eng with hpp
  set det := ¬active (basicStep π p (C.state p) A).1 ∧
    (C.state p).deficit - c + bout.card = 0 with hdet
  -- The acknowledgements delivered to `p` are owed to it.
  have hcle : c ≤ (C.state p).deficit := by
    have h1 : c ≤ ∑ j, (C.chan j p).count .ack :=
      Finset.sum_le_sum fun j _ => Multiset.count_le_of_le _ (hle j)
    have h2 := hC p
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at h2
    omega
  intro i
  -- Channel equations, summed over the other end.
  have hB : ∀ j, (basicMessages (D.chan i j)).card +
      (if j = p then (basicMessages ((A.filter (·.1 = i)).map Prod.snd)).card else 0) =
      (basicMessages (C.chan i j)).card +
        if i = p then (basicMessages ((out.filter (·.1 = j)).map Prod.snd)).card else 0 :=
    fun j => by
      simpa only [card_basicMessages_add, card_basicMessages_ite] using
        congrArg (fun X => (basicMessages X).card) (hchan i j)
  have hK : ∀ j, (D.chan j i).count .ack +
      (if i = p then ((A.filter (·.1 = j)).map Prod.snd).count .ack else 0) =
      (C.chan j i).count .ack +
        if j = p then ((out.filter (·.1 = i)).map Prod.snd).count .ack else 0 :=
    fun j => by
      simpa only [Multiset.count_add, apply_ite (Multiset.count (Message.ack : Message M)),
        Multiset.count_zero] using congrArg (Multiset.count (Message.ack : Message M)) (hchan j i)
  have hBs := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hB j
  have hKs := Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => hK j
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_ite_eq'] at hBs hKs
  have hTs := sum_update_add C.state p new
    (fun st : State P Q => if st.parent = some i then 1 else 0)
  rw [← hstate] at hTs
  -- What the step delivers and sends.
  have hbA : (basicMessages ((A.filter (·.1 = i)).map Prod.snd)).card = inc.count i :=
    card_basicMessages_filter A i
  have hbOut : ∑ j, (basicMessages ((out.filter (·.1 = j)).map Prod.snd)).card = bout.card := by
    rw [sum_card_basicMessages, hout, basicDelivery_add, basicDelivery_add, basicDelivery_map_basic,
      basicDelivery_map_ack]
    split_ifs
    · rw [basicDelivery_map_ack, add_zero, add_zero]
    · simp [basicDelivery]
  have hkOut : ((out.filter (·.1 = i)).map Prod.snd).count .ack =
      (inc - (eng.toList : Multiset P)).count i +
        if det then ((pp.toList : List P) : Multiset P).count i else 0 := by
    rw [hout]
    split_ifs
    · simp only [Multiset.filter_add, Multiset.map_add, Multiset.count_add, count_ack_map_basic,
        count_ack_map_ack, zero_add]
    · simp only [Multiset.filter_add, Multiset.map_add, Multiset.count_add, count_ack_map_basic,
        count_ack_map_ack, zero_add, add_zero]
  have hE : (inc - (eng.toList : Multiset P)).count i +
      ((eng.toList : List P) : Multiset P).count i = inc.count i := by
    have hle' : ((eng.toList : List P) : Multiset P) ≤ inc := by
      rw [heng]
      split_ifs
      · exact head?_toList_le inc
      · exact Multiset.zero_le _
    rw [Multiset.count_sub]
    have := Multiset.count_le_of_le i hle'
    omega
  have hPP : ((pp.toList : List P) : Multiset P).count i =
      (((C.state p).parent.toList : List P) : Multiset P).count i +
        ((eng.toList : List P) : Multiset P).count i := by
    rw [hpp, heng]
    cases hsp : (C.state p).parent with
    | none => simp
    | some x => simp
  have hTold : (if (C.state p).parent = some i then 1 else 0) =
      (((C.state p).parent.toList : List P) : Multiset P).count i := (count_toList_option _ _).symm
  have hpar : new.parent = if det then none else pp := by
    rw [hnew]
  have hTnew : (if new.parent = some i then 1 else 0) =
      if det then 0 else ((pp.toList : List P) : Multiset P).count i := by
    by_cases hd : det
    · simp [hpar, hd]
    · simp only [hpar, hd, ite_false]
      exact (count_toList_option pp i).symm
  have hD : (D.state i).deficit = if i = p then (C.state p).deficit - c + bout.card
      else (C.state i).deficit := by
    rw [hstate, Function.update_apply]
    split_ifs <;> simp [hnew]
  have hCi := hC i
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib] at hCi
  change (D.state i).deficit = _
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  simp only [Finset.mem_univ, ite_true] at hBs hKs
  by_cases hip : i = p
  · subst hip
    simp only [ite_true] at hBs hKs hD
    rw [← hc] at hKs
    by_cases hd : det <;> simp only [hd, ite_true, ite_false] at hkOut hTnew <;> omega
  · simp only [hip, ite_false, Finset.sum_const_zero] at hBs hKs hD
    by_cases hd : det <;> simp only [hd, ite_true, ite_false] at hkOut hTnew <;> omega

-- Basic messages travel along the edges of the computation network.
private def BasicShape (G : Digraph P) (C : Config P (State P Q) (Message M)) : Prop :=
  ∀ q j v, Message.basic v ∈ C.chan q j → G.Adj q j

open Classical in
private theorem overlay_trans (π : Protocol G Q M) (active : Q → Prop) (root i : P)
    (s : State P Q) (A : Multiset (P × Message M)) :
    (overlay π active root).trans i s A =
      ((step π active root i s A).1,
        (step π active root i s A).2.filter fun x => (network G).Adj i x.1) :=
  rfl

omit [DecidableEq P] in
-- The basic messages a step sends are those of the underlying step, to out-neighbours.
private theorem adj_of_mem_basicStep (π : Protocol G Q M) (i : P) (s : State P Q)
    (A : Multiset (P × Message M)) {x : P × M} (hx : x ∈ (basicStep π i s A).2) : G.Adj i x.1 := by
  unfold basicStep at hx
  split_ifs at hx
  · exact π.adj_of_mem_trans _ _ _ x hx
  · simp at hx

omit [DecidableEq P] in
-- A sender of a delivered basic message sent it.
private theorem exists_of_mem_incoming {A : Multiset (P × Message M)} {q : P}
    (hq : q ∈ (basicDelivery A).map Prod.fst) : ∃ v, (q, Message.basic v) ∈ A := by
  obtain ⟨y, hy, rfl⟩ := Multiset.mem_map.mp hq
  obtain ⟨⟨z, m⟩, hz, hzy⟩ := (Multiset.mem_filterMap _ _).mp hy
  cases m with
  | basic v =>
    simp only [Option.some.injEq] at hzy
    exact ⟨v, by rw [← hzy]; exact hz⟩
  | ack => simp at hzy

-- A message delivered from `q` was in the channel from `q`.
private theorem mem_chan_of_mem_delivered {C : Config P (State P Q) (Message M)} {p : P}
    {A : Multiset (P × Message M)} (hle : ∀ i, (A.filter (·.1 = i)).map Prod.snd ≤ C.chan i p)
    {q : P} {m : Message M} (h : (q, m) ∈ A) : m ∈ C.chan q p :=
  Multiset.mem_of_le (hle q) (Multiset.mem_map.mpr ⟨(q, m), Multiset.mem_filter.mpr ⟨h, rfl⟩, rfl⟩)

omit [DecidableEq P] in
-- The engaging sender, if any, delivered a basic message.
private theorem mem_incoming_of_engagement {c : Prop} {_ : Decidable c}
    {A : Multiset (P × Message M)} {q : P}
    (h : (if c then ((basicDelivery A).map Prod.fst).toList.head? else none) = some q) :
    q ∈ (basicDelivery A).map Prod.fst := by
  split_ifs at h
  · exact Multiset.mem_toList.mp (List.mem_of_mem_head? h)

omit [DecidableEq P] in
private theorem mem_of_mem_ite_zero {α : Type*} {c : Prop} {_ : Decidable c} {S : Multiset α}
    {x : α} (h : x ∈ if c then S else 0) : x ∈ S := by
  split_ifs at h
  · exact h
  · simp at h

-- On configurations where basic messages follow the network and parents are in-neighbours, the
-- overlay's filter discards nothing.
private theorem trans_eq_step {π : Protocol G Q M} {active : Q → Prop} {root : P}
    {C : Config P (State P Q) (Message M)} (hT : ParentTree G active root C)
    (hS : BasicShape G C) {p : P} {A : Multiset (P × Message M)}
    (hle : ∀ i, (A.filter (·.1 = i)).map Prod.snd ≤ C.chan i p) :
    (overlay π active root).trans p (C.state p) A = step π active root p (C.state p) A := by
  classical
  rw [overlay_trans]
  refine Prod.ext rfl (Multiset.filter_eq_self.mpr fun x hx => ?_)
  have hinc : ∀ q, q ∈ (basicDelivery A).map Prod.fst → (network G).Adj p q := by
    intro q hq
    obtain ⟨v, hv⟩ := exists_of_mem_incoming hq
    exact Or.inr (hS q p v (mem_chan_of_mem_delivered hle hv))
  rw [step_snd] at hx
  simp only [Multiset.mem_add, Multiset.mem_map] at hx
  rcases hx with (⟨y, hy, rfl⟩ | ⟨q, hq, rfl⟩) | hx
  · exact Or.inl (adj_of_mem_basicStep π p (C.state p) A hy)
  · exact hinc q (Multiset.mem_of_le (Multiset.sub_le_self _ _) hq)
  · obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp (mem_of_mem_ite_zero hx)
    have hq' := Option.mem_toList.mp (Multiset.mem_coe.mp hq)
    cases hpar : (C.state p).parent with
    | some j =>
      rw [hpar, Option.some_or, Option.some.injEq] at hq'
      subst hq'
      exact Or.inr (hT.2.1 p j hpar).1
    | none =>
      rw [hpar, Option.none_or] at hq'
      exact hinc q (mem_incoming_of_engagement hq')


-- Basic messages keep following the network through a transition whose filter discards nothing.
private theorem basicShape_of_tr [DecidableEq M] {π : Protocol G Q M} {active : Q → Prop}
    {root : P} {C D : Config P (State P Q) (Message M)} {e : Event P (Message M)}
    (hS : BasicShape G C) (htr : (overlay π active root).lts.Tr C e D)
    (hf : (overlay π active root).trans e.proc (C.state e.proc) e.delivered =
      step π active root e.proc (C.state e.proc) e.delivered) : BasicShape G D := by
  classical
  intro q j v hv
  have hv' := (chan_add_of_tr htr hf q j).symm ▸ Multiset.mem_add.mpr (Or.inl hv)
  rcases Multiset.mem_add.mp hv' with hC | hO
  · exact hS q j v hC
  · split_ifs at hO with hq
    · subst hq
      obtain ⟨⟨j', m⟩, hm, rfl⟩ := Multiset.mem_map.mp hO
      obtain ⟨hmo, rfl⟩ := Multiset.mem_filter.mp hm
      rw [step_snd] at hmo
      simp only [Multiset.mem_add, Multiset.mem_map] at hmo
      rcases hmo with (⟨y, hy, hyx⟩ | ⟨r, -, hr⟩) | hmo
      · simp only [Prod.mk.injEq] at hyx
        rw [← hyx.1]
        exact adj_of_mem_basicStep π _ _ _ hy
      · simp at hr
      · obtain ⟨r, -, hr⟩ := Multiset.mem_map.mp (mem_of_mem_ite_zero hmo)
        simp at hr
    · simp at hO

omit [DecidableEq P] in
private theorem no_self_parent {G : Digraph P} {active : Q → Prop} {root : P}
    {C : Config P (State P Q) (Message M)} (hT : ParentTree G active root C) (i : P) :
    (C.state i).parent ≠ some i := by
  intro hi
  have key : ∀ x, Relation.ReflTransGen (fun p q => (C.state p).parent = some q) x root →
      x = i → False := by
    intro x hx
    induction hx using Relation.ReflTransGen.head_induction_on with
    | refl =>
      intro h
      rw [← h, hT.1] at hi
      exact absurd hi (by simp)
    | head hxy _ ih =>
      intro h
      subst h
      rw [hi, Option.some.injEq] at hxy
      exact ih hxy.symm
  obtain ⟨-, hchain⟩ := hT.2.1 i i hi
  exact key i hchain rfl

omit [DecidableEq P] in
-- A parent chain to the root that avoids the children of `p` survives a change of `p`'s parent.
private theorem chain_transfer {R R' : P → P → Prop} {p root : P}
    (hRR : ∀ y z, y ≠ p → R y z → R' y z) (hnochild : ∀ y, ¬R y p) {x : P} (hx : x ≠ p)
    (h : Relation.ReflTransGen R x root) : Relation.ReflTransGen R' x root := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact .refl
  | @head a c hac _ ih =>
    have hc : c ≠ p := fun hcp => hnochild a (hcp ▸ hac)
    exact .head (hRR a c hx hac) (ih hc)

-- Under deficit accounting, a process with zero deficit is nobody's parent.
private theorem parent_ne_of_deficit_eq_zero [Fintype P] [DecidableEq M]
    {C : Config P (State P Q) (Message M)} (hC : Accounting C) {i : P}
    (hi : (C.state i).deficit = 0) (y : P) : (C.state y).parent ≠ some i := by
  intro hy
  have h := hC i
  rw [hi, eq_comm, Finset.sum_eq_zero_iff] at h
  have := h y (Finset.mem_univ y)
  rw [ite_eq_left hy] at this
  omega

-- Under deficit accounting, a process with a basic message in transit has positive deficit.
private theorem deficit_pos_of_basic [Fintype P] [DecidableEq M]
    {C : Config P (State P Q) (Message M)} (hC : Accounting C) {j k : P} {v : M}
    (hv : Message.basic v ∈ C.chan j k) : 0 < (C.state j).deficit := by
  rw [hC j]
  have h1 : 0 < (basicMessages (C.chan j k)).card :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨v, (Multiset.mem_filterMap _ _).mpr ⟨_, hv, rfl⟩⟩
  have h2 := Finset.single_le_sum (f := fun x => (basicMessages (C.chan j x)).card +
      (C.chan x j).count .ack + if (C.state x).parent = some j then 1 else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
  omega


-- Under deficit accounting, a process with an acknowledgement in transit to it has positive
-- deficit.
private theorem deficit_pos_of_ack [Fintype P] [DecidableEq M]
    {C : Config P (State P Q) (Message M)} (hC : Accounting C) {j k : P}
    (hm : (Message.ack : Message M) ∈ C.chan j k) : 0 < (C.state k).deficit := by
  rw [hC k]
  have h1 : 0 < (C.chan j k).count .ack := Multiset.count_pos.mpr hm
  have h2 := Finset.single_le_sum (f := fun x => (basicMessages (C.chan k x)).card +
      (C.chan x k).count .ack + if (C.state x).parent = some k then 1 else 0)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

open Classical in
-- The parent tree survives a transition whose filter discards nothing.
private theorem parentTree_of_tr [Fintype P] [DecidableEq M] {π : Protocol G Q M}
    {active : Q → Prop} {root : P}
    (hdiffusing : ∀ i q, ¬active q → ¬active (π.trans i q 0).1 ∧ (π.trans i q 0).2 = 0)
    {C D : Config P (State P Q) (Message M)} {e : Event P (Message M)}
    (hC : Accounting C) (hT : ParentTree G active root C) (hS : BasicShape G C)
    (hD : Accounting D) (htr : (overlay π active root).lts.Tr C e D)
    (hf : (overlay π active root).trans e.proc (C.state e.proc) e.delivered =
      step π active root e.proc (C.state e.proc) e.delivered) :
    ParentTree G active root D := by
  have hstate := state_of_tr htr hf
  have hle := htr.1
  obtain ⟨p, A⟩ := e
  dsimp only at hstate hle
  set c := ∑ j, ((A.filter (·.1 = j)).map Prod.snd).count (Message.ack : Message M) with hc
  have hcA : ∀ inst, (@Multiset.filter _ (fun x : P × Message M => x.2 = .ack) inst A).card = c :=
    fun inst => (sum_count_ack A).symm
  have hnew := step_fst' π active root p (C.state p) A c hcA
  set new := (step π active root p (C.state p) A).1 with hnew_def
  set inc := (basicDelivery A).map Prod.fst with hinc
  set eng := (if p ≠ root ∧ (C.state p).parent = none then inc.toList.head? else none) with heng
  set det := ¬active (basicStep π p (C.state p) A).1 ∧
    (C.state p).deficit - c + (basicStep π p (C.state p) A).2.card = 0 with hdet
  have hpar : new.parent = if det then none else (C.state p).parent.or eng := by rw [hnew]
  have hloc : new.localState = (basicStep π p (C.state p) A).1 := by rw [hnew]
  have hdef : new.deficit = (C.state p).deficit - c + (basicStep π p (C.state p) A).2.card := by
    rw [hnew]
  have hDp : D.state p = new := by rw [hstate, Function.update_self]
  have hDo : ∀ j, j ≠ p → D.state j = C.state j := fun j hj => by
    rw [hstate, Function.update_of_ne hj]
  -- The engaging sender delivered a basic message along an edge, so it has positive deficit.
  have heng_adj : ∀ j, eng = some j → G.Adj j p ∧ 0 < (C.state j).deficit := by
    intro j hj
    obtain ⟨v, hv⟩ := exists_of_mem_incoming (mem_incoming_of_engagement hj)
    have hm := mem_chan_of_mem_delivered hle hv
    exact ⟨hS j p v hm, deficit_pos_of_basic hC hm⟩
  -- A process that engages was disengaged.
  have heng_p : ∀ j, eng = some j → p ≠ root ∧ (C.state p).parent = none := by
    intro j hj
    rw [heng] at hj
    split_ifs at hj with h
    exact h
  -- A process whose parent changes has no children.
  have hnochild : new.parent ≠ (C.state p).parent → ∀ y, (C.state y).parent ≠ some p := by
    intro hne y
    by_cases hd : det
    · have h0 : (D.state p).deficit = 0 := by rw [hDp, hdef]; exact hd.2
      by_cases hyp : y = p
      · subst hyp
        exact no_self_parent hT y
      · rw [← hDo y hyp]
        exact parent_ne_of_deficit_eq_zero hD h0 y
    · rw [hpar, ite_eq_right hd] at hne
      cases hp : (C.state p).parent with
      | some x => rw [hp, Option.some_or] at hne; exact absurd rfl hne
      | none =>
        rw [hp, Option.none_or] at hne
        obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp hne
        obtain ⟨hpr, -⟩ := heng_p j hj
        exact parent_ne_of_deficit_eq_zero hC (hT.2.2 p hpr hp).2 y
  refine ⟨?_, ?_, ?_⟩
  · by_cases hpr : p = root
    · subst hpr
      rw [hDp, hpar]
      split_ifs
      · rfl
      · rw [hT.1, Option.none_or, heng, ite_eq_right (fun h => h.1 rfl)]
    · rw [hDo root (Ne.symm hpr)]
      exact hT.1
  · intro i j hij
    by_cases hsame : new.parent = (C.state p).parent
    · have hall : ∀ y, (D.state y).parent = (C.state y).parent := fun y => by
        by_cases hy : y = p
        · subst hy
          rw [hDp]
          exact hsame
        · rw [hDo y hy]
      rw [hall] at hij
      obtain ⟨hadj, hchain⟩ := hT.2.1 i j hij
      exact ⟨hadj, Relation.ReflTransGen.mono (fun y z h => (hall y).trans h) _ _ hchain⟩
    · have hnc := hnochild hsame
      have hmove : ∀ y z, y ≠ p → (C.state y).parent = some z → (D.state y).parent = some z :=
        fun y z hy h => by rw [hDo y hy]; exact h
      by_cases hip : i = p
      · subst hip
        rw [hDp, hpar] at hij
        split_ifs at hij with hd
        cases hp : (C.state i).parent with
        | some x =>
          exact absurd (by rw [hpar, ite_eq_right hd, hp, Option.some_or]) hsame
        | none =>
          rw [hp, Option.none_or] at hij
          obtain ⟨hadj, hpos⟩ := heng_adj j hij
          have hDi : (D.state i).parent = some j := by
            rw [hDp, hpar, ite_eq_right hd, hp, Option.none_or]
            exact hij
          refine ⟨hadj, .head hDi ?_⟩
          by_cases hjr : j = root
          · subst hjr
            exact .refl
          · cases hpj : (C.state j).parent with
            | none => exact absurd (hT.2.2 j hjr hpj).2 (Nat.pos_iff_ne_zero.mp hpos)
            | some k =>
              have hji : j ≠ i := fun h => by
                subst h
                obtain ⟨hpr, hpn⟩ := heng_p _ hij
                exact absurd (hT.2.2 _ hpr hpn).2 (Nat.pos_iff_ne_zero.mp hpos)
              exact chain_transfer hmove hnc hji (hT.2.1 j k hpj).2
      · rw [hDo i hip] at hij
        obtain ⟨hadj, hchain⟩ := hT.2.1 i j hij
        exact ⟨hadj, chain_transfer hmove hnc hip hchain⟩
  · intro i hir hi
    by_cases hip : i = p
    · subst hip
      rw [hDp] at hi ⊢
      by_cases hd : det
      · rw [hloc, hdef]
        exact hd
      · exfalso
        rw [hpar, ite_eq_right hd, Option.or_eq_none_iff] at hi
        obtain ⟨hpn, hen⟩ := hi
        obtain ⟨hpas, hd0⟩ := hT.2.2 i hir hpn
        have hinc0 : inc = 0 := by
          rw [heng, ite_eq_left ⟨hir, hpn⟩, List.head?_eq_none_iff, Multiset.toList_eq_nil] at hen
          exact hen
        have hA0 : A = 0 := by
          refine Multiset.eq_zero_of_forall_notMem fun ⟨j, m⟩ hjm => ?_
          cases m with
          | basic v =>
            have hj : j ∈ inc := Multiset.mem_map.mpr
              ⟨(j, v), (Multiset.mem_filterMap _ _).mpr ⟨(j, .basic v), hjm, rfl⟩, rfl⟩
            rw [hinc0] at hj
            exact Multiset.notMem_zero j hj
          | ack =>
            have := deficit_pos_of_ack hC (mem_chan_of_mem_delivered hle hjm)
            omega
        have hc0 : c = 0 := by
          rw [hc, hA0]
          simp
        have hb : basicStep π i (C.state i) A = π.trans i (C.state i).localState 0 := by
          rw [hA0]
          unfold basicStep
          simp [basicDelivery]
        obtain ⟨hpas', hsend⟩ := hdiffusing i _ hpas
        apply hd
        change ¬active (basicStep π i (C.state i) A).1 ∧
          (C.state i).deficit - c + (basicStep π i (C.state i) A).2.card = 0
        rw [hb, hc0, hd0, hsend]
        exact ⟨hpas', rfl⟩
    · rw [hDo i hip] at hi ⊢
      exact hT.2.2 i hir hi


-- The invariant of the safety proof holds initially.
private theorem inv_initial [Fintype P] [DecidableEq M] {π : Protocol G Q M}
    {active : Q → Prop} {root : P} (hinit : ∀ i q, q ∈ π.init i → (active q ↔ i = root))
    {C : Config P (State P Q) (Message M)} (h : (overlay π active root).IsInitial C) :
    Accounting C ∧ ParentTree G active root C ∧ BasicShape G C := by
  obtain ⟨hst, hch⟩ := h
  have hst' : ∀ i, (C.state i).localState ∈ π.init i ∧ (C.state i).deficit = 0 ∧
      (C.state i).parent = none := hst
  refine ⟨fun i => ?_, ⟨(hst' root).2.2, fun i j hij => ?_, fun i hi _ => ?_⟩, fun q j v hv => ?_⟩
  · simp [hch, (hst' _).2.1, (hst' _).2.2, basicMessages]
  · rw [(hst' i).2.2] at hij
    exact absurd hij (by simp)
  · exact ⟨fun ha => hi ((hinit i _ (hst' i).1).mp ha), (hst' i).2.1⟩
  · rw [hch] at hv
    exact absurd hv (Multiset.notMem_zero _)

-- The invariant of the safety proof survives every transition.
private theorem inv_of_tr [Fintype P] [DecidableEq M] {π : Protocol G Q M} {active : Q → Prop}
    {root : P}
    (hdiffusing : ∀ i q, ¬active q → ¬active (π.trans i q 0).1 ∧ (π.trans i q 0).2 = 0)
    {C D : Config P (State P Q) (Message M)} {e : Event P (Message M)}
    (hinv : Accounting C ∧ ParentTree G active root C ∧ BasicShape G C)
    (htr : (overlay π active root).lts.Tr C e D) :
    Accounting D ∧ ParentTree G active root D ∧ BasicShape G D := by
  obtain ⟨hC, hT, hS⟩ := hinv
  have hf := trans_eq_step (π := π) hT hS htr.1
  have hD := accounting_of_tr hC htr hf
  exact ⟨hD, parentTree_of_tr hdiffusing hC hT hS hD htr hf, basicShape_of_tr hS htr hf⟩

-- If the root is passive with zero deficit, the overlay is quiescent.
private theorem quiescent_of_detected [Fintype P] [DecidableEq M] {active : Q → Prop} {root : P}
    {C : Config P (State P Q) (Message M)} (hC : Accounting C) (hT : ParentTree G active root C)
    (hdet : Detected active root C) : Quiescent active C := by
  obtain ⟨hpas, hd0⟩ := hdet
  have hdis : ∀ i, (C.state i).parent = none := by
    intro i
    by_contra h
    obtain ⟨j, hj⟩ := Option.ne_none_iff_exists'.mp h
    rcases Relation.ReflTransGen.cases_tail (hT.2.1 i j hj).2 with hir | ⟨x, -, hx⟩
    · rw [← hir, hT.1] at hj
      exact absurd hj (by simp)
    · exact parent_ne_of_deficit_eq_zero hC hd0 x hx
  have hall : ∀ i, ¬active (C.state i).localState ∧ (C.state i).deficit = 0 := by
    intro i
    by_cases hir : i = root
    · subst hir
      exact ⟨hpas, hd0⟩
    · exact hT.2.2 i hir (hdis i)
  refine ⟨fun i => (hall i).1, fun i j => ?_⟩
  have hi := hC i
  rw [(hall i).2, eq_comm, Finset.sum_eq_zero_iff] at hi
  have hj := hC j
  rw [(hall j).2, eq_comm, Finset.sum_eq_zero_iff] at hj
  have h1 := hi j (Finset.mem_univ j)
  have h2 := hj i (Finset.mem_univ i)
  refine eq_zero_of_basicMessages_eq_zero (Multiset.card_eq_zero.mp ?_) ?_ <;> omega


end Safety


/-- **Safety of the Dijkstra–Scholten termination detection overlay.** Consider a finite network
of processes with a designated root, in which each process is active or passive, initially only
the root is active, and a passive process that receives nothing stays passive and sends no basic
message. Run the Dijkstra–Scholten overlay on it, with acknowledgements travelling along reverse
edges: each process counts its deficit, the basic messages it has sent and not yet seen
acknowledged; a process other than the root that has no parent takes the sender of one delivered
basic message as its parent and keeps the acknowledgement of that message; every other delivered
basic message is acknowledged at once; and a process that is passive with zero deficit
acknowledges its parent and releases it. Then every configuration reached by a finite execution
has the following properties. The deficit of each process $i$ equals the number of basic messages
in transit from $i$, plus the number of acknowledgements in transit to $i$, plus the number of
processes whose parent is $i$. The root has no parent; whenever a process $j$ is the parent of a
process $i$, the network has an edge from $j$ to $i$ and following parents from $i$ leads to the
root; and every process other than the root that has no parent is passive with zero deficit. In
every step that can occur, the overlay sends every message that its step produces, all addressed
to neighbours in the network extended by its reverse edges. If the root is passive with zero
deficit, then every process is passive and every channel, for basic messages and for
acknowledgements alike, is empty.
Source: derived here, for Theorem 2 of E. W. Dijkstra and C. S. Scholten, "Termination detection
for diffusing computations", EWD687a, 1979, p. 5,
https://www.cs.utexas.edu/users/EWD/ewd06xx/EWD687a.PDF (the version read), with its deficit
invariants P0–P3 (pp. 1–2) and its tree of engagement edges (pp. 4–5), which are stated there for
a computation that an environment without incoming edges starts once, with acknowledgements that
a node may defer, deficits counted per edge, messages received one at a time, and termination as
the end of all messages; here the root is a process like any other, every basic message except
the engaging one is acknowledged at once, one step may deliver several messages, the deficit is
counted per process, and the conclusion also covers the acknowledgement channels and the messages
that the overlay sends. -/
theorem terminationDetection_safety
    {P Q M : Type*} [Fintype P] [DecidableEq P] [DecidableEq M]
    {G : Digraph P} (π : Protocol G Q M) (active : Q → Prop) (root : P)
    (hinit : ∀ i q, q ∈ π.init i → (active q ↔ i = root))
    (hdiffusing : ∀ i q, ¬active q →
      ¬active (π.trans i q 0).1 ∧ (π.trans i q 0).2 = 0) :
    ∀ C₀ es C Cs, (overlay π active root).IsExecution C₀ es C Cs →
      Accounting C ∧ ParentTree G active root C ∧
      (∀ e D, (overlay π active root).lts.Tr C e D →
        (overlay π active root).trans e.proc (C.state e.proc) e.delivered =
          step π active root e.proc (C.state e.proc) e.delivered) ∧
      (Detected active root C → Quiescent active C) := by
  intro C₀ es C Cs hex
  obtain ⟨hinit0, hexec⟩ := hex
  suffices h : ∀ {D es' D' Ds}, (overlay π active root).lts.Execution D es' D' Ds →
      Accounting D ∧ ParentTree G active root D ∧ BasicShape G D →
      Accounting D' ∧ ParentTree G active root D' ∧ BasicShape G D' by
    obtain ⟨hC, hT, hS⟩ := h hexec (inv_initial hinit hinit0)
    exact ⟨hC, hT, fun e D htr => trans_eq_step hT hS htr.1, quiescent_of_detected hC hT⟩
  intro D es' D' Ds hex hD
  induction hex with
  | refl => exact hD
  | stepL htr _ ih => exact ih (inv_of_tr hdiffusing hD htr)

end Cslib.Distributed.AsyncMessagePassing.DijkstraScholten
