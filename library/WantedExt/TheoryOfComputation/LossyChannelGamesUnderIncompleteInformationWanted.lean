/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Data.Fintype.Basic
public import CSLibExt.Computability.Distributed.LossyChannelGames

@[expose] public section

namespace WantedExt.TheoryOfComputation.LossyChannelGamesUnderIncompleteInformationWanted

open Cslib.Distributed.LossyChannelGames

/-- **Lossy channel game under incomplete information.** The two finite processes
start at their designated locations with empty channels and either process scheduled.
The finiteness assumptions restrict the location, channel, message and label sets
to finite sets; in particular there are only finitely many possible transition tuples.
The two label alphabets are kept disjoint, and the controllable labels belong to
the first alphabet. The observed channels must include every channel tested or
read by the first process.

A move of the scheduled process performs a guarded FIFO transition, permitting
subword loss both before and after it, and permits either next scheduler choice.
The observation gives the scheduler, the first location and, only on turns of
process $0$, the heads of the observed channels. On such turns, proposals and
responses use the labels enabled by **strong** steps: player $\exists$ may propose
an enabled controllable label, or $\bot$ if none exists or an uncontrollable label
is enabled. Player $\forall$ takes the proposed label or an enabled uncontrollable
one. On other turns the proposal is $\bot$ and any move is permitted.

Finite plays end without a move. For a visible priority function, the solving
predicate asks for a strategy depending only on the observations at turns of
process $0$ and the labels taken on those turns. Every infinite play following
it must have even least priority among the observations occurring infinitely
often (parity), or among all observations occurring (weak parity).

Source: Rayna Dimitrova and Bernd Finkbeiner, “Lossy Channel Games under
Incomplete Information,” EPTCS 112 (2013), 43–51, doi:10.4204/EPTCS.112.9. -/
def_wanted lossyChannelGameUnderIncompleteInformation
    (Q₀ Q₁ C M L₀ L₁ : Type)
    [_q₀Fin : Fintype Q₀] [_q₁Fin : Fintype Q₁]
    [_cFin : Fintype C] [_mFin : Fintype M]
    [_l₀Fin : Fintype L₀] [_l₁Fin : Fintype L₁]
    (start₀ : Q₀) (start₁ : Q₁)
    (δ₀ : Q₀ → L₀ → (C → ChannelGuard M) → (C → ChannelOperation M) → Q₀ → Prop)
    (δ₁ : Q₁ → L₁ → (C → ChannelGuard M) → (C → ChannelOperation M) → Q₁ → Prop)
    (ctrl : Set L₀) (observed : Set C)
    (_coverage : ∀ (q : Q₀) (a : L₀) (g : C → ChannelGuard M)
        (u : C → ChannelOperation M) (r : Q₀), δ₀ q a g u r →
        ∀ c : C, (g c ≠ .always ∨ ∃ m : M, u c = .read m) → c ∈ observed) :
    let W := C → List M
    let S := Bool × Q₀ × Q₁ × W
    let O := Bool × Q₀ × ({c : C // c ∈ observed} → Option M)
    let A := Sum L₀ L₁
    let R := S × Option L₀ × A
    let holdsGuard (g : ChannelGuard M) (w : List M) : Prop :=
      match g with
      | .always => True
      | .empty => w = []
      | .front m => w.head? = some m
    let performs (u : ChannelOperation M) (w v : List M) : Prop :=
      match u with
      | .keep => v = w
      | .write m => v = w ++ [m]
      | .read m => w = m :: v
    let fires (Q L : Type)
        (δ : Q → L → (C → ChannelGuard M) → (C → ChannelOperation M) → Q → Prop)
        (q : Q) (a : L) (r : Q) (w v : W) : Prop :=
      ∃ (g : C → ChannelGuard M) (u : C → ChannelOperation M),
        δ q a g u r ∧
          ∀ c : C, holdsGuard (g c) (w c) ∧ performs (u c) (w c) (v c)
    let strong (q₀ : Q₀) (q₁ : Q₁) (w : W) (a : A)
        (r₀ : Q₀) (r₁ : Q₁) (v : W) : Prop :=
      match a with
      | .inl x => r₁ = q₁ ∧ fires Q₀ L₀ δ₀ q₀ x r₀ w v
      | .inr x => r₀ = q₀ ∧ fires Q₁ L₁ δ₁ q₁ x r₁ w v
    let subword (v w : W) : Prop := ∀ c : C, List.Sublist (v c) (w c)
    let owns (p : Bool) (a : A) : Prop :=
      match a with
      | .inl _ => p = false
      | .inr _ => p = true
    let initial (s : S) : Prop :=
      match s with
      | (_, q₀, q₁, w) => q₀ = start₀ ∧ q₁ = start₁ ∧ ∀ c : C, w c = []
    let move (s : S) (a : A) (t : S) : Prop :=
      match s, t with
      | (p, q₀, q₁, w), (_, r₀, r₁, v) =>
        owns p a ∧ ∃ u z : W,
          subword u w ∧ strong q₀ q₁ u a r₀ r₁ z ∧ subword v z
    let observe (s : S) : O :=
      match s with
      | (p, q₀, _, w) =>
        (p, q₀, fun c => if p = false then (w c.val).head? else none)
    let enabled (o : O) (x : L₀) : Prop :=
      ∃ (q₀ : Q₀) (q₁ : Q₁) (w : W) (r₀ : Q₀) (r₁ : Q₁) (v : W),
        observe (false, q₀, q₁, w) = o ∧ strong q₀ q₁ w (.inl x) r₀ r₁ v
    let allowed (s : S) (b : Option L₀) : Prop :=
      let en := enabled (observe s)
      match s.1, b with
      | false, some x => en x ∧ x ∈ ctrl
      | false, none =>
        (¬ ∃ x : L₀, en x ∧ x ∈ ctrl) ∨ (∃ x : L₀, en x ∧ x ∉ ctrl)
      | true, none => True
      | true, some _ => False
    let legalRound (s : S) (b : Option L₀) (a : A) (t : S) : Prop :=
      allowed s b ∧ move s a t ∧
        (match a with
         | .inl x => (b = some x ∧ x ∈ ctrl) ∨ (enabled (observe s) x ∧ x ∉ ctrl)
         | .inr _ => True)
    let legalHistory (rs : List R) (t : S) : Prop :=
      let z := rs.foldr (fun (r : R) (tail : S × Prop) =>
        (r.1, legalRound r.1 r.2.1 r.2.2 tail.1 ∧ tail.2)) (t, True)
      initial z.1 ∧ z.2
    let finitePlay (rs : List R) (t : S) : Prop :=
      legalHistory rs t ∧ ¬ ∃ (a : A) (s : S), move t a s
    let infinitePlay (s : Nat → S) (b : Nat → Option L₀) (a : Nat → A) : Prop :=
      initial (s 0) ∧ ∀ i : Nat, legalRound (s i) (b i) (a i) (s (i + 1))
    let H := {h : List R × S // legalHistory h.1 h.2 ∧ h.2.1 = false}
    let Strategy := (h : H) → {b : Option L₀ // allowed h.val.2 b}
    let view (rs : List R) : List (O × L₀) :=
      rs.filterMap fun r =>
        match r.1.1, r.2.2 with
        | false, .inl x => some (observe r.1, x)
        | _, _ => none
    let based (σ : Strategy) : Prop :=
      ∀ h k : H, view h.val.1 = view k.val.1 →
        observe h.val.2 = observe k.val.2 → (σ h).val = (σ k).val
    let follows (σ : Strategy) (s : Nat → S) (b : Nat → Option L₀)
        (a : Nat → A) : Prop :=
      ∀ (i : Nat) (h : H),
        h.val = ((List.range i).map (fun j => (s j, b j, a j)), s i) →
          b i = (σ h).val
    let objective (weak : Bool) (n : Nat) (pr : O → Fin (n + 1))
        (s : Nat → S) : Prop :=
      let relevant (o : O) : Prop :=
        if weak = true then ∃ i : Nat, observe (s i) = o
        else ∀ i : Nat, ∃ j : Nat, i ≤ j ∧ observe (s j) = o
      ∃ o : O, relevant o ∧ (pr o).val % 2 = 0 ∧
        ∀ o' : O, relevant o' → pr o ≤ pr o'
    let wins (weak : Bool) (n : Nat) (pr : O → Fin (n + 1)) (σ : Strategy) : Prop :=
      ∀ (s : Nat → S) (b : Nat → Option L₀) (a : Nat → A),
        infinitePlay s b a → follows σ s b a → objective weak n pr s
    let solvable (weak : Bool) (n : Nat) (pr : O → Fin (n + 1)) : Prop :=
      ∃ σ : Strategy, based σ ∧ wins weak n pr σ
    {G : ChannelGameData S O L₀ L₁ //
      G.initial = initial ∧ G.move = move ∧ G.observe = observe ∧
      G.enabled = enabled ∧ G.allowed = allowed ∧ G.legalRound = legalRound ∧
      G.legalHistory = legalHistory ∧ G.finitePlay = finitePlay ∧
      G.infinitePlay = infinitePlay ∧ G.solvable = solvable}

end WantedExt.TheoryOfComputation.LossyChannelGamesUnderIncompleteInformationWanted
