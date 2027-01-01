/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.FreeCellAnchors
public import CSLibExt.Complexity.NPComplete.FreeCellMacroRel
public import Mathlib.Data.Multiset.Bind

/-!
# FreeCell profiles

A slot holds a fixed prefix and a matching interval of one lane. A free slot may be reserved
empty. Stock is the multiset of mobile cards outside the reserved slots.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal

open List Relation

abbrev Point := Bool × ℕ
abbrev Stock := Multiset Point

def point (x : Card) : Point := (lane x, x.2)

def band (l : Bool) (u b : ℕ) : Stock :=
  ↑((List.range' u (b - u)).map fun r => (l, r))

@[ext] structure GSlot where
  base : List Card
  l : Bool
  b : ℕ
  u : ℕ
  deriving DecidableEq

def GSlot.free (l : Bool) (b u : ℕ) : GSlot := ⟨[], l, b, u⟩
def GSlot.tip (a : GSlot) : Point := (a.l, a.u)
def GSlot.cards (a : GSlot) : Stock := band a.l a.u a.b
def GSlot.atTip (a : GSlot) (u : ℕ) : GSlot := {a with u}
def GSlot.empty (a : GSlot) : Prop := a.base = [] ∧ a.u = a.b
instance instDecidableGSlotEmpty (a : GSlot) : Decidable a.empty := by
  unfold GSlot.empty; infer_instance

def pileSlot (p : List Card) : GSlot :=
  let f := fixedPart p
  let x := p.reverse.headD (0, 0)
  ⟨f, lane x, if f = [] then (p.headD (0, 0)).2 + 1 else (f.reverse.headD (0, 0)).2, x.2⟩

@[ext] structure Profile where
  cols : Multiset GSlot
  stock : Stock

def profile (s : State) : Profile := ⟨↑(s.1.map pileSlot), ↑(s.2.map point)⟩
def Profile.tips (P : Profile) : Stock := P.cols.map GSlot.tip
def Profile.inventory (P : Profile) : Stock := P.cols.bind GSlot.cards + P.stock
def Profile.live (P : Profile) : Profile := ⟨P.cols.filter (fun a => ¬a.empty), P.stock⟩
def Profile.add (P : Profile) (a : GSlot) : Profile := ⟨a ::ₘ P.cols, P.stock⟩
def Profile.settled (P : Profile) : Prop :=
  ∀ a ∈ P.cols, ∀ x, a.u = x + 1 → (a.l, x) ∉ P.stock

def gw (i : FreeCellInstance) := min i.2.1 (4 * i.1)
def gc (i : FreeCellInstance) := min i.2.2.1 (4 * i.1)
def Profile.spare (P : Profile) (i : FreeCellInstance) := gw i - P.cols.card

def Profile.OK (P : Profile) (i : FreeCellInstance) : Prop :=
  P.cols.card ≤ gw i ∧ (∀ a ∈ P.cols, 1 ≤ a.u ∧ a.u ≤ a.b ∧ a.b ≤ i.1 + 1) ∧
  (∀ z ∈ P.stock, 1 ≤ z.2 ∧ z.2 ≤ i.1) ∧ (∀ z, P.inventory.count z ≤ 2)

def Profile.Physical (P : Profile) (i : FreeCellInstance) : Prop :=
  P.OK i ∧ P.stock.card ≤ gc i

inductive GMove : Profile → Profile → Prop
  | cell (T : Multiset GSlot) (K : Stock) (a : GSlot) (x : ℕ) (h : a.u = x + 1) :
      GMove ⟨a ::ₘ T, (a.l, x) ::ₘ K⟩ ⟨a.atTip x ::ₘ T, K⟩
  | reserve (P : Profile) (l : Bool) (b : ℕ) : GMove P (P.add (.free l b b))
  | exchange (T : Multiset GSlot) (K : Stock) (a d : GSlot) (hl : a.l = d.l)
      (he : a.u + 1 = d.u) (hb : d.u ≤ a.b) :
      GMove ⟨a ::ₘ d ::ₘ T, K⟩ ⟨a.atTip d.u ::ₘ d.atTip a.u ::ₘ T, K⟩

def PhysStep (i : FreeCellInstance) (P Q : Profile) : Prop :=
  P.Physical i ∧ Q.Physical i ∧ (GMove P Q ∨ GMove Q P)

end MetaMathlibExt.Complexity.NPComplete.FreeCell.Internal
