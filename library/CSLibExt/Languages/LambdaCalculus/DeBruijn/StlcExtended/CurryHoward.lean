/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Languages.LambdaCalculus.DeBruijn.StlcExtended.Substitution
public import Cslib.Logics.Propositional.NaturalDeduction.Basic

/-!
# Curry–Howard for conjunction and implication

A context lists the types of the available parcels, newest first. A position names one
parcel, not one formula: two entries may have the same type. Both trees and terms use
these de Bruijn indices, so renaming a bound label does not change either object.
CSLib's finite sets of hypotheses suffice only after erasing the labels.
-/

@[expose] public section

namespace Cslib.Languages.LambdaCalculus.StlcExtended.CurryHoward

universe u

variable {Base : Type u} {Γ Δ : List (Ty Base)} {A : Ty Base}

/-- Types built from atoms by product and arrow alone. -/
def Simple : Ty Base → Prop
  | .base _ => True
  | .prod A B | .arr A B => Simple A ∧ Simple B
  | _ => False

/-- The product–arrow fragment of the extended calculus in a simple context. Checking
binder domains excludes intermediate types outside the fragment, even in a discarded branch. -/
def InFragment : {Γ : List (Ty Base)} → {A : Ty Base} → Tm Γ A → Prop
  | _, _, .var _ => True
  | _, _, .lam (A := A) t => Simple A ∧ InFragment t
  | _, _, .app f a | _, _, .pair f a => InFragment f ∧ InFragment a
  | _, _, .fst p | _, _, .snd p => InFragment p
  | _, _, _ => False

/-- Natural deductions with labelled assumptions. Implication introduction discharges
all uses of the newest parcel, including the case of no uses. -/
inductive Deduction : List (Ty Base) → Ty Base → Type u where
  | hyp {Γ : List (Ty Base)} {A : Ty Base} : Var Γ A → Deduction Γ A
  | impI {Γ : List (Ty Base)} {A B : Ty Base} :
      Simple A → Deduction (A :: Γ) B → Deduction Γ (.arr A B)
  | impE {Γ : List (Ty Base)} {A B : Ty Base} :
      Deduction Γ (.arr A B) → Deduction Γ A → Deduction Γ B
  | andI {Γ : List (Ty Base)} {A B : Ty Base} :
      Deduction Γ A → Deduction Γ B → Deduction Γ (.prod A B)
  | andEL {Γ : List (Ty Base)} {A B : Ty Base} : Deduction Γ (.prod A B) → Deduction Γ A
  | andER {Γ : List (Ty Base)} {A B : Ty Base} : Deduction Γ (.prod A B) → Deduction Γ B

/-- Read each rule as the corresponding typed term constructor. -/
def Deduction.term : {Γ : List (Ty Base)} → {A : Ty Base} → Deduction Γ A → Tm Γ A
  | _, _, .hyp x => .var x
  | _, _, .impI _ d => .lam d.term
  | _, _, .impE f a => .app f.term a.term
  | _, _, .andI d e => .pair d.term e.term
  | _, _, .andEL d => .fst d.term
  | _, _, .andER d => .snd d.term

def position : {Γ : List (Ty Base)} → {A : Ty Base} → Var Γ A → ℕ
  | _, _, .zero => 0
  | _, _, .succ x => position x + 1

/-- Positions of parcels with undischarged leaves. -/
def Deduction.uses : {Γ : List (Ty Base)} → {A : Ty Base} → Deduction Γ A → Set ℕ
  | _, _, .hyp x => {position x}
  | _, _, .impI _ d => {i | i + 1 ∈ d.uses}
  | _, _, .impE d e | _, _, .andI d e => d.uses ∪ e.uses
  | _, _, .andEL d | _, _, .andER d => d.uses

/-- Free positions for terms of the product–arrow fragment. -/
def free : {Γ : List (Ty Base)} → {A : Ty Base} → Tm Γ A → Set ℕ
  | _, _, .var x => {position x}
  | _, _, .lam t => {i | i + 1 ∈ free t}
  | _, _, .app f a | _, _, .pair f a => free f ∪ free a
  | _, _, .fst p | _, _, .snd p => free p
  | _, _, _ => ∅

namespace Deduction

def rename : {Γ Δ : List (Ty Base)} → Ren Γ Δ → {A : Ty Base} → Deduction Γ A → Deduction Δ A
  | _, _, ρ, _, .hyp x => .hyp (ρ x)
  | _, _, ρ, _, .impI h d => .impI h (rename (Var.lift ρ) d)
  | _, _, ρ, _, .impE f a => .impE (rename ρ f) (rename ρ a)
  | _, _, ρ, _, .andI d e => .andI (rename ρ d) (rename ρ e)
  | _, _, ρ, _, .andEL d => .andEL (rename ρ d)
  | _, _, ρ, _, .andER d => .andER (rename ρ d)

abbrev Replacement (Γ Δ : List (Ty Base)) := ∀ {A}, Var Γ A → Deduction Δ A

def lift (σ : Replacement Γ Δ) : Replacement (A :: Γ) (A :: Δ)
  | _, .zero => .hyp .zero
  | _, .succ x => rename (fun y => .succ y) (σ x)

/-- Graft a deduction at each open leaf, shifting its free labels past each discharge. -/
def graft : {Γ Δ : List (Ty Base)} → Replacement Γ Δ → {A : Ty Base} →
    Deduction Γ A → Deduction Δ A
  | _, _, σ, _, .hyp x => σ x
  | _, _, σ, _, .impI h d => .impI h (graft (lift σ) d)
  | _, _, σ, _, .impE f a => .impE (graft σ f) (graft σ a)
  | _, _, σ, _, .andI d e => .andI (graft σ d) (graft σ e)
  | _, _, σ, _, .andEL d => .andEL (graft σ d)
  | _, _, σ, _, .andER d => .andER (graft σ d)

def single (a : Deduction Γ A) : Replacement (A :: Γ) Γ
  | _, .zero => a
  | _, .succ x => .hyp x

end Deduction

/-- Contract one introduction–elimination detour anywhere in a deduction. -/
inductive Detour : {Γ : List (Ty Base)} → {A : Ty Base} → Deduction Γ A → Deduction Γ A → Prop
  | imp {Γ : List (Ty Base)} {A B : Ty Base} (h : Simple A) (d : Deduction (A :: Γ) B)
      (a : Deduction Γ A) : Detour (.impE (.impI h d) a) (d.graft a.single)
  | left {Γ : List (Ty Base)} {A B : Ty Base} (d : Deduction Γ A) (e : Deduction Γ B) :
      Detour (.andEL (.andI d e)) d
  | right {Γ : List (Ty Base)} {A B : Ty Base} (d : Deduction Γ A) (e : Deduction Γ B) :
      Detour (.andER (.andI d e)) e
  | impI {Γ : List (Ty Base)} {A B : Ty Base} (h : Simple A) {d e : Deduction (A :: Γ) B} :
      Detour d e → Detour (.impI h d) (.impI h e)
  | major {Γ : List (Ty Base)} {A B : Ty Base} {f g : Deduction Γ (.arr A B)} (a : Deduction Γ A) :
      Detour f g → Detour (.impE f a) (.impE g a)
  | minor {Γ : List (Ty Base)} {A B : Ty Base} (f : Deduction Γ (.arr A B)) {a b : Deduction Γ A} :
      Detour a b → Detour (.impE f a) (.impE f b)
  | andIL {Γ : List (Ty Base)} {A B : Ty Base} {d e : Deduction Γ A} (a : Deduction Γ B) :
      Detour d e → Detour (.andI d a) (.andI e a)
  | andIR {Γ : List (Ty Base)} {A B : Ty Base} (d : Deduction Γ A) {a b : Deduction Γ B} :
      Detour a b → Detour (.andI d a) (.andI d b)
  | andEL {Γ : List (Ty Base)} {A B : Ty Base} {d e : Deduction Γ (.prod A B)} :
      Detour d e → Detour (.andEL d) (.andEL e)
  | andER {Γ : List (Ty Base)} {A B : Ty Base} {d e : Deduction Γ (.prod A B)} :
      Detour d e → Detour (.andER d) (.andER e)

/-- Full β and projection contraction, not the extended calculus's eager evaluation. -/
inductive Contract : {Γ : List (Ty Base)} → {A : Ty Base} → Tm Γ A → Tm Γ A → Prop
  | beta {Γ : List (Ty Base)} {A B : Ty Base} (t : Tm (A :: Γ) B) (a : Tm Γ A) :
      Contract (.app (.lam t) a) (t.instantiate a)
  | left {Γ : List (Ty Base)} {A B : Ty Base} (a : Tm Γ A) (b : Tm Γ B) :
      Contract (.fst (.pair a b)) a
  | right {Γ : List (Ty Base)} {A B : Ty Base} (a : Tm Γ A) (b : Tm Γ B) :
      Contract (.snd (.pair a b)) b
  | lam {Γ : List (Ty Base)} {A B : Ty Base} {t u : Tm (A :: Γ) B} :
      Contract t u → Contract (.lam t) (.lam u)
  | appL {Γ : List (Ty Base)} {A B : Ty Base} {f g : Tm Γ (.arr A B)} (a : Tm Γ A) :
      Contract f g → Contract (.app f a) (.app g a)
  | appR {Γ : List (Ty Base)} {A B : Ty Base} (f : Tm Γ (.arr A B)) {a b : Tm Γ A} :
      Contract a b → Contract (.app f a) (.app f b)
  | pairL {Γ : List (Ty Base)} {A B : Ty Base} {a b : Tm Γ A} (t : Tm Γ B) :
      Contract a b → Contract (.pair a t) (.pair b t)
  | pairR {Γ : List (Ty Base)} {A B : Ty Base} (t : Tm Γ A) {a b : Tm Γ B} :
      Contract a b → Contract (.pair t a) (.pair t b)
  | fst {Γ : List (Ty Base)} {A B : Ty Base} {p q : Tm Γ (.prod A B)} :
      Contract p q → Contract (.fst p) (.fst q)
  | snd {Γ : List (Ty Base)} {A B : Ty Base} {p q : Tm Γ (.prod A B)} :
      Contract p q → Contract (.snd p) (.snd q)

open Cslib.Logic.PL Cslib.Logic.PL.NaturalDeduction

/-- Read a simple type as a formula. The fallback is unused on simple types. -/
def formula : Ty Base → Proposition Base
  | .base a => .atom a
  | .prod A B => .and (formula A) (formula B)
  | .arr A B => .imp (formula A) (formula B)
  | _ => .falsum

open Classical in
noncomputable def hypotheses : List (Ty Base) → Ctx Base
  | [] => ∅
  | A :: Γ => insert (formula A) (hypotheses Γ)

theorem mem_hypotheses (x : Var Γ A) : formula A ∈ hypotheses Γ := by
  classical
  induction x with
  | zero => simp [hypotheses]
  | succ _ ih => exact Finset.mem_insert_of_mem ih

open Classical in
/-- Forget which parcel of a given formula supplied each assumption. -/
noncomputable def Deduction.erase : {Γ : List (Ty Base)} → {A : Ty Base} →
    Deduction Γ A → Derivation ∅ (hypotheses Γ) (formula A)
  | _, _, .hyp x => .ass (mem_hypotheses x)
  | Γ, _, .impI _ d => .impI (hypotheses Γ) d.erase
  | _, _, .impE f a => .impE f.erase a.erase
  | _, _, .andI d e => .andI d.erase e.erase
  | _, _, .andEL d => .andE₁ d.erase
  | _, _, .andER d => .andE₂ d.erase

open Classical in
/-- Unlabelled deductions using only the fragment's rules and discharging only simple formulas. -/
def Plain : {Δ : Ctx Base} → {P : Proposition Base} → Derivation ∅ Δ P → Prop
  | _, _, .ass _ => True
  | _, _, .impI (A := P) _ d => (∃ A, Simple A ∧ formula A = P) ∧ Plain d
  | _, _, .impE d e | _, _, .andI d e => Plain d ∧ Plain e
  | _, _, .andE₁ d | _, _, .andE₂ d => Plain d
  | _, _, _ => False

end Cslib.Languages.LambdaCalculus.StlcExtended.CurryHoward
