/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Short.ClosestShortRoot
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Input.ClosestNamedSearch
public import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Input.ClosestTimeConditional

@[expose] public section

/-! # Join the outer short search to its canonical root initialization -/

namespace Cslib.Complexity.ClosestShortRoot

open Function _root_.Turing Computability MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding
open MetaMathlibExt.BitstringEncoding
open Cslib.Complexity.PermutationConsensus Cslib.Complexity.ClosestAssembly
open Cslib.Complexity.PermutationConsensus.ClosestSearch

/- The outer program starts with a single exact framed pending node, and returns its bit before
halting. Its step bound can contain a fixed polynomial in the numeric threshold. -/
structure OuterReturn (J A : Type) [DecidableEq J] where
  input : J
  output : J
  entry : A
  exit : A
  prog : A → TM2.Stmt (fun _ : J => Bool) A Bool
  halt_exit : prog exit = .halt
  coeff : ℕ
  degree : ℕ
  exponent : ℕ
  runs : ∀ x xs d, wellFormed (x::xs) = true →
    ∃ w S, RunLe prog (coeff*((bitEncode (x::xs)).length+d+1)^degree*factor exponent d)
      ⟨some entry,false,update (fun _ => []) input (delimit (rootPayload (x::xs) x d))⟩
      ⟨some exit,w,S⟩ ∧ S output = [accepts (.moves .shortBlock) .closest none (x::xs,d)]

inductive JointK (J : Type) | root (k : K) | host (j : J) | degree
  deriving DecidableEq, Fintype

inductive JointLab (A : Type) | root (l : Lab) | host (a : A) | startHost
  deriving DecidableEq, Fintype

section Join

variable {J A : Type} [DecidableEq J] (Q : OuterReturn J A)

def rootKey (k : K) : JointK J := if k = .pending then .host Q.input else .root k

def rootEmb : SEmb (fun _ : K => Bool) (fun _ : JointK J => Bool) where
  e := rootKey Q
  inj a b h := by
    by_cases ha : a = .pending <;> by_cases hb : b = .pending <;> simp_all [rootKey]
  ι _ := Equiv.refl Bool

def hostEmb : SEmb (fun _ : J => Bool) (fun _ : JointK J => Bool) where
  e := .host
  inj _ _ h := JointK.host.inj h
  ι _ := Equiv.refl Bool

def rootLab : Lab → JointLab A
  | .done => .startHost
  | l => .root l

/- Initialization and outer DFS share the pending tape; their other work tapes are disjoint. -/
def jointProg : JointLab A → TM2.Stmt (fun _ : JointK J => Bool) (JointLab A) Bool
  | .root l => mapS (rootEmb Q) rootLab (prog l)
  | .host a => mapS hostEmb JointLab.host (Q.prog a)
  | .startHost => .peek .degree (fun _ _ => false) (.goto fun _ => .host Q.entry)

private theorem root_embeds : Embeds (rootEmb Q) rootLab prog (jointProg Q) := by
  intro l
  cases l <;> first | exact Or.inl rfl | exact Or.inr rfl

private theorem host_embeds : Embeds hostEmb JointLab.host Q.prog (jointProg Q) := fun _ =>
  Or.inl rfl

private theorem rootTime_le (L d : ℕ) : time L d ≤ 50*(L+d+1)^2 := by
  let u := L+d+1
  have h1 : 1 ≤ u := by dsimp [u]; omega
  have hu : u ≤ u^2 := by
    simpa only [Nat.mul_one,pow_two] using Nat.mul_le_mul_left u h1
  have hC : (d+1)*(9*d+10) ≤ 10*u^2 := by
    calc
      _ ≤ u*(10*u) := Nat.mul_le_mul (by dsimp [u]; omega) (by dsimp [u]; omega)
      _ = _ := by ring
  change (d+1)*(9*d+10)+40*u ≤ 50*u^2
  have h := Nat.mul_le_mul_left 40 hu
  omega

private lemma time_combined (C k c L d : ℕ) :
    time L d + 1 + C*(L+d+1)^k*factor c d ≤
      (C+51)*(L+1)^(k+2)*factor (c+(k+2)) d := by
  let u := L+d+1
  have hu : 1 ≤ u := by dsimp [u]; omega
  have hsq : 1 ≤ u^2 := Nat.pow_pos (by omega)
  have hRoot : time L d + 1 ≤ 51*u^2 := by
    have h := rootTime_le L d
    change time L d ≤ 50*u^2 at h
    omega
  have hf : 1 ≤ factor c d := Nat.pow_pos (by omega)
  have h0 := hRoot.trans (Nat.mul_le_mul_left 51
    (Nat.pow_le_pow_right hu (show 2 ≤ k+2 by omega)))
  have h1 := Nat.mul_le_mul_right (factor c d) (Nat.mul_le_mul_left C (Nat.pow_le_pow_right hu
    (show k ≤ k+2 by omega)))
  calc
    _ ≤ (51*u^(k+2))*factor c d + C*u^(k+2)*factor c d := by
      apply Nat.add_le_add _ h1
      exact h0.trans (by simpa only [Nat.mul_one] using Nat.mul_le_mul_left (51*u^(k+2)) hf)
    _ = (C+51)*(u^(k+2)*factor c d) := by ring
    _ ≤ (C+51)*((L+1)^(k+2)*factor (c+(k+2)) d) :=
      Nat.mul_le_mul_left _ (absorb_parameter_poly L d (k+2) c)
    _ = _ := by rw [Nat.mul_assoc]

private lemma joint_run (x : List ℕ) (xs : List (List ℕ)) (d : ℕ)
    (wf : wellFormed (x::xs) = true) :
    ∃ v T, RunLe (jointProg Q) ((Q.coeff+51)*((bitEncode (x::xs)).length+1)^(Q.degree+2)*
        factor (Q.exponent+(Q.degree+2)) d)
      ⟨some (.root start),false,namedInput (.root .rows) (.root threshold) .degree (x::xs) d⟩
      ⟨some (.host Q.exit),v,T⟩ ∧ T (.host Q.output) = [accepts (.moves .shortBlock) .closest none
        (x::xs,d)] := by
  let S : JointK J → List Bool := namedInput (.root .rows) (.root threshold) .degree (x::xs) d
  have hS : Agree (rootEmb Q) (initial (x::xs) d) S := by
    intro k
    change S (rootKey Q k) = ((initial (x::xs) d) k).map id
    rw [List.map_id]
    cases k with
    | clock a =>
      cases a with
      | out => rfl
      | order a => cases a with
        | temp => rfl
        | work side => cases side <;> rfl
        | word side => cases side <;> rfl
    | pending => rfl
    | _ => rfl
  obtain ⟨v,T,hR,hPending,hFrame⟩ := run_embedded (rootEmb Q) rootLab (root_embeds Q)
    x xs d false S hS
  have hP : T (.host Q.input) = delimit (rootPayload (x::xs) x d) := by
    change T (.host Q.input) = (delimit (rootPayload (x::xs) x d)).map id at hPending
    simpa only [List.map_id] using hPending
  have hAgree : Agree hostEmb (update (fun _ => []) Q.input (delimit (rootPayload (x::xs) x d))) T
    := by
    intro j
    change T (.host j) = (update (fun _ => []) Q.input (delimit (rootPayload (x::xs) x d)) j).map id
    rw [List.map_id]
    by_cases hj : j = Q.input
    · rw [hj,update_self,hP]
    · rw [update_of_ne hj]
      have hn (k : K) : (rootEmb Q).e k ≠ .host j := by
        change rootKey Q k ≠ .host j
        by_cases hk : k = .pending <;> simp [rootKey,hk,Ne.symm hj]
      rw [hFrame (.host j) hn]
      rfl
  have hReset : Run (jointProg Q) 1 ⟨some .startHost,v,T⟩ ⟨some (.host Q.entry),false,T⟩ :=
    Run.single rfl
  obtain ⟨w,U,hHost,hOut⟩ := Q.runs x xs d wf
  obtain ⟨V,hOther,hMap,_⟩ := runLe_embed JointLab.host (host_embeds Q) hHost hAgree
  have hB := hMap Q.output
  change V (.host Q.output) = (U Q.output).map id at hB
  rw [hOut,List.map_id] at hB
  exact ⟨w,V,((hR.trans (hReset.le le_rfl)).trans hOther).mono (time_combined _ _ _ _ _),hB⟩

/- The verified named machine meets the polynomial envelope of the raw-input assembler. -/
noncomputable def namedSearch : NamedSearch .shortBlock (JointK J) (JointLab A) where
  rows := .root .rows
  threshold := .root threshold
  degree := .degree
  output := .host Q.output
  rt := by intro h; cases h
  rn := by intro h; cases h
  tn := by intro h; cases h
  ro := by intro h; cases h
  threshold_ne_output := by intro h; cases h
  no := by intro h; cases h
  entry := .root start
  exit := .host Q.exit
  initial := false
  prog := jointProg Q
  halt_exit := by simp only [jointProg,Q.halt_exit,mapS]
  q := Polynomial.C (Q.coeff+51) * (Polynomial.X+1)^(Q.degree+2)
  c := Q.exponent+(Q.degree+2)
  runs := by
    intro rs d hwf
    cases rs with
    | nil => simp [wellFormed] at hwf
    | cons x xs =>
      obtain ⟨v,T,h,ho⟩ := joint_run Q x xs d hwf
      refine ⟨v,T,h.mono ?_,ho⟩
      simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_add,
        Polynomial.eval_X,Polynomial.eval_one]
      have hL : (bitEncode (x::xs)).length+1 ≤ size (x::xs) d+1 := by
        unfold size
        omega
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL _))

end Join

end Cslib.Complexity.ClosestShortRoot
