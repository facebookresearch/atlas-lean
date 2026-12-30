/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal.LSProgram
public import CSLibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal.BinaryBits
import Mathlib.Tactic.FinCases

-- Log-space emitter for the single-tape Turing machine tableau circuit.
--
-- For a fixed deterministic single-tape machine `tm : SingleTapeTM Symbol`, injective bit embedding
-- `ι : Bool → Symbol`, and width parameters `d ≥ 1`, `k₀ ≥ 2`, this module constructs an 8-stack
-- `LSStmt` program that streams `bitEncode (w.length, tmCircuit tm ι (widthOf d k₀ w.length)
-- w.length, w)` onto the output tape while keeping every stack height bounded by
-- `2 * widthOf d k₀ w.length + cellBits tm + 4 = O(log (w.length + 1))`.

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal.EmitterSub

open _root_.Turing Function MetaMathlibExt BitstringEncoding Computability
open Cslib.Turing Cslib.Complexity.Classes
open LSProgram Tableau BinaryBits

-- Stack layout and generic subroutine builders

abbrev sN : Fin 8 := 0
abbrev sW : Fin 8 := 1
abbrev sT : Fin 8 := 2
abbrev sI : Fin 8 := 3
abbrev sJ : Fin 8 := 4
abbrev sM : Fin 8 := 5
abbrev sTmp : Fin 8 := 6
abbrev sTmp2 : Fin 8 := 7

abbrev St := Bool × Bool

section Subroutines

variable {Λ : Type}

def emitList : List Bool → LSStmt 8 Λ St → LSStmt 8 Λ St
  | [], k => k
  | b :: bs, k => .emit (fun _ => b) (emitList bs k)

def pushList (i : Fin 8) : List Bool → LSStmt 8 Λ St → LSStmt 8 Λ St
  | [], k => k
  | b :: bs, k => .push i (fun _ => b) (pushList i bs k)

theorem stepAux_emitList {input : List Bool} (bs : List Bool) (k : LSStmt 8 Λ St)
    (v : St) (p : Fin (input.length + 2)) (S : Fin 8 → List Bool) (o : List Bool) :
    stepAux (emitList bs k) v p S o = stepAux k v p S (o ++ bs) := by
  induction bs generalizing o with
  | nil => simp [emitList]
  | cons b bs ih =>
    simp only [emitList, stepAux, ih, List.append_assoc, List.singleton_append]

theorem stepAux_pushList {input : List Bool} (i : Fin 8) (bs : List Bool)
    (k : LSStmt 8 Λ St) (v : St) (p : Fin (input.length + 2)) (S : Fin 8 → List Bool)
    (o : List Bool) :
    stepAux (pushList i bs k) v p S o =
      stepAux k v p (update S i (bs.reverse ++ S i)) o := by
  induction bs generalizing S with
  | nil => simp [pushList]
  | cons b bs ih =>
    simp only [pushList, stepAux, ih, update_self, update_idem, List.reverse_cons,
      List.append_assoc, List.singleton_append]

-- Move `src` onto `dst` (reversing `src`), preserving `v.1`.
def moveStmt (src dst : Fin 8) (self next : Λ) : LSStmt 8 Λ St :=
  .peek src (fun v o => (v.1, o.isSome)) <| .branch (fun v => v.2)
    (.pop src (fun v o => (v.1, o.getD false)) <| .push dst (fun v => v.2) <| .goto fun _ => self)
    (.goto fun _ => next)

theorem move_run {input : List Bool} {M : Λ → LSStmt 8 Λ St} {H : ℕ}
    {src dst : Fin 8} (hne : src ≠ dst) {self next : Λ}
    (hM : M self = moveStmt src dst self next)
    (v : St) (p : Fin (input.length + 2)) (S : Fin 8 → List Bool) (o : List Bool)
    (hH : ∀ i, (S i).length ≤ H) (hsum : (S src).length + (S dst).length ≤ H) :
    ∃ b : Bool, LSReaches M H ⟨some self, v, p, S, o⟩
      ⟨some next, (v.1, b), p, update (update S src []) dst ((S src).reverse ++ S dst), o⟩ := by
  generalize hxs : S src = xs
  induction xs generalizing S v with
  | nil =>
    refine ⟨false, LSReaches.single ?_ hH ?_⟩
    · simp only [LSProgram.step, hM, moveStmt, stepAux, hxs, List.head?_nil, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, List.reverse_nil, List.nil_append]
      congr 1; funext k
      by_cases hkd : k = dst
      · subst hkd; simp
      · by_cases hks : k = src
        · subst hks; simp [hkd, hxs]
        · simp [hkd, hks]
    · intro i
      by_cases hid : i = dst
      · subst hid; simp [hH i]
      · by_cases his : i = src
        · subst his; simp [hid]
        · simp [hid, his, hH i]
  | cons x xs ih =>
    let S' := update (update S src xs) dst (x :: S dst)
    have hstep : LSProgram.step M ⟨some self, v, p, S, o⟩ =
        ⟨some self, (v.1, x), p, S', o⟩ := by
      simp [LSProgram.step, hM, moveStmt, stepAux, hxs, S', hne.symm]
    have hH' : ∀ i, (S' i).length ≤ H := by
      intro i
      by_cases hid : i = dst
      · subst hid; simp only [S', update_self, List.length_cons]
        rw [hxs, List.length_cons] at hsum; omega
      · by_cases his : i = src
        · subst his; simp only [S', update_of_ne hid, update_self]
          have := hH i; rw [hxs, List.length_cons] at this; omega
        · simp [S', hid, his, hH i]
    have hsum' : (S' src).length + (S' dst).length ≤ H := by
      simp only [S', update_of_ne hne, update_self, List.length_cons]
      rw [hxs, List.length_cons] at hsum; omega
    obtain ⟨b, hr⟩ := ih (v.1, x) S' hH' hsum' (by simp [S', hne])
    refine ⟨b, (LSReaches.single hstep hH hH').trans ?_⟩
    convert hr using 2
    funext k
    by_cases hkd : k = dst
    · subst hkd; simp [S']
    · by_cases hks : k = src
      · subst hks; simp [S', hkd]
      · simp [S', hkd, hks]

-- Copy `sTmp` back to both `src` and `dst`, preserving `v.1`.
def copyBackStmt (src dst : Fin 8) (self next : Λ) : LSStmt 8 Λ St :=
  .peek sTmp (fun v o => (v.1, o.isSome)) <| .branch (fun v => v.2)
    (.pop sTmp (fun v o => (v.1, o.getD false)) <| .push src (fun v => v.2) <|
      .push dst (fun v => v.2) <| .goto fun _ => self)
    (.goto fun _ => next)

theorem copyBack_run {input : List Bool} {M : Λ → LSStmt 8 Λ St} {H : ℕ}
    {src dst : Fin 8} (hsd : src ≠ dst) (hst : src ≠ sTmp) (hdt : dst ≠ sTmp)
    {self next : Λ} (hM : M self = copyBackStmt src dst self next)
    (v : St) (p : Fin (input.length + 2)) (S : Fin 8 → List Bool) (o : List Bool)
    (hH : ∀ i, (S i).length ≤ H)
    (hs1 : (S sTmp).length + (S src).length ≤ H) (hs2 : (S sTmp).length + (S dst).length ≤ H) :
    ∃ b : Bool, LSReaches M H ⟨some self, v, p, S, o⟩
      ⟨some next, (v.1, b), p,
        update (update (update S sTmp []) src ((S sTmp).reverse ++ S src)) dst
          ((S sTmp).reverse ++ S dst), o⟩ := by
  generalize hxs : S sTmp = xs
  induction xs generalizing S v with
  | nil =>
    refine ⟨false, LSReaches.single ?_ hH ?_⟩
    · simp only [LSProgram.step, hM, copyBackStmt, stepAux, hxs, List.head?_nil, Option.isSome_none,
        Bool.false_eq_true, ↓reduceIte, List.reverse_nil, List.nil_append]
      congr 1; funext k
      by_cases hkd : k = dst
      · subst hkd; simp
      · by_cases hks : k = src
        · subst hks; simp [hkd]
        · by_cases hkt : k = sTmp
          · subst hkt; simp [hkd, hks, hxs]
          · simp [hkd, hks, hkt]
    · intro i
      by_cases hid : i = dst
      · subst hid; simp [hH i]
      · by_cases his : i = src
        · subst his; simp [hid, hH i]
        · by_cases hit : i = sTmp
          · subst hit; simp [hid, his]
          · simp [hid, his, hit, hH i]
  | cons x xs ih =>
    let S' := update (update (update S sTmp xs) src (x :: S src)) dst (x :: S dst)
    have hstep : LSProgram.step M ⟨some self, v, p, S, o⟩ =
        ⟨some self, (v.1, x), p, S', o⟩ := by
      simp [LSProgram.step, hM, copyBackStmt, stepAux, hxs, S', hsd.symm, hst, hdt]
    have hH' : ∀ i, (S' i).length ≤ H := by
      intro i
      by_cases hid : i = dst
      · subst hid; simp only [S', update_self, List.length_cons]
        rw [hxs, List.length_cons] at hs2; omega
      · by_cases his : i = src
        · subst his; simp only [S', update_of_ne hid, update_self, List.length_cons]
          rw [hxs, List.length_cons] at hs1; omega
        · by_cases hit : i = sTmp
          · subst hit; simp only [S', update_of_ne hid, update_of_ne his, update_self]
            have := hH sTmp; rw [hxs, List.length_cons] at this; omega
          · simp [S', hid, his, hit, hH i]
    have hs1' : (S' sTmp).length + (S' src).length ≤ H := by
      simp only [S', update_of_ne hdt.symm, update_of_ne hst.symm, update_self,
        update_of_ne hsd, List.length_cons]
      rw [hxs, List.length_cons] at hs1; omega
    have hs2' : (S' sTmp).length + (S' dst).length ≤ H := by
      simp only [S', update_of_ne hdt.symm, update_of_ne hst.symm, update_self, List.length_cons]
      rw [hxs, List.length_cons] at hs2; omega
    obtain ⟨b, hr⟩ := ih (v.1, x) S' hH' hs1' hs2'
      (by simp [S', hdt.symm, hst.symm])
    refine ⟨b, (LSReaches.single hstep hH hH').trans ?_⟩
    convert hr using 2
    funext k
    by_cases hkd : k = dst
    · subst hkd; simp [S']
    · by_cases hks : k = src
      · subst hks; simp [S', hkd]
      · by_cases hkt : k = sTmp
        · subst hkt; simp [S', hkd, hks]
        · simp [S', hkd, hks, hkt]

theorem copy_run {input : List Bool} {M : Λ → LSStmt 8 Λ St} {H : ℕ}
    {src dst : Fin 8} (hsd : src ≠ dst) (hst : src ≠ sTmp) (hdt : dst ≠ sTmp)
    {l1 l2 next : Λ} (h1 : M l1 = moveStmt src sTmp l1 l2)
    (h2 : M l2 = copyBackStmt src dst l2 next)
    (v : St) (p : Fin (input.length + 2)) (S : Fin 8 → List Bool) (o : List Bool)
    (hTmp : S sTmp = []) (hH : ∀ i, (S i).length ≤ H)
    (hsum : (S src).length + (S dst).length ≤ H) :
    ∃ b : Bool, LSReaches M H ⟨some l1, v, p, S, o⟩
      ⟨some next, (v.1, b), p, update S dst (S src ++ S dst), o⟩ := by
  obtain ⟨b1, hr1⟩ := move_run hst h1 v p S o hH (by rw [hTmp]; simp [hH src])
  let S1 := update (update S src []) sTmp ((S src).reverse ++ S sTmp)
  have hH1 : ∀ i, (S1 i).length ≤ H := by
    intro i
    by_cases hit : i = sTmp
    · subst hit; simp [S1, hTmp, hH src]
    · by_cases his : i = src
      · subst his; simp [S1, hit]
      · simp [S1, hit, his, hH i]
  have hs1 : (S1 sTmp).length + (S1 src).length ≤ H := by
    simp [S1, hTmp, hst, hH src]
  have hs2 : (S1 sTmp).length + (S1 dst).length ≤ H := by
    simp [S1, hTmp, hdt, hsd.symm, hsum]
  obtain ⟨b2, hr2⟩ := copyBack_run hsd hst hdt h2 (v.1, b1) p S1 o hH1 hs1 hs2
  refine ⟨b2, hr1.trans ?_⟩
  convert hr2 using 2
  funext k
  by_cases hkd : k = dst
  · subst hkd; simp [S1, hTmp, hdt, hsd.symm]
  · by_cases hks : k = src
    · subst hks; simp [S1, hTmp, hkd, hst]
    · by_cases hkt : k = sTmp
      · subst hkt; simp [S1, hTmp, hkd, hks]
      · simp [S1, hkd, hks, hkt]

-- Binary increment (`unbounded = true` grows on overflow; `unbounded = false` wraps fixed width).
def incPhase1Stmt (stk : Fin 8) (unb : Bool) (self phase2 : Λ) : LSStmt 8 Λ St :=
  .peek stk (fun v o => (v.1, o.isSome)) <| .branch (fun v => v.2)
    (.pop stk (fun v o => (v.1, o.getD false)) <| .branch (fun v => v.2)
      (.push sTmp (fun _ => false) <| .goto fun _ => self)
      (.push sTmp (fun _ => true) <| .goto fun _ => phase2))
    (if unb then .push sTmp (fun _ => true) <| .goto fun _ => phase2
     else .goto fun _ => phase2)

theorem inc_run {input : List Bool} {M : Λ → LSStmt 8 Λ St} {H : ℕ}
    {stk : Fin 8} (hst : stk ≠ sTmp) (unb : Bool) {l1 l2 next : Λ}
    (h1 : M l1 = incPhase1Stmt stk unb l1 l2)
    (h2 : M l2 = moveStmt sTmp stk l2 next)
    (v : St) (p : Fin (input.length + 2)) (S : Fin 8 → List Bool) (o : List Bool)
    (hTmp : S sTmp = []) (hH : ∀ i, (S i).length ≤ H)
    (hbound : (S stk).length + (if unb then 1 else 0) ≤ H) :
    ∃ b : Bool, LSReaches M H ⟨some l1, v, p, S, o⟩
      ⟨some next, (v.1, b), p,
        update S stk (if unb then incUnbBits (S stk) else incFixBits (S stk)), o⟩ := by
  have hloop : ∀ (xs acc : List Bool) (S' : Fin 8 → List Bool) (v' : St),
      S' stk = xs → S' sTmp = acc → (∀ i, (S' i).length ≤ H) →
      xs.length + acc.length + (if unb then 1 else 0) ≤ H →
      ∃ b : Bool, LSReaches M H ⟨some l1, v', p, S', o⟩
        ⟨some next, (v'.1, b), p,
          update (update S' sTmp []) stk
            (acc.reverse ++ if unb then incUnbBits xs else incFixBits xs), o⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc S' v' hS hA hH' hlen
      cases unb with
      | false =>
        have hstep : LSProgram.step M ⟨some l1, v', p, S', o⟩ =
            ⟨some l2, (v'.1, false), p, S', o⟩ := by
          simp [LSProgram.step, h1, incPhase1Stmt, stepAux, hS]
        obtain ⟨b, hr⟩ := move_run hst.symm h2 (v'.1, false) p S' o hH'
          (by rw [hS, hA]; simp at hlen ⊢; omega)
        refine ⟨b, (LSReaches.single hstep hH' hH').trans ?_⟩
        convert hr using 2
        funext k; by_cases hk : k = stk
        · subst hk; simp [hS, hA, incFixBits]
        · by_cases ht : k = sTmp
          · subst ht; simp [hk]
          · simp [hk, ht]
      | true =>
        let S1 := update S' sTmp (true :: acc)
        have hstep : LSProgram.step M ⟨some l1, v', p, S', o⟩ =
            ⟨some l2, (v'.1, false), p, S1, o⟩ := by
          simp [LSProgram.step, h1, incPhase1Stmt, stepAux, hS, hA, S1]
        have hH1 : ∀ i, (S1 i).length ≤ H := by
          intro i; by_cases ht : i = sTmp
          · subst ht; simp only [S1, update_self, List.length_cons]
            simp at hlen; omega
          · simp [S1, ht, hH' i]
        obtain ⟨b, hr⟩ := move_run hst.symm h2 (v'.1, false) p S1 o hH1
          (by simp [S1, hst, hS]; simp at hlen; omega)
        refine ⟨b, (LSReaches.single hstep hH' hH1).trans ?_⟩
        convert hr using 2
        funext k; by_cases hk : k = stk
        · subst hk; simp [S1, hst, hS, incUnbBits]
        · by_cases ht : k = sTmp
          · subst ht; simp [S1, hk]
          · simp [S1, hk, ht]
    | cons x xs ih =>
      intro acc S' v' hS hA hH' hlen
      cases x with
      | false =>
        let S1 := update (update S' stk xs) sTmp (true :: acc)
        have hstep : LSProgram.step M ⟨some l1, v', p, S', o⟩ =
            ⟨some l2, (v'.1, false), p, S1, o⟩ := by
          simp [LSProgram.step, h1, incPhase1Stmt, stepAux, hS, hA, S1, hst.symm]
        have hH1 : ∀ i, (S1 i).length ≤ H := by
          intro i; by_cases ht : i = sTmp
          · subst ht; simp only [S1, update_self, List.length_cons]
            simp only [List.length_cons] at hlen; omega
          · by_cases hs : i = stk
            · subst hs; simp only [S1, update_of_ne ht, update_self]
              have := hH' i; rw [hS, List.length_cons] at this; omega
            · simp [S1, ht, hs, hH' i]
        obtain ⟨b, hr⟩ := move_run hst.symm h2 (v'.1, false) p S1 o hH1
          (by simp only [S1, update_self, update_of_ne hst, List.length_cons]
              simp only [List.length_cons] at hlen; omega)
        refine ⟨b, (LSReaches.single hstep hH' hH1).trans ?_⟩
        convert hr using 2
        funext k; by_cases hk : k = stk
        · subst hk; cases unb <;> simp [S1, hst, incUnbBits, incFixBits]
        · by_cases ht : k = sTmp
          · subst ht; simp [S1, hk]
          · simp [S1, hk, ht]
      | true =>
        let S1 := update (update S' stk xs) sTmp (false :: acc)
        have hstep : LSProgram.step M ⟨some l1, v', p, S', o⟩ =
            ⟨some l1, (v'.1, true), p, S1, o⟩ := by
          simp [LSProgram.step, h1, incPhase1Stmt, stepAux, hS, hA, S1, hst.symm]
        have hH1 : ∀ i, (S1 i).length ≤ H := by
          intro i; by_cases ht : i = sTmp
          · subst ht; simp only [S1, update_self, List.length_cons]
            simp only [List.length_cons] at hlen; omega
          · by_cases hs : i = stk
            · subst hs; simp only [S1, update_of_ne ht, update_self]
              have := hH' i; rw [hS, List.length_cons] at this; omega
            · simp [S1, ht, hs, hH' i]
        obtain ⟨b, hr⟩ := ih (false :: acc) S1 (v'.1, true)
          (by simp [S1, hst]) (by simp [S1]) hH1
          (by simp only [List.length_cons] at hlen ⊢; omega)
        refine ⟨b, (LSReaches.single hstep hH' hH1).trans ?_⟩
        convert hr using 2
        funext k; by_cases hk : k = stk
        · subst hk; cases unb <;> simp [S1, incUnbBits, incFixBits]
        · by_cases ht : k = sTmp
          · subst ht; simp [S1, hk]
          · simp [S1, hk, ht]
  obtain ⟨b, hr⟩ := hloop (S stk) [] S v rfl hTmp hH (by simpa using hbound)
  refine ⟨b, ?_⟩
  convert hr using 2
  funext k; by_cases hk : k = stk
  · subst hk; simp
  · by_cases ht : k = sTmp
    · subst ht; simp [hk, hTmp]
    · simp [hk, ht]

-- Fixed-width binary decrement on `stk` via `sTmp`.
def decPhase1Stmt (stk : Fin 8) (self phase2 : Λ) : LSStmt 8 Λ St :=
  .peek stk (fun v o => (v.1, o.isSome)) <| .branch (fun v => v.2)
    (.pop stk (fun v o => (v.1, o.getD false)) <| .branch (fun v => v.2)
      (.push sTmp (fun _ => false) <| .goto fun _ => phase2)
      (.push sTmp (fun _ => true) <| .goto fun _ => self))
    (.goto fun _ => phase2)

theorem decFix_run {input : List Bool} {M : Λ → LSStmt 8 Λ St} {H : ℕ}
    {stk : Fin 8} (hst : stk ≠ sTmp) {l1 l2 next : Λ}
    (h1 : M l1 = decPhase1Stmt stk l1 l2)
    (h2 : M l2 = moveStmt sTmp stk l2 next)
    (v : St) (p : Fin (input.length + 2)) (S : Fin 8 → List Bool) (o : List Bool)
    (hTmp : S sTmp = []) (hH : ∀ i, (S i).length ≤ H) :
    ∃ b : Bool, LSReaches M H ⟨some l1, v, p, S, o⟩
      ⟨some next, (v.1, b), p, update S stk (decFixBits (S stk)), o⟩ := by
  have hloop : ∀ (xs acc : List Bool) (S' : Fin 8 → List Bool) (v' : St),
      S' stk = xs → S' sTmp = acc → (∀ i, (S' i).length ≤ H) →
      xs.length + acc.length ≤ H →
      ∃ b : Bool, LSReaches M H ⟨some l1, v', p, S', o⟩
        ⟨some next, (v'.1, b), p,
          update (update S' sTmp []) stk (acc.reverse ++ decFixBits xs), o⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc S' v' hS hA hH' hlen
      have hstep : LSProgram.step M ⟨some l1, v', p, S', o⟩ =
          ⟨some l2, (v'.1, false), p, S', o⟩ := by
        simp [LSProgram.step, h1, decPhase1Stmt, stepAux, hS]
      obtain ⟨b, hr⟩ := move_run hst.symm h2 (v'.1, false) p S' o hH'
        (by rw [hS, hA]; simpa using hlen)
      refine ⟨b, (LSReaches.single hstep hH' hH').trans ?_⟩
      convert hr using 2
      funext k; by_cases hk : k = stk
      · subst hk; simp [hS, hA, decFixBits]
      · by_cases ht : k = sTmp
        · subst ht; simp [hk]
        · simp [hk, ht]
    | cons x xs ih =>
      intro acc S' v' hS hA hH' hlen
      cases x with
      | true =>
        let S1 := update (update S' stk xs) sTmp (false :: acc)
        have hstep : LSProgram.step M ⟨some l1, v', p, S', o⟩ =
            ⟨some l2, (v'.1, true), p, S1, o⟩ := by
          simp [LSProgram.step, h1, decPhase1Stmt, stepAux, hS, hA, S1, hst.symm]
        have hH1 : ∀ i, (S1 i).length ≤ H := by
          intro i; by_cases ht : i = sTmp
          · subst ht; simp only [S1, update_self, List.length_cons]
            simp only [List.length_cons] at hlen; omega
          · by_cases hs : i = stk
            · subst hs; simp only [S1, update_of_ne ht, update_self]
              have := hH' i; rw [hS, List.length_cons] at this; omega
            · simp [S1, ht, hs, hH' i]
        obtain ⟨b, hr⟩ := move_run hst.symm h2 (v'.1, true) p S1 o hH1
          (by simp only [S1, update_self, update_of_ne hst, List.length_cons]
              simp only [List.length_cons] at hlen; omega)
        refine ⟨b, (LSReaches.single hstep hH' hH1).trans ?_⟩
        convert hr using 2
        funext k; by_cases hk : k = stk
        · subst hk; simp [S1, hst, decFixBits]
        · by_cases ht : k = sTmp
          · subst ht; simp [S1, hk]
          · simp [S1, hk, ht]
      | false =>
        let S1 := update (update S' stk xs) sTmp (true :: acc)
        have hstep : LSProgram.step M ⟨some l1, v', p, S', o⟩ =
            ⟨some l1, (v'.1, false), p, S1, o⟩ := by
          simp [LSProgram.step, h1, decPhase1Stmt, stepAux, hS, hA, S1, hst.symm]
        have hH1 : ∀ i, (S1 i).length ≤ H := by
          intro i; by_cases ht : i = sTmp
          · subst ht; simp only [S1, update_self, List.length_cons]
            simp only [List.length_cons] at hlen; omega
          · by_cases hs : i = stk
            · subst hs; simp only [S1, update_of_ne ht, update_self]
              have := hH' i; rw [hS, List.length_cons] at this; omega
            · simp [S1, ht, hs, hH' i]
        obtain ⟨b, hr⟩ := ih (true :: acc) S1 (v'.1, false)
          (by simp [S1, hst]) (by simp [S1]) hH1
          (by simp only [List.length_cons] at hlen ⊢; omega)
        refine ⟨b, (LSReaches.single hstep hH' hH1).trans ?_⟩
        convert hr using 2
        funext k; by_cases hk : k = stk
        · subst hk; simp [S1, decFixBits]
        · by_cases ht : k = sTmp
          · subst ht; simp [S1, hk]
          · simp [S1, hk, ht]
  obtain ⟨b, hr⟩ := hloop (S stk) [] S v rfl hTmp hH (by simpa using hH stk)
  refine ⟨b, ?_⟩
  convert hr using 2
  funext k; by_cases hk : k = stk
  · subst hk; simp
  · by_cases ht : k = sTmp
    · subst ht; simp [hk, hTmp]
    · simp [hk, ht]

-- Canonical natural-number emitter from `sM` (clearing `sM` and `sTmp`).
def emitCanonStmt (depth3 : Bool) (l : Fin 4 → Λ) (next : Λ) : Fin 4 → LSStmt 8 Λ St
  | 0 => moveStmt sM sTmp (l 0) (l 1)
  | 1 =>
      .peek sTmp (fun v o => (v.1, o.isSome)) <| .branch (fun v => v.2)
        (.pop sTmp (fun v o => (v.1, o.getD false)) <| .branch (fun v => v.2)
          (.push sM (fun _ => true) <| .goto fun _ => l 2)
          (.goto fun _ => l 1))
        (emitList (if depth3 then [true, true, true, false] else [false]) (.goto fun _ => next))
  | 2 => moveStmt sTmp sM (l 2) (l 3)
  | 3 =>
      .peek sM (fun v o => (v.1, o.isSome)) <| .branch (fun v => v.2)
        (.pop sM (fun v o => (v.1, o.getD false)) <|
          (if depth3 then
            emitList [true, true, true, true, true, true, true]
              (.emit (fun v => v.2) (.goto fun _ => l 3))
          else
            .emit (fun _ => true) (.emit (fun v => v.2) (.goto fun _ => l 3))))
        (emitList (if depth3 then [true, true, true, false] else [false]) (.goto fun _ => next))

theorem emitCanonM_run {input : List Bool} {M : Λ → LSStmt 8 Λ St} {H : ℕ}
    (depth3 : Bool) (l : Fin 4 → Λ) (next : Λ)
    (hM : ∀ j : Fin 4, M (l j) = emitCanonStmt depth3 l next j)
    (v : St) (p : Fin (input.length + 2)) (S : Fin 8 → List Bool) (o : List Bool)
    (hTmp : S sTmp = []) (hH : ∀ i, (S i).length ≤ H) :
    ∃ b : Bool, LSReaches M H ⟨some (l 0), v, p, S, o⟩
      ⟨some next, (v.1, b), p, update S sM [],
        o ++ if depth3 then emitRefBits (bitsVal (S sM))
             else delimit (encodeNat (bitsVal (S sM)))⟩ := by
  have hmt : sM ≠ sTmp := by decide
  obtain ⟨b1, hr1⟩ := move_run hmt (hM 0) v p S o hH (by rw [hTmp]; simp [hH sM])
  let S1 := update (update S sM []) sTmp ((S sM).reverse ++ S sTmp)
  have hH1 : ∀ i, (S1 i).length ≤ H := by
    intro i; by_cases ht : i = sTmp
    · subst ht; simp [S1, hTmp, hH sM]
    · by_cases hm : i = sM
      · subst hm; simp [S1, ht]
      · simp [S1, ht, hm, hH i]
  have hdrain : ∀ (cs : List Bool) (S3 : Fin 8 → List Bool) (v3 : St) (o3 : List Bool),
      S3 sM = cs → (∀ i, (S3 i).length ≤ H) →
      ∃ b : Bool, LSReaches M H ⟨some (l 3), v3, p, S3, o3⟩
        ⟨some next, (v3.1, b), p, update S3 sM [],
          o3 ++ (cs.flatMap fun c => if depth3 then [true, true, true, true, true, true, true, c]
            else [true, c]) ++ (if depth3 then [true, true, true, false] else [false])⟩ := by
    intro cs
    induction cs with
    | nil =>
      intro S3 v3 o3 hSm hH3
      refine ⟨false, LSReaches.single ?_ hH3 ?_⟩
      · simp only [LSProgram.step, hM 3, emitCanonStmt, stepAux, hSm, List.head?_nil,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte, stepAux_emitList, List.flatMap_nil,
          List.append_nil]
        congr 1; funext k; by_cases hk : k = sM
        · subst hk; simp [hSm]
        · simp [hk]
      · intro i; by_cases hk : i = sM
        · subst hk; simp
        · simp [hk, hH3 i]
    | cons c cs ih =>
      intro S3 v3 o3 hSm hH3
      let S3' := update S3 sM cs
      have hH3' : ∀ i, (S3' i).length ≤ H := by
        intro i; by_cases hk : i = sM
        · subst hk; simp only [S3', update_self]
          have := hH3 sM; rw [hSm, List.length_cons] at this; omega
        · simp [S3', hk, hH3 i]
      have hstep : LSProgram.step M ⟨some (l 3), v3, p, S3, o3⟩ =
          ⟨some (l 3), (v3.1, c), p, S3',
            o3 ++ (if depth3 then [true, true, true, true, true, true, true, c]
              else [true, c])⟩ := by
        cases depth3 <;>
          simp [LSProgram.step, hM 3, emitCanonStmt, stepAux, hSm, S3', stepAux_emitList,
            List.append_assoc]
      obtain ⟨b, hr⟩ := ih S3' (v3.1, c) _ (by simp [S3']) hH3'
      refine ⟨b, (LSReaches.single hstep hH3 hH3').trans ?_⟩
      convert hr using 2
      · funext k; by_cases hk : k = sM <;> simp [S3', hk]
      · simp [List.append_assoc]
  have hstrip : ∀ (rs : List Bool) (S2 : Fin 8 → List Bool) (v2 : St),
      S2 sTmp = rs → S2 sM = [] → (∀ i, (S2 i).length ≤ H) →
      ∃ b : Bool, LSReaches M H ⟨some (l 1), v2, p, S2, o⟩
        ⟨some next, (v2.1, b), p, update (update S2 sTmp []) sM [],
          o ++ ((stripLeadingFalse rs).reverse.flatMap fun c =>
              if depth3 then [true, true, true, true, true, true, true, c] else [true, c]) ++
            (if depth3 then [true, true, true, false] else [false])⟩ := by
    intro rs
    induction rs with
    | nil =>
      intro S2 v2 hT hM0 hH2
      refine ⟨false, LSReaches.single ?_ hH2 ?_⟩
      · simp only [LSProgram.step, hM 1, emitCanonStmt, stepAux, hT, List.head?_nil,
          Option.isSome_none, Bool.false_eq_true, ↓reduceIte, stepAux_emitList,
          stripLeadingFalse, List.reverse_nil, List.flatMap_nil, List.append_nil]
        congr 1; funext k; by_cases hk : k = sM
        · subst hk; simp [hM0]
        · by_cases ht : k = sTmp
          · subst ht; simp [hk, hT]
          · simp [hk, ht]
      · intro i; by_cases hk : i = sM
        · subst hk; simp
        · by_cases ht : i = sTmp
          · subst ht; simp [hk]
          · simp [hk, ht, hH2 i]
    | cons r rs ih =>
      intro S2 v2 hT hM0 hH2
      cases r with
      | false =>
        let S2' := update S2 sTmp rs
        have hstep : LSProgram.step M ⟨some (l 1), v2, p, S2, o⟩ =
            ⟨some (l 1), (v2.1, false), p, S2', o⟩ := by
          simp [LSProgram.step, hM 1, emitCanonStmt, stepAux, hT, S2']
        have hH2' : ∀ i, (S2' i).length ≤ H := by
          intro i; by_cases ht : i = sTmp
          · subst ht; simp only [S2', update_self]
            have := hH2 sTmp; rw [hT, List.length_cons] at this; omega
          · simp [S2', ht, hH2 i]
        obtain ⟨b, hr⟩ := ih S2' (v2.1, false) (by simp [S2']) (by simp [S2', hmt, hM0]) hH2'
        refine ⟨b, (LSReaches.single hstep hH2 hH2').trans ?_⟩
        convert hr using 2
        · funext k; by_cases hm : k = sM
          · subst hm; simp [S2']
          · by_cases ht : k = sTmp
            · subst ht; simp [S2', hm]
            · simp [S2', hm, ht]
        · simp [stripLeadingFalse]
      | true =>
        let S2' := update (update S2 sTmp rs) sM [true]
        have hstep : LSProgram.step M ⟨some (l 1), v2, p, S2, o⟩ =
            ⟨some (l 2), (v2.1, true), p, S2', o⟩ := by
          simp [LSProgram.step, hM 1, emitCanonStmt, stepAux, hT, hM0, S2', hmt]
        have hH2' : ∀ i, (S2' i).length ≤ H := by
          intro i; by_cases hm : i = sM
          · subst hm; simp only [S2', update_self, List.length_singleton]
            have := hH2 sTmp; rw [hT, List.length_cons] at this; omega
          · by_cases ht : i = sTmp
            · subst ht; simp only [S2', update_of_ne hm, update_self]
              have := hH2 sTmp; rw [hT, List.length_cons] at this; omega
            · simp [S2', hm, ht, hH2 i]
        obtain ⟨b2, hr2⟩ := move_run hmt.symm (hM 2) (v2.1, true) p S2' o hH2'
          (by simp only [S2', update_of_ne hmt.symm, update_self, List.length_singleton]
              have := hH2 sTmp; rw [hT, List.length_cons] at this; omega)
        let S3 := update (update S2' sTmp []) sM ((S2' sTmp).reverse ++ S2' sM)
        have hH3 : ∀ i, (S3 i).length ≤ H := by
          intro i; by_cases hm : i = sM
          · subst hm; simp only [S3, update_self, S2', update_of_ne hmt.symm, List.length_append,
              List.length_reverse, List.length_singleton]
            have := hH2 sTmp; rw [hT, List.length_cons] at this; omega
          · by_cases ht : i = sTmp
            · subst ht; simp [S3, hm]
            · simp [S3, S2', hm, ht, hH2 i]
        obtain ⟨b3, hr3⟩ := hdrain (rs.reverse ++ [true]) S3 (v2.1, b2) o
          (by simp [S3, S2', hmt.symm]) hH3
        refine ⟨b3, ((LSReaches.single hstep hH2 hH2').trans hr2).trans ?_⟩
        convert hr3 using 2
        · funext k; by_cases hm : k = sM
          · subst hm; simp [S3]
          · by_cases ht : k = sTmp
            · subst ht; simp [S3, hm]
            · simp [S3, S2', hm, ht]
        · simp [stripLeadingFalse]
  obtain ⟨b, hr2⟩ := hstrip (S sM).reverse S1 (v.1, b1) (by simp [S1, hTmp])
    (by simp [S1, hmt]) hH1
  refine ⟨b, hr1.trans ?_⟩
  have hbits : ((stripLeadingFalse (S sM).reverse).reverse.flatMap fun c =>
        if depth3 then [true, true, true, true, true, true, true, c] else [true, c]) ++
      (if depth3 then [true, true, true, false] else [false]) =
      if depth3 then emitRefBits (bitsVal (S sM))
      else delimit (encodeNat (bitsVal (S sM))) := by
    have hc : (stripLeadingFalse (S sM).reverse).reverse = encodeNat (bitsVal (S sM)) :=
      canonBits_eq_encodeNat (S sM)
    rw [hc]
    cases depth3
    · simp only [Bool.false_eq_true, ↓reduceIte, delimit_eq_doubleTrue, doubleTrue]
    · simp only [↓reduceIte, emitRefBits_eq]
  convert hr2 using 2
  · funext k; by_cases hm : k = sM
    · subst hm; simp [S1]
    · by_cases ht : k = sTmp
      · subst ht; simp [S1, hm, hTmp]
      · simp [S1, hm, ht]
  · rw [← hbits, List.append_assoc]

-- Emit `emitRefBits (gateIdx tm W t i o)` using 9 labels.
def emitIdxStmt (g oVal : ℕ) (l : Fin 9 → Λ) (next : Λ) : Fin 9 → LSStmt 8 Λ St
  | 0 => moveStmt sT sTmp (l 0) (l 1)
  | 1 => copyBackStmt sT sM (l 1) (l 2)
  | 2 => moveStmt sI sTmp (l 2) (l 3)
  | 3 => copyBackStmt sI sM (l 3) (l 4)
  | 4 => pushList sM (fixedBits g oVal).reverse (.goto fun _ => l 5)
  | 5 => emitCanonStmt true (fun j => l ⟨j.val + 5, by omega⟩) next 0
  | 6 => emitCanonStmt true (fun j => l ⟨j.val + 5, by omega⟩) next 1
  | 7 => emitCanonStmt true (fun j => l ⟨j.val + 5, by omega⟩) next 2
  | 8 => emitCanonStmt true (fun j => l ⟨j.val + 5, by omega⟩) next 3

theorem emitIdx_run {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : SingleTapeTM Symbol) {input : List Bool} {M : Λ → LSStmt 8 Λ St} {H W t i oVal : ℕ}
    (ht : t ≤ 2 ^ W) (hi : i < 2 ^ (W + 2)) (ho : oVal < blockSize tm)
    (l : Fin 9 → Λ) (next : Λ)
    (hM : ∀ j : Fin 9, M (l j) = emitIdxStmt (cellBits tm) oVal l next j)
    (v : St) (p : Fin (input.length + 2)) (S : Fin 8 → List Bool) (o : List Bool)
    (hST : S sT = fixedBits (W + 1) t) (hSI : S sI = fixedBits (W + 2) i)
    (hSM : S sM = []) (hTmp : S sTmp = [])
    (hH : ∀ k, (S k).length ≤ H)
    (hHbig : cellBits tm + (W + 2) + (W + 1) ≤ H) :
    ∃ b : Bool, LSReaches M H ⟨some (l 0), v, p, S, o⟩
      ⟨some next, (v.1, b), p, S, o ++ emitRefBits (gateIdx tm W t i oVal)⟩ := by
  obtain ⟨b1, hr1⟩ := copy_run (by decide : sT ≠ sM) (by decide : sT ≠ sTmp)
    (by decide : sM ≠ sTmp) (hM 0) (hM 1) v p S o hTmp hH
    (by rw [hST, hSM, length_fixedBits]; simp; omega)
  let S1 := update S sM (S sT ++ S sM)
  have hH1 : ∀ k, (S1 k).length ≤ H := by
    intro k; by_cases hk : k = sM
    · subst hk; simp [S1, hST, hSM, length_fixedBits]; omega
    · simp [S1, hk, hH k]
  obtain ⟨b2, hr2⟩ := copy_run (by decide : sI ≠ sM) (by decide : sI ≠ sTmp)
    (by decide : sM ≠ sTmp) (hM 2) (hM 3) (v.1, b1) p S1 o
    (by simp [S1, sM, sTmp, hTmp]) hH1
    (by simp [S1, sI, sM, hST, hSI, hSM, length_fixedBits]; omega)
  let S2 := update S1 sM (S1 sI ++ S1 sM)
  have hH2 : ∀ k, (S2 k).length ≤ H := by
    intro k; by_cases hk : k = sM
    · subst hk; simp [S2, S1, sI, sM, hST, hSI, hSM, length_fixedBits]; omega
    · simp [S2, hk, hH1 k]
  let S3 := update S2 sM (fixedBits (cellBits tm) oVal ++ S2 sM)
  have hstep4 : LSProgram.step M ⟨some (l 4), (v.1, b2), p, S2, o⟩ =
      ⟨some (l 5), (v.1, b2), p, S3, o⟩ := by
    simp [LSProgram.step, hM 4, emitIdxStmt, stepAux_pushList, stepAux, S3]
  have hH3 : ∀ k, (S3 k).length ≤ H := by
    intro k; by_cases hk : k = sM
    · subst hk; simp [S3, S2, S1, sI, sM, hST, hSI, hSM, length_fixedBits]; omega
    · simp [S3, hk, hH2 k]
  obtain ⟨b3, hr3⟩ := emitCanonM_run true (fun j => l ⟨j.val + 5, by omega⟩) next
    (fun j => by fin_cases j <;> exact hM _) (v.1, b2) p S3 o
    (by simp [S3, S2, S1, sM, sTmp, hTmp]) hH3
  have h5 : (⟨(0 : Fin 4).val + 5, by omega⟩ : Fin 9) = 5 := rfl
  rw [h5] at hr3
  have hval : bitsVal (S3 sM) = gateIdx tm W t i oVal := by
    have hS3M : S3 sM = fixedBits (cellBits tm) oVal ++ fixedBits (W + 2) i ++
        fixedBits (W + 1) t := by
      simp [S3, S2, S1, sI, sM, hST, hSI, hSM, List.append_assoc]
    rw [hS3M]
    have hcanon := canonBits_gateIdx tm ht hi ho
    rw [canonBits_eq_encodeNat] at hcanon
    exact Computability.encodingNatBool.encode_injective hcanon
  refine ⟨b3, (hr1.trans (hr2.trans ((LSReaches.single hstep4 hH2 hH3).trans ?_)))⟩
  convert hr3 using 2
  · funext k; by_cases hk : k = sM
    · subst hk; simp [hSM]
    · simp [S3, S2, S1, hk]
  · simp [hval]

-- Check whether every bit of `stk` equals `val`, writing result into `v.1` and preserving stacks.
def checkAllStmt (stk : Fin 8) (val : Bool) (l : Fin 3 → Λ) (next : Λ) :
    Fin 3 → LSStmt 8 Λ St
  | 0 => .load (fun _ => (true, false)) (.goto fun _ => l 1)
  | 1 =>
      .peek stk (fun v o => (v.1, o.isSome)) <| .branch (fun v => v.2)
        (.pop stk (fun v o => (v.1 && (o.getD false == val), o.getD false)) <|
          .push sTmp (fun v => v.2) <| .goto fun _ => l 1)
        (.goto fun _ => l 2)
  | 2 => moveStmt sTmp stk (l 2) next

theorem checkAll_run {input : List Bool} {M : Λ → LSStmt 8 Λ St} {H : ℕ}
    {stk : Fin 8} (hst : stk ≠ sTmp) (val : Bool) (l : Fin 3 → Λ) (next : Λ)
    (hM : ∀ j : Fin 3, M (l j) = checkAllStmt stk val l next j)
    (v : St) (p : Fin (input.length + 2)) (S : Fin 8 → List Bool) (o : List Bool)
    (hTmp : S sTmp = []) (hH : ∀ i, (S i).length ≤ H) :
    ∃ b : Bool, LSReaches M H ⟨some (l 0), v, p, S, o⟩
      ⟨some next, ((S stk).all (· == val), b), p, S, o⟩ := by
  have hstep0 : LSProgram.step M ⟨some (l 0), v, p, S, o⟩ =
      ⟨some (l 1), (true, false), p, S, o⟩ := by
    simp [LSProgram.step, hM 0, checkAllStmt, stepAux]
  have hloop : ∀ (xs acc : List Bool) (S' : Fin 8 → List Bool) (flag sc : Bool),
      S' stk = xs → S' sTmp = acc → (∀ i, (S' i).length ≤ H) → xs.length + acc.length ≤ H →
      ∃ b : Bool, LSReaches M H ⟨some (l 1), (flag, sc), p, S', o⟩
        ⟨some next, (flag && xs.all (· == val), b), p,
          update (update S' sTmp []) stk (acc.reverse ++ xs), o⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc S' flag sc hS hA hH' hlen
      have hstep : LSProgram.step M ⟨some (l 1), (flag, sc), p, S', o⟩ =
          ⟨some (l 2), (flag, false), p, S', o⟩ := by
        simp [LSProgram.step, hM 1, checkAllStmt, stepAux, hS]
      obtain ⟨b, hr⟩ := move_run hst.symm (hM 2) (flag, false) p S' o hH'
        (by rw [hS, hA]; simpa using hlen)
      refine ⟨b, (LSReaches.single hstep hH' hH').trans ?_⟩
      convert hr using 2
      · simp
      · funext k; by_cases hk : k = stk
        · subst hk; simp [hS, hA]
        · by_cases ht : k = sTmp
          · subst ht; simp [hk]
          · simp [hk, ht]
    | cons x xs ih =>
      intro acc S' flag sc hS hA hH' hlen
      let S1 := update (update S' stk xs) sTmp (x :: acc)
      have hstep : LSProgram.step M ⟨some (l 1), (flag, sc), p, S', o⟩ =
          ⟨some (l 1), (flag && (x == val), x), p, S1, o⟩ := by
        simp [LSProgram.step, hM 1, checkAllStmt, stepAux, hS, hA, S1, hst.symm]
      have hH1 : ∀ i, (S1 i).length ≤ H := by
        intro i; by_cases ht : i = sTmp
        · subst ht; simp only [S1, update_self, List.length_cons]
          simp only [List.length_cons] at hlen; omega
        · by_cases hs : i = stk
          · subst hs; simp only [S1, update_of_ne ht, update_self]
            have := hH' i; rw [hS, List.length_cons] at this; omega
          · simp [S1, ht, hs, hH' i]
      obtain ⟨b, hr⟩ := ih (x :: acc) S1 (flag && (x == val)) x
        (by simp [S1, hst]) (by simp [S1]) hH1
        (by simp only [List.length_cons] at hlen ⊢; omega)
      refine ⟨b, (LSReaches.single hstep hH' hH1).trans ?_⟩
      convert hr using 2
      · simp [Bool.and_assoc]
      · funext k; by_cases hk : k = stk
        · subst hk; simp [S1]
        · by_cases ht : k = sTmp
          · subst ht; simp [S1, hk]
          · simp [S1, hk, ht]
  obtain ⟨b, hr⟩ := hloop (S stk) [] S true false rfl hTmp hH (by simpa using hH stk)
  refine ⟨b, (LSReaches.single hstep0 hH hH).trans ?_⟩
  convert hr using 2
  · simp
  · funext k; by_cases hk : k = stk
    · subst hk; simp
    · by_cases ht : k = sTmp
      · subst ht; simp [hk, hTmp]
      · simp [hk, ht]

-- Read MSB (bottom bit) of `stk` into `v.1`, preserving all stacks.
def checkMsbStmt (stk : Fin 8) (l : Fin 3 → Λ) (next : Λ) : Fin 3 → LSStmt 8 Λ St
  | 0 => moveStmt stk sTmp (l 0) (l 1)
  | 1 => .peek sTmp (fun _ o => (o.getD false, false)) (.goto fun _ => l 2)
  | 2 => moveStmt sTmp stk (l 2) next

theorem checkMsb_run {input : List Bool} {M : Λ → LSStmt 8 Λ St} {H : ℕ}
    {stk : Fin 8} (hst : stk ≠ sTmp) (l : Fin 3 → Λ) (next : Λ)
    (hM : ∀ j : Fin 3, M (l j) = checkMsbStmt stk l next j)
    (v : St) (p : Fin (input.length + 2)) (S : Fin 8 → List Bool) (o : List Bool)
    (hTmp : S sTmp = []) (hH : ∀ i, (S i).length ≤ H) :
    ∃ b : Bool, LSReaches M H ⟨some (l 0), v, p, S, o⟩
      ⟨some next, ((S stk).reverse.headD false, b), p, S, o⟩ := by
  obtain ⟨b1, hr1⟩ := move_run hst (hM 0) v p S o hH (by rw [hTmp]; simp [hH stk])
  let S1 := update (update S stk []) sTmp ((S stk).reverse ++ S sTmp)
  have hH1 : ∀ i, (S1 i).length ≤ H := by
    intro i; by_cases ht : i = sTmp
    · subst ht; simp [S1, hTmp, hH stk]
    · by_cases hs : i = stk
      · subst hs; simp [S1, ht]
      · simp [S1, ht, hs, hH i]
  have hstep1 : LSProgram.step M ⟨some (l 1), (v.1, b1), p, S1, o⟩ =
      ⟨some (l 2), ((S stk).reverse.headD false, false), p, S1, o⟩ := by
    simp [LSProgram.step, hM 1, checkMsbStmt, stepAux, S1, hTmp]
  obtain ⟨b2, hr2⟩ := move_run hst.symm (hM 2) ((S stk).reverse.headD false, false) p S1 o hH1
    (by simp [S1, hTmp, hst, hH stk])
  refine ⟨b2, hr1.trans ((LSReaches.single hstep1 hH1 hH1).trans ?_)⟩
  convert hr2 using 2
  funext k; by_cases hk : k = stk
  · subst hk; simp [S1, hst, hTmp]
  · by_cases ht : k = sTmp
    · subst ht; simp [S1, hk, hTmp]
    · simp [S1, hk, ht]

-- Compare `sJ < sN` (equal-length binary numbers) into `v.1`, preserving all stacks.
def checkLtJNStmt (l : Fin 4 → Λ) (next : Λ) : Fin 4 → LSStmt 8 Λ St
  | 0 => .load (fun _ => (false, false)) (.goto fun _ => l 1)
  | 1 =>
      .peek sJ (fun v o => (v.1, o.isSome)) <| .branch (fun v => v.2)
        (.pop sJ (fun v o => (v.1, o.getD false)) <| .push sTmp (fun v => v.2) <|
          .pop sN (fun v o => (if v.2 == o.getD false then v.1 else o.getD false, o.getD false)) <|
          .push sTmp2 (fun v => v.2) <| .goto fun _ => l 1)
        (.goto fun _ => l 2)
  | 2 => moveStmt sTmp sJ (l 2) (l 3)
  | 3 => moveStmt sTmp2 sN (l 3) next

theorem checkLtJN_run {input : List Bool} {M : Λ → LSStmt 8 Λ St} {H : ℕ}
    (l : Fin 4 → Λ) (next : Λ) (hM : ∀ j : Fin 4, M (l j) = checkLtJNStmt l next j)
    (v : St) (p : Fin (input.length + 2)) (S : Fin 8 → List Bool) (o : List Bool)
    (hTmp : S sTmp = []) (hTmp2 : S sTmp2 = []) (hlen : (S sJ).length = (S sN).length)
    (hH : ∀ i, (S i).length ≤ H) :
    ∃ b : Bool, LSReaches M H ⟨some (l 0), v, p, S, o⟩
      ⟨some next, (ltBitsLoop (S sJ) (S sN) false, b), p, S, o⟩ := by
  have hstep0 : LSProgram.step M ⟨some (l 0), v, p, S, o⟩ =
      ⟨some (l 1), (false, false), p, S, o⟩ := by
    simp [LSProgram.step, hM 0, checkLtJNStmt, stepAux]
  have hloop : ∀ (as bs accA accB : List Bool) (S' : Fin 8 → List Bool) (flag sc : Bool),
      as.length = bs.length → S' sJ = as → S' sN = bs → S' sTmp = accA → S' sTmp2 = accB →
      (∀ i, (S' i).length ≤ H) → as.length + accA.length ≤ H → bs.length + accB.length ≤ H →
      ∃ b : Bool, LSReaches M H ⟨some (l 1), (flag, sc), p, S', o⟩
        ⟨some next, (ltBitsLoop as bs flag, b), p,
          update (update (update (update S' sTmp []) sJ (accA.reverse ++ as)) sTmp2 [])
            sN (accB.reverse ++ bs), o⟩ := by
    intro as
    induction as with
    | nil =>
      intro bs accA accB S' flag sc heq hJ hN hA hB hH' hlA hlB
      cases bs with
      | cons _ _ => simp at heq
      | nil =>
        have hstep : LSProgram.step M ⟨some (l 1), (flag, sc), p, S', o⟩ =
            ⟨some (l 2), (flag, false), p, S', o⟩ := by
          simp [LSProgram.step, hM 1, checkLtJNStmt, stepAux, hJ]
        obtain ⟨b1, hr1⟩ := move_run (by decide : sTmp ≠ sJ) (hM 2) (flag, false) p S' o hH'
          (by rw [hJ, hA]; simpa using hlA)
        let S1 := update (update S' sTmp []) sJ (S' sTmp |>.reverse |>.append (S' sJ))
        have hH1 : ∀ i, (S1 i).length ≤ H := by
          intro i; by_cases hj : i = sJ
          · subst hj; simp [S1, hJ, hA]; simpa using hlA
          · by_cases ht : i = sTmp
            · subst ht; simp [S1, hj]
            · simp [S1, hj, ht, hH' i]
        obtain ⟨b2, hr2⟩ := move_run (by decide : sTmp2 ≠ sN) (hM 3) (flag, b1) p S1 o hH1
          (by simp [S1, sN, sJ, sTmp, sTmp2, hN, hB]; simpa using hlB)
        refine ⟨b2, ((LSReaches.single hstep hH' hH').trans hr1).trans ?_⟩
        convert hr2 using 2
        · rfl
        · funext k; fin_cases k <;> simp [S1, sN, sJ, sTmp, sTmp2, hJ, hN, hA, hB]
    | cons a as ih =>
      intro bs accA accB S' flag sc heq hJ hN hA hB hH' hlA hlB
      cases bs with
      | nil => simp at heq
      | cons b bs =>
        let flag' := if a == b then flag else b
        let S1 := update (update (update (update S' sJ as) sTmp (a :: accA)) sN bs)
          sTmp2 (b :: accB)
        have hstep : LSProgram.step M ⟨some (l 1), (flag, sc), p, S', o⟩ =
            ⟨some (l 1), (flag', b), p, S1, o⟩ := by
          simp only [LSProgram.step, hM 1, checkLtJNStmt, stepAux, hJ, List.head?_cons,
            Option.isSome_some, ↓reduceIte, Option.getD_some, List.tail_cons,
            update_of_ne (by decide : sTmp ≠ sJ), hA, update_of_ne (by decide : sN ≠ sTmp),
            update_of_ne (by decide : sN ≠ sJ), hN, update_of_ne (by decide : sTmp2 ≠ sN),
            update_of_ne (by decide : sTmp2 ≠ sTmp), update_of_ne (by decide : sTmp2 ≠ sJ), hB]
          rfl
        have hH1 : ∀ i, (S1 i).length ≤ H := by
          intro i
          fin_cases i
          · simp [S1, sN, sJ, sTmp, sTmp2]
            have := hH' sN; rw [hN, List.length_cons] at this; omega
          · simp [S1, sN, sJ, sTmp, sTmp2, hH' 1]
          · simp [S1, sN, sJ, sTmp, sTmp2, hH' 2]
          · simp [S1, sN, sJ, sTmp, sTmp2, hH' 3]
          · simp [S1, sN, sJ, sTmp, sTmp2]
            have := hH' sJ; rw [hJ, List.length_cons] at this; omega
          · simp [S1, sN, sJ, sTmp, sTmp2, hH' 5]
          · simp [S1, sN, sJ, sTmp, sTmp2]
            simp only [List.length_cons] at hlA; omega
          · simp [S1, sN, sJ, sTmp, sTmp2]
            simp only [List.length_cons] at hlB; omega
        obtain ⟨b', hr⟩ := ih bs (a :: accA) (b :: accB) S1 flag' b (by simpa using heq)
          (by simp [S1, sN, sJ, sTmp, sTmp2]) (by simp [S1, sN, sJ, sTmp, sTmp2])
          (by simp [S1, sN, sJ, sTmp, sTmp2]) (by simp [S1, sN, sJ, sTmp, sTmp2])
          hH1 (by simp only [List.length_cons] at hlA ⊢; omega)
          (by simp only [List.length_cons] at hlB ⊢; omega)
        refine ⟨b', (LSReaches.single hstep hH' hH1).trans ?_⟩
        convert hr using 2
        · rfl
        · funext k; fin_cases k <;> simp [S1, sN, sJ, sTmp, sTmp2]
  obtain ⟨b, hr⟩ := hloop (S sJ) (S sN) [] [] S false false hlen rfl rfl hTmp hTmp2 hH
    (by simpa using hH sJ) (by simpa using hH sN)
  refine ⟨b, (LSReaches.single hstep0 hH hH).trans ?_⟩
  convert hr using 2
  funext k; fin_cases k <;> simp [sN, sJ, sTmp, sTmp2, hTmp, hTmp2]

-- Check `sI = fixedBits (W + 2) (2 ^ W + 1)` using `sW = replicate W true` (`W ≥ 2`).
def checkAtHeadStmt (l : Fin 5 → Λ) (next : Λ) : Fin 5 → LSStmt 8 Λ St
  | 0 =>
      .pop sI (fun _ o => (o.getD false, o.getD false)) <| .push sTmp (fun v => v.2) <|
      .pop sW (fun v o => (v.1, o.getD false)) <| .push sTmp2 (fun v => v.2) <|
      .goto fun _ => l 1
  | 1 =>
      .peek sW (fun v o => (v.1, o.isSome)) <| .branch (fun v => v.2)
        (.pop sW (fun v o => (v.1, o.getD false)) <| .push sTmp2 (fun v => v.2) <|
          .pop sI (fun v o => (v.1 && !o.getD false, o.getD false)) <|
          .push sTmp (fun v => v.2) <| .goto fun _ => l 1)
        (.goto fun _ => l 2)
  | 2 =>
      .pop sI (fun v o => (v.1 && o.getD false, o.getD false)) <| .push sTmp (fun v => v.2) <|
      .pop sI (fun v o => (v.1 && !o.getD false, o.getD false)) <| .push sTmp (fun v => v.2) <|
      .goto fun _ => l 3
  | 3 => moveStmt sTmp sI (l 3) (l 4)
  | 4 => moveStmt sTmp2 sW (l 4) next

theorem checkAtHead_run {input : List Bool} {M : Λ → LSStmt 8 Λ St} {H W i : ℕ}
    (hW : 2 ≤ W) (hi : i < 2 ^ (W + 2))
    (l : Fin 5 → Λ) (next : Λ) (hM : ∀ j : Fin 5, M (l j) = checkAtHeadStmt l next j)
    (v : St) (p : Fin (input.length + 2)) (S : Fin 8 → List Bool) (o : List Bool)
    (hSI : S sI = fixedBits (W + 2) i) (hSW : S sW = List.replicate W true)
    (hTmp : S sTmp = []) (hTmp2 : S sTmp2 = []) (hH : ∀ k, (S k).length ≤ H) :
    ∃ b : Bool, LSReaches M H ⟨some (l 0), v, p, S, o⟩
      ⟨some next, (decide (i = 2 ^ W + 1), b), p, S, o⟩ := by
  have hIlen : (fixedBits (W + 2) i).length = W + 2 := length_fixedBits _ _
  -- Decompose `fixedBits (W + 2) i = b0 :: mid ++ [bW, bW1]` with `mid.length = W - 1`.
  have hdecomp : ∃ (b0 bW bW1 : Bool) (mid : List Bool),
      mid.length = W - 1 ∧ fixedBits (W + 2) i = b0 :: (mid ++ [bW, bW1]) := by
    cases h0 : fixedBits (W + 2) i with
    | nil => simp [h0] at hIlen
    | cons b0 rest =>
      have hrest : rest.length = W + 1 := by simp [h0] at hIlen; omega
      let mid := rest.take (W - 1)
      let tail2 := rest.drop (W - 1)
      have hmid : mid.length = W - 1 := by simp [mid, hrest]; omega
      have htail : tail2.length = 2 := by simp [tail2, hrest]; omega
      match h2 : tail2 with
      | [bW, bW1] =>
        refine ⟨b0, bW, bW1, mid, hmid, ?_⟩
        rw [← h2]; exact congrArg (b0 :: ·) (List.take_append_drop (W - 1) rest).symm
      | [] | [_] | _ :: _ :: _ :: _ => simp at htail
  obtain ⟨b0, bW, bW1, mid, hmidLen, hIeq⟩ := hdecomp
  have hWsucc : W = (W - 1) + 1 := by omega
  have hWrep : List.replicate W true = true :: List.replicate (W - 1) true := by
    conv_lhs => rw [hWsucc, List.replicate_succ]
  -- Step 0: pop `b0` and first `true` of `sW`.
  let S0 := update (update (update (update S sI (mid ++ [bW, bW1])) sTmp [b0])
    sW (List.replicate (W - 1) true)) sTmp2 [true]
  have hstep0 : LSProgram.step M ⟨some (l 0), v, p, S, o⟩ =
      ⟨some (l 1), (b0, true), p, S0, o⟩ := by
    simp only [LSProgram.step, hM 0, checkAtHeadStmt, stepAux, hSI, hIeq, List.head?_cons,
      Option.getD_some, List.tail_cons, update_of_ne (by decide : sTmp ≠ sI), hTmp,
      update_of_ne (by decide : sW ≠ sTmp), update_of_ne (by decide : sW ≠ sI), hSW, hWrep,
      update_of_ne (by decide : sTmp2 ≠ sW), update_of_ne (by decide : sTmp2 ≠ sTmp),
      update_of_ne (by decide : sTmp2 ≠ sI), hTmp2]
    rfl
  have hH0 : ∀ k, (S0 k).length ≤ H := by
    intro k; fin_cases k
    · simp [S0, sI, sW, sTmp, sTmp2, hH 0]
    · simp [S0, sI, sW, sTmp, sTmp2]
      have := hH sW; rw [hSW, List.length_replicate] at this; omega
    · simp [S0, sI, sW, sTmp, sTmp2, hH 2]
    · simp [S0, sI, sW, sTmp, sTmp2, hmidLen]
      have := hH sI; rw [hSI, hIlen] at this; omega
    · simp [S0, sI, sW, sTmp, sTmp2, hH 4]
    · simp [S0, sI, sW, sTmp, sTmp2, hH 5]
    · simp [S0, sI, sW, sTmp, sTmp2]
      have := hH sI; rw [hSI, hIlen] at this; omega
    · simp [S0, sI, sW, sTmp, sTmp2]
      have := hH sW; rw [hSW, List.length_replicate] at this; omega
  -- Loop at `l 1`: consume `mid` alongside `sW = replicate mid.length true`.
  have hloop : ∀ (xs accI accW : List Bool) (S' : Fin 8 → List Bool) (flag sc : Bool),
      S' sI = xs ++ [bW, bW1] → S' sW = List.replicate xs.length true →
      S' sTmp = accI → S' sTmp2 = accW → (∀ k, (S' k).length ≤ H) →
      xs.length + 2 + accI.length ≤ H → xs.length + accW.length ≤ H →
      ∃ b : Bool, LSReaches M H ⟨some (l 1), (flag, sc), p, S', o⟩
        ⟨some (l 2), (flag && xs.all (· == false), b), p,
          update (update (update (update S' sW []) sTmp2 (List.replicate xs.length true ++ accW))
            sI [bW, bW1]) sTmp (xs.reverse ++ accI), o⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro accI accW S' flag sc hI' hW' hA hB hH' _ _
      refine ⟨false, LSReaches.single ?_ hH' ?_⟩
      · simp only [LSProgram.step, hM 1, checkAtHeadStmt, stepAux, hW', List.length_nil,
          List.replicate_zero, List.head?_nil, Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          List.all_nil, Bool.and_true, List.nil_append, List.reverse_nil]
        congr 1; funext k; fin_cases k <;> simp [sI, sW, sTmp, sTmp2, hI', hW', hA, hB]
      · intro k
        fin_cases k
        · simpa [sI, sW, sTmp, sTmp2] using hH' 0
        · simp [sI, sW, sTmp, sTmp2]
        · simpa [sI, sW, sTmp, sTmp2] using hH' 2
        · have := hH' sI; rw [hI'] at this; simpa [sI, sW, sTmp, sTmp2] using this
        · simpa [sI, sW, sTmp, sTmp2] using hH' 4
        · simpa [sI, sW, sTmp, sTmp2] using hH' 5
        · simpa [sI, sW, sTmp, sTmp2, ← hA] using hH' sTmp
        · simpa [sI, sW, sTmp, sTmp2, ← hB] using hH' sTmp2
    | cons x xs ih =>
      intro accI accW S' flag sc hI' hW' hA hB hH' hlI hlW
      let S1 := update (update (update (update S' sW (List.replicate xs.length true))
        sTmp2 (true :: accW)) sI (xs ++ [bW, bW1])) sTmp (x :: accI)
      have hstep : LSProgram.step M ⟨some (l 1), (flag, sc), p, S', o⟩ =
          ⟨some (l 1), (flag && !x, x), p, S1, o⟩ := by
        simp only [LSProgram.step, hM 1, checkAtHeadStmt, stepAux, hW', List.length_cons,
          List.replicate_succ, List.head?_cons, Option.isSome_some, ↓reduceIte, Option.getD_some,
          List.tail_cons, update_of_ne (by decide : sTmp2 ≠ sW), hB,
          update_of_ne (by decide : sI ≠ sTmp2), update_of_ne (by decide : sI ≠ sW), hI',
          List.cons_append, update_of_ne (by decide : sTmp ≠ sI),
          update_of_ne (by decide : sTmp ≠ sTmp2), update_of_ne (by decide : sTmp ≠ sW), hA]
        rfl
      have hH1 : ∀ k, (S1 k).length ≤ H := by
        intro k; fin_cases k
        · simp [S1, sI, sW, sTmp, sTmp2, hH' 0]
        · simp [S1, sI, sW, sTmp, sTmp2]
          simp only [List.length_cons] at hlW; omega
        · simp [S1, sI, sW, sTmp, sTmp2, hH' 2]
        · simp [S1, sI, sW, sTmp, sTmp2]
          simp only [List.length_cons] at hlI; omega
        · simp [S1, sI, sW, sTmp, sTmp2, hH' 4]
        · simp [S1, sI, sW, sTmp, sTmp2, hH' 5]
        · simp [S1, sI, sW, sTmp, sTmp2]
          simp only [List.length_cons] at hlI; omega
        · simp [S1, sI, sW, sTmp, sTmp2]
          simp only [List.length_cons] at hlW; omega
      obtain ⟨b, hr⟩ := ih (x :: accI) (true :: accW) S1 (flag && !x) x
        (by simp [S1, sI, sW, sTmp, sTmp2]) (by simp [S1, sI, sW, sTmp, sTmp2])
        (by simp [S1, sI, sW, sTmp, sTmp2]) (by simp [S1, sI, sW, sTmp, sTmp2])
        hH1 (by simp only [List.length_cons] at hlI ⊢; omega)
        (by simp only [List.length_cons] at hlW ⊢; omega)
      refine ⟨b, (LSReaches.single hstep hH' hH1).trans ?_⟩
      convert hr using 2
      · cases x <;> simp
      · funext k; fin_cases k <;> simp [S1, sI, sW, sTmp, sTmp2, List.replicate_succ']
  have hSIH : W + 2 ≤ H := by have := hH sI; rwa [hSI, hIlen] at this
  have hSWH : W ≤ H := by have := hH sW; rwa [hSW, List.length_replicate] at this
  obtain ⟨b1, hr1⟩ := hloop mid [b0] [true] S0 b0 true
    (by simp [S0, sI, sW, sTmp, sTmp2]) (by rw [hmidLen]; simp [S0, sI, sW, sTmp, sTmp2])
    (by simp [S0, sI, sW, sTmp, sTmp2]) (by simp [S0, sI, sW, sTmp, sTmp2])
    hH0 (by simp [hmidLen]; omega) (by simp [hmidLen]; omega)
  let S1 := update (update (update (update S0 sW [])
    sTmp2 (List.replicate mid.length true ++ [true])) sI [bW, bW1]) sTmp (mid.reverse ++ [b0])
  have hH1 : ∀ k, (S1 k).length ≤ H := by
    intro k; fin_cases k
    · simp [S1, S0, sI, sW, sTmp, sTmp2, hH 0]
    · simp [S1, sI, sW, sTmp, sTmp2]
    · simp [S1, S0, sI, sW, sTmp, sTmp2, hH 2]
    · simp [S1, sI, sW, sTmp, sTmp2]; omega
    · simp [S1, S0, sI, sW, sTmp, sTmp2, hH 4]
    · simp [S1, S0, sI, sW, sTmp, sTmp2, hH 5]
    · simp [S1, sI, sW, sTmp, sTmp2, hmidLen]; omega
    · simp [S1, sI, sW, sTmp, sTmp2, hmidLen]; omega
  -- Step at `l 2`: pop `bW` and `bW1`.
  let flagAll := (b0 && mid.all (· == false)) && bW && !bW1
  let S2 := update (update S1 sI []) sTmp (bW1 :: bW :: (mid.reverse ++ [b0]))
  have hstep2 : LSProgram.step M ⟨some (l 2), (b0 && mid.all (· == false), b1), p, S1, o⟩ =
      ⟨some (l 3), (flagAll, bW1), p, S2, o⟩ := by
    simp only [LSProgram.step, hM 2, checkAtHeadStmt, stepAux, S1, sI, sW, sTmp, sTmp2,
      update_of_ne, update_self, ne_eq, Fin.reduceEq, not_false_eq_true, List.head?_cons,
      Option.getD_some, List.tail_cons, S2, flagAll]
    congr 1; funext k; fin_cases k <;> simp
  have hH2 : ∀ k, (S2 k).length ≤ H := by
    intro k; fin_cases k
    · simp [S2, S1, S0, sI, sW, sTmp, sTmp2, hH 0]
    · simp [S2, S1, sI, sW, sTmp, sTmp2]
    · simp [S2, S1, S0, sI, sW, sTmp, sTmp2, hH 2]
    · simp [S2, sI, sTmp]
    · simp [S2, S1, S0, sI, sW, sTmp, sTmp2, hH 4]
    · simp [S2, S1, S0, sI, sW, sTmp, sTmp2, hH 5]
    · simp [S2, sI, sTmp, hmidLen]; omega
    · simp [S2, S1, sI, sW, sTmp, sTmp2, hmidLen]; omega
  -- Restore `sTmp → sI` (`l 3`) and `sTmp2 → sW` (`l 4`).
  obtain ⟨b3, hr3⟩ := move_run (by decide : sTmp ≠ sI) (hM 3) (flagAll, bW1) p S2 o hH2
    (by simp [S2, sI, sTmp, hmidLen]; omega)
  let S3 := update (update S2 sTmp []) sI ((S2 sTmp).reverse ++ S2 sI)
  have hH3 : ∀ k, (S3 k).length ≤ H := by
    intro k; fin_cases k
    · simp [S3, S2, S1, S0, sI, sW, sTmp, sTmp2, hH 0]
    · simp [S3, S2, S1, sI, sW, sTmp, sTmp2]
    · simp [S3, S2, S1, S0, sI, sW, sTmp, sTmp2, hH 2]
    · simp [S3, S2, sI, sTmp, hmidLen]; omega
    · simp [S3, S2, S1, S0, sI, sW, sTmp, sTmp2, hH 4]
    · simp [S3, S2, S1, S0, sI, sW, sTmp, sTmp2, hH 5]
    · simp [S3, sI, sTmp]
    · simp [S3, S2, S1, sI, sW, sTmp, sTmp2, hmidLen]; omega
  obtain ⟨b4, hr4⟩ := move_run (by decide : sTmp2 ≠ sW) (hM 4) (flagAll, b3) p S3 o hH3
    (by simp [S3, S2, S1, sI, sW, sTmp, sTmp2, hmidLen]; omega)
  have hflag : flagAll = decide (i = 2 ^ W + 1) := by
    rw [Bool.eq_iff_iff, decide_eq_true_iff]
    have hpow : 2 ^ W + 1 < 2 ^ (W + 2) := by
      have : 4 ≤ 2 ^ W := by have := Nat.pow_le_pow_right (by decide : 0 < 2) hW; omega
      rw [pow_add]; omega
    have hfixed := fixedBits_powTwoPlusOne hW
    constructor
    · intro h
      simp only [flagAll, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true,
        beq_iff_eq] at h
      have hb0 : b0 = true := h.1.1.1
      have hmidAll : ∀ x ∈ mid, x = false := h.1.1.2
      have hbW : bW = true := h.1.2
      have hbW1 : bW1 = false := h.2
      have hmidEq : mid = List.replicate (W - 1) false := by
        refine List.ext_getElem (by simp [hmidLen]) fun r hr _ => ?_
        simpa using hmidAll mid[r] (List.getElem_mem hr)
      have hEq : fixedBits (W + 2) i = fixedBits (W + 2) (2 ^ W + 1) := by
        rw [hIeq, hb0, hmidEq, hbW, hbW1, hfixed]
      have hv := congrArg bitsVal hEq
      rwa [bitsVal_fixedBits hi, bitsVal_fixedBits hpow] at hv
    · intro heq
      subst heq
      rw [hfixed] at hIeq
      injection hIeq with hb0 hrest
      have hmidEq : mid = List.replicate (W - 1) false := by
        have := congrArg (List.take (W - 1)) hrest
        simpa [hmidLen] using this.symm
      have htail : [bW, bW1] = [true, false] := by
        have := congrArg (List.drop (W - 1)) hrest
        simpa [hmidLen] using this.symm
      injection htail with hbW htail'
      injection htail' with hbW1 _
      simp [flagAll, hb0, hmidEq, hbW, hbW1]
  refine ⟨b4, ((LSReaches.single hstep0 hH hH0).trans hr1).trans
    ((LSReaches.single hstep2 hH1 hH2).trans (hr3.trans ?_))⟩
  convert hr4 using 2
  · rw [hflag]
  · funext k; fin_cases k
    · simp [S3, S2, S1, S0, sI, sW, sTmp, sTmp2]
    · simp only [S3, S2, S1, S0, sI, sW, sTmp, sTmp2, update_self, update_of_ne, ne_eq,
        Fin.reduceEq, not_false_eq_true, List.append_nil, List.reverse_append,
        List.reverse_replicate, List.reverse_singleton, List.singleton_append, hmidLen,
        ← List.replicate_succ, ← hWsucc]
      exact hSW
    · simp [S3, S2, S1, S0, sI, sW, sTmp, sTmp2]
    · simp [S3, S2, S1, S0, sI, sW, sTmp, sTmp2, hSI, hIeq, List.append_assoc]
    · simp [S3, S2, S1, S0, sI, sW, sTmp, sTmp2]
    · simp [S3, S2, S1, S0, sI, sW, sTmp, sTmp2]
    · simp [S3, S2, S1, S0, sI, sW, sTmp, sTmp2, hTmp]
    · simp [S3, S2, S1, S0, sI, sW, sTmp, sTmp2, hTmp2]

end Subroutines

end MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal.EmitterSub
