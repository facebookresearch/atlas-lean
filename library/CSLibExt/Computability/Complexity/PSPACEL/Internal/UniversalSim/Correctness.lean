/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PSPACEL.Internal.UniversalSim.Machine
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

@[expose] public section

set_option autoImplicit false

namespace Cslib.Complexity.PSPACEL.Internal.UniversalSim

open _root_.Turing Cslib.Turing.MultiTapeTM

-- ---------------------------------------------------------------------------
-- 4. Termination and faithful simulation
-- ---------------------------------------------------------------------------

private def tapeOfList (l : List Bool) (z : ℤ) : Option Bool :=
  if 0 ≤ z then l[z.toNat]? else none

private lemma tapeOfList_nat (l : List Bool) (j : ℕ) :
    tapeOfList l (j : ℤ) = l[j]? := by
  simp [tapeOfList]

private lemma tapeOfList_neg (l : List Bool) (z : ℤ) (hz : z < 0) :
    tapeOfList l z = none := by
  simp [tapeOfList, show ¬ (0 ≤ z) by omega]

private lemma tapeOfList_set (l : List Bool) (j : ℕ) (hj : j < l.length) (b : Bool) :
    Function.update (tapeOfList l) (j : ℤ) (some b) = tapeOfList (l.set j b) := by
  funext z
  by_cases hz : z = (j : ℤ)
  · subst hz; simp [tapeOfList, hj]
  · rw [Function.update_of_ne hz]
    by_cases h0 : 0 ≤ z
    · have hne : z.toNat ≠ j := by omega
      simp [tapeOfList, h0, List.getElem?_set_ne hne.symm]
    · simp [tapeOfList, h0]

private lemma tapeOfList_append_one (l : List Bool) (b : Bool) :
    Function.update (tapeOfList l) (l.length : ℤ) (some b) = tapeOfList (l ++ [b]) := by
  funext z
  by_cases hz : z = (l.length : ℤ)
  · subst hz; simp [tapeOfList]
  · rw [Function.update_of_ne hz]
    by_cases h0 : 0 ≤ z
    · by_cases hlt : z.toNat < l.length
      · simp [tapeOfList, h0, List.getElem?_append_left hlt]
      · have hgt : l.length < z.toNat := by omega
        have h1 : l[z.toNat]? = none := List.getElem?_eq_none (by omega)
        have h2 : (l ++ [b])[z.toNat]? = none := List.getElem?_eq_none (by simp; omega)
        simp [tapeOfList, h0, h1, h2]
    · simp [tapeOfList, h0]

private lemma tapeOfList_update_eq (l : List Bool) (j : ℕ) (hj : l.length = j) (b : Bool) :
    Function.update (tapeOfList l) (j : ℤ) (some b) = tapeOfList (l ++ [b]) := by
  subst hj; exact tapeOfList_append_one l b

private def blankOn (a b : ℤ) (z : ℤ) : Option Bool :=
  if a ≤ z ∧ z ≤ b then some false else none

private def workDef (n : ℕ) (wt : ℤ → Option Bool) (z : ℤ) : Option Bool :=
  if -(n : ℤ) ≤ z ∧ z ≤ n then some (wt z).isSome else none

private def workVal (n : ℕ) (wt : ℤ → Option Bool) (z : ℤ) : Option Bool :=
  if -(n : ℤ) ≤ z ∧ z ≤ n then some ((wt z).getD false) else none

private lemma blankOn_eq_workDef (n : ℕ) : blankOn (-(n : ℤ)) n = workDef n (fun _ => none) := by
  funext z; simp [blankOn, workDef]

private lemma blankOn_eq_workVal (n : ℕ) : blankOn (-(n : ℤ)) n = workVal n (fun _ => none) := by
  funext z; simp [blankOn, workVal]

private lemma workDef_update (n : ℕ) (wt : ℤ → Option Bool) (p : ℤ)
    (hp1 : -(n : ℤ) ≤ p) (hp2 : p ≤ n) (ww : Option Bool) :
    Function.update (workDef n wt) p (some (encOptBool ww).1) =
      workDef n (Function.update wt p ww) := by
  funext z
  by_cases hz : z = p
  · subst hz; cases ww with
    | none => simp [workDef, hp1, hp2, encOptBool]
    | some b => cases b <;> simp [workDef, hp1, hp2, encOptBool]
  · simp [Function.update_of_ne hz, workDef]

private lemma workVal_update (n : ℕ) (wt : ℤ → Option Bool) (p : ℤ)
    (hp1 : -(n : ℤ) ≤ p) (hp2 : p ≤ n) (ww : Option Bool) :
    Function.update (workVal n wt) p (some (encOptBool ww).2) =
      workVal n (Function.update wt p ww) := by
  funext z
  by_cases hz : z = p
  · subst hz; cases ww with
    | none => simp [workVal, hp1, hp2, encOptBool]
    | some b => cases b <;> simp [workVal, hp1, hp2, encOptBool]
  · simp [Function.update_of_ne hz, workVal]

private lemma decOptBool_work (wt : ℤ → Option Bool) (p : ℤ) :
    decOptBool (wt p).isSome ((wt p).getD false) = wt p := by
  cases wt p with
  | none => rfl
  | some b => cases b <;> rfl

private def updTape (t : ℤ → Option Bool) (p : ℤ) (w : Option (Option Bool)) : ℤ → Option Bool :=
  match w with | none => t | some s => Function.update t p s

private def uCfg {x : List Bool} (st : Option UState) (ip : Fin (x.length + 2))
    (t0 t1 t2 t3 t4 t5 : ℤ → Option Bool) (p0 p2 p3 p4 p5 : ℤ) (out : List Bool) :
    Cfg 6 Bool UState x where
  state := st
  inputPos := ip
  workTapes i := match i with
    | ⟨0, _⟩ => t0 | ⟨1, _⟩ => t1 | ⟨2, _⟩ => t2
    | ⟨3, _⟩ => t3 | ⟨4, _⟩ => t4 | ⟨5, _⟩ => t5
  workTapePos i := match i with
    | ⟨0, _⟩ => p0 | ⟨1, _⟩ => p0 | ⟨2, _⟩ => p2
    | ⟨3, _⟩ => p3 | ⟨4, _⟩ => p4 | ⟨5, _⟩ => p5
  output := out

private lemma apply_uAct_uCfg {x : List Bool} {st : Option UState} {ip : Fin (x.length + 2)}
    {t0 t1 t2 t3 t4 t5 : ℤ → Option Bool} {p0 p2 p3 p4 p5 : ℤ} {out : List Bool}
    {q : Option UState} {dm : SignType} {m0 m1 m2 m3 m4 m5 : WM} {o' : Option Bool}
    (hm : m0.2 = m1.2) :
    (uAct q dm m0 m1 m2 m3 m4 m5 o').apply (uCfg st ip t0 t1 t2 t3 t4 t5 p0 p2 p3 p4 p5 out) =
      uCfg q (moveInputPos ip dm)
        (updTape t0 p0 m0.1) (updTape t1 p0 m1.1) (updTape t2 p2 m2.1)
        (updTape t3 p3 m3.1) (updTape t4 p4 m4.1) (updTape t5 p5 m5.1)
        (p0 + m0.2) (p2 + m2.2) (p3 + m3.2) (p4 + m4.2) (p5 + m5.2) (out ++ o'.toList) := by
  apply Cfg.ext <;> try rfl
  · funext i; fin_cases i
    · cases h0 : m0.1 <;> simp [uAct, uCfg, Action.apply, updTape, h0]
    · cases h1 : m1.1 <;> simp [uAct, uCfg, Action.apply, updTape, h1]
    · cases h2 : m2.1 <;> simp [uAct, uCfg, Action.apply, updTape, h2]
    · cases h3 : m3.1 <;> simp [uAct, uCfg, Action.apply, updTape, h3]
    · cases h4 : m4.1 <;> simp [uAct, uCfg, Action.apply, updTape, h4]
    · cases h5 : m5.1 <;> simp [uAct, uCfg, Action.apply, updTape, h5]
  · funext i; fin_cases i <;> simp [uAct, uCfg, Action.apply, hm]

private lemma step_uCfg {x : List Bool} (s : UState) (ip : Fin (x.length + 2))
    (t0 t1 t2 t3 t4 t5 : ℤ → Option Bool) (p0 p2 p3 p4 p5 : ℤ) (out : List Bool) :
    univTM.step (uCfg (some s) ip t0 t1 t2 t3 t4 t5 p0 p2 p3 p4 p5 out) =
      (uTr s (uCfg (some s) ip t0 t1 t2 t3 t4 t5 p0 p2 p3 p4 p5 out).inputSymbol
        (fun i => match i with
          | ⟨0, _⟩ => t0 p0 | ⟨1, _⟩ => t1 p0 | ⟨2, _⟩ => t2 p2
          | ⟨3, _⟩ => t3 p3 | ⟨4, _⟩ => t4 p4 | ⟨5, _⟩ => t5 p5)).apply
        (uCfg (some s) ip t0 t1 t2 t3 t4 t5 p0 p2 p3 p4 p5 out) := by
  rw [univTM, MultiTapeTM.step_of_state rfl, MultiTapeTM.tr_ofTr]
  congr 2; funext i; fin_cases i <;> rfl

private def Reaches {x : List Bool} (c d : Cfg 6 Bool UState x) : Prop :=
  ∃ u, univTM.runFrom c u = d

private lemma Reaches.refl {x : List Bool} (c : Cfg 6 Bool UState x) : Reaches c c :=
  ⟨0, rfl⟩

private lemma Reaches.step {x : List Bool} {c d : Cfg 6 Bool UState x}
    (h : univTM.step c = d) : Reaches c d :=
  ⟨1, by rw [MultiTapeTM.runFrom_succ]; exact h⟩

private lemma Reaches.trans {x : List Bool} {c d e : Cfg 6 Bool UState x}
    (h1 : Reaches c d) (h2 : Reaches d e) : Reaches c e := by
  rcases h1 with ⟨u, rfl⟩; rcases h2 with ⟨v, rfl⟩
  exact ⟨u + v, by rw [MultiTapeTM.runFrom_add]⟩

private def Aborts {x : List Bool} (c : Cfg 6 Bool UState x) : Prop :=
  ∃ d, Reaches c d ∧ d.Halted ∧ d.output = [false]

private lemma Reaches.aborts {x : List Bool} {c d : Cfg 6 Bool UState x}
    (h1 : Reaches c d) (h2 : Aborts d) : Aborts c := by
  rcases h2 with ⟨e, h2, hh, ho⟩; exact ⟨e, h1.trans h2, hh, ho⟩

private lemma aborts_of_abortStep {x : List Bool} {c : Cfg 6 Bool UState x}
    (hs : univTM.step c = abortAct.apply c) (ho : c.output = []) : Aborts c :=
  ⟨abortAct.apply c, Reaches.step hs, rfl, by simp [abortAct, uAct, Action.apply, ho]⟩

private lemma computes_of_reaches_halt {x : List Bool} {c : Cfg 6 Bool UState x} {ans : List Bool}
    (hr : Reaches (univTM.initCfg x) c) (hh : c.Halted) (ho : c.output = ans) :
    univTM.Computes x ans := by
  rcases hr with ⟨u, hu⟩
  exact ⟨u, by rw [hu]; exact hh, by rw [hu]; exact ho⟩

private lemma split_leading_ones (x : List Bool) :
    ∃ b tail, x = List.replicate b true ++ tail ∧ (tail = [] ∨ ∃ rest, tail = false :: rest) := by
  induction x with
  | nil => exact ⟨0, [], rfl, Or.inl rfl⟩
  | cons hd tl ih =>
    cases hd with
    | false => exact ⟨0, false :: tl, rfl, Or.inr ⟨tl, rfl⟩⟩
    | true =>
      rcases ih with ⟨b, tail, htl, hcase⟩
      exact ⟨b + 1, tail, by simp [List.replicate_succ, htl], hcase⟩

private lemma initR_loop (x : List Bool) (hx : 0 < x.length) :
    ∀ (rem j : ℕ) (hj : j + rem = x.length),
      Reaches
        (uCfg (x := x) (some .initR) ⟨j + 1, by omega⟩
          (blankOn 0 (max 0 ((j : ℤ) - 1))) (blankOn 0 (max 0 ((j : ℤ) - 1)))
          (tapeOfList (x.take j)) (fun _ => none) (fun _ => none)
          (tapeOfList (List.replicate j false)) j j 0 0 j [])
        (uCfg (x := x) (some .initBack1) ⟨x.length, by omega⟩
          (blankOn 0 x.length) (blankOn 0 x.length) (tapeOfList x)
          (fun _ => none) (fun _ => none) (tapeOfList (List.replicate x.length false))
          (x.length - 1 : ℤ) (x.length - 1 : ℤ) 0 0 (x.length - 1 : ℤ) []) := by
  intro rem
  induction rem with
  | zero =>
    intro j hj
    have hje : j = x.length := by omega
    subst j
    have hin : (uCfg (x := x) (some .initR) ⟨x.length + 1, by omega⟩
        (blankOn 0 (max 0 ((x.length : ℤ) - 1))) (blankOn 0 (max 0 ((x.length : ℤ) - 1)))
        (tapeOfList (x.take x.length)) (fun _ => none) (fun _ => none)
        (tapeOfList (List.replicate x.length false))
        x.length x.length 0 0 x.length []).inputSymbol =
        none := inputSymbol_eq_none_of_boundary (Or.inr rfl)
    exact Reaches.step (by
      rw [step_uCfg, hin]; simp only [uTr]
      rw [apply_uAct_uCfg rfl]
      have hmv : moveInputPos (⟨x.length + 1, by omega⟩ : Fin (x.length + 2)) (-1) =
          ⟨x.length, by omega⟩ := by
        apply Fin.ext
        have := val_moveInputPos_eq (⟨x.length + 1, by omega⟩ : Fin (x.length + 2)) (-1)
        simp only [SignType.cast] at this; dsimp only at this ⊢; omega
      have hbl : updTape (blankOn 0 (max 0 ((x.length : ℤ) - 1))) x.length (some (some false)) =
          blankOn 0 x.length := by
        funext z; by_cases hz : z = x.length
        · subst hz; simp [updTape, blankOn]
        · simp only [updTape, Function.update_of_ne hz, blankOn]
          have hiff : (0 ≤ z ∧ z ≤ max 0 ((x.length : ℤ) - 1)) ↔ (0 ≤ z ∧ z ≤ x.length) := by omega
          rw [if_congr hiff rfl rfl]
      rw [hmv, hbl]; simp [updTape, List.take_length, sub_eq_add_neg])
  | succ rem ih =>
    intro j hj
    have hlt : j < x.length := by omega
    have hin : (uCfg (x := x) (some .initR) ⟨j + 1, by omega⟩
        (blankOn 0 (max 0 ((j : ℤ) - 1))) (blankOn 0 (max 0 ((j : ℤ) - 1)))
        (tapeOfList (x.take j)) (fun _ => none) (fun _ => none)
        (tapeOfList (List.replicate j false)) j j 0 0 j []).inputSymbol = some x[j] :=
      inputSymbolInner j (by change j + 1 = 1 + j; omega) hlt
    have hs : univTM.step (uCfg (x := x) (some .initR) ⟨j + 1, by omega⟩
        (blankOn 0 (max 0 ((j : ℤ) - 1))) (blankOn 0 (max 0 ((j : ℤ) - 1)))
        (tapeOfList (x.take j)) (fun _ => none) (fun _ => none)
        (tapeOfList (List.replicate j false)) j j 0 0 j []) =
        uCfg (x := x) (some .initR) ⟨j + 1 + 1, by omega⟩
          (blankOn 0 (max 0 (((j + 1 : ℕ) : ℤ) - 1))) (blankOn 0 (max 0 (((j + 1 : ℕ) : ℤ) - 1)))
          (tapeOfList (x.take (j + 1))) (fun _ => none) (fun _ => none)
          (tapeOfList (List.replicate (j + 1) false))
          ((j + 1 : ℕ) : ℤ) ((j + 1 : ℕ) : ℤ) 0 0 ((j + 1 : ℕ) : ℤ) [] := by
      rw [step_uCfg, hin]; simp only [uTr]
      rw [apply_uAct_uCfg rfl]
      have hmv : moveInputPos (⟨j + 1, by omega⟩ : Fin (x.length + 2)) 1 =
          ⟨j + 1 + 1, by omega⟩ := by
        apply Fin.ext
        have := val_moveInputPos_eq (⟨j + 1, by omega⟩ : Fin (x.length + 2)) 1
        simp only [SignType.cast] at this; dsimp only at this ⊢; omega
      have hbl : updTape (blankOn 0 (max 0 ((j : ℤ) - 1))) j (some (some false)) =
          blankOn 0 (max 0 (((j + 1 : ℕ) : ℤ) - 1)) := by
        funext z; by_cases hz : z = j
        · subst hz; simp [updTape, blankOn]
        · simp only [updTape, Function.update_of_ne hz, blankOn]
          have hiff : (0 ≤ z ∧ z ≤ max 0 ((j : ℤ) - 1)) ↔
              (0 ≤ z ∧ z ≤ max 0 (((j + 1 : ℕ) : ℤ) - 1)) := by omega
          rw [if_congr hiff rfl rfl]
      have htk : updTape (tapeOfList (x.take j)) j (some (some x[j])) =
          tapeOfList (x.take (j + 1)) := by
        rw [updTape, tapeOfList_update_eq (x.take j) j (by simp [Nat.min_eq_left hlt.le]),
          List.take_succ_eq_append_getElem hlt]
      have hrep : updTape (tapeOfList (List.replicate j false)) j (some (some false)) =
          tapeOfList (List.replicate (j + 1) false) := by
        rw [updTape, tapeOfList_update_eq (List.replicate j false) j List.length_replicate,
          List.replicate_succ']
      rw [hmv, hbl, htk, hrep]; simp [updTape]
    exact (Reaches.step hs).trans (ih (j + 1) (by omega))

private lemma initBack1_loop (x : List Bool) (hx : 0 < x.length) :
    ∀ (j : ℕ) (hj : j ≤ x.length),
      Reaches
        (uCfg (x := x) (some .initBack1) ⟨j, by omega⟩
          (blankOn 0 x.length) (blankOn 0 x.length) (tapeOfList x)
          (fun _ => none) (fun _ => none) (tapeOfList (List.replicate x.length false))
          ((j : ℤ) - 1) ((j : ℤ) - 1) 0 0 ((j : ℤ) - 1) [])
        (uCfg (x := x) (some .initL) 1
          (blankOn 0 x.length) (blankOn 0 x.length) (tapeOfList x)
          (fun _ => none) (fun _ => none) (tapeOfList (List.replicate x.length false))
          0 0 0 0 0 []) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hin : (uCfg (x := x) (some .initBack1) ⟨0, by omega⟩
        (blankOn 0 x.length) (blankOn 0 x.length) (tapeOfList x)
        (fun _ => none) (fun _ => none) (tapeOfList (List.replicate x.length false))
        (-1) (-1) 0 0 (-1) []).inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inl rfl)
    exact Reaches.step (by
      simp only [Nat.cast_zero, zero_sub]
      rw [step_uCfg, hin]; simp only [uTr]
      rw [apply_uAct_uCfg rfl]
      have hmv : moveInputPos (⟨0, by omega⟩ : Fin (x.length + 2)) 1 = 1 := by
        apply Fin.ext
        have := val_moveInputPos_eq (⟨0, by omega⟩ : Fin (x.length + 2)) 1
        simp only [SignType.cast] at this
        change (moveInputPos ⟨0, by omega⟩ 1).val = 1 % (x.length + 2)
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      rw [hmv]; simp [updTape])
  | succ j ih =>
    intro hj
    have hin : (uCfg (x := x) (some .initBack1) ⟨j + 1, by omega⟩
        (blankOn 0 x.length) (blankOn 0 x.length) (tapeOfList x)
        (fun _ => none) (fun _ => none) (tapeOfList (List.replicate x.length false))
        (((j + 1 : ℕ) : ℤ) - 1) (((j + 1 : ℕ) : ℤ) - 1) 0 0
        (((j + 1 : ℕ) : ℤ) - 1) []).inputSymbol =
        some x[j] := inputSymbolInner j (by change j + 1 = 1 + j; omega) (by omega)
    have hs : univTM.step (uCfg (x := x) (some .initBack1) ⟨j + 1, by omega⟩
        (blankOn 0 x.length) (blankOn 0 x.length) (tapeOfList x)
        (fun _ => none) (fun _ => none) (tapeOfList (List.replicate x.length false))
        (((j + 1 : ℕ) : ℤ) - 1) (((j + 1 : ℕ) : ℤ) - 1) 0 0 (((j + 1 : ℕ) : ℤ) - 1) []) =
        uCfg (x := x) (some .initBack1) ⟨j, by omega⟩
          (blankOn 0 x.length) (blankOn 0 x.length) (tapeOfList x)
          (fun _ => none) (fun _ => none) (tapeOfList (List.replicate x.length false))
          ((j : ℤ) - 1) ((j : ℤ) - 1) 0 0 ((j : ℤ) - 1) [] := by
      rw [step_uCfg, hin]; simp only [uTr]
      rw [apply_uAct_uCfg rfl]
      have hmv : moveInputPos (⟨j + 1, by omega⟩ : Fin (x.length + 2)) (-1) = ⟨j, by omega⟩ := by
        apply Fin.ext
        have := val_moveInputPos_eq (⟨j + 1, by omega⟩ : Fin (x.length + 2)) (-1)
        simp only [SignType.cast] at this; dsimp only at this ⊢; omega
      have hsub : (((j + 1 : ℕ) : ℤ) - 1) + -1 = (j : ℤ) - 1 := by push_cast; ring
      simp only [hmv, SignType.coe_neg_one, SignType.coe_zero, add_zero, hsub, updTape,
        Option.toList_none, List.append_nil]
    exact (Reaches.step hs).trans (ih (by omega))

private lemma initL_loop (x : List Bool) (hx : 0 < x.length) :
    ∀ (rem j : ℕ) (hj : j + rem = x.length),
      Reaches
        (uCfg (x := x) (some .initL) ⟨j + 1, by omega⟩
          (blankOn (min 0 (-(j : ℤ) + 1)) x.length) (blankOn (min 0 (-(j : ℤ) + 1)) x.length)
          (tapeOfList x) (fun _ => none) (fun _ => none)
          (tapeOfList (List.replicate x.length false)) (-(j : ℤ)) 0 0 0 0 [])
        (uCfg (x := x) (some .initBack2) ⟨x.length, by omega⟩
          (blankOn (-(x.length : ℤ)) x.length) (blankOn (-(x.length : ℤ)) x.length)
          (tapeOfList x) (fun _ => none) (fun _ => none)
          (tapeOfList (List.replicate x.length false)) (-(x.length : ℤ) + 1) 0 0 0 0 []) := by
  intro rem
  induction rem with
  | zero =>
    intro j hj
    have hje : j = x.length := by omega
    subst j
    have hin : (uCfg (x := x) (some .initL) ⟨x.length + 1, by omega⟩
        (blankOn (min 0 (-(x.length : ℤ) + 1)) x.length)
        (blankOn (min 0 (-(x.length : ℤ) + 1)) x.length)
        (tapeOfList x) (fun _ => none) (fun _ => none)
        (tapeOfList (List.replicate x.length false)) (-(x.length : ℤ)) 0 0 0 0 []).inputSymbol =
        none := inputSymbol_eq_none_of_boundary (Or.inr rfl)
    exact Reaches.step (by
      rw [step_uCfg, hin]; simp only [uTr]
      rw [apply_uAct_uCfg rfl]
      have hmv : moveInputPos (⟨x.length + 1, by omega⟩ : Fin (x.length + 2)) (-1) =
          ⟨x.length, by omega⟩ := by
        apply Fin.ext
        have := val_moveInputPos_eq (⟨x.length + 1, by omega⟩ : Fin (x.length + 2)) (-1)
        simp only [SignType.cast] at this; dsimp only at this ⊢; omega
      have hbl : updTape (blankOn (min 0 (-(x.length : ℤ) + 1)) x.length)
          (-(x.length : ℤ)) (some (some false)) = blankOn (-(x.length : ℤ)) x.length := by
        funext z; by_cases hz : z = -(x.length : ℤ)
        · subst hz; simp [updTape, blankOn]
        · simp only [updTape, Function.update_of_ne hz, blankOn]
          have hiff : (min 0 (-(x.length : ℤ) + 1) ≤ z ∧ z ≤ x.length) ↔
              (-(x.length : ℤ) ≤ z ∧ z ≤ x.length) := by omega
          rw [if_congr hiff rfl rfl]
      rw [hmv, hbl]; simp [updTape])
  | succ rem ih =>
    intro j hj
    have hlt : j < x.length := by omega
    have hin : (uCfg (x := x) (some .initL) ⟨j + 1, by omega⟩
        (blankOn (min 0 (-(j : ℤ) + 1)) x.length) (blankOn (min 0 (-(j : ℤ) + 1)) x.length)
        (tapeOfList x) (fun _ => none) (fun _ => none)
        (tapeOfList (List.replicate x.length false)) (-(j : ℤ)) 0 0 0 0 []).inputSymbol =
        some x[j] := inputSymbolInner j (by change j + 1 = 1 + j; omega) hlt
    have hs : univTM.step (uCfg (x := x) (some .initL) ⟨j + 1, by omega⟩
        (blankOn (min 0 (-(j : ℤ) + 1)) x.length) (blankOn (min 0 (-(j : ℤ) + 1)) x.length)
        (tapeOfList x) (fun _ => none) (fun _ => none)
        (tapeOfList (List.replicate x.length false)) (-(j : ℤ)) 0 0 0 0 []) =
        uCfg (x := x) (some .initL) ⟨j + 1 + 1, by omega⟩
          (blankOn (min 0 (-((j + 1 : ℕ) : ℤ) + 1)) x.length)
          (blankOn (min 0 (-((j + 1 : ℕ) : ℤ) + 1)) x.length)
          (tapeOfList x) (fun _ => none) (fun _ => none)
          (tapeOfList (List.replicate x.length false)) (-((j + 1 : ℕ) : ℤ)) 0 0 0 0 [] := by
      rw [step_uCfg, hin]; simp only [uTr]
      rw [apply_uAct_uCfg rfl]
      have hmv : moveInputPos (⟨j + 1, by omega⟩ : Fin (x.length + 2)) 1 =
          ⟨j + 1 + 1, by omega⟩ := by
        apply Fin.ext
        have := val_moveInputPos_eq (⟨j + 1, by omega⟩ : Fin (x.length + 2)) 1
        simp only [SignType.cast] at this; dsimp only at this ⊢; omega
      have hbl : updTape (blankOn (min 0 (-(j : ℤ) + 1)) x.length)
          (-(j : ℤ)) (some (some false)) = blankOn (min 0 (-((j + 1 : ℕ) : ℤ) + 1)) x.length := by
        funext z; by_cases hz : z = -(j : ℤ)
        · subst hz; simp [updTape, blankOn]
        · simp only [updTape, Function.update_of_ne hz, blankOn]
          have hiff : (min 0 (-(j : ℤ) + 1) ≤ z ∧ z ≤ x.length) ↔
              (min 0 (-((j + 1 : ℕ) : ℤ) + 1) ≤ z ∧ z ≤ x.length) := by omega
          rw [if_congr hiff rfl rfl]
      have hneg : -(j : ℤ) + -1 = -((j + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [hmv, hbl]
      simp only [SignType.coe_neg_one, SignType.coe_zero, add_zero, hneg, updTape,
        Option.toList_none, List.append_nil]
    exact (Reaches.step hs).trans (ih (j + 1) (by omega))

private lemma initBack2_loop (x : List Bool) (hx : 0 < x.length) :
    ∀ (j : ℕ) (hj : j ≤ x.length),
      Reaches
        (uCfg (x := x) (some .initBack2) ⟨j, by omega⟩
          (blankOn (-(x.length : ℤ)) x.length) (blankOn (-(x.length : ℤ)) x.length)
          (tapeOfList x) (fun _ => none) (fun _ => none)
          (tapeOfList (List.replicate x.length false)) (-((j : ℤ) - 1)) 0 0 0 0 [])
        (uCfg (x := x) (some (.parseB false)) 1
          (workDef x.length (fun _ => none)) (workVal x.length (fun _ => none))
          (tapeOfList x) (fun _ => none) (fun _ => none)
          (tapeOfList (List.replicate x.length false)) 0 0 0 0 0 []) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hin : (uCfg (x := x) (some .initBack2) ⟨0, by omega⟩
        (blankOn (-(x.length : ℤ)) x.length) (blankOn (-(x.length : ℤ)) x.length)
        (tapeOfList x) (fun _ => none) (fun _ => none)
        (tapeOfList (List.replicate x.length false)) 1 0 0 0 0 []).inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (Or.inl rfl)
    exact Reaches.step (by
      simp only [Nat.cast_zero, zero_sub, neg_neg]
      rw [step_uCfg, hin]; simp only [uTr]
      rw [apply_uAct_uCfg rfl]
      have hmv : moveInputPos (⟨0, by omega⟩ : Fin (x.length + 2)) 1 = 1 := by
        apply Fin.ext
        have := val_moveInputPos_eq (⟨0, by omega⟩ : Fin (x.length + 2)) 1
        simp only [SignType.cast] at this
        change (moveInputPos ⟨0, by omega⟩ 1).val = 1 % (x.length + 2)
        rw [Nat.mod_eq_of_lt (by omega)]; omega
      have hdv : workDef x.length (fun _ => none) = workVal x.length (fun _ => none) := by
        funext z; simp [workDef, workVal]
      rw [hmv, ← hdv]; simp [updTape, blankOn_eq_workDef])
  | succ j ih =>
    intro hj
    have hin : (uCfg (x := x) (some .initBack2) ⟨j + 1, by omega⟩
        (blankOn (-(x.length : ℤ)) x.length) (blankOn (-(x.length : ℤ)) x.length)
        (tapeOfList x) (fun _ => none) (fun _ => none)
        (tapeOfList (List.replicate x.length false))
        (-(((j + 1 : ℕ) : ℤ) - 1)) 0 0 0 0 []).inputSymbol =
        some x[j] := inputSymbolInner j (by change j + 1 = 1 + j; omega) (by omega)
    have hs : univTM.step (uCfg (x := x) (some .initBack2) ⟨j + 1, by omega⟩
        (blankOn (-(x.length : ℤ)) x.length) (blankOn (-(x.length : ℤ)) x.length)
        (tapeOfList x) (fun _ => none) (fun _ => none)
        (tapeOfList (List.replicate x.length false)) (-(((j + 1 : ℕ) : ℤ) - 1)) 0 0 0 0 []) =
        uCfg (x := x) (some .initBack2) ⟨j, by omega⟩
          (blankOn (-(x.length : ℤ)) x.length) (blankOn (-(x.length : ℤ)) x.length)
          (tapeOfList x) (fun _ => none) (fun _ => none)
          (tapeOfList (List.replicate x.length false)) (-((j : ℤ) - 1)) 0 0 0 0 [] := by
      rw [step_uCfg, hin]; simp only [uTr]
      rw [apply_uAct_uCfg rfl]
      have hmv : moveInputPos (⟨j + 1, by omega⟩ : Fin (x.length + 2)) (-1) = ⟨j, by omega⟩ := by
        apply Fin.ext
        have := val_moveInputPos_eq (⟨j + 1, by omega⟩ : Fin (x.length + 2)) (-1)
        simp only [SignType.cast] at this; dsimp only at this ⊢; omega
      have hneg : -(((j + 1 : ℕ) : ℤ) - 1) + 1 = -((j : ℤ) - 1) := by push_cast; ring
      simp only [hmv, SignType.coe_one, SignType.coe_zero, add_zero, hneg, updTape,
        Option.toList_none, List.append_nil]
    exact (Reaches.step hs).trans (ih (by omega))

private lemma parseB_loop {x : List Bool} {b : ℕ} {tail : List Bool}
    (hx : x = List.replicate b true ++ tail) :
    ∀ (rem j : ℕ), j + rem = b →
      Reaches
        (uCfg (x := x) (some (.parseB (decide (0 < j)))) 1
          (workDef x.length (fun _ => none)) (workVal x.length (fun _ => none))
          (tapeOfList x) (tapeOfList (List.replicate j false))
          (tapeOfList (List.replicate j false)) (tapeOfList (List.replicate x.length false))
          0 j j j 0 [])
        (uCfg (x := x) (some (.parseB (decide (0 < b)))) 1
          (workDef x.length (fun _ => none)) (workVal x.length (fun _ => none))
          (tapeOfList x) (tapeOfList (List.replicate b false))
          (tapeOfList (List.replicate b false)) (tapeOfList (List.replicate x.length false))
          0 b b b 0 []) := by
  intro rem
  induction rem with
  | zero =>
    intro j hj; have hje : j = b := by omega
    subst j; exact Reaches.refl _
  | succ rem ih =>
    intro j hj
    have hlt : j < b := by omega
    have hx_j : tapeOfList x (j : ℤ) = some true := by
      rw [tapeOfList_nat, hx, List.getElem?_append_left (by simp [hlt])]
      simp [hlt]
    have hs : univTM.step (uCfg (x := x) (some (.parseB (decide (0 < j)))) 1
        (workDef x.length (fun _ => none)) (workVal x.length (fun _ => none))
        (tapeOfList x) (tapeOfList (List.replicate j false))
        (tapeOfList (List.replicate j false)) (tapeOfList (List.replicate x.length false))
        0 j j j 0 []) =
        uCfg (x := x) (some (.parseB (decide (0 < j + 1)))) 1
          (workDef x.length (fun _ => none)) (workVal x.length (fun _ => none))
          (tapeOfList x) (tapeOfList (List.replicate (j + 1) false))
          (tapeOfList (List.replicate (j + 1) false)) (tapeOfList (List.replicate x.length false))
          0 ((j + 1 : ℕ) : ℤ) ((j + 1 : ℕ) : ℤ) ((j + 1 : ℕ) : ℤ) 0 [] := by
      rw [step_uCfg]; simp only [uTr, hx_j]
      rw [apply_uAct_uCfg rfl]
      have hrep : updTape (tapeOfList (List.replicate j false)) j (some (some false)) =
          tapeOfList (List.replicate (j + 1) false) := by
        rw [updTape, tapeOfList_update_eq (List.replicate j false) j List.length_replicate,
          List.replicate_succ']
      rw [hrep]; simp [updTape]
    exact (Reaches.step hs).trans (ih (j + 1) (by omega))

private lemma parseRew_loop {x : List Bool} (b : ℕ) :
    ∀ (j : ℕ), j ≤ b →
      Reaches
        (uCfg (x := x) (some .parseRew) 1
          (workDef x.length (fun _ => none)) (workVal x.length (fun _ => none))
          (tapeOfList x) (tapeOfList (List.replicate b false))
          (tapeOfList (List.replicate b false)) (tapeOfList (List.replicate x.length false))
          0 ((j : ℤ) - 1) ((j : ℤ) - 1) ((j : ℤ) - 1) 0 [])
        (uCfg (x := x) (some (.simStart .empty)) 1
          (workDef x.length (fun _ => none)) (workVal x.length (fun _ => none))
          (tapeOfList x) (tapeOfList (List.replicate b false))
          (tapeOfList (List.replicate b false)) (tapeOfList (List.replicate x.length false))
          0 0 0 0 0 []) := by
  intro j
  induction j with
  | zero =>
    intro _
    have hs : univTM.step (uCfg (x := x) (some .parseRew) 1
        (workDef x.length (fun _ => none)) (workVal x.length (fun _ => none))
        (tapeOfList x) (tapeOfList (List.replicate b false))
        (tapeOfList (List.replicate b false)) (tapeOfList (List.replicate x.length false))
        0 ((0 : ℕ) - 1 : ℤ) ((0 : ℕ) - 1 : ℤ) ((0 : ℕ) - 1 : ℤ) 0 []) =
        uCfg (x := x) (some (.simStart .empty)) 1
          (workDef x.length (fun _ => none)) (workVal x.length (fun _ => none))
          (tapeOfList x) (tapeOfList (List.replicate b false))
          (tapeOfList (List.replicate b false)) (tapeOfList (List.replicate x.length false))
          0 0 0 0 0 [] := by
      simp only [Nat.cast_zero, zero_sub]
      rw [step_uCfg]; simp only [uTr, tapeOfList_neg _ (-1) (by omega)]
      rw [apply_uAct_uCfg rfl]; simp [updTape]
    exact Reaches.step hs
  | succ j ih =>
    intro hj
    have hlt : j < b := by omega
    have hs : univTM.step (uCfg (x := x) (some .parseRew) 1
        (workDef x.length (fun _ => none)) (workVal x.length (fun _ => none))
        (tapeOfList x) (tapeOfList (List.replicate b false))
        (tapeOfList (List.replicate b false)) (tapeOfList (List.replicate x.length false))
        0 (((j + 1 : ℕ) : ℤ) - 1) (((j + 1 : ℕ) : ℤ) - 1) (((j + 1 : ℕ) : ℤ) - 1) 0 []) =
        uCfg (x := x) (some .parseRew) 1
          (workDef x.length (fun _ => none)) (workVal x.length (fun _ => none))
          (tapeOfList x) (tapeOfList (List.replicate b false))
          (tapeOfList (List.replicate b false)) (tapeOfList (List.replicate x.length false))
          0 ((j : ℤ) - 1) ((j : ℤ) - 1) ((j : ℤ) - 1) 0 [] := by
      have heq : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by push_cast; ring
      rw [heq, step_uCfg]
      have hw : tapeOfList (List.replicate b false) (j : ℤ) = some false := by
        rw [tapeOfList_nat]; simp [hlt]
      simp only [uTr, hw]; rw [apply_uAct_uCfg rfl]
      simp [updTape, sub_eq_add_neg]
    exact (Reaches.step hs).trans (ih (by omega))

private lemma init_pre (x : List Bool) (hx : 0 < x.length) :
    Reaches (univTM.initCfg x)
      (uCfg (some (.parseB false)) 1
        (workDef x.length (fun _ => none)) (workVal x.length (fun _ => none))
        (tapeOfList x) (tapeOfList (List.replicate 0 false))
        (tapeOfList (List.replicate 0 false)) (tapeOfList (List.replicate x.length false))
        0 0 0 0 0 []) := by
  have hinit_eq : univTM.initCfg x =
      uCfg (some .initStart) 1 (fun _ => none) (fun _ => none) (fun _ => none)
        (fun _ => none) (fun _ => none) (fun _ => none) 0 0 0 0 0 [] := by
    apply Cfg.ext <;> try rfl
    · funext i; fin_cases i <;> rfl
    · funext i; fin_cases i <;> rfl
  rw [hinit_eq]
  have h1eq : (1 : Fin (x.length + 2)) = ⟨1, by omega⟩ := by
    apply Fin.ext; change 1 % (x.length + 2) = 1; exact Nat.mod_eq_of_lt (by omega)
  have hin0 : (uCfg (x := x) (some .initStart) 1 (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none) 0 0 0 0 0 []).inputSymbol =
      some x[0] := inputSymbolInner 0 (by change (1 : Fin (x.length + 2)).val = 1 + 0; rw [h1eq]) hx
  have hs0 : univTM.step (uCfg (x := x) (some .initStart) 1 (fun _ => none) (fun _ => none)
      (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none) 0 0 0 0 0 []) =
      uCfg (x := x) (some .initR) ⟨0 + 1, by omega⟩
        (blankOn 0 (max 0 ((0 : ℕ) - 1 : ℤ))) (blankOn 0 (max 0 ((0 : ℕ) - 1 : ℤ)))
        (tapeOfList (x.take 0)) (fun _ => none) (fun _ => none)
        (tapeOfList (List.replicate 0 false)) ((0 : ℕ) : ℤ) ((0 : ℕ) : ℤ) 0 0 ((0 : ℕ) : ℤ) [] := by
    rw [step_uCfg, hin0]; simp only [uTr]
    rw [apply_uAct_uCfg rfl]
    have hbl0 : updTape (fun _ => none) 0 (some (some false)) = blankOn 0 0 := by
      funext z; by_cases hz : z = 0
      · subst hz; simp [updTape, blankOn]
      · simp [updTape, Function.update_of_ne hz, blankOn]; omega
    have htol0 : tapeOfList [] = fun _ => none := by funext z; simp [tapeOfList]
    have hmax0 : max (0 : ℤ) ((0 : ℕ) - 1 : ℤ) = 0 := by omega
    rw [hbl0, hmax0, h1eq]
    simp [htol0, updTape]
  have hR := initR_loop x hx x.length 0 (by omega)
  have hB1 := initBack1_loop x hx x.length le_rfl
  have hL := initL_loop x hx x.length 0 (by omega)
  have hB2 := initBack2_loop x hx x.length le_rfl
  have htol0 : tapeOfList (List.replicate 0 false) = fun _ => none := by
    funext z; simp [tapeOfList]
  have hmin0 : min (0 : ℤ) (-(0 : ℕ) + 1) = 0 := by omega
  have hneg1 : -((x.length : ℤ) - 1) = -(x.length : ℤ) + 1 := by ring
  rw [htol0]
  rw [hmin0] at hL; rw [← h1eq] at hL; rw [hneg1] at hB2
  exact (Reaches.step hs0).trans (hR.trans (hB1.trans (hL.trans hB2)))

private lemma init_run_valid {x : List Bool} {b : ℕ} {rest : List Bool}
    (hb : 0 < b) (hx : x = List.replicate b true ++ false :: rest) :
    Reaches (univTM.initCfg x)
      (uCfg (some (.simStart .empty)) 1
        (workDef x.length (fun _ => none)) (workVal x.length (fun _ => none))
        (tapeOfList x) (tapeOfList (List.replicate b false))
        (tapeOfList (List.replicate b false)) (tapeOfList (List.replicate x.length false))
        0 0 0 0 0 []) := by
  have hpos : 0 < x.length := by rw [hx]; simp
  have hP := parseB_loop hx b 0 (by omega)
  simp only [Nat.lt_irrefl, decide_false, Nat.cast_zero] at hP
  have hfb : tapeOfList x (b : ℤ) = some false := by
    rw [tapeOfList_nat, hx, List.getElem?_append_right (by simp)]; simp
  have hstep_rew : univTM.step (uCfg (x := x) (some (.parseB (decide (0 < b)))) 1
      (workDef x.length (fun _ => none)) (workVal x.length (fun _ => none))
      (tapeOfList x) (tapeOfList (List.replicate b false))
      (tapeOfList (List.replicate b false)) (tapeOfList (List.replicate x.length false))
      0 b b b 0 []) =
      uCfg (x := x) (some .parseRew) 1
        (workDef x.length (fun _ => none)) (workVal x.length (fun _ => none))
        (tapeOfList x) (tapeOfList (List.replicate b false))
        (tapeOfList (List.replicate b false)) (tapeOfList (List.replicate x.length false))
        0 ((b : ℤ) - 1) ((b : ℤ) - 1) ((b : ℤ) - 1) 0 [] := by
    rw [step_uCfg]; simp only [uTr, hfb, hb, decide_true, ↓reduceIte]
    rw [apply_uAct_uCfg rfl]; simp [updTape, sub_eq_add_neg]
  exact ((init_pre x hpos).trans hP).trans
    ((Reaches.step hstep_rew).trans (parseRew_loop b b le_rfl))

private lemma init_run (x : List Bool) :
    (∃ b rest, 0 < b ∧ x = List.replicate b true ++ false :: rest ∧
      Reaches (univTM.initCfg x)
        (uCfg (some (.simStart .empty)) 1
          (workDef x.length (fun _ => none)) (workVal x.length (fun _ => none))
          (tapeOfList x) (tapeOfList (List.replicate b false))
          (tapeOfList (List.replicate b false)) (tapeOfList (List.replicate x.length false))
          0 0 0 0 0 [])) ∨
    Aborts (univTM.initCfg x) := by
  by_cases hnil : x = []
  · subst hnil; right
    have hinit_eq : univTM.initCfg [] =
        uCfg (some .initStart) 1 (fun _ => none) (fun _ => none) (fun _ => none)
          (fun _ => none) (fun _ => none) (fun _ => none) 0 0 0 0 0 [] := by
      apply Cfg.ext <;> try rfl
      · funext i; fin_cases i <;> rfl
      · funext i; fin_cases i <;> rfl
    rw [hinit_eq]
    have hin : (uCfg (x := []) (some .initStart) 1 (fun _ => none) (fun _ => none)
        (fun _ => none) (fun _ => none) (fun _ => none) (fun _ => none) 0 0 0 0 0 []).inputSymbol =
        none := inputSymbol_eq_none_of_boundary (Or.inr (by decide))
    exact aborts_of_abortStep (by rw [step_uCfg, hin]; rfl) rfl
  · have hpos : 0 < x.length := List.length_pos_of_ne_nil hnil
    obtain ⟨b, tail, hx_eq, htail⟩ := split_leading_ones x
    have hP := parseB_loop hx_eq b 0 (by omega)
    simp only [Nat.lt_irrefl, decide_false, Nat.cast_zero] at hP
    have hreachB := (init_pre x hpos).trans hP
    rcases htail with rfl | ⟨rest, rfl⟩
    · right
      have hnone : tapeOfList x (b : ℤ) = none := by
        rw [tapeOfList_nat, hx_eq]; simp
      exact hreachB.aborts (aborts_of_abortStep (by rw [step_uCfg]; simp [uTr, hnone]) rfl)
    · by_cases hb : 0 < b
      · left; exact ⟨b, rest, hb, hx_eq, init_run_valid hb hx_eq⟩
      · right
        have hfb : tapeOfList x (b : ℤ) = some false := by
          rw [tapeOfList_nat, hx_eq, List.getElem?_append_right (by simp)]; simp
        exact hreachB.aborts (aborts_of_abortStep
          (by rw [step_uCfg]; simp [uTr, hfb, hb]) rfl)

-- Generic copyState + copyRew
private lemma copyState_run {x : List Bool} {b : ℕ}
    (o : OutState) (off : Fin 9) (ip : Fin (x.length + 2)) (wt : ℤ → Option Bool) (p0 : ℤ)
    (stL idxL clkL : List Bool) (hst : stL.length = b) (hidx : idxL.length = b) :
    Reaches
      (uCfg (x := x) (some (.copyState o off)) ip (workDef x.length wt) (workVal x.length wt)
        (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 0 0 0 0 [])
      (uCfg (some (.skipHdr o off)) ip (workDef x.length wt) (workVal x.length wt)
        (tapeOfList x) (tapeOfList stL) (tapeOfList stL) (tapeOfList clkL) p0 0 0 0 0 []) := by
  have hfwd : ∀ (rem j : ℕ) (cur : List Bool), j + rem = b → cur.length = b →
      (∀ i < j, cur[i]? = stL[i]?) →
      Reaches
        (uCfg (x := x) (some (.copyState o off)) ip (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList cur) (tapeOfList clkL) p0 0 j j 0 [])
        (uCfg (some (.copyRew o off)) ip (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList stL) (tapeOfList clkL)
          p0 0 ((b : ℤ) - 1) ((b : ℤ) - 1) 0 []) := by
    intro rem
    induction rem with
    | zero =>
      intro j cur hj hcl hmatch
      have hje : j = b := by omega
      subst j
      have hcur_eq : cur = stL := List.ext_getElem? fun i => by
        by_cases hi : i < b
        · exact hmatch i hi
        · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
      subst cur
      have hnone : tapeOfList stL (b : ℤ) = none := by
        rw [tapeOfList_nat, List.getElem?_eq_none (by omega)]
      exact Reaches.step (by
        rw [step_uCfg]; simp only [uTr, hnone]
        rw [apply_uAct_uCfg rfl]; simp [updTape, sub_eq_add_neg])
    | succ rem ih =>
      intro j cur hj hcl hmatch
      have hlt : j < b := by omega
      have h3 : tapeOfList stL (j : ℤ) = some (stL[j]'(by omega)) := by
        rw [tapeOfList_nat, List.getElem?_eq_getElem (by omega)]
      have h4 : tapeOfList cur (j : ℤ) = some (cur[j]'(by omega)) := by
        rw [tapeOfList_nat, List.getElem?_eq_getElem (by omega)]
      set cur' := cur.set j (stL[j]'(by omega))
      have hs : univTM.step (uCfg (x := x) (some (.copyState o off)) ip
          (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList cur) (tapeOfList clkL) p0 0 j j 0 []) =
          uCfg (some (.copyState o off)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList cur') (tapeOfList clkL)
            p0 0 ((j + 1 : ℕ) : ℤ) ((j + 1 : ℕ) : ℤ) 0 [] := by
        rw [step_uCfg]; simp only [uTr, h3, h4]
        rw [apply_uAct_uCfg rfl]
        have hupd : updTape (tapeOfList cur) j (some (some (stL[j]'(by omega)))) =
            tapeOfList cur' := by
          rw [updTape, tapeOfList_set cur j (by omega)]
        rw [hupd]; simp [updTape]
      refine (Reaches.step hs).trans (ih (j + 1) cur' (by omega) (by simp [cur', hcl]) ?_)
      intro i hi
      by_cases hij : i = j
      · subst hij
        simp [cur', hcl, hlt, List.getElem?_eq_getElem (by omega : i < stL.length)]
      · simp [cur', List.getElem?_set_ne (Ne.symm hij), hmatch i (by omega)]
  have hrew : ∀ (j : ℕ), j ≤ b →
      Reaches
        (uCfg (x := x) (some (.copyRew o off)) ip (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList stL) (tapeOfList clkL)
          p0 0 ((j : ℤ) - 1) ((j : ℤ) - 1) 0 [])
        (uCfg (some (.skipHdr o off)) ip (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList stL) (tapeOfList clkL) p0 0 0 0 0 []) := by
    intro j
    induction j with
    | zero =>
      intro _
      exact Reaches.step (by
        simp only [Nat.cast_zero, zero_sub]
        rw [step_uCfg]; simp only [uTr, tapeOfList_neg _ (-1) (by omega)]
        rw [apply_uAct_uCfg rfl]; simp [updTape])
    | succ j ih =>
      intro hj
      have heq : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by push_cast; ring
      have h3 : tapeOfList stL (j : ℤ) = some (stL[j]'(by omega)) := by
        rw [tapeOfList_nat, List.getElem?_eq_getElem (by omega)]
      have hs : univTM.step (uCfg (x := x) (some (.copyRew o off)) ip
          (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList stL) (tapeOfList clkL)
          p0 0 (((j + 1 : ℕ) : ℤ) - 1) (((j + 1 : ℕ) : ℤ) - 1) 0 []) =
          uCfg (some (.copyRew o off)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList stL) (tapeOfList clkL)
            p0 0 ((j : ℤ) - 1) ((j : ℤ) - 1) 0 [] := by
        rw [heq, step_uCfg]; simp only [uTr, h3]
        rw [apply_uAct_uCfg rfl]; simp [updTape, sub_eq_add_neg]
      exact (Reaches.step hs).trans (ih (by omega))
  exact (hfwd b 0 idxL (by omega) hidx (fun _ h => by omega)).trans (hrew b le_rfl)

-- skipHdr
private lemma skipHdr_run {x : List Bool} {b : ℕ} {rest : List Bool}
    (hx : x = List.replicate b true ++ false :: rest)
    (o : OutState) (off : Fin 9) (ip : Fin (x.length + 2)) (wt : ℤ → Option Bool) (p0 : ℤ)
    (stL idxL clkL : List Bool) :
    Reaches
      (uCfg (x := x) (some (.skipHdr o off)) ip (workDef x.length wt) (workVal x.length wt)
        (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 0 0 0 0 [])
      (uCfg (some (.decIdx o off)) ip (workDef x.length wt) (workVal x.length wt)
        (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
        p0 ((b + 1 : ℕ) : ℤ) 0 0 0 []) := by
  have hloop : ∀ (rem j : ℕ), j + rem = b →
      Reaches
        (uCfg (x := x) (some (.skipHdr o off)) ip (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 j 0 0 0 [])
        (uCfg (some (.skipHdr o off)) ip (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 b 0 0 0 []) := by
    intro rem
    induction rem with
    | zero =>
      intro j hj
      have hje : j = b := by omega
      subst j; exact Reaches.refl _
    | succ rem ih =>
      intro j hj
      have hlt : j < b := by omega
      have h2 : tapeOfList x (j : ℤ) = some true := by
        rw [tapeOfList_nat, hx, List.getElem?_append_left (by simp [hlt])]; simp [hlt]
      have hs : univTM.step (uCfg (x := x) (some (.skipHdr o off)) ip
          (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 j 0 0 0 []) =
          uCfg (some (.skipHdr o off)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
            p0 ((j + 1 : ℕ) : ℤ) 0 0 0 [] := by
        rw [step_uCfg]; simp only [uTr, h2]; rw [apply_uAct_uCfg rfl]; simp [updTape]
      exact (Reaches.step hs).trans (ih (j + 1) (by omega))
  have hfb : tapeOfList x (b : ℤ) = some false := by
    rw [tapeOfList_nat, hx, List.getElem?_append_right (by simp)]; simp
  exact (hloop b 0 (by omega)).trans (Reaches.step (by
    rw [step_uCfg]; simp only [uTr, hfb]; rw [apply_uAct_uCfg rfl]; simp [updTape]))

-- Binary decrement & increment helpers
private lemma natOfBits_eq_zero_iff (l : List Bool) :
    natOfBits l = 0 ↔ l = List.replicate l.length false := by
  induction l with
  | nil => simp [natOfBits]
  | cons bit bs ih =>
    simp only [natOfBits, List.length_cons, List.replicate_succ]
    cases bit
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_add, List.cons.injEq, true_and]
      constructor <;> intro h
      · exact ih.mp (by omega)
      · rw [ih.mpr h]
    · constructor <;> intro h
      · simp at h
      · cases h

private lemma natOfBits_eq_max_iff (l : List Bool) :
    natOfBits l + 1 = 2 ^ l.length ↔ l = List.replicate l.length true := by
  induction l with
  | nil => simp [natOfBits]
  | cons bit bs ih =>
    simp only [natOfBits, List.length_cons, List.replicate_succ, pow_succ']
    have hlt := natOfBits_lt bs
    cases bit
    · constructor <;> intro h
      · simp at h; omega
      · cases h
    · simp only [↓reduceIte, List.cons.injEq, true_and]
      constructor <;> intro h
      · exact ih.mp (by omega)
      · have := ih.mpr h; omega

private lemma exists_lowest_true (l : List Bool) (h : 0 < natOfBits l) :
    ∃ k < l.length, (∀ i < k, l[i]? = some false) ∧ l[k]? = some true := by
  induction l with
  | nil => simp [natOfBits] at h
  | cons bit bs ih =>
    cases bit with
    | true => exact ⟨0, by simp, fun _ hi => by omega, rfl⟩
    | false =>
      simp only [natOfBits, Bool.false_eq_true, ↓reduceIte, zero_add] at h
      obtain ⟨k, hk, hlo, hhi⟩ := ih (by omega)
      refine ⟨k + 1, by simp; omega, fun i hi => ?_, by simpa using hhi⟩
      cases i with
      | zero => rfl
      | succ i => exact hlo i (by omega)

private lemma exists_lowest_false (l : List Bool) (h : natOfBits l + 1 < 2 ^ l.length) :
    ∃ k < l.length, (∀ i < k, l[i]? = some true) ∧ l[k]? = some false := by
  induction l with
  | nil => simp [natOfBits] at h
  | cons bit bs ih =>
    cases bit with
    | false => exact ⟨0, by simp, fun _ hi => by omega, rfl⟩
    | true =>
      simp only [natOfBits, ↓reduceIte, List.length_cons, pow_succ'] at h
      obtain ⟨k, hk, hlo, hhi⟩ := ih (by omega)
      refine ⟨k + 1, by simp; omega, fun i hi => ?_, by simpa using hhi⟩
      cases i with
      | zero => rfl
      | succ i => exact hlo i (by omega)

private lemma natOfBits_flip_dec (l : List Bool) (k : ℕ) (hk : k < l.length)
    (hlo : ∀ i < k, l[i]? = some false) (hhi : l[k]? = some true) :
    natOfBits (List.replicate k true ++ false :: l.drop (k + 1)) + 1 = natOfBits l := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp at hk
    | cons bit bs =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hhi
      subst hhi; simp [natOfBits]; omega
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons bit bs =>
      have hb0 : bit = false := by
        have := hlo 0 (Nat.zero_lt_succ k); simpa using this
      subst hb0
      have hsub := ih bs (by simpa using hk)
        (fun i hi => by simpa using hlo (i + 1) (by omega))
        (by simpa using hhi)
      simp only [List.replicate_succ, List.cons_append, natOfBits, ↓reduceIte,
        Bool.false_eq_true, zero_add, List.drop_succ_cons]
      omega

private lemma natOfBits_flip_inc (l : List Bool) (k : ℕ) (hk : k < l.length)
    (hlo : ∀ i < k, l[i]? = some true) (hhi : l[k]? = some false) :
    natOfBits (List.replicate k false ++ true :: l.drop (k + 1)) = natOfBits l + 1 := by
  induction k generalizing l with
  | zero =>
    cases l with
    | nil => simp at hk
    | cons bit bs =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hhi
      subst hhi; simp [natOfBits]; omega
  | succ k ih =>
    cases l with
    | nil => simp at hk
    | cons bit bs =>
      have hb0 : bit = true := by
        have := hlo 0 (Nat.zero_lt_succ k); simpa using this
      subst hb0
      have hsub := ih bs (by simpa using hk)
        (fun i hi => by simpa using hlo (i + 1) (by omega))
        (by simpa using hhi)
      simp only [List.replicate_succ, List.cons_append, natOfBits, ↓reduceIte,
        Bool.false_eq_true, zero_add, List.drop_succ_cons]
      omega

private lemma set_prefix_eq {l : List Bool} {k : ℕ} (hk : k < l.length) (bit : Bool) :
    (List.replicate k bit ++ l.drop k).set k bit =
      List.replicate (k + 1) bit ++ l.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons hk, List.set_append]
  simp only [List.length_replicate, lt_self_iff_false, ↓reduceIte, Nat.sub_self, List.set_cons_zero,
    List.replicate_succ', List.append_assoc, List.singleton_append]

private lemma set_at_k_eq {l : List Bool} {k : ℕ} (hk : k < l.length) (b1 b2 : Bool) :
    (List.replicate k b1 ++ l.drop k).set k b2 = List.replicate k b1 ++ b2 :: l.drop (k + 1) := by
  rw [List.drop_eq_getElem_cons hk, List.set_append]
  simp only [List.length_replicate, lt_self_iff_false, ↓reduceIte, Nat.sub_self, List.set_cons_zero]

-- decIdx_run: decrements idxT (> 0 -> skipEntries true 9; = 0 -> skipEntries false off)
private lemma decIdx_run {x : List Bool} {b : ℕ}
    (o : OutState) (off : Fin 9) (ip : Fin (x.length + 2)) (wt : ℤ → Option Bool) (p0 : ℤ)
    (p2 : ℤ) (stL idxL clkL : List Bool) (hidx : idxL.length = b) :
    (0 < natOfBits idxL → ∃ idxL', idxL'.length = b ∧ natOfBits idxL' = natOfBits idxL - 1 ∧
      Reaches
        (uCfg (x := x) (some (.decIdx o off)) ip (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p2 0 0 0 [])
        (uCfg (some (.skipEntries o off true 9)) ip (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL') (tapeOfList clkL) p0 p2 0 0 0 [])) ∧
    (natOfBits idxL = 0 →
      Reaches
        (uCfg (x := x) (some (.decIdx o off)) ip (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p2 0 0 0 [])
        (uCfg (some (.skipEntries o off false off.castSucc)) ip
          (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList (List.replicate b false))
          (tapeOfList clkL) p0 p2 0 0 0 [])) := by
  have hflip : ∀ (k : ℕ), k ≤ b → (∀ i < k, idxL[i]? = some false) →
      ∀ (rem j : ℕ), j + rem = k →
        Reaches
          (uCfg (x := x) (some (.decIdx o off)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList (List.replicate j true ++ idxL.drop j))
            (tapeOfList clkL) p0 p2 0 j 0 [])
          (uCfg (some (.decIdx o off)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList (List.replicate k true ++ idxL.drop k))
            (tapeOfList clkL) p0 p2 0 k 0 []) := by
    intro k hk hlo rem
    induction rem with
    | zero =>
      intro j hj
      have hje : j = k := by omega
      subst j; exact Reaches.refl _
    | succ rem ih =>
      intro j hj
      have hlt : j < k := by omega
      have hlen : (List.replicate j true ++ idxL.drop j).length = b := by simp; omega
      have hw4 : tapeOfList (List.replicate j true ++ idxL.drop j) (j : ℤ) = some false := by
        rw [tapeOfList_nat, List.getElem?_append_right (by simp)]
        simp [List.getElem?_drop, hlo j hlt]
      have hs : univTM.step (uCfg (x := x) (some (.decIdx o off)) ip
          (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList (List.replicate j true ++ idxL.drop j))
          (tapeOfList clkL) p0 p2 0 j 0 []) =
          uCfg (some (.decIdx o off)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL)
            (tapeOfList (List.replicate (j + 1) true ++ idxL.drop (j + 1)))
            (tapeOfList clkL) p0 p2 0 ((j + 1 : ℕ) : ℤ) 0 [] := by
        rw [step_uCfg]; simp only [uTr, hw4]; rw [apply_uAct_uCfg rfl]
        have hupd : updTape (tapeOfList (List.replicate j true ++ idxL.drop j)) j
            (some (some true)) =
            tapeOfList (List.replicate (j + 1) true ++ idxL.drop (j + 1)) := by
          rw [updTape, tapeOfList_set (List.replicate j true ++ idxL.drop j) j (by omega),
            set_prefix_eq (by omega : j < idxL.length)]
        rw [hupd]; simp [updTape]
      exact (Reaches.step hs).trans (ih (j + 1) (by omega))
  constructor
  · intro hpos
    obtain ⟨k, hk, hlo, hhi⟩ := exists_lowest_true idxL hpos
    set idxL' := List.replicate k true ++ false :: idxL.drop (k + 1)
    have hlen' : idxL'.length = b := by simp [idxL', hidx]; omega
    have hnat' : natOfBits idxL' = natOfBits idxL - 1 := by
      have := natOfBits_flip_dec idxL k hk hlo hhi; dsimp only [idxL']; omega
    have h1 := hflip k (by omega) hlo k 0 (by omega)
    simp only [List.replicate_zero, List.nil_append, List.drop_zero, Nat.cast_zero] at h1
    have hw4 : tapeOfList (List.replicate k true ++ idxL.drop k) (k : ℤ) = some true := by
      rw [tapeOfList_nat, List.getElem?_append_right (by simp)]
      simp [List.getElem?_drop, hhi]
    have hs_hit : univTM.step (uCfg (x := x) (some (.decIdx o off)) ip
        (workDef x.length wt) (workVal x.length wt)
        (tapeOfList x) (tapeOfList stL) (tapeOfList (List.replicate k true ++ idxL.drop k))
        (tapeOfList clkL) p0 p2 0 k 0 []) =
        uCfg (some (.decRewHit o off)) ip (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL') (tapeOfList clkL)
          p0 p2 0 ((k : ℤ) - 1) 0 [] := by
      rw [step_uCfg]; simp only [uTr, hw4]; rw [apply_uAct_uCfg rfl]
      have hupd : updTape (tapeOfList (List.replicate k true ++ idxL.drop k)) k
          (some (some false)) = tapeOfList idxL' := by
        rw [updTape, tapeOfList_set (List.replicate k true ++ idxL.drop k) k (by simp; omega),
          set_at_k_eq hk]
      rw [hupd]; simp [updTape, sub_eq_add_neg]
    have hrew : ∀ (j : ℕ), j ≤ b →
        Reaches
          (uCfg (x := x) (some (.decRewHit o off)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL') (tapeOfList clkL)
            p0 p2 0 ((j : ℤ) - 1) 0 [])
          (uCfg (some (.skipEntries o off true 9)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL') (tapeOfList clkL)
            p0 p2 0 0 0 []) := by
      intro j; induction j with
      | zero =>
        intro _
        exact Reaches.step (by
          simp only [Nat.cast_zero, zero_sub]
          rw [step_uCfg]; simp only [uTr, tapeOfList_neg _ (-1) (by omega)]
          rw [apply_uAct_uCfg rfl]; simp [updTape])
      | succ j ih =>
        intro hj
        have heq : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by push_cast; ring
        have hw : tapeOfList idxL' (j : ℤ) = some (idxL'[j]'(by omega)) := by
          rw [tapeOfList_nat, List.getElem?_eq_getElem (by omega)]
        have hs : univTM.step (uCfg (x := x) (some (.decRewHit o off)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL') (tapeOfList clkL)
            p0 p2 0 (((j + 1 : ℕ) : ℤ) - 1) 0 []) =
            uCfg (some (.decRewHit o off)) ip (workDef x.length wt) (workVal x.length wt)
              (tapeOfList x) (tapeOfList stL) (tapeOfList idxL') (tapeOfList clkL)
              p0 p2 0 ((j : ℤ) - 1) 0 [] := by
          rw [heq, step_uCfg]; simp only [uTr, hw]
          rw [apply_uAct_uCfg rfl]; simp [updTape, sub_eq_add_neg]
        exact (Reaches.step hs).trans (ih (by omega))
    exact ⟨idxL', hlen', hnat', h1.trans ((Reaches.step hs_hit).trans (hrew k (by omega)))⟩
  · intro hzero
    have hrep : idxL = List.replicate b false := by
      rw [← hidx]; exact (natOfBits_eq_zero_iff idxL).mp hzero
    have h1 := hflip b le_rfl (fun i hi => by rw [hrep]; simp [hi]) b 0 (by omega)
    simp only [List.replicate_zero, List.nil_append, List.drop_zero, Nat.cast_zero,
      List.drop_eq_nil_of_le (le_of_eq hidx), List.append_nil] at h1
    have hnone : tapeOfList (List.replicate b true) (b : ℤ) = none := by
      rw [tapeOfList_nat, List.getElem?_eq_none (by simp)]
    have hs_zero : univTM.step (uCfg (x := x) (some (.decIdx o off)) ip
        (workDef x.length wt) (workVal x.length wt)
        (tapeOfList x) (tapeOfList stL) (tapeOfList (List.replicate b true))
        (tapeOfList clkL) p0 p2 0 b 0 []) =
        uCfg (some (.decRewZero o off)) ip (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL)
          (tapeOfList (List.replicate b true ++ List.replicate (b - b) false))
          (tapeOfList clkL) p0 p2 0 ((b : ℤ) - 1) 0 [] := by
      rw [step_uCfg]; simp only [uTr, hnone]; rw [apply_uAct_uCfg rfl]
      simp [updTape, sub_eq_add_neg]
    have hrew : ∀ (j : ℕ), j ≤ b →
        Reaches
          (uCfg (x := x) (some (.decRewZero o off)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL)
            (tapeOfList (List.replicate j true ++ List.replicate (b - j) false))
            (tapeOfList clkL) p0 p2 0 ((j : ℤ) - 1) 0 [])
          (uCfg (some (.skipEntries o off false off.castSucc)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList (List.replicate b false))
            (tapeOfList clkL) p0 p2 0 0 0 []) := by
      intro j; induction j with
      | zero =>
        intro _
        exact Reaches.step (by
          simp only [Nat.cast_zero, zero_sub, List.replicate_zero, List.nil_append, Nat.sub_zero]
          rw [step_uCfg]; simp only [uTr, tapeOfList_neg _ (-1) (by omega)]
          rw [apply_uAct_uCfg rfl]; simp [updTape])
      | succ j ih =>
        intro hj
        have heq : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by push_cast; ring
        have hw : tapeOfList (List.replicate (j + 1) true ++ List.replicate (b - (j + 1)) false)
            (j : ℤ) = some true := by
          rw [tapeOfList_nat, List.getElem?_append_left (by simp)]
          simp
        have hset : (List.replicate (j + 1) true ++
            List.replicate (b - (j + 1)) false).set j false =
            List.replicate j true ++ List.replicate (b - j) false := by
          rw [List.replicate_succ', List.append_assoc, List.singleton_append, List.set_append]
          simp [List.length_replicate, show b - j = b - (j + 1) + 1 by omega, List.replicate_succ]
        have hs : univTM.step (uCfg (x := x) (some (.decRewZero o off)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL)
            (tapeOfList (List.replicate (j + 1) true ++ List.replicate (b - (j + 1)) false))
            (tapeOfList clkL) p0 p2 0 (((j + 1 : ℕ) : ℤ) - 1) 0 []) =
            uCfg (some (.decRewZero o off)) ip (workDef x.length wt) (workVal x.length wt)
              (tapeOfList x) (tapeOfList stL)
              (tapeOfList (List.replicate j true ++ List.replicate (b - j) false))
              (tapeOfList clkL) p0 p2 0 ((j : ℤ) - 1) 0 [] := by
          rw [heq, step_uCfg]; simp only [uTr, hw]; rw [apply_uAct_uCfg rfl]
          have hupd : updTape (tapeOfList (List.replicate (j + 1) true ++
              List.replicate (b - (j + 1)) false)) j (some (some false)) =
              tapeOfList (List.replicate j true ++ List.replicate (b - j) false) := by
            rw [updTape, tapeOfList_set _ j (by simp; omega), hset]
          rw [hupd]; simp [updTape, sub_eq_add_neg]
        exact (Reaches.step hs).trans (ih (by omega))
    exact h1.trans ((Reaches.step hs_zero).trans (hrew b le_rfl))

-- skipEntries_run: skips rem * (9 + b) cells on codeT (or aborts if past x.length)
private lemma skipEntries_run {x : List Bool} {b : ℕ}
    (o : OutState) (off : Fin 9) (mode : Bool) (ip : Fin (x.length + 2))
    (wt : ℤ → Option Bool) (p0 : ℤ) (stL idxL clkL : List Bool) (hst : stL.length = b) :
    ∀ (rem : Fin 10) (p : ℕ), p ≤ x.length →
      (p + rem.val * (9 + b) ≤ x.length →
        Reaches
          (uCfg (x := x) (some (.skipEntries o off mode rem)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p 0 0 0 [])
          (uCfg (some (if mode then .decIdx o off else .readEntry o 0 (fun _ => false))) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
            p0 ((p + rem.val * (9 + b) : ℕ) : ℤ) 0 0 0 [])) ∧
      (x.length < p + rem.val * (9 + b) →
        Aborts (uCfg (x := x) (some (.skipEntries o off mode rem)) ip
          (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p 0 0 0 [])) := by
  have hfixed : ∀ (r : Fin 9) (f : Fin 10) (p : ℕ), p ≤ x.length →
      (p + f.val ≤ x.length →
        Reaches
          (uCfg (x := x) (some (.skipFixed o off mode r f)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p 0 0 0 [])
          (uCfg (some (.skipB o off mode r)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
            p0 ((p + f.val : ℕ) : ℤ) 0 0 0 [])) ∧
      (x.length < p + f.val →
        Aborts (uCfg (x := x) (some (.skipFixed o off mode r f)) ip
          (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p 0 0 0 [])) := by
    intro r f
    obtain ⟨fn, hfn⟩ := f
    induction fn with
    | zero =>
      intro p hp; constructor
      · intro _
        have hs : univTM.step (uCfg (x := x) (some (.skipFixed o off mode r ⟨0, hfn⟩)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p 0 0 0 []) =
            uCfg (x := x) (some (.skipB o off mode r)) ip
              (workDef x.length wt) (workVal x.length wt)
              (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
              p0 ((p + (⟨0, hfn⟩ : Fin 10).val : ℕ) : ℤ) 0 0 0 [] := by
          rw [step_uCfg]; simp only [uTr, Nat.lt_irrefl, ↓reduceDIte]
          rw [apply_uAct_uCfg rfl]; simp [updTape]
        exact Reaches.step hs
      · intro h; dsimp only at h; omega
    | succ fn ih =>
      intro p hp
      have hpos : 0 < fn + 1 := Nat.zero_lt_succ fn
      have hstep : ∀ (hp' : p < x.length),
          univTM.step (uCfg (x := x) (some (.skipFixed o off mode r ⟨fn + 1, hfn⟩)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p 0 0 0 []) =
          uCfg (some (.skipFixed o off mode r ⟨fn, by omega⟩)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
            p0 ((p + 1 : ℕ) : ℤ) 0 0 0 [] := by
        intro hp'
        have h2 : tapeOfList x (p : ℤ) = some x[p] := by
          rw [tapeOfList_nat, List.getElem?_eq_getElem hp']
        rw [step_uCfg]; simp only [uTr, hpos, ↓reduceDIte, h2, Nat.add_sub_cancel]
        rw [apply_uAct_uCfg rfl]; simp [updTape]
      constructor
      · intro hle; dsimp only at hle
        have h1 := Reaches.step (hstep (by omega))
        have h2 := (ih (by omega) (p + 1) (by omega)).1 (by dsimp only; omega)
        have heq : p + 1 + (⟨fn, by omega⟩ : Fin 10).val = p + (⟨fn + 1, hfn⟩ : Fin 10).val := by
          dsimp only; omega
        rw [heq] at h2; exact h1.trans h2
      · intro hgt; dsimp only at hgt
        by_cases hp' : p < x.length
        · exact (Reaches.step (hstep hp')).aborts
            ((ih (by omega) (p + 1) (by omega)).2 (by dsimp only; omega))
        · have hnone : tapeOfList x (p : ℤ) = none := by
            rw [tapeOfList_nat, List.getElem?_eq_none (by omega)]
          exact aborts_of_abortStep
            (by rw [step_uCfg]; simp [uTr, hpos, hnone]) rfl
  have hskipB : ∀ (r : Fin 9) (p : ℕ), p ≤ x.length →
      (p + b ≤ x.length →
        Reaches
          (uCfg (x := x) (some (.skipB o off mode r)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p 0 0 0 [])
          (uCfg (some (.skipEntries o off mode r.castSucc)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
            p0 ((p + b : ℕ) : ℤ) 0 0 0 [])) ∧
      (x.length < p + b →
        Aborts (uCfg (x := x) (some (.skipB o off mode r)) ip
          (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p 0 0 0 [])) := by
    intro r p hp
    have hloop : ∀ (rem j : ℕ), j + rem = b → p + j ≤ x.length →
        (p + b ≤ x.length →
          Reaches
            (uCfg (x := x) (some (.skipB o off mode r)) ip
              (workDef x.length wt) (workVal x.length wt)
              (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
              p0 ((p + j : ℕ) : ℤ) j 0 0 [])
            (uCfg (some (.skipBRew o off mode r)) ip (workDef x.length wt) (workVal x.length wt)
              (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
              p0 ((p + b : ℕ) : ℤ) ((b : ℤ) - 1) 0 0 [])) ∧
        (x.length < p + b →
          Aborts (uCfg (x := x) (some (.skipB o off mode r)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
            p0 ((p + j : ℕ) : ℤ) j 0 0 [])) := by
      intro rem; induction rem with
      | zero =>
        intro j hj hpj
        have hje : j = b := by omega
        subst j
        constructor
        · intro _
          have hnone : tapeOfList stL (b : ℤ) = none := by
            rw [tapeOfList_nat, List.getElem?_eq_none (by omega)]
          exact Reaches.step (by
            rw [step_uCfg]; simp only [uTr, hnone]; rw [apply_uAct_uCfg rfl]
            simp [updTape, sub_eq_add_neg])
        · intro hgt; omega
      | succ rem ih =>
        intro j hj hpj
        have hlt : j < b := by omega
        have h3 : tapeOfList stL (j : ℤ) = some (stL[j]'(by omega)) := by
          rw [tapeOfList_nat, List.getElem?_eq_getElem (by omega)]
        have hstep : ∀ (hpj' : p + j < x.length),
            univTM.step (uCfg (x := x) (some (.skipB o off mode r)) ip
              (workDef x.length wt) (workVal x.length wt)
              (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
              p0 ((p + j : ℕ) : ℤ) j 0 0 []) =
            uCfg (some (.skipB o off mode r)) ip (workDef x.length wt) (workVal x.length wt)
              (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
              p0 ((p + (j + 1) : ℕ) : ℤ) ((j + 1 : ℕ) : ℤ) 0 0 [] := by
          intro hpj'
          have h2 : tapeOfList x ((p + j : ℕ) : ℤ) = some x[p + j] := by
            rw [tapeOfList_nat, List.getElem?_eq_getElem hpj']
          have hadd : ((p + j : ℕ) : ℤ) + 1 = ((p + (j + 1) : ℕ) : ℤ) := by push_cast; ring
          have haddj : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
          rw [step_uCfg]; simp only [uTr, h3, h2]; rw [apply_uAct_uCfg rfl]
          simp only [updTape, moveInputPos_zero, SignType.coe_one, SignType.coe_zero, add_zero,
            hadd, haddj, Option.toList_none, List.append_nil]
        constructor
        · intro hle
          exact (Reaches.step (hstep (by omega))).trans ((ih (j + 1) (by omega) (by omega)).1 hle)
        · intro hgt
          by_cases hpj' : p + j < x.length
          · exact (Reaches.step (hstep hpj')).aborts ((ih (j + 1) (by omega) (by omega)).2 hgt)
          · have hnone : tapeOfList x ((p + j : ℕ) : ℤ) = none := by
              rw [tapeOfList_nat, List.getElem?_eq_none (by omega)]
            exact aborts_of_abortStep (by rw [step_uCfg]; simp only [uTr, h3, hnone]) rfl
    have hrew : ∀ (j : ℕ), j ≤ b →
        Reaches
          (uCfg (x := x) (some (.skipBRew o off mode r)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
            p0 ((p + b : ℕ) : ℤ) ((j : ℤ) - 1) 0 0 [])
          (uCfg (some (.skipEntries o off mode r.castSucc)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
            p0 ((p + b : ℕ) : ℤ) 0 0 0 []) := by
      intro j; induction j with
      | zero =>
        intro _
        exact Reaches.step (by
          simp only [Nat.cast_zero, zero_sub]
          rw [step_uCfg]; simp only [uTr, tapeOfList_neg _ (-1) (by omega)]
          rw [apply_uAct_uCfg rfl]; simp [updTape])
      | succ j ih =>
        intro hj
        have heq : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by push_cast; ring
        have h3 : tapeOfList stL (j : ℤ) = some (stL[j]'(by omega)) := by
          rw [tapeOfList_nat, List.getElem?_eq_getElem (by omega)]
        have hs : univTM.step (uCfg (x := x) (some (.skipBRew o off mode r)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
            p0 ((p + b : ℕ) : ℤ) (((j + 1 : ℕ) : ℤ) - 1) 0 0 []) =
            uCfg (some (.skipBRew o off mode r)) ip (workDef x.length wt) (workVal x.length wt)
              (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
              p0 ((p + b : ℕ) : ℤ) ((j : ℤ) - 1) 0 0 [] := by
          rw [heq, step_uCfg]; simp only [uTr, h3]
          rw [apply_uAct_uCfg rfl]; simp [updTape, sub_eq_add_neg]
        exact (Reaches.step hs).trans (ih (by omega))
    constructor
    · intro hle
      have h1 := (hloop b 0 (by omega) (by omega)).1 hle
      simp only [add_zero, Nat.cast_zero] at h1
      exact h1.trans (hrew b le_rfl)
    · intro hgt
      have h1 := (hloop b 0 (by omega) (by omega)).2 hgt
      simpa using h1
  intro rem
  obtain ⟨rn, hrn⟩ := rem
  induction rn with
  | zero =>
    intro p hp; constructor
    · intro _
      have hs : univTM.step (uCfg (x := x) (some (.skipEntries o off mode ⟨0, hrn⟩)) ip
          (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p 0 0 0 []) =
          uCfg (x := x) (some (if mode then .decIdx o off else .readEntry o 0 (fun _ => false))) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
            p0 ((p + (⟨0, hrn⟩ : Fin 10).val * (9 + b) : ℕ) : ℤ) 0 0 0 [] := by
        rw [step_uCfg]; simp only [uTr, Nat.lt_irrefl, ↓reduceDIte]
        cases mode <;> simp only [↓reduceIte, Bool.false_eq_true] <;>
          (rw [apply_uAct_uCfg rfl]; simp [updTape])
      exact Reaches.step hs
    · intro h; dsimp only at h; simp at h; omega
  | succ rn ih =>
    intro p hp
    have hpos : 0 < rn + 1 := Nat.zero_lt_succ rn
    have hs0 : univTM.step (uCfg (x := x) (some (.skipEntries o off mode ⟨rn + 1, hrn⟩)) ip
        (workDef x.length wt) (workVal x.length wt)
        (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p 0 0 0 []) =
        uCfg (some (.skipFixed o off mode ⟨rn, by omega⟩ 9)) ip
          (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p 0 0 0 [] := by
      rw [step_uCfg]; simp only [uTr, hpos, ↓reduceDIte, Nat.add_sub_cancel]
      rw [apply_uAct_uCfg rfl]; simp [updTape]
    constructor
    · intro hle; dsimp only at hle
      have hmul : 9 + b ≤ (rn + 1) * (9 + b) := Nat.le_mul_of_pos_left _ (by omega)
      have h1 := (hfixed ⟨rn, by omega⟩ 9 p hp).1 (by change p + 9 ≤ x.length; omega)
      have h2 := (hskipB ⟨rn, by omega⟩ (p + 9) (by omega)).1 (by omega)
      have h3 := (ih (by omega) (p + 9 + b) (by omega)).1 (by dsimp only; nlinarith)
      have heq : p + 9 + b + (⟨rn, by omega⟩ : Fin 10).val * (9 + b) =
          p + (⟨rn + 1, hrn⟩ : Fin 10).val * (9 + b) := by dsimp only; ring
      rw [heq] at h3
      exact (Reaches.step hs0).trans (h1.trans (h2.trans h3))
    · intro hgt; dsimp only at hgt
      by_cases h1 : p + 9 ≤ x.length
      · by_cases h2 : p + 9 + b ≤ x.length
        · exact (Reaches.step hs0).aborts
            (((hfixed ⟨rn, by omega⟩ 9 p hp).1 h1).aborts
              (((hskipB ⟨rn, by omega⟩ (p + 9) h1).1 h2).aborts
                ((ih (by omega) (p + 9 + b) h2).2 (by dsimp only; nlinarith))))
        · exact (Reaches.step hs0).aborts
            (((hfixed ⟨rn, by omega⟩ 9 p hp).1 h1).aborts
              ((hskipB ⟨rn, by omega⟩ (p + 9) h1).2 (by omega)))
      · exact (Reaches.step hs0).aborts ((hfixed ⟨rn, by omega⟩ 9 p hp).2 (by omega))

-- row_loop: iterates decIdx + skipEntries 9 down to 0, then skips off entries
private lemma row_loop {x : List Bool} {b : ℕ}
    (o : OutState) (off : Fin 9) (ip : Fin (x.length + 2))
    (wt : ℤ → Option Bool) (p0 : ℤ) (stL clkL : List Bool) (hst : stL.length = b) :
    ∀ (q : ℕ) (idxL : List Bool) (p : ℕ),
      idxL.length = b → natOfBits idxL = q → p ≤ x.length →
      (p + q * (9 * (9 + b)) + off.val * (9 + b) ≤ x.length →
        Reaches
          (uCfg (x := x) (some (.decIdx o off)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p 0 0 0 [])
          (uCfg (some (.readEntry o 0 (fun _ => false))) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList (List.replicate b false))
            (tapeOfList clkL) p0 ((p + q * (9 * (9 + b)) + off.val * (9 + b) : ℕ) : ℤ) 0 0 0 [])) ∧
      (x.length < p + q * (9 * (9 + b)) + off.val * (9 + b) →
        Aborts (uCfg (x := x) (some (.decIdx o off)) ip
          (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p 0 0 0 [])) := by
  intro q
  induction q with
  | zero =>
    intro idxL p hidx hnat hp
    have hd := (decIdx_run o off ip wt p0 p stL idxL clkL hidx).2 hnat
    have hs := skipEntries_run o off false ip wt p0 stL (List.replicate b false) clkL hst
      off.castSucc p hp
    simp only [zero_mul, add_zero, Fin.val_castSucc, Bool.false_eq_true, ↓reduceIte] at hs ⊢
    exact ⟨fun hle => hd.trans (hs.1 hle), fun hgt => hd.aborts (hs.2 hgt)⟩
  | succ q ih =>
    intro idxL p hidx hnat hp
    obtain ⟨idxL', hidx', hnat', hd⟩ :=
      (decIdx_run o off ip wt p0 p stL idxL clkL hidx).1 (by omega)
    have hnat'' : natOfBits idxL' = q := by omega
    have hs := skipEntries_run o off true ip wt p0 stL idxL' clkL hst 9 p hp
    have h9 : (9 : Fin 10).val = 9 := rfl
    simp only [↓reduceIte, h9] at hs
    constructor
    · intro hle
      have h1 := hs.1 (by nlinarith)
      have h2 := (ih idxL' (p + 9 * (9 + b)) hidx' hnat'' (by nlinarith)).1 (by nlinarith)
      have heq : p + 9 * (9 + b) + q * (9 * (9 + b)) + off.val * (9 + b) =
          p + (q + 1) * (9 * (9 + b)) + off.val * (9 + b) := by ring
      rw [heq] at h2
      exact hd.trans (h1.trans h2)
    · intro hgt
      by_cases h1 : p + 9 * (9 + b) ≤ x.length
      · exact hd.aborts ((hs.1 h1).aborts
          ((ih idxL' (p + 9 * (9 + b)) hidx' hnat'' h1).2 (by nlinarith)))
      · exact hd.aborts (hs.2 (by omega))

-- readEntry_run: reads 9 bits at p..p+8
private lemma readEntry_run {x : List Bool}
    (o : OutState) (ip : Fin (x.length + 2)) (wt : ℤ → Option Bool) (p0 : ℤ)
    (stL idxL clkL : List Bool) (p : ℕ) :
    (∀ (hle : p + 9 ≤ x.length),
      Reaches
        (uCfg (x := x) (some (.readEntry o 0 (fun _ => false))) ip
          (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p 0 0 0 [])
        (uCfg (some (.readEntry o 9 (fun i => x[p + i.val]'(by omega)))) ip
          (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
          p0 ((p + 9 : ℕ) : ℤ) 0 0 0 [])) ∧
    (x.length < p + 9 →
      Aborts (uCfg (x := x) (some (.readEntry o 0 (fun _ => false))) ip
        (workDef x.length wt) (workVal x.length wt)
        (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p 0 0 0 [])) := by
  have hloop : ∀ (rem j : ℕ) (hj : j + rem = 9) (bits : Fin 9 → Bool),
      (∀ (hle : p + 9 ≤ x.length), (∀ i : Fin 9, i.val < j → bits i = x[p + i.val]'(by omega)) →
        Reaches
          (uCfg (x := x) (some (.readEntry o ⟨j, by omega⟩ bits)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
            p0 ((p + j : ℕ) : ℤ) 0 0 0 [])
          (uCfg (some (.readEntry o 9 (fun i => x[p + i.val]'(by omega)))) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
            p0 ((p + 9 : ℕ) : ℤ) 0 0 0 [])) ∧
      (x.length < p + 9 → p + j ≤ x.length →
        Aborts (uCfg (x := x) (some (.readEntry o ⟨j, by omega⟩ bits)) ip
          (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
          p0 ((p + j : ℕ) : ℤ) 0 0 0 [])) := by
    intro rem; induction rem with
    | zero =>
      intro j hj bits
      have hje : j = 9 := by omega
      subst j
      constructor
      · intro hle hmatch
        have hbeq : bits = fun i : Fin 9 => x[p + i.val]'(by omega) := by
          funext i; exact hmatch i i.isLt
        rw [hbeq]; exact Reaches.refl _
      · intro hgt hpj; omega
    | succ rem ih =>
      intro j hj bits
      have hlt9 : j < 9 := by omega
      have hadd : ((p + j : ℕ) : ℤ) + 1 = ((p + (j + 1) : ℕ) : ℤ) := by push_cast; ring
      constructor
      · intro hle hmatch
        have h2 : tapeOfList x ((p + j : ℕ) : ℤ) = some (x[p + j]'(by omega)) := by
          rw [tapeOfList_nat, List.getElem?_eq_getElem (by omega)]
        set bits' := Function.update bits ⟨j, hlt9⟩ (x[p + j]'(by omega))
        have hs : univTM.step (uCfg (x := x) (some (.readEntry o ⟨j, by omega⟩ bits)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
            p0 ((p + j : ℕ) : ℤ) 0 0 0 []) =
            uCfg (some (.readEntry o ⟨j + 1, by omega⟩ bits')) ip
              (workDef x.length wt) (workVal x.length wt)
              (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
              p0 ((p + (j + 1) : ℕ) : ℤ) 0 0 0 [] := by
          rw [step_uCfg]; simp only [uTr, hlt9, ↓reduceDIte, h2]; rw [apply_uAct_uCfg rfl]
          simp only [updTape, bits', moveInputPos_zero, SignType.coe_one, SignType.coe_zero,
            add_zero, hadd, Option.toList_none, List.append_nil]
        refine (Reaches.step hs).trans ((ih (j + 1) (by omega) bits').1 hle ?_)
        intro i hi
        by_cases hij : i = ⟨j, hlt9⟩
        · subst hij; simp [bits']
        · have : i.val < j := by have : i.val ≠ j := fun h => hij (Fin.ext h); omega
          simp [bits', Function.update_of_ne hij, hmatch i this]
      · intro hgt hpj
        by_cases hlt : p + j < x.length
        · have h2 : tapeOfList x ((p + j : ℕ) : ℤ) = some x[p + j] := by
            rw [tapeOfList_nat, List.getElem?_eq_getElem hlt]
          set bits' := Function.update bits ⟨j, hlt9⟩ x[p + j]
          have hs : univTM.step (uCfg (x := x) (some (.readEntry o ⟨j, by omega⟩ bits)) ip
              (workDef x.length wt) (workVal x.length wt)
              (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
              p0 ((p + j : ℕ) : ℤ) 0 0 0 []) =
              uCfg (some (.readEntry o ⟨j + 1, by omega⟩ bits')) ip
                (workDef x.length wt) (workVal x.length wt)
                (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
                p0 ((p + (j + 1) : ℕ) : ℤ) 0 0 0 [] := by
            rw [step_uCfg]; simp only [uTr, hlt9, ↓reduceDIte, h2]; rw [apply_uAct_uCfg rfl]
            simp only [updTape, bits', moveInputPos_zero, SignType.coe_one, SignType.coe_zero,
              add_zero, hadd, Option.toList_none, List.append_nil]
          exact (Reaches.step hs).aborts ((ih (j + 1) (by omega) bits').2 hgt (by omega))
        · have hnone : tapeOfList x ((p + j : ℕ) : ℤ) = none := by
            rw [tapeOfList_nat, List.getElem?_eq_none (by omega)]
          exact aborts_of_abortStep
            (by rw [step_uCfg]; simp only [uTr, hlt9, ↓reduceDIte, hnone]) rfl
  constructor
  · intro hle
    simpa using (hloop 9 0 rfl (fun _ => false)).1 hle (fun _ h => by omega)
  · intro hgt
    by_cases hp : p ≤ x.length
    · simpa using (hloop 9 0 rfl (fun _ => false)).2 hgt hp
    · have hnone : tapeOfList x (p : ℤ) = none := by
        rw [tapeOfList_nat, List.getElem?_eq_none (by omega)]
      exact aborts_of_abortStep (by rw [step_uCfg]; simp [uTr, hnone]) rfl

-- loadState + loadRew + rewCode
private lemma loadState_rewCode_run {x : List Bool} {b : ℕ}
    (o : OutState) (im : SignType) (ww : Option Bool) (wm : SignType)
    (ip : Fin (x.length + 2)) (wt : ℤ → Option Bool) (p0 : ℤ)
    (hp01 : -(x.length : ℤ) ≤ p0) (hp02 : p0 ≤ x.length)
    (stL idxL clkL : List Bool) (hst : stL.length = b) (p : ℕ) (_hp1 : 1 ≤ p) (hpx : p ≤ x.length) :
    (p + b ≤ x.length →
      Reaches
        (uCfg (x := x) (some (.loadState o im ww wm)) ip
          (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p 0 0 0 [])
        (uCfg (some (.tickClk o)) (moveInputPos ip im)
          (workDef x.length (Function.update wt p0 ww))
          (workVal x.length (Function.update wt p0 ww))
          (tapeOfList x) (tapeOfList ((x.drop p).take b)) (tapeOfList idxL) (tapeOfList clkL)
          (p0 + wm) 0 0 0 0 [])) ∧
    (x.length < p + b →
      Aborts (uCfg (x := x) (some (.loadState o im ww wm)) ip
        (workDef x.length wt) (workVal x.length wt)
        (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 p 0 0 0 [])) := by
  have hload : ∀ (rem j : ℕ) (cur : List Bool), j + rem = b → cur.length = b →
      p + j ≤ x.length →
      (∀ i < j, cur[i]? = x[p + i]?) →
      (p + b ≤ x.length →
        Reaches
          (uCfg (x := x) (some (.loadState o im ww wm)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList cur) (tapeOfList idxL) (tapeOfList clkL)
            p0 ((p + j : ℕ) : ℤ) j 0 0 [])
          (uCfg (some (.loadRew o im ww wm)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList ((x.drop p).take b)) (tapeOfList idxL) (tapeOfList clkL)
            p0 ((p + b : ℕ) : ℤ) ((b : ℤ) - 1) 0 0 [])) ∧
      (x.length < p + b →
        Aborts (uCfg (x := x) (some (.loadState o im ww wm)) ip
          (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList cur) (tapeOfList idxL) (tapeOfList clkL)
          p0 ((p + j : ℕ) : ℤ) j 0 0 [])) := by
    intro rem; induction rem with
    | zero =>
      intro j cur hj hcl hpj hmatch
      have hje : j = b := by omega
      subst j
      constructor
      · intro hle
        have hcur_eq : cur = (x.drop p).take b := List.ext_getElem? fun i => by
          by_cases hi : i < b
          · rw [hmatch i hi, List.getElem?_take_of_lt hi, List.getElem?_drop]
          · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]
        subst cur
        have hnone : tapeOfList ((x.drop p).take b) (b : ℤ) = none := by
          rw [tapeOfList_nat, List.getElem?_eq_none (by simp)]
        exact Reaches.step (by
          rw [step_uCfg]; simp only [uTr, hnone]; rw [apply_uAct_uCfg rfl]
          simp [updTape, sub_eq_add_neg])
      · intro hgt; omega
    | succ rem ih =>
      intro j cur hj hcl hpj hmatch
      have hlt : j < b := by omega
      have hadd : ((p + j : ℕ) : ℤ) + 1 = ((p + (j + 1) : ℕ) : ℤ) := by push_cast; ring
      have haddj : (j : ℤ) + 1 = ((j + 1 : ℕ) : ℤ) := by push_cast; ring
      have h3 : tapeOfList cur (j : ℤ) = some (cur[j]'(by omega)) := by
        rw [tapeOfList_nat, List.getElem?_eq_getElem (by omega)]
      constructor
      · intro hle
        have h2 : tapeOfList x ((p + j : ℕ) : ℤ) = some (x[p + j]'(by omega)) := by
          rw [tapeOfList_nat, List.getElem?_eq_getElem (by omega)]
        set cur' := cur.set j (x[p + j]'(by omega))
        have hs : univTM.step (uCfg (x := x) (some (.loadState o im ww wm)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList cur) (tapeOfList idxL) (tapeOfList clkL)
            p0 ((p + j : ℕ) : ℤ) j 0 0 []) =
            uCfg (some (.loadState o im ww wm)) ip (workDef x.length wt) (workVal x.length wt)
              (tapeOfList x) (tapeOfList cur') (tapeOfList idxL) (tapeOfList clkL)
              p0 ((p + (j + 1) : ℕ) : ℤ) ((j + 1 : ℕ) : ℤ) 0 0 [] := by
          rw [step_uCfg]; simp only [uTr, h3, h2]; rw [apply_uAct_uCfg rfl]
          have hupd : updTape (tapeOfList cur) j (some (some (x[p + j]'(by omega)))) =
              tapeOfList cur' := by
            rw [updTape, tapeOfList_set cur j (by omega)]
          rw [hupd]
          simp only [updTape, moveInputPos_zero, SignType.coe_one, SignType.coe_zero, add_zero,
            hadd, haddj, Option.toList_none, List.append_nil]
        refine (Reaches.step hs).trans
          ((ih (j + 1) cur' (by omega) (by simp [cur', hcl]) (by omega) ?_).1 hle)
        intro i hi
        by_cases hij : i = j
        · subst hij; simp [cur', hcl, hlt, List.getElem?_eq_getElem (by omega : p + i < x.length)]
        · simp [cur', List.getElem?_set_ne (Ne.symm hij), hmatch i (by omega)]
      · intro hgt
        by_cases hlt2 : p + j < x.length
        · have h2 : tapeOfList x ((p + j : ℕ) : ℤ) = some x[p + j] := by
            rw [tapeOfList_nat, List.getElem?_eq_getElem hlt2]
          set cur' := cur.set j x[p + j]
          have hs : univTM.step (uCfg (x := x) (some (.loadState o im ww wm)) ip
              (workDef x.length wt) (workVal x.length wt)
              (tapeOfList x) (tapeOfList cur) (tapeOfList idxL) (tapeOfList clkL)
              p0 ((p + j : ℕ) : ℤ) j 0 0 []) =
              uCfg (some (.loadState o im ww wm)) ip (workDef x.length wt) (workVal x.length wt)
                (tapeOfList x) (tapeOfList cur') (tapeOfList idxL) (tapeOfList clkL)
                p0 ((p + (j + 1) : ℕ) : ℤ) ((j + 1 : ℕ) : ℤ) 0 0 [] := by
            rw [step_uCfg]; simp only [uTr, h3, h2]; rw [apply_uAct_uCfg rfl]
            have hupd : updTape (tapeOfList cur) j (some (some x[p + j])) = tapeOfList cur' := by
              rw [updTape, tapeOfList_set cur j (by omega)]
            rw [hupd]
            simp only [updTape, moveInputPos_zero, SignType.coe_one, SignType.coe_zero, add_zero,
              hadd, haddj, Option.toList_none, List.append_nil]
          exact (Reaches.step hs).aborts
            ((ih (j + 1) cur' (by omega) (by simp [cur', hcl]) (by omega) (fun i hi => by
              by_cases hij : i = j
              · subst hij; simp [cur', hcl, hlt, List.getElem?_eq_getElem hlt2]
              · simp [cur', List.getElem?_set_ne (Ne.symm hij), hmatch i (by omega)])).2 hgt)
        · have hnone : tapeOfList x ((p + j : ℕ) : ℤ) = none := by
            rw [tapeOfList_nat, List.getElem?_eq_none (by omega)]
          exact aborts_of_abortStep (by rw [step_uCfg]; simp only [uTr, h3, hnone]) rfl
  constructor
  · intro hle
    set stL' := (x.drop p).take b
    have hst' : stL'.length = b := by simp [stL']; omega
    have h1 := (hload b 0 stL (by omega) hst hpx (fun _ h => by omega)).1 hle
    simp only [add_zero, Nat.cast_zero] at h1
    have hrew3 : ∀ (j : ℕ), j ≤ b →
        Reaches
          (uCfg (x := x) (some (.loadRew o im ww wm)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL') (tapeOfList idxL) (tapeOfList clkL)
            p0 ((p + b : ℕ) : ℤ) ((j : ℤ) - 1) 0 0 [])
          (uCfg (some (.rewCode o im ww wm)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL') (tapeOfList idxL) (tapeOfList clkL)
            p0 (((p + b : ℕ) : ℤ) - 1) 0 0 0 []) := by
      intro j; induction j with
      | zero =>
        intro _
        exact Reaches.step (by
          simp only [Nat.cast_zero, zero_sub]
          rw [step_uCfg]; simp only [uTr, tapeOfList_neg _ (-1) (by omega)]
          rw [apply_uAct_uCfg rfl]; simp [updTape, sub_eq_add_neg])
      | succ j ih =>
        intro hj
        have heq : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by push_cast; ring
        have h3 : tapeOfList stL' (j : ℤ) = some (stL'[j]'(by omega)) := by
          rw [tapeOfList_nat, List.getElem?_eq_getElem (by omega)]
        have hs : univTM.step (uCfg (x := x) (some (.loadRew o im ww wm)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL') (tapeOfList idxL) (tapeOfList clkL)
            p0 ((p + b : ℕ) : ℤ) (((j + 1 : ℕ) : ℤ) - 1) 0 0 []) =
            uCfg (some (.loadRew o im ww wm)) ip (workDef x.length wt) (workVal x.length wt)
              (tapeOfList x) (tapeOfList stL') (tapeOfList idxL) (tapeOfList clkL)
              p0 ((p + b : ℕ) : ℤ) ((j : ℤ) - 1) 0 0 [] := by
          rw [heq, step_uCfg]; simp only [uTr, h3]
          rw [apply_uAct_uCfg rfl]; simp [updTape, sub_eq_add_neg]
        exact (Reaches.step hs).trans (ih (by omega))
    have hrew2 : ∀ (j : ℕ), j ≤ x.length →
        Reaches
          (uCfg (x := x) (some (.rewCode o im ww wm)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL') (tapeOfList idxL) (tapeOfList clkL)
            p0 ((j : ℤ) - 1) 0 0 0 [])
          (uCfg (some (.tickClk o)) (moveInputPos ip im)
            (workDef x.length (Function.update wt p0 ww))
            (workVal x.length (Function.update wt p0 ww))
            (tapeOfList x) (tapeOfList stL') (tapeOfList idxL) (tapeOfList clkL)
            (p0 + wm) 0 0 0 0 []) := by
      intro j; induction j with
      | zero =>
        intro _
        exact Reaches.step (by
          simp only [Nat.cast_zero, zero_sub]
          rw [step_uCfg]; simp only [uTr, tapeOfList_neg _ (-1) (by omega)]
          rw [apply_uAct_uCfg (m0 := (some (some (encOptBool ww).1), wm))
            (m1 := (some (some (encOptBool ww).2), wm)) rfl]
          simp [updTape, workDef_update _ _ _ hp01 hp02, workVal_update _ _ _ hp01 hp02])
      | succ j ih =>
        intro hj
        have heq : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by push_cast; ring
        have h2 : tapeOfList x (j : ℤ) = some (x[j]'(by omega)) := by
          rw [tapeOfList_nat, List.getElem?_eq_getElem (by omega)]
        have hs : univTM.step (uCfg (x := x) (some (.rewCode o im ww wm)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL') (tapeOfList idxL) (tapeOfList clkL)
            p0 (((j + 1 : ℕ) : ℤ) - 1) 0 0 0 []) =
            uCfg (some (.rewCode o im ww wm)) ip (workDef x.length wt) (workVal x.length wt)
              (tapeOfList x) (tapeOfList stL') (tapeOfList idxL) (tapeOfList clkL)
              p0 ((j : ℤ) - 1) 0 0 0 [] := by
          rw [heq, step_uCfg]; simp only [uTr, h2]
          rw [apply_uAct_uCfg rfl]; simp [updTape, sub_eq_add_neg]
        exact (Reaches.step hs).trans (ih (by omega))
    exact h1.trans ((hrew3 b le_rfl).trans (hrew2 (p + b) hle))
  · intro hgt
    simpa using (hload b 0 stL (by omega) hst hpx (fun _ h => by omega)).2 hgt

-- tickClk_run: increments n-bit binary clkT, or aborts on overflow
private lemma tickClk_run {x : List Bool}
    (o : OutState) (ip : Fin (x.length + 2)) (wt : ℤ → Option Bool) (p0 : ℤ)
    (stL idxL clkL : List Bool) (hclk : clkL.length = x.length) :
    (natOfBits clkL + 1 < 2 ^ x.length →
      ∃ clkL', clkL'.length = x.length ∧ natOfBits clkL' = natOfBits clkL + 1 ∧
        Reaches
          (uCfg (x := x) (some (.tickClk o)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 0 0 0 0 [])
          (uCfg (some (.simStart o)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL') p0 0 0 0 0 [])) ∧
    (natOfBits clkL + 1 = 2 ^ x.length →
      Aborts (uCfg (x := x) (some (.tickClk o)) ip (workDef x.length wt) (workVal x.length wt)
        (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 0 0 0 0 [])) := by
  have hflip : ∀ (k : ℕ), k ≤ x.length → (∀ i < k, clkL[i]? = some true) →
      ∀ (rem j : ℕ), j + rem = k →
        Reaches
          (uCfg (x := x) (some (.tickClk o)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL)
            (tapeOfList (List.replicate j false ++ clkL.drop j)) p0 0 0 0 j [])
          (uCfg (some (.tickClk o)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL)
            (tapeOfList (List.replicate k false ++ clkL.drop k)) p0 0 0 0 k []) := by
    intro k hk hlo rem; induction rem with
    | zero =>
      intro j hj
      have hje : j = k := by omega
      subst j; exact Reaches.refl _
    | succ rem ih =>
      intro j hj
      have hlt : j < k := by omega
      have hlen : (List.replicate j false ++ clkL.drop j).length = x.length := by simp; omega
      have hw5 : tapeOfList (List.replicate j false ++ clkL.drop j) (j : ℤ) = some true := by
        rw [tapeOfList_nat, List.getElem?_append_right (by simp)]
        simp [List.getElem?_drop, hlo j hlt]
      have hs : univTM.step (uCfg (x := x) (some (.tickClk o)) ip
          (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL)
          (tapeOfList (List.replicate j false ++ clkL.drop j)) p0 0 0 0 j []) =
          uCfg (some (.tickClk o)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL)
            (tapeOfList (List.replicate (j + 1) false ++ clkL.drop (j + 1)))
            p0 0 0 0 ((j + 1 : ℕ) : ℤ) [] := by
        rw [step_uCfg]; simp only [uTr, hw5]; rw [apply_uAct_uCfg rfl]
        have hupd : updTape (tapeOfList (List.replicate j false ++ clkL.drop j)) j
            (some (some false)) =
            tapeOfList (List.replicate (j + 1) false ++ clkL.drop (j + 1)) := by
          rw [updTape, tapeOfList_set (List.replicate j false ++ clkL.drop j) j (by omega),
            set_prefix_eq (by omega : j < clkL.length)]
        rw [hupd]; simp [updTape]
      exact (Reaches.step hs).trans (ih (j + 1) (by omega))
  constructor
  · intro hlt
    obtain ⟨k, hk, hlo, hhi⟩ := exists_lowest_false clkL (by rwa [hclk])
    set clkL' := List.replicate k false ++ true :: clkL.drop (k + 1)
    have hlen' : clkL'.length = x.length := by simp [clkL', hclk]; omega
    have hnat' : natOfBits clkL' = natOfBits clkL + 1 := natOfBits_flip_inc clkL k hk hlo hhi
    have h1 := hflip k (by omega) hlo k 0 (by omega)
    simp only [List.replicate_zero, List.nil_append, List.drop_zero, Nat.cast_zero] at h1
    have hw5 : tapeOfList (List.replicate k false ++ clkL.drop k) (k : ℤ) = some false := by
      rw [tapeOfList_nat, List.getElem?_append_right (by simp)]
      simp [List.getElem?_drop, hhi]
    have hs_hit : univTM.step (uCfg (x := x) (some (.tickClk o)) ip
        (workDef x.length wt) (workVal x.length wt)
        (tapeOfList x) (tapeOfList stL) (tapeOfList idxL)
        (tapeOfList (List.replicate k false ++ clkL.drop k)) p0 0 0 0 k []) =
        uCfg (some (.tickRew o)) ip (workDef x.length wt) (workVal x.length wt)
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL')
          p0 0 0 0 ((k : ℤ) - 1) [] := by
      rw [step_uCfg]; simp only [uTr, hw5]; rw [apply_uAct_uCfg rfl]
      have hupd : updTape (tapeOfList (List.replicate k false ++ clkL.drop k)) k
          (some (some true)) = tapeOfList clkL' := by
        rw [updTape, tapeOfList_set (List.replicate k false ++ clkL.drop k) k (by simp; omega),
          set_at_k_eq hk]
      rw [hupd]; simp [updTape, sub_eq_add_neg]
    have hrew : ∀ (j : ℕ), j ≤ x.length →
        Reaches
          (uCfg (x := x) (some (.tickRew o)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL')
            p0 0 0 0 ((j : ℤ) - 1) [])
          (uCfg (some (.simStart o)) ip (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL')
            p0 0 0 0 0 []) := by
      intro j; induction j with
      | zero =>
        intro _
        exact Reaches.step (by
          simp only [Nat.cast_zero, zero_sub]
          rw [step_uCfg]; simp only [uTr, tapeOfList_neg _ (-1) (by omega)]
          rw [apply_uAct_uCfg rfl]; simp [updTape])
      | succ j ih =>
        intro hj
        have heq : (((j + 1 : ℕ) : ℤ) - 1) = (j : ℤ) := by push_cast; ring
        have hw : tapeOfList clkL' (j : ℤ) = some (clkL'[j]'(by omega)) := by
          rw [tapeOfList_nat, List.getElem?_eq_getElem (by omega)]
        have hs : univTM.step (uCfg (x := x) (some (.tickRew o)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL')
            p0 0 0 0 (((j + 1 : ℕ) : ℤ) - 1) []) =
            uCfg (some (.tickRew o)) ip (workDef x.length wt) (workVal x.length wt)
              (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL')
              p0 0 0 0 ((j : ℤ) - 1) [] := by
          rw [heq, step_uCfg]; simp only [uTr, hw]
          rw [apply_uAct_uCfg rfl]; simp [updTape, sub_eq_add_neg]
        exact (Reaches.step hs).trans (ih (by omega))
    exact ⟨clkL', hlen', hnat', h1.trans ((Reaches.step hs_hit).trans (hrew k (by omega)))⟩
  · intro hmax
    have hrep : clkL = List.replicate x.length true := by
      rw [← hclk]; exact (natOfBits_eq_max_iff clkL).mp (by rwa [hclk])
    have h1 := hflip x.length le_rfl (fun i hi => by rw [hrep]; simp [hi]) x.length 0 (by omega)
    simp only [List.replicate_zero, List.nil_append, List.drop_zero, Nat.cast_zero,
      List.drop_eq_nil_of_le (le_of_eq hclk), List.append_nil] at h1
    have hnone : tapeOfList (List.replicate x.length false) (x.length : ℤ) = none := by
      rw [tapeOfList_nat, List.getElem?_eq_none (by simp)]
    exact h1.aborts (aborts_of_abortStep (by rw [step_uCfg]; simp [uTr, hnone]) rfl)

-- Universal termination: univTM halts with [true] or [false] on every input x
theorem univTM_outputs_bool (x : List Bool) : ∃ ans : Bool, univTM.Computes x [ans] := by
  rcases init_run x with ⟨b, rest, hb, hx, hinit⟩ | ⟨d, hr, hh, ho⟩
  · have hloop : ∀ (rem : ℕ) (o : OutState) (ip : Fin (x.length + 2)) (wt : ℤ → Option Bool)
        (p0 : ℤ) (stL idxL clkL : List Bool),
        stL.length = b → idxL.length = b → clkL.length = x.length →
        natOfBits clkL + rem = 2 ^ x.length →
        ∃ (ans : Bool) (d : Cfg 6 Bool UState x),
          Reaches
            (uCfg (x := x) (some (.simStart o)) ip (workDef x.length wt) (workVal x.length wt)
              (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 0 0 0 0 [])
            d ∧ d.Halted ∧ d.output = [ans] := by
      intro rem; induction rem with
      | zero =>
        intro _ _ _ _ _ _ clkL _ _ hclk hsum
        have := natOfBits_lt clkL; rw [hclk] at this; omega
      | succ rem ih =>
        intro o ip wt p0 stL idxL clkL hst hidx hclk hsum
        by_cases hp0 : -(x.length : ℤ) ≤ p0 ∧ p0 ≤ x.length
        · set c0 := uCfg (x := x) (some (.simStart o)) ip
            (workDef x.length wt) (workVal x.length wt)
            (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 0 0 0 0 []
          set off : Fin 9 := ⟨3 * (symIdx c0.inputSymbol).val + (symIdx (wt p0)).val,
            by have := (symIdx c0.inputSymbol).isLt; have := (symIdx (wt p0)).isLt; omega⟩
          have hs0 : univTM.step c0 =
              uCfg (some (.copyState o off)) ip (workDef x.length wt) (workVal x.length wt)
                (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
                p0 0 0 0 0 [] := by
            rw [step_uCfg]
            simp only [uTr, workDef, workVal, hp0.1, hp0.2, and_self, ↓reduceIte,
              Option.getD_some, decOptBool_work]
            rw [apply_uAct_uCfg rfl]; simp [updTape, off, c0]
          have h1 := (Reaches.step hs0).trans
            ((copyState_run o off ip wt p0 stL idxL clkL hst hidx).trans
              (skipHdr_run hx o off ip wt p0 stL stL clkL))
          set p_ent := (b + 1) + natOfBits stL * (9 * (9 + b)) + off.val * (9 + b)
          have hb1le : b + 1 ≤ x.length := by rw [hx]; simp
          have hrow := row_loop o off ip wt p0 stL clkL hst
            (natOfBits stL) stL (b + 1) hst rfl hb1le
          by_cases hrow_le : p_ent ≤ x.length
          · have h2 := h1.trans (hrow.1 hrow_le)
            have hread := readEntry_run o ip wt p0 stL (List.replicate b false) clkL p_ent
            by_cases hread_le : p_ent + 9 ≤ x.length
            · have h3 := h2.trans (hread.1 hread_le)
              set bits : Fin 9 → Bool := fun i => x[p_ent + i.val]'(by omega)
              cases hb8 : bits 8 with
              | false =>
                set o' := stepOut o (decOptBool (bits 6) (bits 7))
                have hs_halt : univTM.step (uCfg (x := x) (some (.readEntry o 9 bits)) ip
                    (workDef x.length wt) (workVal x.length wt)
                    (tapeOfList x) (tapeOfList stL) (tapeOfList (List.replicate b false))
                    (tapeOfList clkL) p0 ((p_ent + 9 : ℕ) : ℤ) 0 0 0 []) =
                    uCfg none ip (workDef x.length wt) (workVal x.length wt)
                      (tapeOfList x) (tapeOfList stL) (tapeOfList (List.replicate b false))
                      (tapeOfList clkL) p0 ((p_ent + 9 : ℕ) : ℤ) 0 0 0
                      [decide (o' ≠ .accepted)] := by
                  rw [step_uCfg]
                  simp only [uTr, show ¬ ((9 : Fin 10).val < 9) by decide, ↓reduceDIte, hb8,
                    Bool.false_eq_true, ↓reduceIte]
                  rw [apply_uAct_uCfg rfl]; simp [updTape, o']
                exact ⟨decide (o' ≠ .accepted), _, h3.trans (Reaches.step hs_halt), rfl, rfl⟩
              | true =>
                set im := decSign (bits 0) (bits 1)
                set ww := decOptBool (bits 2) (bits 3)
                set wm := decSign (bits 4) (bits 5)
                set o' := stepOut o (decOptBool (bits 6) (bits 7))
                have hs_load : univTM.step (uCfg (x := x) (some (.readEntry o 9 bits)) ip
                    (workDef x.length wt) (workVal x.length wt)
                    (tapeOfList x) (tapeOfList stL) (tapeOfList (List.replicate b false))
                    (tapeOfList clkL) p0 ((p_ent + 9 : ℕ) : ℤ) 0 0 0 []) =
                    uCfg (some (.loadState o' im ww wm)) ip
                      (workDef x.length wt) (workVal x.length wt)
                      (tapeOfList x) (tapeOfList stL) (tapeOfList (List.replicate b false))
                      (tapeOfList clkL) p0 ((p_ent + 9 : ℕ) : ℤ) 0 0 0 [] := by
                  rw [step_uCfg]
                  simp only [uTr, show ¬ ((9 : Fin 10).val < 9) by decide, ↓reduceDIte, hb8,
                    ↓reduceIte]
                  rw [apply_uAct_uCfg rfl]; simp [updTape, im, ww, wm, o']
                have hload := loadState_rewCode_run o' im ww wm ip wt p0 hp0.1 hp0.2
                  stL (List.replicate b false) clkL hst (p_ent + 9) (by omega) hread_le
                by_cases hload_le : p_ent + 9 + b ≤ x.length
                · have h4 := h3.trans ((Reaches.step hs_load).trans (hload.1 hload_le))
                  have htick := tickClk_run o' (moveInputPos ip im) (Function.update wt p0 ww)
                    (p0 + wm) ((x.drop (p_ent + 9)).take b) (List.replicate b false) clkL hclk
                  by_cases hrem : 0 < rem
                  · obtain ⟨clkL', hclk', hnat', h5⟩ := htick.1 (by omega)
                    obtain ⟨ans, d, h6, hh, ho⟩ := ih o' (moveInputPos ip im)
                      (Function.update wt p0 ww) (p0 + wm) ((x.drop (p_ent + 9)).take b)
                      (List.replicate b false) clkL' (by simp; omega) (by simp) hclk' (by omega)
                    exact ⟨ans, d, h4.trans (h5.trans h6), hh, ho⟩
                  · obtain ⟨d, h5, hh, ho⟩ := htick.2 (by omega)
                    exact ⟨false, d, h4.trans h5, hh, ho⟩
                · obtain ⟨d, h4, hh, ho⟩ := hload.2 (by omega)
                  exact ⟨false, d, h3.trans ((Reaches.step hs_load).trans h4), hh, ho⟩
            · obtain ⟨d, h3, hh, ho⟩ := hread.2 (by omega)
              exact ⟨false, d, h2.trans h3, hh, ho⟩
          · obtain ⟨d, h2, hh, ho⟩ := hrow.2 (by omega)
            exact ⟨false, d, h1.trans h2, hh, ho⟩
        · have hnone : workDef x.length wt p0 = none := by simp [workDef, hp0]
          obtain ⟨d, hr, hh, ho⟩ := aborts_of_abortStep
            (c := uCfg (x := x) (some (.simStart o)) ip (workDef x.length wt) (workVal x.length wt)
              (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL) p0 0 0 0 0 [])
            (by rw [step_uCfg]; simp [uTr, hnone]) rfl
          exact ⟨false, d, hr, hh, ho⟩
    have hzero : natOfBits (List.replicate x.length false) = 0 := by
      exact (natOfBits_eq_zero_iff _).mpr (by simp)
    obtain ⟨ans, d, hr, hh, ho⟩ := hloop (2 ^ x.length) .empty 1 (fun _ => none) 0
      (List.replicate b false) (List.replicate b false) (List.replicate x.length false)
      (by simp) (by simp) (by simp) (by omega)
    exact ⟨ans, computes_of_reaches_halt (hinit.trans hr) hh ho⟩
  · exact ⟨false, computes_of_reaches_halt hr hh ho⟩

-- Faithful diagonal simulation on padded encodings
theorem univTM_simulates {b : ℕ} (hb : 0 < b) (tm : MultiTapeTM 1 Bool (Fin (2 ^ b)))
    (hq0 : tm.q₀ = ⟨0, Nat.two_pow_pos b⟩) (pad : List Bool) (ans : Bool) (T : ℕ)
    (hT : T < 2 ^ (encodeMachine b tm ++ pad).length)
    (hhalt : (tm.runFrom (tm.initCfg (encodeMachine b tm ++ pad)) T).Halted)
    (hout : (tm.runFrom (tm.initCfg (encodeMachine b tm ++ pad)) T).output = [ans])
    (hspace : ∀ t ≤ T,
      (-(encodeMachine b tm ++ pad).length : ℤ) ≤
        (tm.runFrom (tm.initCfg (encodeMachine b tm ++ pad)) t).workTapePos 0 ∧
      (tm.runFrom (tm.initCfg (encodeMachine b tm ++ pad)) t).workTapePos 0 ≤
        (encodeMachine b tm ++ pad).length) :
    univTM.Computes (encodeMachine b tm ++ pad) [!ans] := by
  set x := encodeMachine b tm ++ pad
  -- Find the first halting step T₀ ≤ T
  classical
  have hex : ∃ t, (tm.runFrom (tm.initCfg x) t).Halted := ⟨T, hhalt⟩
  set T₀ := Nat.find hex
  have hT₀_halt : (tm.runFrom (tm.initCfg x) T₀).Halted := Nat.find_spec hex
  have hT₀_le : T₀ ≤ T := Nat.find_min' hex hhalt
  have hT₀_pos : 0 < T₀ := by
    by_contra h0
    have hze : T₀ = 0 := by omega
    rw [hze] at hT₀_halt
    exact Option.some_ne_none _ hT₀_halt
  have hT₀_out : (tm.runFrom (tm.initCfg x) T₀).output = [ans] := by
    have heq : tm.runFrom (tm.initCfg x) T = tm.runFrom (tm.initCfg x) T₀ := by
      have hadd : T = T₀ + (T - T₀) := by omega
      rw [hadd, MultiTapeTM.runFrom_add, Cslib.Turing.MultiTapeTM.runFrom_of_halted hT₀_halt]
    rw [← heq, hout]
  -- Init reaches simStart matching tm.initCfg x
  have hx_eq : x = List.replicate b true ++ false :: (encodeTable tm ++ pad) := by
    simp [x, encodeMachine]
  have hinit := init_run_valid hb hx_eq
  have hsim_step : ∀ (t : ℕ) (ht : t < T₀) (q : Fin (2 ^ b)) (idxL clkL : List Bool),
      (tm.runFrom (tm.initCfg x) t).state = some q →
      idxL.length = b → clkL.length = x.length → natOfBits clkL = t →
      let c := tm.runFrom (tm.initCfg x) t
      let c' := tm.runFrom (tm.initCfg x) (t + 1)
      (c'.Halted →
        ∃ d, Reaches
          (uCfg (x := x) (some (.simStart (outOfList c.output))) c.inputPos
            (workDef x.length (c.workTapes 0)) (workVal x.length (c.workTapes 0))
            (tapeOfList x) (tapeOfList (bitsOfNat b q.val)) (tapeOfList idxL)
            (tapeOfList clkL) (c.workTapePos 0) 0 0 0 0 [])
          d ∧ d.Halted ∧ d.output = [decide (outOfList c'.output ≠ .accepted)]) ∧
      (∀ q', c'.state = some q' →
        ∃ clkL', clkL'.length = x.length ∧ natOfBits clkL' = t + 1 ∧
          Reaches
            (uCfg (x := x) (some (.simStart (outOfList c.output))) c.inputPos
              (workDef x.length (c.workTapes 0)) (workVal x.length (c.workTapes 0))
              (tapeOfList x) (tapeOfList (bitsOfNat b q.val)) (tapeOfList idxL)
              (tapeOfList clkL) (c.workTapePos 0) 0 0 0 0 [])
            (uCfg (some (.simStart (outOfList c'.output))) c'.inputPos
              (workDef x.length (c'.workTapes 0)) (workVal x.length (c'.workTapes 0))
              (tapeOfList x) (tapeOfList (bitsOfNat b q'.val))
              (tapeOfList (List.replicate b false)) (tapeOfList clkL')
              (c'.workTapePos 0) 0 0 0 0 [])) := by
    intro t ht q idxL clkL hq hidx hclk hnat
    set c := tm.runFrom (tm.initCfg x) t
    set c' := tm.runFrom (tm.initCfg x) (t + 1)
    have hc' : c' = (tm.tr q c.inputSymbol c.workTapeSymbols).apply c := by
      simp only [c', MultiTapeTM.runFrom_succ]; exact MultiTapeTM.step_of_state hq
    have hws_eq : c.workTapeSymbols = fun _ => c.workTapes 0 (c.workTapePos 0) := by
      funext i; rw [Subsingleton.elim i 0]; rfl
    set act := tm.tr q c.inputSymbol (fun _ => c.workTapes 0 (c.workTapePos 0))
    have hact_eq : tm.tr q c.inputSymbol c.workTapeSymbols = act := by rw [hws_eq]
    have hp0 : -(x.length : ℤ) ≤ c.workTapePos 0 ∧ c.workTapePos 0 ≤ x.length := hspace t (by omega)
    set stL := bitsOfNat b q.val
    have hst : stL.length = b := length_bitsOfNat b q.val
    have hst_nat : natOfBits stL = q.val := natOfBits_bitsOfNat b q.val q.isLt
    set c0 := uCfg (x := x) (some (.simStart (outOfList c.output))) c.inputPos
      (workDef x.length (c.workTapes 0)) (workVal x.length (c.workTapes 0))
      (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
      (c.workTapePos 0) 0 0 0 0 []
    have hin_eq : c0.inputSymbol = c.inputSymbol := rfl
    set off : Fin 9 :=
      ⟨3 * (symIdx c.inputSymbol).val + (symIdx (c.workTapes 0 (c.workTapePos 0))).val,
        by have := (symIdx c.inputSymbol).isLt
           have := (symIdx (c.workTapes 0 (c.workTapePos 0))).isLt; omega⟩
    have hs0 : univTM.step c0 =
        uCfg (some (.copyState (outOfList c.output) off)) c.inputPos
          (workDef x.length (c.workTapes 0)) (workVal x.length (c.workTapes 0))
          (tapeOfList x) (tapeOfList stL) (tapeOfList idxL) (tapeOfList clkL)
          (c.workTapePos 0) 0 0 0 0 [] := by
      rw [step_uCfg]
      simp only [uTr, workDef, workVal, hp0.1, hp0.2, and_self, ↓reduceIte,
        Option.getD_some, decOptBool_work]
      rw [apply_uAct_uCfg rfl]; simp [updTape, off, c0, hin_eq]
    set p_ent := (b + 1) + q.val * (9 * (9 + b)) + off.val * (9 + b)
    have hent_get : ∀ j (hj : j < 9 + b),
        x[p_ent + j]? = some
          ((encodeEntry tm q c.inputSymbol (c.workTapes 0 (c.workTapePos 0)))[j]'(by
            rw [length_encodeEntry]; exact hj)) :=
      encodeTable_getElem_entry tm q c.inputSymbol (c.workTapes 0 (c.workTapePos 0)) pad
    have hent_le : p_ent + (9 + b) ≤ x.length := by
      have hlast := hent_get (9 + b - 1) (by omega)
      by_contra hgt
      rw [List.getElem?_eq_none (by omega)] at hlast; cases hlast
    have hto_read : Reaches c0
        (uCfg (some (.readEntry (outOfList c.output) 9 (fun i => x[p_ent + i.val]'(by omega))))
          c.inputPos (workDef x.length (c.workTapes 0)) (workVal x.length (c.workTapes 0))
          (tapeOfList x) (tapeOfList stL) (tapeOfList (List.replicate b false))
          (tapeOfList clkL) (c.workTapePos 0) ((p_ent + 9 : ℕ) : ℤ) 0 0 0 []) := by
      have h1 := (Reaches.step hs0).trans
        ((copyState_run (outOfList c.output) off c.inputPos (c.workTapes 0) (c.workTapePos 0)
            stL idxL clkL hst hidx).trans
          (skipHdr_run hx_eq (outOfList c.output) off c.inputPos (c.workTapes 0) (c.workTapePos 0)
            stL stL clkL))
      have h2 := (row_loop (outOfList c.output) off c.inputPos (c.workTapes 0) (c.workTapePos 0)
        stL clkL hst q.val stL (b + 1) hst hst_nat (by omega)).1 (by omega)
      have h3 := (readEntry_run (outOfList c.output) c.inputPos (c.workTapes 0) (c.workTapePos 0)
        stL (List.replicate b false) clkL p_ent).1 (by omega)
      exact h1.trans (h2.trans h3)
    set bits : Fin 9 → Bool := fun i => x[p_ent + i.val]'(by omega)
    have hbit : ∀ (i : Fin 9), bits i =
        (encodeEntry tm q c.inputSymbol (c.workTapes 0 (c.workTapePos 0)))[i.val]'(by
          rw [length_encodeEntry]; omega) := by
      intro i
      have h := hent_get i.val (by omega)
      rw [List.getElem?_eq_getElem (by omega)] at h
      exact Option.some.inj h
    have him : decSign (bits 0) (bits 1) = act.inputTape := by
      simp [hbit 0, hbit 1, encodeEntry, act, decSign_encSign]
    have hww : decOptBool (bits 2) (bits 3) =
        applyWrite (c.workTapes 0 (c.workTapePos 0)) (act.workTapes 0).1 := by
      simp [hbit 2, hbit 3, encodeEntry, act, decOptBool_encOptBool]
    have hwm : decSign (bits 4) (bits 5) = (act.workTapes 0).2 := by
      simp [hbit 4, hbit 5, encodeEntry, act, decSign_encSign]
    have hob : decOptBool (bits 6) (bits 7) = act.output := by
      simp [hbit 6, hbit 7, encodeEntry, act, decOptBool_encOptBool]
    have hcont : bits 8 = act.state.isSome := by
      simp [hbit 8, encodeEntry, act]
    have hout_step : stepOut (outOfList c.output) (decOptBool (bits 6) (bits 7)) =
        outOfList c'.output := by
      rw [hob, stepOut_outOfList, hc', hact_eq]; rfl
    constructor
    · intro hhalt'
      have hst_none : act.state = none := by
        rw [hc', hact_eq] at hhalt'; exact hhalt'
      have hb8 : bits 8 = false := by rw [hcont, hst_none]; rfl
      have hs_halt : univTM.step (uCfg (x := x) (some (.readEntry (outOfList c.output) 9 bits))
          c.inputPos (workDef x.length (c.workTapes 0)) (workVal x.length (c.workTapes 0))
          (tapeOfList x) (tapeOfList stL) (tapeOfList (List.replicate b false))
          (tapeOfList clkL) (c.workTapePos 0) ((p_ent + 9 : ℕ) : ℤ) 0 0 0 []) =
          uCfg none c.inputPos (workDef x.length (c.workTapes 0)) (workVal x.length (c.workTapes 0))
            (tapeOfList x) (tapeOfList stL) (tapeOfList (List.replicate b false))
            (tapeOfList clkL) (c.workTapePos 0) ((p_ent + 9 : ℕ) : ℤ) 0 0 0
            [decide (outOfList c'.output ≠ .accepted)] := by
        rw [step_uCfg]
        simp only [uTr, show ¬ ((9 : Fin 10).val < 9) by decide, ↓reduceDIte, hb8,
          Bool.false_eq_true, ↓reduceIte, hout_step]
        rw [apply_uAct_uCfg rfl]; simp [updTape]
      exact ⟨_, hto_read.trans (Reaches.step hs_halt), rfl, rfl⟩
    · intro q' hq'
      have hst_some : act.state = some q' := by
        rw [hc', hact_eq] at hq'; exact hq'
      have hb8 : bits 8 = true := by rw [hcont, hst_some]; rfl
      have hs_load : univTM.step (uCfg (x := x) (some (.readEntry (outOfList c.output) 9 bits))
          c.inputPos (workDef x.length (c.workTapes 0)) (workVal x.length (c.workTapes 0))
          (tapeOfList x) (tapeOfList stL) (tapeOfList (List.replicate b false))
          (tapeOfList clkL) (c.workTapePos 0) ((p_ent + 9 : ℕ) : ℤ) 0 0 0 []) =
          uCfg (some (.loadState (outOfList c'.output) act.inputTape
              (applyWrite (c.workTapes 0 (c.workTapePos 0)) (act.workTapes 0).1)
              (act.workTapes 0).2))
            c.inputPos (workDef x.length (c.workTapes 0)) (workVal x.length (c.workTapes 0))
            (tapeOfList x) (tapeOfList stL) (tapeOfList (List.replicate b false))
            (tapeOfList clkL) (c.workTapePos 0) ((p_ent + 9 : ℕ) : ℤ) 0 0 0 [] := by
        rw [step_uCfg]
        simp only [uTr, show ¬ ((9 : Fin 10).val < 9) by decide, ↓reduceDIte, hb8, ↓reduceIte,
          him, hww, hwm, hout_step]
        rw [apply_uAct_uCfg rfl]; simp [updTape]
      have hload := (loadState_rewCode_run (outOfList c'.output) act.inputTape
        (applyWrite (c.workTapes 0 (c.workTapePos 0)) (act.workTapes 0).1) (act.workTapes 0).2
        c.inputPos (c.workTapes 0) (c.workTapePos 0) hp0.1 hp0.2
        stL (List.replicate b false) clkL hst (p_ent + 9) (by omega) (by omega)).1 (by omega)
      have hst'_eq : (x.drop (p_ent + 9)).take b = bitsOfNat b q'.val := by
        apply List.ext_getElem?
        intro i
        by_cases hi : i < b
        · rw [List.getElem?_take_of_lt hi, List.getElem?_drop,
            show p_ent + 9 + i = p_ent + (9 + i) by omega, hent_get (9 + i) (by omega)]
          have hqn : act.state.elim 0 Fin.val = q'.val := by rw [hst_some]; rfl
          have hge : (encodeEntry tm q c.inputSymbol (c.workTapes 0 (c.workTapePos 0)))[9 + i]'(by
              rw [length_encodeEntry]; omega) =
              (bitsOfNat b q'.val)[i]'(by rw [length_bitsOfNat]; exact hi) := by
            unfold encodeEntry
            rw [List.getElem_append_right (by simp)]
            simp only [List.length_cons, List.length_nil, Nat.zero_add]
            have hidx9 : 9 + i - 9 = i := Nat.add_sub_cancel_left 9 i
            change (bitsOfNat b (act.state.elim 0 Fin.val))[9 + i - 9]'(by
              rw [length_bitsOfNat]; omega) = _
            simp only [hqn, hidx9]
          rw [hge, List.getElem?_eq_getElem (by rw [length_bitsOfNat]; exact hi)]
        · rw [List.getElem?_eq_none (by simp; omega),
            List.getElem?_eq_none (by rw [length_bitsOfNat]; omega)]
      have hip' : moveInputPos c.inputPos act.inputTape = c'.inputPos := by
        rw [hc', hact_eq]; rfl
      have hpos' : c.workTapePos 0 + (act.workTapes 0).2 = c'.workTapePos 0 := by
        rw [hc', hact_eq]; rfl
      have hwt' : Function.update (c.workTapes 0) (c.workTapePos 0)
          (applyWrite (c.workTapes 0 (c.workTapePos 0)) (act.workTapes 0).1) = c'.workTapes 0 := by
        rw [hc', hact_eq]; funext z
        cases hwa : (act.workTapes 0).1 with
        | none =>
          by_cases hz : z = c.workTapePos 0
          · subst hz; simp [applyWrite, Action.apply, hwa]
          · simp [Function.update_of_ne hz, Action.apply, hwa]
        | some s =>
          simp [applyWrite, Action.apply, hwa]
      rw [hst'_eq, hip', hpos', hwt'] at hload
      have hclk_lt : natOfBits clkL + 1 < 2 ^ x.length := by omega
      obtain ⟨clkL', hclk', hnat', htick⟩ :=
        (tickClk_run (outOfList c'.output) c'.inputPos (c'.workTapes 0) (c'.workTapePos 0)
          (bitsOfNat b q'.val) (List.replicate b false) clkL hclk).1 hclk_lt
      exact ⟨clkL', hclk', by omega,
        hto_read.trans ((Reaches.step hs_load).trans (hload.trans htick))⟩
  -- Induction on t < T₀
  have hprefix : ∀ t < T₀, ∃ (q : Fin (2 ^ b)) (idxL clkL : List Bool),
      (tm.runFrom (tm.initCfg x) t).state = some q ∧
      idxL.length = b ∧ clkL.length = x.length ∧ natOfBits clkL = t ∧
      let c := tm.runFrom (tm.initCfg x) t
      Reaches (univTM.initCfg x)
        (uCfg (some (.simStart (outOfList c.output))) c.inputPos
          (workDef x.length (c.workTapes 0)) (workVal x.length (c.workTapes 0))
          (tapeOfList x) (tapeOfList (bitsOfNat b q.val)) (tapeOfList idxL)
          (tapeOfList clkL) (c.workTapePos 0) 0 0 0 0 []) := by
    intro t; induction t with
    | zero =>
      intro _
      refine ⟨tm.q₀, List.replicate b false, List.replicate x.length false, rfl,
        by simp, by simp, (natOfBits_eq_zero_iff _).mpr (by simp), ?_⟩
      simpa [hq0, bitsOfNat_zero, outOfList] using hinit
    | succ t ih =>
      intro ht
      obtain ⟨q, idxL, clkL, hq, hidx, hclk, hnat, hr⟩ := ih (by omega)
      have hnh : ¬ (tm.runFrom (tm.initCfg x) (t + 1)).Halted := Nat.find_min hex ht
      cases hq' : (tm.runFrom (tm.initCfg x) (t + 1)).state with
      | none => exact absurd hq' hnh
      | some q' =>
        obtain ⟨clkL', hclk', hnat', hstep⟩ :=
          (hsim_step t (by omega) q idxL clkL hq hidx hclk hnat).2 q' hq'
        exact ⟨q', List.replicate b false, clkL', rfl, by simp, hclk', hnat', hr.trans hstep⟩
  obtain ⟨q, idxL, clkL, hq, hidx, hclk, hnat, hr⟩ := hprefix (T₀ - 1) (by omega)
  have hT₀_sub : T₀ - 1 + 1 = T₀ := by omega
  have hstep_halt := (hsim_step (T₀ - 1) (by omega) q idxL clkL hq hidx hclk hnat).1
    (by rwa [hT₀_sub])
  obtain ⟨d, hd, hdh, hdo⟩ := hstep_halt
  rw [hT₀_sub, hT₀_out] at hdo
  have hflip_ans : decide (outOfList [ans] ≠ .accepted) = !ans := by
    cases ans <;> rfl
  rw [hflip_ans] at hdo
  exact computes_of_reaches_halt (hr.trans hd) hdh hdo

end Cslib.Complexity.PSPACEL.Internal.UniversalSim
