/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
public import MathlibExt.Computability.TuringMachine.Program
import CSLibExt.Complexity.Parameterized.PermutationConsensus.Internal.Stacks.TM2MultiTapeFinite
import MathlibExt.Computability.TuringMachine.StackEmbedding
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-!
# A quadratic clock for binary stack programs

A fixed finite binary stack program can be run for a quadratic number of steps and made to reject
on timeout by a finite-state binary multi-tape machine.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy.Clock

open _root_.Turing MetaMathlibExt.TM2Program MetaMathlibExt.TM2Embedding Function
open Cslib.Turing.MultiTapeTM Cslib.Complexity.TM2ToMultiTape

private inductive Aux where
  | raw | rev | outer | saved | inner | fuel | tmp | out
  deriving DecidableEq

private inductive Prep where
  | scan | restore | main | grow | reset | back | done
  deriving DecidableEq

private abbrev Stacks (K : Type) := K → List Bool
private abbrev Prg (K L : Type) := L → TM2.Stmt (fun _ : K => Bool) L Bool
private abbrev Host (K : Type) := Aux ⊕ K
private abbrev PC (L : Type) := Prep ⊕ L × Bool

variable {K L : Type} [DecidableEq K]

private def result (P : Prg K L) : ℕ → L → Bool → Stacks K → Bool
  | 0, _, _, _ => false
  | t + 1, l, v, S =>
    let d := TM2.stepAux (P l) v S
    match d.l with
    | none => d.var
    | some l' => result P t l' d.var d.stk

private def liftStmt : TM2.Stmt (fun _ : K => Bool) L Bool →
    TM2.Stmt (fun _ : Host K => Bool) (PC L) Bool
  | .push k f q => .push (.inr k) f (liftStmt q)
  | .peek k f q => .peek (.inr k) f (liftStmt q)
  | .pop k f q => .pop (.inr k) f (liftStmt q)
  | .load f q => .load f (liftStmt q)
  | .branch f a b => .branch f (liftStmt a) (liftStmt b)
  | .goto f => .goto fun v => .inr (f v, v)
  | .halt => .push (.inl .out) id (.goto fun _ => .inl .done)

private def go (l : PC L) : TM2.Stmt (fun _ : Host K => Bool) (PC L) Bool := .goto fun _ => l

private def program (P : Prg K L) (entry : L) (init : Bool) (i : K) : Prg (Host K) (PC L)
  | .inl .scan => .peek (.inl .raw) (fun _ o => o.isSome) (.branch id
      (.pop (.inl .raw) (fun _ o => o.getD false)
        (.push (.inl .rev) id (.push (.inl .outer) (fun _ => true)
          (.push (.inl .inner) (fun _ => true) (go (.inl .scan)))))) (go (.inl .restore)))
  | .inl .restore => .peek (.inl .rev) (fun _ o => o.isSome) (.branch id
      (.pop (.inl .rev) (fun _ o => o.getD false) (.push (.inr i) id (go (.inl .restore))))
      (go (.inl .main)))
  | .inl .main => forHead (.inl .outer) (.inl .saved) true (.inl .grow) (.inl .back)
  | .inl .grow => xfer (.inl .inner) [⟨.inl .fuel, true⟩, ⟨.inl .tmp, true⟩]
      (.inl .grow) (.inl .reset)
  | .inl .reset => xfer (.inl .tmp) [⟨.inl .inner, true⟩] (.inl .reset) (.inl .main)
  | .inl .back => xfer (.inl .saved) [⟨.inl .outer, true⟩] (.inl .back) (.inr (entry, init))
  | .inr (l, v) => .pop (.inl .fuel) (fun _ o => o.isSome) (.branch id
      (.load (fun _ => v) (liftStmt (P l)))
      (.push (.inl .out) (fun _ => false) (go (.inl .done))))
  | .inl .done => .halt

private instance finiteAux : Finite Aux := by
  let f : Aux → Fin 8 := fun x => ⟨x.ctorIdx, by cases x <;> decide⟩
  apply Finite.of_injective f
  intro x y h
  have he := congrArg Fin.val h
  dsimp only [f] at he
  cases x <;> cases y <;> first | rfl | exact absurd he (by decide)

private instance finitePrep : Finite Prep := by
  let f : Prep → Fin 7 := fun x => ⟨x.ctorIdx, by cases x <;> decide⟩
  apply Finite.of_injective f
  intro x y h
  have he := congrArg Fin.val h
  dsimp only [f] at he
  cases x <;> cases y <;> first | rfl | exact absurd he (by decide)

private def frame (A : Stacks Aux) (D : Stacks K) : Stacks (Host K) := Sum.elim A D

omit [DecidableEq K] in
private theorem frameL (A : Stacks Aux) (D : Stacks K) (j : Aux) : frame A D (.inl j) = A j := rfl
omit [DecidableEq K] in
private theorem frameR (A : Stacks Aux) (D : Stacks K) (j : K) : frame A D (.inr j) = D j := rfl

private theorem upAux (A : Stacks Aux) (D : Stacks K) (a : Aux) (w : List Bool) :
    update (frame A D) (.inl a) w = frame (update A a w) D := by
  funext j
  cases j with
  | inl b => by_cases h : b = a <;> simp [frame, update, h]
  | inr b => simp [frame, update]

private theorem upData (A : Stacks Aux) (D : Stacks K) (i : K) (w : List Bool) :
    update (frame A D) (.inr i) w = frame A (update D i w) := by
  funext j
  cases j with
  | inl b => simp [frame, update]
  | inr j => by_cases h : j = i <;> simp [frame, update, h]

private def finish (A : Stacks Aux) (d : TM2.Cfg (fun _ : K => Bool) L Bool) :
    TM2.Cfg (fun _ : Host K => Bool) (PC L) Bool :=
  match d.l with
  | none => ⟨some (.inl .done), d.var, frame (update A .out (d.var :: A .out)) d.stk⟩
  | some l => ⟨some (.inr (l, d.var)), d.var, frame A d.stk⟩

private theorem lift_ok (q : TM2.Stmt (fun _ : K => Bool) L Bool) (v : Bool) (A : Stacks Aux)
    (D : Stacks K) : TM2.stepAux (liftStmt q) v (frame A D) = finish A (TM2.stepAux q v D) := by
  induction q generalizing v D with
  | push k f q ih =>
    simpa only [liftStmt, TM2.stepAux, upData, frameR] using ih v (update D k (f v :: D k))
  | peek k f q ih => exact ih _ _
  | pop k f q ih =>
    simpa only [liftStmt, TM2.stepAux, upData,
      frameR] using ih (f v (D k).head?) (update D k (D k).tail)
  | load f q ih => exact ih _ _
  | branch f a b ia ib => cases h : f v <;> simp [liftStmt, TM2.stepAux, h, ia, ib]
  | goto f => rfl
  | halt => simp only [liftStmt, TM2.stepAux, finish, id_eq, upAux, frameL]

private theorem execute (P : Prg K L) (entry : L) (init : Bool) (i : K) (t : ℕ)
    (l : L) (v u : Bool) (A : Stacks Aux) (D : Stacks K)
    (hg : A .fuel = cnt true t) (ho : A .out = []) :
    ∃ z W, RunLe (program P entry init i) (t + 1) ⟨some (.inr (l, v)), u, frame A D⟩
      ⟨some (.inl .done), z, W⟩ ∧ W (.inl .out) = [result P t l v D] := by
  induction t generalizing l v u A D with
  | zero =>
    refine ⟨false, frame (update A .out [false]) D, (Run.single (M :=
      program P entry init i) ?_).le le_rfl, ?_⟩
    · have e : update A .fuel [] = A := by rw [← show A .fuel = [] from hg, update_eq_self]
      simp only [program, TM2.stepAux, frameL, hg, cnt_zero, List.head?_nil, List.tail_nil,
        Option.isSome_none, id_eq, Bool.cond_false, go, upAux, e, ho]
    · simp [frameL, result]
  | succ t ih =>
    let A' := update A .fuel (cnt true t)
    let d := TM2.stepAux (P l) v D
    have first : Run (program P entry init i) 1 ⟨some (.inr (l, v)), u,
      frame A D⟩ (finish A' d) := by
      apply Run.single
      simp only [program, TM2.stepAux, frameL, hg, cnt_succ, List.head?_cons, List.tail_cons,
        Option.isSome_some, id_eq, Bool.cond_true, upAux]
      exact lift_ok ..
    have hout : A' .out = [] := by simp [A', ho]
    cases hl : d.l with
    | none =>
      simp only [finish, hl] at first
      refine ⟨_, _, first.le (by omega), ?_⟩
      change _ = [match d.l with | none => d.var | some l' => result P t l' d.var d.stk]
      simp [frameL, hl, hout]
    | some l' =>
      simp only [finish, hl] at first
      obtain ⟨z, W, run, ans⟩ := ih l' d.var d.var A' d.stk (update_self ..) hout
      refine ⟨z, W, ((first.le le_rfl).trans run).mono (by omega), ?_⟩
      change _ = [match d.l with | none => d.var | some l' => result P t l' d.var d.stk]
      rwa [hl]

private def auxLoad (raw rev : List Bool) (n : ℕ) : Stacks Aux
  | .raw => raw
  | .rev => rev
  | .outer | .inner => cnt true n
  | _ => []

private def data (i : K) (w : List Bool) : Stacks K := update (fun _ => []) i w

private theorem scan (P : Prg K L) (entry : L) (init : Bool) (i : K)
    (w rev : List Bool) (n : ℕ) (u : Bool) (D : Stacks K) :
    Run (program P entry init i) (w.length + 1)
      ⟨some (.inl .scan), u, frame (auxLoad w rev n) D⟩
      ⟨some (.inl .restore), false, frame (auxLoad [] (w.reverse ++ rev) (n + w.length)) D⟩ := by
  induction w generalizing rev n u with
  | nil => simpa [program, go, TM2.stepAux, frameL, auxLoad] using
      (Run.single (M := program P entry init i) (l := .inl .scan) (v := u)
        (S := frame (auxLoad [] rev n) D) rfl)
  | cons b w ih =>
    have h : Run (program P entry init i) 1 ⟨some (.inl .scan), u, frame (auxLoad (b :: w) rev n) D⟩
        ⟨some (.inl .scan), b, frame (auxLoad w (b :: rev) (n + 1)) D⟩ := by
      apply Run.single
      simp only [program, go, TM2.stepAux, frameL, upAux, auxLoad, List.head?_cons,
        Option.isSome_some,
        id_eq, Bool.cond_true, List.tail_cons, Option.getD_some]
      congr 2
      funext j
      cases j <;> rfl
    simpa [List.reverse_cons, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      h.trans (ih (b :: rev) (n + 1) b)

private theorem restore (P : Prg K L) (entry : L) (init : Bool) (i : K)
    (w acc : List Bool) (n : ℕ) (u : Bool) :
    Run (program P entry init i) (w.length + 1)
      ⟨some (.inl .restore), u, frame (auxLoad [] w n) (data i acc)⟩
      ⟨some (.inl .main), false, frame (auxLoad [] [] n) (data i (w.reverse ++ acc))⟩ := by
  induction w generalizing acc u with
  | nil => simpa [program, go, TM2.stepAux, frameL, auxLoad] using
      (Run.single (M := program P entry init i) (l := .inl .restore) (v := u)
        (S := frame (auxLoad [] [] n) (data i acc)) rfl)
  | cons b w ih =>
    have h : Run (program P entry init i) 1
        ⟨some (.inl .restore), u, frame (auxLoad [] (b :: w) n) (data i acc)⟩
        ⟨some (.inl .restore), b, frame (auxLoad [] w n) (data i (b :: acc))⟩ := by
      apply Run.single
      simp only [program, go, TM2.stepAux, frameL, frameR, upAux, upData, auxLoad, List.head?_cons,
        Option.isSome_some, id_eq, Bool.cond_true, List.tail_cons, Option.getD_some,
        data, update_self, update_idem]
      congr 2
      funext j
      cases j <;> rfl
    simpa [List.reverse_cons, Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using
      h.trans (ih (b :: acc) b)

private def budget (n : ℕ) := (n + 1 + (n + 1) + (n * (2 * n + 3) + n + 2)) + (n ^ 2 + 1)

private theorem clocked_run (P : Prg K L) (entry : L) (init : Bool) (i : K) (w : List Bool) :
    ∃ z W, RunLe (program P entry init i) (budget w.length)
      ⟨some (.inl .scan), false, frame (auxLoad w [] 0) (data i [])⟩
      ⟨some (.inl .done), z, W⟩ ∧ W (.inl .out) = [result P (w.length ^ 2) entry init
        (data i w)] := by
  let n := w.length
  let S := frame (auxLoad [] [] n) (data i w)
  let A := update (auxLoad [] [] n) .fuel (cnt true (n ^ 2))
  have h₁ := scan P entry init i w [] 0 false (data i [])
  have h₂ := restore P entry init i w.reverse [] n false
  simp only [List.append_nil, Nat.zero_add] at h₁
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at h₂
  have h₃ := mul_run (M := program P entry init i)
    (head := .inl .main) (body := .inl .grow) (l₂ := .inl .reset) (rest := .inl .back)
    (next := .inr (entry, init)) (a := .inl .outer) (ad := .inl .saved) (b := .inl .inner)
    (c := .inl .fuel) (t := .inl .tmp) (ua := true) (uad := true) (ub := true) (uc := true)
    (ut := true) rfl rfl rfl rfl (by simp) n n 0 false S rfl rfl rfl rfl rfl
  simp only [Nat.add_zero, ← Nat.pow_two, S, upAux] at h₃
  obtain ⟨z, W, h₄, out⟩ := execute P entry init i (n ^ 2) entry init false A (data i w)
    (update_self ..) rfl
  exact ⟨z, W, (((h₁.trans h₂).trans h₃).le le_rfl).trans h₄, out⟩

private theorem cutoff_machine [Finite K] [Finite L] (P : Prg K L) (entry : L) (init : Bool)
    (i : K) : ∃ (k N C : ℕ) (m : MultiTapeTM k Bool (Fin N)), ∀ w : List Bool,
      m.Computes w [result P (w.length ^ 2) entry init (data i w)] ∧
      m.RunsInTime w (C * (budget w.length + 1) + ioCost w [result P
        (w.length ^ 2) entry init (data i w)]) := by
  classical
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin (Host K)
  let E : SEmb (fun _ : Host K => Bool) (fun _ : Fin k => Bool) :=
    ⟨e, e.injective, fun _ => .refl _⟩
  let P' : Prg (Fin k) (PC L) := fun l => mapS E id (program P entry init i l)
  have emb : Embeds E id (program P entry init i) P' := fun _ => Or.inl rfl
  obtain ⟨N, C, m, run⟩ := exists_finMachine P' (.inl .scan) false (e (.inl .raw)) (e (.inl .out))
  refine ⟨k, N, C, m, fun w => ?_⟩
  obtain ⟨z, W, hw, hwo⟩ := clocked_run P entry init i w
  have hj : Agree E (frame (auxLoad w [] 0) (data i [])) (loaded (e (.inl .raw)) w) := by
    intro j
    by_cases h : j = .inl .raw
    · subst j; simp [E, loaded, frameL, auxLoad]
    · have hn := e.injective.ne h
      cases j with
      | inl j => cases j <;> simp_all [E, loaded, frameL, auxLoad, update]
      | inr j => simp [E, loaded, hn, frameR, data, update]
  obtain ⟨W', hr, ha, -⟩ := runLe_embed id emb hw hj
  have final : Run P' 1 ⟨some (.inl .done), z, W'⟩ ⟨none, z, W'⟩ := Run.single rfl
  have out := ha (.inl .out)
  simp only [hwo, E, List.map_singleton, Equiv.refl_apply] at out
  obtain ⟨ht, hd⟩ := run w _ _ (hr.trans (final.le le_rfl)) rfl
  exact ⟨out ▸ hd, out ▸ ht⟩

private theorem cutoff_mem [Finite K] [Finite L] (P : Prg K L) (entry : L) (init : Bool)
    (i : K) : {w : List Bool | result P (w.length ^ 2) entry init (data i w) = true} ∈
      DTIME (fun n => n ^ 2) := by
  let pred := fun w : List Bool => result P (w.length ^ 2) entry init (data i w)
  obtain ⟨k, N, C, m, hm⟩ := cutoff_machine P entry init i
  have ht : TimeBoundedBy m (fun n => (9 * C + 2) * n ^ 2 + (12 * C + 8)) := by
    intro w
    apply (hm w).2.mono
    rw [ioCost_eq]
    simp only [List.length_cons, List.length_nil, budget]
    have h : w.length ≤ w.length ^ 2 + 1 := by cases w.length <;> nlinarith
    nlinarith [Nat.mul_le_mul_left C h]
  have hd : Decides m {w | pred w = true} := by
    intro w
    have e : _root_.Turing.MultiTapeTM.indicator {w | pred w = true} w = pred w := by
      unfold _root_.Turing.MultiTapeTM.indicator
      cases h : pred w <;> simp [h]
    rw [e]
    exact (hm w).1
  exact mem_DTIME_iff.mpr ⟨9 * C + 2, 12 * C + 8, k, Fin N, inferInstance, m,
    hd, ht, _, ht.spaceBoundedBy⟩

private def clockAnswer {K L : Type} [DecidableEq K] (P : Clock.Prg K L) (B : ℕ)
    (d : TM2.Cfg (fun _ : K => Bool) L Bool) : Bool :=
  d.l.elim d.var fun l => Clock.result P B l d.var d.stk

private theorem answer_of_run {K L : Type} [DecidableEq K] (P : Clock.Prg K L) (n B : ℕ)
    (c d : TM2.Cfg (fun _ : K => Bool) L Bool) (run : Run P n c d) (bound : n ≤
      B) (end_ : d.l = none) :
    clockAnswer P B c = d.var := by
  induction n generalizing B c with
  | zero =>
    have eq : c = d := Option.some.inj run
    simp [clockAnswer, eq, end_]
  | succ n ih =>
    cases B with
    | zero => omega
    | succ B =>
      obtain ⟨l, v, S⟩ := c
      unfold Run at run
      rw [iterate_succ_apply] at run
      cases l with
      | none =>
        change (flip bind (TM2.step P))^[n] none = some d at run
        rw [iter_none] at run
        contradiction
      | some l =>
        let next := TM2.stepAux (P l) v S
        change Run P n next d at run
        have ans := ih B next run (by omega)
        change (match next.l with
          | none => next.var
          | some q => Clock.result P B q next.var next.stk) = _
        cases e : next.l <;> simpa [clockAnswer, e] using ans

/-- The language obtained by clocking a binary stack program, with its native time bound and
its agreement with every run halting before the cutoff. -/
public structure ClockedLanguage {K L : Type} [DecidableEq K]
    (P : L → TM2.Stmt (fun _ : K => Bool) L Bool) (entry : L) (init : Bool) (i : K) where
  /-- The language accepted by the clocked program. -/
  language : Set (List Bool)
  /-- The compiled decider runs in quadratic time. -/
  quadratic : language ∈ DTIME (fun n => n ^ 2)
  /-- A run halting before the cutoff decides membership by its final bit. -/
  on_halt : ∀ w d, RunLe P (w.length ^ 2)
    ⟨some entry, init, update (fun _ => []) i w⟩ d → d.l = none → (w ∈ language ↔ d.var = true)

/-- Run the given program for at most the square of the input length, accepting only a timely
halt whose final bit is true. -/
public def compileClock [Finite K] [Finite L] (P : L → TM2.Stmt (fun _ : K => Bool) L Bool)
    (entry : L) (init : Bool) (i : K) : ClockedLanguage P entry init i where
  language := {w | result P (w.length ^ 2) entry init (data i w) = true}
  quadratic := cutoff_mem P entry init i
  on_halt w d h e := by
    obtain ⟨n, hn, hr⟩ := h
    have ans := answer_of_run P n _ _ _ hr hn e
    change result P (w.length ^ 2) entry init (data i w) = d.var at ans
    change result P (w.length ^ 2) entry init (data i w) = true ↔ _
    rw [ans]

end MetaMathlibExt.Complexity.KeyTheorems.TimeHierarchy.Clock
