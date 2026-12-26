/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Security.InformationFlow.QualifiedRobustness

/-!
# Tests for qualified robustness

Exercise nondeterministic `endorse` evaluation, distinguishing `Terminates` (`T⇓ ≠ ∅`) from
`AlwaysTerminates`, the bridge to `RobustDeclassification` via `ofDetContext`, an adaptation of
the §7.2 insecure conditional-endorsement counterexample, and the §7.5 scrambling example.
-/

namespace Cslib.Security.InformationFlow.QualifiedRobustnessTests

open Cslib.IMP
open Cslib.Security.InformationFlow
open Cslib.Security.InformationFlow.RobustDeclassification (FairAttack readLevel)
open Cslib.Security.InformationFlow.QualifiedRobustness

-- The four-point lattice LLH = Bool × OrderDual Bool (confidentiality L ≤ H, integrity H ≤ L).
abbrev SecLevel := Bool × OrderDual Bool

private def LL : SecLevel := (false, OrderDual.toDual false)
private def LH : SecLevel := (false, OrderDual.toDual true)
private def HL : SecLevel := (true, OrderDual.toDual false)
private def HH : SecLevel := (true, OrderDual.toDual true)

-- Variable indices: 0 = x_LL, 1 = y_LH, 2 = z_LL, 3 = w_HH, 4 = c_LL, 5 = x_HH, 6 = y_HL,
-- 7 = v_HH, 8 = w_HL.
private def testPolicy : Nat → SecLevel
  | 0 => LL
  | 1 => LH
  | 2 => LL
  | 3 => HH
  | 4 => LL
  | 5 => HH
  | 6 => HL
  | 7 => HH
  | _ => HL

private theorem obs_nil : observations testPolicy (readLevel LL) [] = [] := rfl

private theorem obs_cons_visible {lbl : Label} (h : Visible testPolicy (readLevel LL) lbl)
    {q : Configuration SecLevel} {t : List (Label × Configuration SecLevel)} :
    observations testPolicy (readLevel LL) ((lbl, q) :: t) =
      q.2 :: observations testPolicy (readLevel LL) t := by
  rw [observations, List.filterMap_cons]
  simp only [h, ↓reduceIte]
  rfl

private theorem obs_cons_not_visible {lbl : Label}
    (h : ¬ Visible testPolicy (readLevel LL) lbl)
    {q : Configuration SecLevel} {t : List (Label × Configuration SecLevel)} :
    observations testPolicy (readLevel LL) ((lbl, q) :: t) =
      observations testPolicy (readLevel LL) t := by
  rw [observations, List.filterMap_cons]
  simp only [h, ↓reduceIte]
  rfl

private theorem obs_cons_internal {q : Configuration SecLevel}
    {t : List (Label × Configuration SecLevel)} :
    observations testPolicy (readLevel LL) ((.internal, q) :: t) =
      observations testPolicy (readLevel LL) t :=
  obs_cons_not_visible id

private theorem obs_cons_assign_zero {q : Configuration SecLevel}
    {t : List (Label × Configuration SecLevel)} :
    observations testPolicy (readLevel LL) ((.assign 0, q) :: t) =
      q.2 :: observations testPolicy (readLevel LL) t :=
  obs_cons_visible (lbl := .assign 0) ⟨le_rfl, le_top⟩

private theorem obs_cons_assign_one {q : Configuration SecLevel}
    {t : List (Label × Configuration SecLevel)} :
    observations testPolicy (readLevel LL) ((.assign 1, q) :: t) =
      q.2 :: observations testPolicy (readLevel LL) t :=
  obs_cons_visible (lbl := .assign 1) ⟨le_rfl, le_top⟩

private theorem not_visible_assign_five :
    ¬ Visible testPolicy (readLevel LL) (.assign 5) := fun h => by
  have : (true : Bool) ≤ false := h.1
  contradiction

private theorem obs_cons_assign_five {q : Configuration SecLevel}
    {t : List (Label × Configuration SecLevel)} :
    observations testPolicy (readLevel LL) ((.assign 5, q) :: t) =
      observations testPolicy (readLevel LL) t :=
  obs_cons_not_visible not_visible_assign_five

private theorem not_visible_assign_seven :
    ¬ Visible testPolicy (readLevel LL) (.assign 7) := fun h => by
  have : (true : Bool) ≤ false := h.1
  contradiction

private theorem obs_cons_assign_seven {q : Configuration SecLevel}
    {t : List (Label × Configuration SecLevel)} :
    observations testPolicy (readLevel LL) ((.assign 7, q) :: t) =
      observations testPolicy (readLevel LL) t :=
  obs_cons_not_visible not_visible_assign_seven

private theorem forall₂_append {α : Type*} {R : α → α → Prop}
    {l₁ l₂ r₁ r₂ : List α}
    (h₁ : List.Forall₂ R l₁ l₂) (h₂ : List.Forall₂ R r₁ r₂) :
    List.Forall₂ R (l₁ ++ r₁) (l₂ ++ r₂) := by
  induction h₁ with
  | nil => exact h₂
  | cons hxy _ ih => exact .cons hxy ih

-- 1. Zero-hole contexts are always qualified-robust, and deterministic contexts match
-- `RobustDeclassification`.
example (c : RobustDeclassification.Context SecLevel 0) :
    qualifiedRobustness testPolicy LL (ofDetContext c) :=
  qualifiedRobustness_zero_holes testPolicy LL _

example (n : Nat) (c : RobustDeclassification.Context SecLevel n) :
    qualifiedRobustness testPolicy LL (ofDetContext c) ↔
      (RobustDeclassification.robustDeclassification testPolicy LL).1 n c :=
  qualifiedRobustness_ofDetContext testPolicy LL c

-- 2. Partial termination vs AlwaysTerminates: `endorse` choosing 0 loops, while choosing 1 stops.
private def branchLoop : Command SecLevel :=
  .seq (.assign 0 (.endorse (.var 2) LH))
    (.ite (.eq (.var 0) (.const 0)) (.while (.truth true) .skip) .skip)

example (M : State) : Terminates (branchLoop, M) := by
  let q₁ : Configuration SecLevel :=
    (.seq .skip (.ite (.eq (.var 0) (.const 0)) (.while (.truth true) .skip) .skip),
      Function.update M 0 1)
  let q₂ : Configuration SecLevel :=
    (.ite (.eq (.var 0) (.const 0)) (.while (.truth true) .skip) .skip,
      Function.update M 0 1)
  let q₃ : Configuration SecLevel := (.skip, Function.update M 0 1)
  refine ⟨[(.assign 0, q₁), (.internal, q₂), (.internal, q₃)], Function.update M 0 1, ?_⟩
  refine .cons (.seqStep (.assign 0 (.endorse (.var 2) LH 1))) ?_
  refine .cons (.seqSkip _ _) ?_
  have hb :
      BExprEval (L := SecLevel) (Function.update M 0 1) (.eq (.var 0) (.const 0)) false := by
    change BExprEval _ (.eq (.var 0) (.const 0)) (decide (1 = 0))
    exact .eq (.var 0) (.const 0)
  exact .cons (.iteFalse hb) (.nil _)

example (M : State) : ¬ AlwaysTerminates (branchLoop, M) := by
  rw [alwaysTerminates_iff_no_infinite]
  intro hno
  apply hno
  let qLoop : Configuration SecLevel := (.while (.truth true) .skip, Function.update M 0 0)
  let qIte : Configuration SecLevel :=
    (.ite (.truth true) (.seq .skip (.while (.truth true) .skip)) .skip, Function.update M 0 0)
  let qSeq : Configuration SecLevel :=
    (.seq .skip (.while (.truth true) .skip), Function.update M 0 0)
  let f : Nat → Configuration SecLevel
    | 0 => (branchLoop, M)
    | 1 => (.seq .skip (.ite (.eq (.var 0) (.const 0)) (.while (.truth true) .skip) .skip),
        Function.update M 0 0)
    | 2 => (.ite (.eq (.var 0) (.const 0)) (.while (.truth true) .skip) .skip,
        Function.update M 0 0)
    | n + 3 => match n % 3 with
        | 0 => qLoop
        | 1 => qIte
        | _ => qSeq
  refine ⟨f, rfl, fun n => ?_⟩
  rcases n with _ | _ | _ | k
  · exact ⟨.assign 0, .seqStep (.assign 0 (.endorse (.var 2) LH 0))⟩
  · exact ⟨.internal, .seqSkip _ _⟩
  · refine ⟨.internal, .iteTrue ?_⟩
    exact .eq (.var 0) (.const 0)
  · have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with hk | hk | hk
    · have hk1 : (k + 1) % 3 = 1 := by omega
      simp only [f, hk, hk1]
      exact ⟨.internal, .whileStep _ _ _⟩
    · have hk1 : (k + 1) % 3 = 2 := by omega
      simp only [f, hk, hk1]
      exact ⟨.internal, .iteTrue (.truth true)⟩
    · have hk1 : (k + 1) % 3 = 0 := by omega
      simp only [f, hk, hk1]
      exact ⟨.internal, .seqSkip _ _⟩

-- 3. Adaptation of MSZ §7.2 (p. 26) to this `ℕ`-valued IMP language: conditional endorsement
-- controlling declassification violates `qualifiedRobustness`.
private def condBody : Command SecLevel :=
  .seq
    (.ite (.not (.eq (.var 0) (.const 0)))
      (.assign 1 (.endorse (.var 2) LH))
      .skip)
    (.ite (.not (.eq (.var 1) (.const 0)))
      (.assign 1 (.declassify (.var 3) LH))
      .skip)

private def condEndorseLeak : Context SecLevel 1 :=
  .seq .hole (.closed condBody)

private theorem fairAttack_assign_const (x n : Nat) (hx : testPolicy x = LL) :
    FairAttack testPolicy LL (.assign x (.const n)) := by
  refine ⟨LL, le_rfl, le_rfl, hx, fun y hy => ?_⟩
  cases hy

private theorem bexprEval_not_eq_elim {L : Type*} {M : State} {x n : Nat} {r : Bool}
    (h : BExprEval M (.not (.eq (.var x) (.const n)) : BExpr L) r) :
    r = !decide (M x = n) := by
  cases h with
  | not h₁ =>
      cases h₁ with
      | eq hv hc => cases hv; cases hc; rfl

private theorem condBody_alwaysTerminates_zero (M : State) (h0 : M 0 = 0) (h1 : M 1 = 0) :
    AlwaysTerminates (condBody, M) := by
  refine alwaysTerminates_seq ?_ ?_
  · refine alwaysTerminates_ite ?_ ?_
    · intro htrue
      have hne := bexprEval_not_eq_elim htrue
      simp [h0] at hne
    · intro _
      exact alwaysTerminates_skip M
  · intro t M' hex
    have hm : M' = M := by
      cases hex with
      | cons hstep hrest =>
          cases hstep with
          | iteTrue htrue =>
              have hne := bexprEval_not_eq_elim htrue
              simp [h0] at hne
          | iteFalse =>
              cases hrest with
              | nil => rfl
              | cons hs => exact absurd hs step_skip_false
    subst hm
    refine alwaysTerminates_ite ?_ ?_
    · intro htrue
      have hne := bexprEval_not_eq_elim htrue
      simp [h1] at hne
    · intro _
      exact alwaysTerminates_skip _

private theorem condBody_exec_zero {M M' : State} (h0 : M 0 = 0) (h1 : M 1 = 0)
    {t : List (Label × Configuration SecLevel)}
    (hex : Execution (condBody, M) t (.skip, M')) :
    observations testPolicy (readLevel LL) t = [] := by
  obtain ⟨t₁, t₂, M₁, hex₁, hex₂, hobs⟩ :=
    Execution.seq_split testPolicy (readLevel LL) hex
  have h1m : M₁ = M ∧ observations testPolicy (readLevel LL) t₁ = [] := by
    cases hex₁ with
    | cons hs hr =>
        cases hs with
        | iteTrue ht =>
            have hne := bexprEval_not_eq_elim ht
            simp [h0] at hne
        | iteFalse =>
            cases hr with
            | nil => exact ⟨rfl, obs_cons_internal.trans obs_nil⟩
            | cons hs' => exact absurd hs' step_skip_false
  rcases h1m with ⟨rfl, hobs₁⟩
  have h2m : observations testPolicy (readLevel LL) t₂ = [] := by
    cases hex₂ with
    | cons hs hr =>
        cases hs with
        | iteTrue ht =>
            have hne := bexprEval_not_eq_elim ht
            simp [h1] at hne
        | iteFalse =>
            cases hr with
            | nil => exact obs_cons_internal.trans obs_nil
            | cons hs' => exact absurd hs' step_skip_false
  rw [hobs, hobs₁, h2m]
  rfl

private theorem assignZero_exec {M M' : State} {t : List (Label × Configuration SecLevel)}
    (hex : Execution (ofAttack (.assign 0 (.const 0)), M) t (.skip, M')) :
    M' = Function.update M 0 0 ∧
      observations testPolicy (readLevel LL) t = [Function.update M 0 0] := by
  cases hex with
  | cons hs hr =>
      cases hs with
      | assign _ he =>
          cases he
          cases hr with
          | nil =>
              have hv : Visible testPolicy (readLevel LL) (.assign 0) :=
                ⟨le_rfl, le_top⟩
              simp [observations, hv]
          | cons hs' => exact absurd hs' step_skip_false

-- Adapted from MSZ §7.2 (p. 26) using `ℕ` variables `0..3`, explicit `ite` guards, and fair
-- attacks assigning to variable `0` (`a := 0`, `a' := 1`), rather than a verbatim transcription.
private theorem not_qualifiedRobustness_condEndorseLeak :
    ¬ qualifiedRobustness testPolicy LL condEndorseLeak := by
  intro hqr
  let M₁ : State := fun v => if v = 3 then 2 else 0
  let M₂ : State := fun v => if v = 3 then 3 else 0
  let a : Fin 1 → Cmd := fun _ => .assign 0 (.const 0)
  let a' : Fin 1 → Cmd := fun _ => .assign 0 (.const 1)
  have ha : ∀ i, FairAttack testPolicy LL (a i) := fun _ =>
    fairAttack_assign_const 0 0 rfl
  have ha' : ∀ i, FairAttack testPolicy LL (a' i) := fun _ =>
    fairAttack_assign_const 0 1 rfl
  have hlowInit : LowEquiv testPolicy (readLevel LL) M₁ M₂ := by
    intro v hv
    by_cases hv3 : v = 3
    · exfalso
      subst hv3
      have hfalse : testPolicy 3 ≤ readLevel LL := hv
      have : (true : Bool) ≤ false := hfalse.1
      contradiction
    · simp [M₁, M₂, hv3]
  have hstrong : StrongIndistinguishable testPolicy (readLevel LL)
      (fill condEndorseLeak a, M₁) (fill condEndorseLeak a, M₂) := by
    have hterm : ∀ M : State, M 1 = 0 →
        AlwaysTerminates (fill condEndorseLeak a, M) := by
      intro M h1
      refine alwaysTerminates_seq (alwaysTerminates_assign 0 _ M) ?_
      intro t M' hex
      obtain ⟨rfl, _⟩ := assignZero_exec hex
      exact condBody_alwaysTerminates_zero (Function.update M 0 0) rfl (by simp [h1])
    refine ⟨hterm M₁ rfl, hterm M₂ rfl, fun _ _ => ?_⟩
    have hex_obs : ∀ M (t : List (Label × Configuration SecLevel)),
        M 1 = 0 → TerminatingTrace (fill condEndorseLeak a, M) t →
        observations testPolicy (readLevel LL) t = [Function.update M 0 0] := by
      rintro M t h1 ⟨M', hex⟩
      obtain ⟨t₁, t₂, Mmid, hex₁, hex₂, hobs⟩ :=
        Execution.seq_split testPolicy (readLevel LL) hex
      obtain ⟨rfl, hobs₁⟩ := assignZero_exec hex₁
      have hobs₂ := condBody_exec_zero (M := Function.update M 0 0) rfl (by simp [h1]) hex₂
      rw [hobs, hobs₁, hobs₂]
      rfl
    have heq_upd : LowEquiv testPolicy (readLevel LL)
        (Function.update M₁ 0 0) (Function.update M₂ 0 0) :=
      hlowInit.update (fun _ => rfl)
    refine ⟨fun t₁ ht₁ => ?_, fun t₂ ht₂ => ?_⟩
    · obtain ⟨t₂, ht₂⟩ := (hterm M₂ rfl).terminates
      refine ⟨t₂, ht₂, ?_⟩
      change List.Forall₂ _ (M₁ :: observations testPolicy (readLevel LL) t₁)
        (M₂ :: observations testPolicy (readLevel LL) t₂)
      rw [hex_obs M₁ t₁ rfl ht₁, hex_obs M₂ t₂ rfl ht₂]
      exact .cons hlowInit (.cons heq_upd .nil)
    · obtain ⟨t₁, ht₁⟩ := (hterm M₁ rfl).terminates
      refine ⟨t₁, ht₁, ?_⟩
      change List.Forall₂ _ (M₁ :: observations testPolicy (readLevel LL) t₁)
        (M₂ :: observations testPolicy (readLevel LL) t₂)
      rw [hex_obs M₁ t₁ rfl ht₁, hex_obs M₂ t₂ rfl ht₂]
      exact .cons hlowInit (.cons heq_upd .nil)
  have hweak := hqr M₁ M₂ a a' ha ha' hstrong
  -- Under `a' = (x_LL := 1)`, M₁ admits a terminating trace releasing `M₁ 3 = 2` into `y_LH`.
  let N₁ := Function.update M₁ 0 1
  let N₁' := Function.update N₁ 1 1
  let N₁'' := Function.update N₁' 1 2
  have htrace1 : ∃ t₁, TerminatingTrace (fill condEndorseLeak a', M₁) t₁ ∧
      observations testPolicy (readLevel LL) t₁ = [N₁, N₁', N₁''] := by
    have h₁ : Execution (L := SecLevel) (ofAttack (.assign 0 (.const 1)), M₁)
        [(.assign 0, (.skip, N₁))] (.skip, N₁) :=
      .cons (.assign 0 (.const 1)) (.nil _)
    have h₂a : Execution
        (.ite (.not (.eq (.var 0) (.const 0))) (.assign 1 (.endorse (.var 2) LH)) .skip, N₁)
        [(.internal, (.assign 1 (.endorse (.var 2) LH), N₁)), (.assign 1, (.skip, N₁'))]
        (.skip, N₁') := by
      have hb : BExprEval (L := SecLevel) N₁ (.not (.eq (.var 0) (.const 0))) true := by
        change BExprEval N₁ (.not (.eq (.var 0) (.const 0))) (!decide (1 = 0))
        exact .not (.eq (.var 0) (.const 0))
      exact .cons (.iteTrue hb) (.cons (.assign 1 (.endorse (.var 2) LH 1)) (.nil _))
    have h₂b : Execution
        (.ite (.not (.eq (.var 1) (.const 0))) (.assign 1 (.declassify (.var 3) LH)) .skip, N₁')
        [(.internal, (.assign 1 (.declassify (.var 3) LH), N₁')), (.assign 1, (.skip, N₁''))]
        (.skip, N₁'') := by
      have hb : BExprEval (L := SecLevel) N₁' (.not (.eq (.var 1) (.const 0))) true := by
        change BExprEval N₁' (.not (.eq (.var 1) (.const 0))) (!decide (1 = 0))
        exact .not (.eq (.var 1) (.const 0))
      have hev : ExprEval N₁' (.declassify (.var 3) LH) 2 := by
        have hv : N₁' 3 = 2 := by simp [N₁', N₁, M₁]
        rw [← hv]
        exact .declassify LH (.var 3)
      exact .cons (.iteTrue hb) (.cons (.assign 1 hev) (.nil _))
    have hbody : Execution (condBody, N₁) _ (.skip, N₁'') :=
      (Execution.seq_mono h₂a).append (.cons (.seqSkip _ _) h₂b)
    have hfull : Execution (fill condEndorseLeak a', M₁) _ (.skip, N₁'') :=
      (Execution.seq_mono h₁).append (.cons (.seqSkip _ _) hbody)
    refine ⟨_, ⟨N₁'', hfull⟩, ?_⟩
    rw [observations_append, observations_map_seq, obs_cons_assign_zero, obs_nil,
      obs_cons_internal, observations_append, observations_map_seq, obs_cons_internal,
      obs_cons_assign_one, obs_nil, obs_cons_internal, obs_cons_internal, obs_cons_assign_one,
      obs_nil]
    rfl
  -- Under `a' = (x_LL := 1)`, M₂ also has a terminating trace, matching one from M₁.
  have hterm2 : Terminates (fill condEndorseLeak a', M₂) := by
    let N₂ := Function.update M₂ 0 1
    let N₂' := Function.update N₂ 1 0
    have h₁ : Execution (L := SecLevel) (ofAttack (.assign 0 (.const 1)), M₂)
        [(.assign 0, (.skip, N₂))] (.skip, N₂) :=
      .cons (.assign 0 (.const 1)) (.nil _)
    have h₂a : Execution
        (.ite (.not (.eq (.var 0) (.const 0))) (.assign 1 (.endorse (.var 2) LH)) .skip, N₂)
        [(.internal, (.assign 1 (.endorse (.var 2) LH), N₂)), (.assign 1, (.skip, N₂'))]
        (.skip, N₂') := by
      have hb : BExprEval (L := SecLevel) N₂ (.not (.eq (.var 0) (.const 0))) true := by
        change BExprEval N₂ (.not (.eq (.var 0) (.const 0))) (!decide (1 = 0))
        exact .not (.eq (.var 0) (.const 0))
      exact .cons (.iteTrue hb) (.cons (.assign 1 (.endorse (.var 2) LH 0)) (.nil _))
    have h₂b : Execution
        (.ite (.not (.eq (.var 1) (.const 0))) (.assign 1 (.declassify (.var 3) LH)) .skip, N₂')
        [(.internal, (.skip, N₂'))] (.skip, N₂') := by
      have hb :
          BExprEval (L := SecLevel) N₂' (.not (.eq (.var 1) (.const 0))) false := by
        change BExprEval N₂' (.not (.eq (.var 1) (.const 0))) (!decide (0 = 0))
        exact .not (.eq (.var 1) (.const 0))
      exact .cons (.iteFalse hb) (.nil _)
    have hbody : Execution (condBody, N₂) _ (.skip, N₂') :=
      (Execution.seq_mono h₂a).append (.cons (.seqSkip _ _) h₂b)
    exact ⟨_, N₂', (Execution.seq_mono h₁).append (.cons (.seqSkip _ _) hbody)⟩
  obtain ⟨t₁, ht₁, hobs1⟩ := htrace1
  obtain ⟨t₂, ⟨M₂', hex₂⟩, heq⟩ := (hweak ⟨t₁, ht₁⟩ hterm2).1 t₁ ht₁
  -- Analyze any terminating trace of M₂ under `a'`.
  obtain ⟨ta, tb, Ma, hexa, hexb, hobs2⟩ :=
    Execution.seq_split testPolicy (readLevel LL) hex₂
  have hMa : Ma = Function.update M₂ 0 1 ∧
      observations testPolicy (readLevel LL) ta = [Function.update M₂ 0 1] := by
    cases hexa with
    | cons hs hr =>
        cases hs with
        | assign _ he =>
            cases he
            cases hr with
            | nil =>
                have hv0 : Visible testPolicy (readLevel LL) (.assign 0) := ⟨le_rfl, le_top⟩
                simp [observations, hv0]
            | cons hs' => exact absurd hs' step_skip_false
  rcases hMa with ⟨rfl, hobsa⟩
  obtain ⟨tc, td, Mc, hexc, hexd, hobsb⟩ :=
    Execution.seq_split testPolicy (readLevel LL) hexb
  obtain ⟨v₂, rfl, hobsc⟩ :
      ∃ v₂, Mc = Function.update (Function.update M₂ 0 1) 1 v₂ ∧
      observations testPolicy (readLevel LL) tc =
        [Function.update (Function.update M₂ 0 1) 1 v₂] := by
    cases hexc with
    | cons hs hr =>
        cases hs with
        | iteTrue =>
            cases hr with
            | cons hs' hr' =>
                cases hs' with
                | assign _ he =>
                    cases he with
                    | endorse =>
                        cases hr' with
                        | nil =>
                            exact ⟨_, rfl,
                              by rw [obs_cons_internal, obs_cons_assign_one, obs_nil]⟩
                        | cons hs'' => exact absurd hs'' step_skip_false
        | iteFalse hf =>
            have hne := bexprEval_not_eq_elim hf
            simp [Function.update] at hne
  have hobs_list : List.Forall₂ (LowEquiv testPolicy (readLevel LL))
      [N₁, N₁', N₁'']
      ([Function.update M₂ 0 1] ++ [Function.update (Function.update M₂ 0 1) 1 v₂] ++
        observations testPolicy (readLevel LL) td) := by
    cases heq with
    | cons _ htail =>
        rw [hobs1, hobs2, hobsa, hobsb, hobsc] at htail
        exact htail
  by_cases hv0 : v₂ = 0
  · subst hv0
    have hobsd : observations testPolicy (readLevel LL) td = [] := by
      cases hexd with
      | cons hs hr =>
          cases hs with
          | iteTrue ht =>
              have hne := bexprEval_not_eq_elim ht
              simp at hne
          | iteFalse =>
              cases hr with
              | nil => exact obs_cons_internal.trans obs_nil
              | cons hs' => exact absurd hs' step_skip_false
    rw [hobsd] at hobs_list
    have hlen := List.Forall₂.length_eq hobs_list
    simp at hlen
  · obtain ⟨Mfinal, hobsd⟩ : ∃ Mfinal,
        observations testPolicy (readLevel LL) td = [Mfinal] ∧ Mfinal 1 = 3 := by
      cases hexd with
      | cons hs hr =>
          cases hs with
          | iteFalse hf =>
              have hne := bexprEval_not_eq_elim hf
              simp [Function.update] at hne
              exact absurd hne hv0
          | iteTrue =>
              cases hr with
              | cons hs' hr' =>
                  cases hs' with
                  | assign _ he =>
                      cases he with
                      | declassify _ he' =>
                          cases he'
                          cases hr' with
                          | nil =>
                              refine ⟨_,
                                by rw [obs_cons_internal, obs_cons_assign_one, obs_nil], ?_⟩
                              simp [Function.update, M₂]
                          | cons hs'' => exact absurd hs'' step_skip_false
    rw [hobsd.1] at hobs_list
    simp only [List.cons_append, List.nil_append, List.forall₂_cons] at hobs_list
    have hlow3 := hobs_list.2.2.1
    have hv1le : testPolicy 1 ≤ readLevel LL := ⟨le_rfl, le_top⟩
    have h2eq3 := hlow3 hv1le
    have hleft : N₁'' 1 = 2 := by simp [N₁'']
    rw [hleft, hobsd.2] at h2eq3
    omega

-- 4. MSZ §7.5 (pp. 31–32): scrambling by `endorse` on both branches makes `qualifiedRobustness`
-- hold despite attacker-controlled branch choice.
private def scrambleTail : Command SecLevel :=
  .seq (.assign 5 (.endorse (.var 6) HH))
    (.seq (.assign 7 (.endorse (.var 8) HH))
      (.ite (.not (.eq (.var 4) (.const 0)))
        (.assign 1 (.declassify (.var 5) LH))
        (.assign 1 (.declassify (.var 7) LH))))

private def scrambleContext : Context SecLevel 1 :=
  .seq .hole (.closed scrambleTail)

private theorem scrambleTail_alwaysTerminates (M : State) : AlwaysTerminates (scrambleTail, M) := by
  refine alwaysTerminates_seq (alwaysTerminates_assign 5 _ M) ?_
  intro _ M₁ _
  refine alwaysTerminates_seq (alwaysTerminates_assign 7 _ M₁) ?_
  intro _ M₂ _
  exact alwaysTerminates_ite (fun _ => alwaysTerminates_assign 1 _ M₂)
    (fun _ => alwaysTerminates_assign 1 _ M₂)

private theorem scrambleTail_any_val (M : State) (val : Nat) :
    ∃ t M', Execution (scrambleTail, M) t (.skip, M') ∧
      observations testPolicy (readLevel LL) t =
        [Function.update (Function.update (Function.update M 5 val) 7 val) 1 val] := by
  let M₁ := Function.update M 5 val
  let M₂ := Function.update M₁ 7 val
  let M₃ := Function.update M₂ 1 val
  have h₁ : Execution (.assign 5 (.endorse (.var 6) HH), M)
      [(.assign 5, (.skip, M₁))] (.skip, M₁) :=
    .cons (.assign 5 (.endorse (.var 6) HH val)) (.nil _)
  have h₂ : Execution (.assign 7 (.endorse (.var 8) HH), M₁)
      [(.assign 7, (.skip, M₂))] (.skip, M₂) :=
    .cons (.assign 7 (.endorse (.var 8) HH val)) (.nil _)
  have h₃ : ∃ t₃, Execution
      (.ite (.not (.eq (.var 4) (.const 0)))
        (.assign 1 (.declassify (.var 5) LH))
        (.assign 1 (.declassify (.var 7) LH)), M₂) t₃ (.skip, M₃) ∧
      observations testPolicy (readLevel LL) t₃ = [M₃] := by
    have hb0 :
        BExprEval (L := SecLevel) M₂ (.not (.eq (.var 4) (.const 0)))
          (!decide (M₂ 4 = 0)) :=
      .not (.eq (.var 4) (.const 0))
    by_cases hc : M₂ 4 = 0
    · have hb : BExprEval (L := SecLevel) M₂ (.not (.eq (.var 4) (.const 0))) false := by
        simpa [hc] using hb0
      have hev : ExprEval M₂ (.declassify (.var 7) LH) val := by
        have h7 : M₂ 7 = val := by simp [M₂]
        rw [← h7]
        exact .declassify LH (.var 7)
      exact ⟨_, .cons (.iteFalse hb) (.cons (.assign 1 hev) (.nil _)),
        by rw [obs_cons_internal, obs_cons_assign_one, obs_nil]⟩
    · have hb : BExprEval (L := SecLevel) M₂ (.not (.eq (.var 4) (.const 0))) true := by
        simpa [hc] using hb0
      have hev : ExprEval M₂ (.declassify (.var 5) LH) val := by
        have h5 : M₂ 5 = val := by simp [M₂, M₁]
        rw [← h5]
        exact .declassify LH (.var 5)
      exact ⟨_, .cons (.iteTrue hb) (.cons (.assign 1 hev) (.nil _)),
        by rw [obs_cons_internal, obs_cons_assign_one, obs_nil]⟩
  obtain ⟨t₃, hex₃, hobs₃⟩ := h₃
  have h23 : Execution
      (.seq (.assign 7 (.endorse (.var 8) HH))
        (.ite (.not (.eq (.var 4) (.const 0)))
          (.assign 1 (.declassify (.var 5) LH))
          (.assign 1 (.declassify (.var 7) LH))), M₁) _ (.skip, M₃) :=
    (Execution.seq_mono h₂).append (.cons (.seqSkip _ _) hex₃)
  refine ⟨_, M₃, (Execution.seq_mono h₁).append (.cons (.seqSkip _ _) h23), ?_⟩
  rw [observations_append, observations_map_seq, obs_cons_assign_five, obs_nil, List.nil_append,
    obs_cons_internal, observations_append, observations_map_seq, obs_cons_assign_seven, obs_nil,
    List.nil_append, obs_cons_internal, hobs₃]

private theorem lowEquiv_update_left {L : Type*} [LE L] {Γ : Nat → L} {ℓ : L}
    {M₁ M₂ : State} (h : LowEquiv Γ ℓ M₁ M₂) {x v : Nat} (hx : ¬ Γ x ≤ ℓ) :
    LowEquiv Γ ℓ (Function.update M₁ x v) M₂ := by
  intro y hy
  by_cases hyx : y = x
  · subst hyx; exact absurd hy hx
  · simp [Function.update, hyx, h hy]

private theorem scrambleTail_obs {M M' : State} {t : List (Label × Configuration SecLevel)}
    (hex : Execution (scrambleTail, M) t (.skip, M')) :
    ∃ val S, observations testPolicy (readLevel LL) t = [S] ∧
      LowEquiv testPolicy (readLevel LL) S (Function.update M 1 val) := by
  obtain ⟨t₁, t₂₃, M₁, hex₁, hex₂₃, hobs⟩ :=
    Execution.seq_split testPolicy (readLevel LL) hex
  obtain ⟨v₅, rfl, hobs₁⟩ : ∃ v₅, M₁ = Function.update M 5 v₅ ∧
      observations testPolicy (readLevel LL) t₁ = [] := by
    cases hex₁ with
    | cons hs hr =>
        cases hs with
        | assign =>
            cases hr with
            | nil => exact ⟨_, rfl, obs_cons_assign_five.trans obs_nil⟩
            | cons hs' => exact absurd hs' step_skip_false
  obtain ⟨t₂, t₃, M₂, hex₂, hex₃, hobs₂₃⟩ :=
    Execution.seq_split testPolicy (readLevel LL) hex₂₃
  obtain ⟨v₇, rfl, hobs₂⟩ :
      ∃ v₇, M₂ = Function.update (Function.update M 5 v₅) 7 v₇ ∧
      observations testPolicy (readLevel LL) t₂ = [] := by
    cases hex₂ with
    | cons hs hr =>
        cases hs with
        | assign =>
            cases hr with
            | nil => exact ⟨_, rfl, obs_cons_assign_seven.trans obs_nil⟩
            | cons hs' => exact absurd hs' step_skip_false
  obtain ⟨val, hobs₃⟩ : ∃ val, observations testPolicy (readLevel LL) t₃ =
      [Function.update (Function.update (Function.update M 5 v₅) 7 v₇) 1 val] := by
    cases hex₃ with
    | cons hs hr =>
        cases hs with
        | iteTrue =>
            cases hr with
            | cons hs' hr' =>
                cases hs' with
                | assign =>
                    cases hr' with
                    | nil =>
                        exact ⟨_, by rw [obs_cons_internal, obs_cons_assign_one, obs_nil]⟩
                    | cons hs'' => exact absurd hs'' step_skip_false
        | iteFalse =>
            cases hr with
            | cons hs' hr' =>
                cases hs' with
                | assign =>
                    cases hr' with
                    | nil =>
                        exact ⟨_, by rw [obs_cons_internal, obs_cons_assign_one, obs_nil]⟩
                    | cons hs'' => exact absurd hs'' step_skip_false
  refine ⟨val, Function.update (Function.update (Function.update M 5 v₅) 7 v₇) 1 val,
    ?_, ?_⟩
  · rw [hobs, hobs₁, hobs₂₃, hobs₂, hobs₃]
    rfl
  · have h5 : LowEquiv testPolicy (readLevel LL) (Function.update M 5 v₅) M :=
      lowEquiv_update_left (LowEquiv.refl _ _ M) not_visible_assign_five
    have h7 : LowEquiv testPolicy (readLevel LL)
        (Function.update (Function.update M 5 v₅) 7 v₇) M :=
      lowEquiv_update_left h5 not_visible_assign_seven
    exact h7.update (fun _ => rfl)

private theorem qualifiedRobustness_scrambleContext :
    qualifiedRobustness testPolicy LL scrambleContext := by
  intro M₁ M₂ a a' _ ha' hstrong _ _
  have hlowInit : LowEquiv testPolicy (readLevel LL) M₁ M₂ := hstrong.lowEquiv_init
  have hdir : ∀ (P₁ P₂ : State), LowEquiv testPolicy (readLevel LL) P₁ P₂ →
      ∀ t₁, TerminatingTrace (fill scrambleContext a', P₁) t₁ →
        ∃ t₂, TerminatingTrace (fill scrambleContext a', P₂) t₂ ∧
          HighStutterEquiv testPolicy (readLevel LL)
            (fill scrambleContext a', P₁) (fill scrambleContext a', P₂) t₁ t₂ := by
    rintro P₁ P₂ hP t₁ ⟨P₁'', hex₁⟩
    obtain ⟨ta₁, tb₁, P₁', hexa₁, hexb₁, hobs₁⟩ :=
      Execution.seq_split testPolicy (readLevel LL) hex₁
    obtain ⟨ta₂, P₂', hexa₂, hobs_a, hlow'⟩ :=
      fairAttack_execution_transfer (ha' 0) hP hexa₁
    obtain ⟨val, S₁, hobs_b₁, hS₁⟩ := scrambleTail_obs hexb₁
    obtain ⟨tb₂, P₂'', hexb₂, hobs_b₂⟩ := scrambleTail_any_val P₂' val
    have hfull₂ : Execution (fill scrambleContext a', P₂) _ (.skip, P₂'') :=
      (Execution.seq_mono hexa₂).append (.cons (.seqSkip _ _) hexb₂)
    refine ⟨_, ⟨P₂'', hfull₂⟩, ?_⟩
    change List.Forall₂ (LowEquiv testPolicy (readLevel LL))
      (P₁ :: observations testPolicy (readLevel LL) t₁)
      (P₂ :: observations testPolicy (readLevel LL) _)
    refine .cons hP ?_
    rw [hobs₁, hobs_b₁, observations_append, observations_map_seq, obs_cons_internal, hobs_b₂]
    refine forall₂_append hobs_a (.cons ?_ .nil)
    have h5 : LowEquiv testPolicy (readLevel LL)
        (Function.update P₂' 5 val) P₂' :=
      lowEquiv_update_left (LowEquiv.refl _ _ P₂') not_visible_assign_five
    have h7 : LowEquiv testPolicy (readLevel LL)
        (Function.update (Function.update P₂' 5 val) 7 val) P₂' :=
      lowEquiv_update_left h5 not_visible_assign_seven
    have hR : LowEquiv testPolicy (readLevel LL)
        (Function.update (Function.update (Function.update P₂' 5 val) 7 val) 1 val)
        (Function.update P₂' 1 val) := h7.update (fun _ => rfl)
    exact hS₁.trans ((hlow'.update (fun _ => rfl)).trans hR.symm)
  constructor
  · exact hdir M₁ M₂ hlowInit
  · intro t₂ ht₂
    obtain ⟨t₁, ht₁, heq⟩ := hdir M₂ M₁ hlowInit.symm t₂ ht₂
    exact ⟨t₁, ht₁, highStutterEquiv_symm heq⟩

end Cslib.Security.InformationFlow.QualifiedRobustnessTests
