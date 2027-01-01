/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.RegProgNL.Init
public import CSLibExt.Computability.Complexity.RegProgNL.Read

/-!
# Correctness of the log-space interpreter

The interpreter `Cslib.Complexity.RegProgNL.nlMachine pr K` on an input `x` accepts exactly when the
main command of `pr`, started with every register empty, has a run within the bound
`B = K * (⌊log₂ (|x| + 1)⌋ + 1)` (`Exec`) ending with top bit `true` in the result register
(`Cslib.Complexity.RegProgNL.nlMachine_accepts_iff`), and every configuration it reaches keeps every
work
head within `B + ⌊log₂ (|x| + 1)⌋ + 3` cells of the origin
(`Cslib.Complexity.RegProgNL.nlMachine_inWin`).

The proof follows a run of the machine from one command boundary to the next. Soundness
(the private `nlMachine_sound`) turns a halting run from the start of a command into an
`Exec` derivation of that command and the rest of the run, by strong induction on the length of
the run; completeness (the private `nlMachine_complete`) turns an `Exec` derivation into a
run, by induction on the derivation.

## Main results

- `Cslib.Complexity.RegProgNL.nlMachine_accepts_iff`: accepting computation paths and runs of the
program.
- `Cslib.Complexity.RegProgNL.nlMachine_inWin`: every reachable configuration lies in the window.
-/

@[expose] public section

namespace Cslib.Complexity.RegProgNL

open _root_.Turing Function Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE Relation

noncomputable section

variable {R P : Type} [Fintype R] [DecidableEq R] [DecidableEq P] [Fintype P]
  {pr : Prog R NLOracle P} {K : ℕ} {x : List Bool}

/-! ### Runs from halted and stuck configurations -/

private theorem relatesInSteps_halted {N : ℕ} {a e : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R
    (SubCmd pr) K) x}
    (ha : a.Halted) (h : RelatesInSteps (nlMachine pr K).Step a e N) : e = a := by
  induction h with
  | refl => rfl
  | tail b c n _ hs ih =>
    subst ih
    exact (MultiTapeNTM.step_of_halt ha).1 hs

private theorem relatesInSteps_of_stuck {N : ℕ} {a e : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R
    (SubCmd pr) K) x}
    (hs : ∀ c', ¬ (nlMachine pr K).Step a c') (h : RelatesInSteps
        (nlMachine pr K).Step a e N) : e = a := by
  cases N with
  | zero => exact h.zero.symm
  | succ N =>
    obtain ⟨b, hb, -⟩ := h.succ'
    exact (hs b hb).elim

private theorem relatesInSteps_stuck {N : ℕ} {a e : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R
    (SubCmd pr) K) x}
    (hs : ∀ c', ¬ (nlMachine pr K).Step a c') (ha : ¬ a.Halted)
    (h : RelatesInSteps (nlMachine pr K).Step a e N) (he : e.Halted) : False := by
  rw [relatesInSteps_of_stuck hs h] at he
  exact ha he

variable {B w : ℕ} {Dl : List Bool}

private theorem bndCfg_not_halted (q : NLState R (SubCmd pr) K) (s : Regs R) (κ : List (SubCmd pr))
    (ip : Fin (x.length + 2)) : ¬ (bndCfg x B Dl q s κ ip).Halted := by
  simp [cfgOf]

section Bnd

variable (hw : B + 2 ≤ w) (hD : Dl.length + 1 ≤ w)

include hw hD

private theorem inWin_bndCfg {s : Regs R} {κ : List (SubCmd pr)} (hF : Fits B κ.length s)
    (q : NLState R (SubCmd pr) K)
    (ip : Fin (x.length + 2)) : InWin w (bndCfg x B Dl q s κ ip) :=
  inWin_cfgOf (stdHeads_bound (fun r' => by have := hF.2 r'; simp [regLens]; omega) hF.1
      (by omega) hw hD)

omit hw hD in
private theorem no_step_whl {s : Regs R} {κ : List (SubCmd pr)} {ip : Fin
    (x.length + 2)} {c : SubCmd pr}
    {r : R} {onF onT : Bool} {b : Cmd R NLOracle P} (hc : c.val = .whl r onF onT b)
    (hcond : loopOn onF onT (s r).head? = true) (hκ : B ≤ κ.length)
    (c' : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R (SubCmd pr) K) x) :
    ¬ (nlMachine pr K).Step (bndCfg x B Dl (.exec c) s κ ip) c' :=
  not_step_of_nlTrans_eq_nil (by simp [nlTrans, nlExecTrans, hc, reg_read, hcond,
      kapM_read_none hκ]) c'

private theorem ret_split {s : Regs R} {κ : List (SubCmd pr)} {ip : Fin
    (x.length + 2)} {c : SubCmd pr}
    {N : ℕ} {e : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R (SubCmd pr) K) x} (hF : ∀ r,
        (s r).length ≤ B)
    (hk : (c :: κ).length ≤ B)
    (h : RelatesInSteps (nlMachine pr K).Step (bndCfg x B Dl .ret s (c :: κ) ip) e N)
    (he : e.Halted) :
    ∃ N', N' < N ∧ RelatesInSteps (nlMachine pr K).Step (bndCfg x B Dl (.exec c) s κ ip) e N' := by
  obtain ⟨h1, h2⟩ := (step_ret_cons (w := w) hw hD hF c hk).split_halt h he
  exact ⟨N - 1, by omega, h2⟩

omit [Fintype R] hw hD in
private theorem fits_push {s : Regs R} {n : ℕ} {o : R} {l : List Bool} (hk : n ≤ B)
    (hF : ∀ r, (s r).length ≤ B) (ho : (s o).length + l.length ≤ B) :
    Fits B n (update s o (l ++ s o)) := by
  refine ⟨hk, fun r' => ?_⟩
  by_cases h : r' = o
  · subst h; simp; omega
  · rw [update_of_ne h]; exact hF r'

/-! ### Soundness -/

/-- **Soundness of the interpreter.** A run from the start of a command `c` to a halted
configuration passes through the end of `c` after a run of `c` within the bound. -/
private theorem nlMachine_sound :
    ∀ N (c : SubCmd pr) (s : Regs R) (κ : List (SubCmd pr)) (ip : Fin (x.length + 2))
      (e : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R (SubCmd pr) K) x), Fits B κ.length s →
      RelatesInSteps (nlMachine pr K).Step (bndCfg x B Dl (.exec c) s κ ip) e N → e.Halted →
      ∃ s' ip' N', N' < N ∧ Exec pr.body (nlRet x) B κ.length c.val s s' ∧
        RelatesInSteps (nlMachine pr K).Step (bndCfg x B Dl .ret s' κ ip') e N' := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro c s κ ip e hF h he
  have hF2 := hF.2
  have hk := hF.1
  have stuck : (∀ c', ¬ (nlMachine pr K).Step (bndCfg x B Dl (.exec c) s κ ip) c') → False :=
    fun hs => relatesInSteps_stuck hs (bndCfg_not_halted _ _ _ _) h he
  have hc := c.2
  rcases hcv : c.val with _ | ⟨r, b⟩ | r | ⟨c₁, c₂⟩ | ⟨r, cn, cf, ct⟩ | ⟨r, onF, onT, b⟩ | p |
    ⟨j, i, o⟩
  · obtain ⟨h1, h2⟩ := (step_skip hw hD hF2 hk c hcv).split_halt h he
    exact ⟨s, ip, N - 1, by omega, Exec.skip hF, h2⟩
  · by_cases hr : (s r).length < B
    · obtain ⟨h1, h2⟩ := (step_push hw hD hF2 hk c hcv hr).split_halt h he
      refine ⟨_, ip, N - 2, by omega, Exec.push ?_, h2⟩
      have := fits_push (l := [b]) hk hF2 (o := r) (by simp; omega)
      simpa using this
    · exact (stuck (no_step_push c hcv (by omega))).elim
  · obtain ⟨h1, h2⟩ := (step_pop hw hD hF2 hk c hcv).split_halt h he
    exact ⟨_, ip, N - 1, by omega, Exec.pop hF, h2⟩
  · by_cases hκ : κ.length < B
    · obtain ⟨h1, h2⟩ := (step_seq hw hD hF2 c hcv hκ).split_halt h he
      rw [hcv] at hc
      have hc₁ : c₁ ∈ allSubs pr := sub_mem pr hc (by simp [Cmd.subs, Cmd.mem_subs_self])
      have hc₂ : c₂ ∈ allSubs pr := sub_mem pr hc (by simp [Cmd.subs, Cmd.mem_subs_self])
      rw [toSubCmd_val pr hc₁, toSubCmd_val pr hc₂] at h2
      obtain ⟨s₂, ip₂, N₂, hN₂, hE₁, hR₂⟩ := ih (N - 2) (by omega) ⟨c₁, hc₁⟩ s
        (⟨c₂, hc₂⟩ :: κ) ip e ⟨by simp; omega, hF2⟩ h2 he
      have hF₂ := hE₁.fits_end
      obtain ⟨N₃, hN₃, hR₃⟩ := ret_split hw hD hF₂.2 hF₂.1 hR₂ he
      obtain ⟨s₃, ip₃, N₄, hN₄, hE₂, hR₄⟩ := ih N₃ (by omega) ⟨c₂, hc₂⟩ s₂ κ ip₂ e
        (hF₂.mono (by simp)) hR₃ he
      exact ⟨s₃, ip₃, N₄, by omega, Exec.seq hE₁ hE₂, hR₄⟩
    · exact (stuck (no_step_seq c hcv (by omega))).elim
  · rw [hcv] at hc
    have hb : pick cn cf ct (s r).head? ∈ allSubs pr := by
      cases (s r).head? with
      | none => exact sub_mem pr hc (by simp [Cmd.subs, pick, Cmd.mem_subs_self])
      | some b => cases b <;> exact sub_mem pr hc (by simp [Cmd.subs, pick, Cmd.mem_subs_self])
    obtain ⟨h1, h2⟩ := (step_ifh hw hD hF2 hk c hcv).split_halt h he
    rw [toSubCmd_val pr hb] at h2
    obtain ⟨s', ip', N', hN', hE, hR⟩ := ih (N - 1) (by omega) ⟨_, hb⟩ s κ ip e hF h2 he
    exact ⟨s', ip', N', by omega, Exec.ifh hE, hR⟩
  · by_cases hcond : loopOn onF onT (s r).head? = true
    · by_cases hκ : κ.length < B
      · obtain ⟨h1, h2⟩ := (step_whl_true hw hD hF2 c hcv hcond hκ).split_halt h he
        have hc' := hc
        rw [hcv] at hc'
        have hb : b ∈ allSubs pr := sub_mem pr hc' (by simp [Cmd.subs, Cmd.mem_subs_self])
        rw [toSubCmd_val pr hb] at h2
        obtain ⟨s₂, ip₂, N₂, hN₂, hE₁, hR₂⟩ := ih (N - 2) (by omega) ⟨b, hb⟩ s (c :: κ) ip e
          ⟨by simp; omega, hF2⟩ h2 he
        have hF₂ := hE₁.fits_end
        obtain ⟨N₃, hN₃, hR₃⟩ := ret_split hw hD hF₂.2 hF₂.1 hR₂ he
        obtain ⟨s₃, ip₃, N₄, hN₄, hE₂, hR₄⟩ := ih N₃ (by omega) c s₂ κ ip₂ e
          (hF₂.mono (by simp)) hR₃ he
        rw [hcv] at hE₂
        exact ⟨s₃, ip₃, N₄, by omega, Exec.whlT hcond hE₁ hE₂, hR₄⟩
      · exact (stuck (no_step_whl hcv hcond (by omega))).elim
    · have hf : loopOn onF onT (s r).head? = false := by simpa using hcond
      obtain ⟨h1, h2⟩ := (step_whl_false hw hD hF2 hk c hcv hf).split_halt h he
      exact ⟨s, ip, N - 1, by omega, Exec.whlF hf hF, h2⟩
  · obtain ⟨h1, h2⟩ := (step_proc hw hD hF2 hk c hcv).split_halt h he
    rw [toSubCmd_val pr (body_mem pr p)] at h2
    obtain ⟨s', ip', N', hN', hE, hR⟩ := ih (N - 1) (by omega) ⟨_, body_mem pr p⟩ s κ ip e hF
      h2 he
    exact ⟨s', ip', N', by omega, Exec.proc hE, hR⟩
  · cases j with
    | guess =>
      by_cases ho : (s o).length < B
      · cases N with
        | zero => exact absurd (h.zero ▸ he) (bndCfg_not_halted _ _ _ _)
        | succ N =>
          obtain ⟨c', hs, hr⟩ := h.succ'
          obtain ⟨b, rfl⟩ := (step_guess c hcv ho c').1 hs
          obtain ⟨h1, h2⟩ := (step_pushB_none hw hD hF2 hk o b ho).split_halt hr he
          refine ⟨_, ip, N - 1, by omega, Exec.call (out := [b]) (by simp [nlRet]) ?_, h2⟩
          exact fits_push hk hF2 (by simp; omega)
      · exact (stuck (no_step_guess c hcv (by omega))).elim
    | read =>
      by_cases ho : (s o).length + 2 ≤ B
      · obtain ⟨m, ip', hdp⟩ := step_read hw hD hF2 hk i o ip c hcv ho
        obtain ⟨h1, h2⟩ := hdp.split_halt h he
        have hm : m ≠ 0 := by
          rintro rfl
          have := congrArg Cfg.state hdp.eq_of_zero
          simp [cfgOf] at this
        have hE : Exec pr.body (nlRet x) B κ.length (.call .read i o) s
            (update s o (symBits (inputTapeAt x (addrVal (s i))) ++ s o)) := by
          have := Exec.call (body := pr.body) (Ret := nlRet x) (B := B) (n := κ.length)
            (j := NLOracle.read) (i := i) (o := o) (s := s)
            (out := (symBits (inputTapeAt x (addrVal (s i)))).reverse) rfl
            (by rw [List.reverse_reverse]; exact fits_push hk hF2 (by rw [symBits_eq]; simp; omega))
          rwa [List.reverse_reverse] at this
        exact ⟨_, ip', N - m, by omega, hE, h2⟩
      · obtain ⟨m, e', hdp, -, hne, hst⟩ := read_stuck hw hD hF2 hk i o ip c hcv (by omega)
        obtain ⟨h1, h2⟩ := hdp.split_halt h he
        exact (relatesInSteps_stuck hst hne h2 he).elim

/-! ### Completeness -/

/-- **Completeness of the interpreter.** A run of a command within the bound is a run of the
machine from the start of the command to its end. -/
private theorem nlMachine_complete {n : ℕ} {c : Cmd R NLOracle P} {s s' : Regs R}
    (h : Exec pr.body (nlRet x) B n c s s') :
    ∀ (hc : c ∈ allSubs pr) (κ : List (SubCmd pr)), κ.length = n → ∀ ip : Fin (x.length + 2),
      ∃ N ip', RelatesInSteps (nlMachine pr K).Step (bndCfg x B Dl (.exec ⟨c, hc⟩) s κ ip)
        (bndCfg x B Dl .ret s' κ ip') N := by
  induction h with
  | @skip n s hF =>
    intro hc κ hκ ip
    subst hκ
    exact ⟨_, ip, (step_skip hw hD hF.2 hF.1 ⟨_, hc⟩ rfl).relatesInSteps⟩
  | @push n s r b hF =>
    intro hc κ hκ ip
    subst hκ
    have hF0 := (Exec.push (body := pr.body) (Ret := nlRet x) hF).fits_start
    have hr : (s r).length < B := by have := hF.2 r; simp at this; omega
    exact ⟨_, ip, (step_push hw hD hF0.2 hF0.1 ⟨_, hc⟩ rfl hr).relatesInSteps⟩
  | @pop n s r hF =>
    intro hc κ hκ ip
    subst hκ
    exact ⟨_, ip, (step_pop hw hD hF.2 hF.1 ⟨_, hc⟩ rfl).relatesInSteps⟩
  | @seq n s₁ s₂ s₃ c d h₁ h₂ ih₁ ih₂ =>
    intro hc κ hκ ip
    subst hκ
    have hc₁ : c ∈ allSubs pr := sub_mem pr hc (by simp [Cmd.subs, Cmd.mem_subs_self])
    have hd : d ∈ allSubs pr := sub_mem pr hc (by simp [Cmd.subs, Cmd.mem_subs_self])
    have hF₁ := h₁.fits_start
    have hs := step_seq (pr := pr) (K := K) (x := x) (ip := ip) (κ := κ) hw hD hF₁.2
      ⟨_, hc⟩ rfl (by have := hF₁.1; omega)
    rw [toSubCmd_val pr hc₁, toSubCmd_val pr hd] at hs
    obtain ⟨N₁, ip₁, r₁⟩ := ih₁ hc₁ (⟨d, hd⟩ :: κ) rfl ip
    have hF₂ := h₁.fits_end
    have hret := step_ret_cons (pr := pr) (K := K) (x := x) (ip := ip₁) hw hD hF₂.2 ⟨d, hd⟩ hF₂.1
    obtain ⟨N₂, ip₂, r₂⟩ := ih₂ hd κ rfl ip₁
    exact ⟨_, ip₂, hs.relatesInSteps.trans (r₁.trans (hret.relatesInSteps.trans r₂))⟩
  | @ifh n s s' r cn cf ct h ih =>
    intro hc κ hκ ip
    subst hκ
    have hb : pick cn cf ct (s r).head? ∈ allSubs pr := by
      cases (s r).head? with
      | none => exact sub_mem pr hc (by simp [Cmd.subs, pick, Cmd.mem_subs_self])
      | some b => cases b <;> exact sub_mem pr hc (by simp [Cmd.subs, pick, Cmd.mem_subs_self])
    have hF := h.fits_start
    have hs := step_ifh (pr := pr) (K := K) (x := x) (ip := ip) hw hD hF.2 hF.1 ⟨_, hc⟩ rfl
    rw [toSubCmd_val pr hb] at hs
    obtain ⟨N₁, ip₁, r₁⟩ := ih hb κ rfl ip
    exact ⟨_, ip₁, hs.relatesInSteps.trans r₁⟩
  | @whlT n s₁ s₂ s₃ r onF onT c hcond h₁ h₂ ih₁ ih₂ =>
    intro hc κ hκ ip
    subst hκ
    have hcb : c ∈ allSubs pr := sub_mem pr hc (by simp [Cmd.subs, Cmd.mem_subs_self])
    have hF₁ := h₁.fits_start
    have hs := step_whl_true (pr := pr) (K := K) (x := x) (ip := ip) (κ := κ) hw hD hF₁.2
      ⟨_, hc⟩ rfl hcond (by have := hF₁.1; omega)
    rw [toSubCmd_val pr hcb] at hs
    obtain ⟨N₁, ip₁, r₁⟩ := ih₁ hcb (⟨_, hc⟩ :: κ) rfl ip
    have hF₂ := h₁.fits_end
    have hret := step_ret_cons (pr := pr) (K := K) (x := x) (ip := ip₁) hw hD hF₂.2 ⟨_, hc⟩ hF₂.1
    obtain ⟨N₂, ip₂, r₂⟩ := ih₂ hc κ rfl ip₁
    exact ⟨_, ip₂, hs.relatesInSteps.trans (r₁.trans (hret.relatesInSteps.trans r₂))⟩
  | @whlF n s r onF onT c hcond hF =>
    intro hc κ hκ ip
    subst hκ
    exact ⟨_, ip, (step_whl_false hw hD hF.2 hF.1 ⟨_, hc⟩ rfl hcond).relatesInSteps⟩
  | @proc n s s' p h ih =>
    intro hc κ hκ ip
    subst hκ
    have hF := h.fits_start
    have hs := step_proc (pr := pr) (K := K) (x := x) (ip := ip) hw hD hF.2 hF.1 ⟨_, hc⟩ rfl
    rw [toSubCmd_val pr (body_mem pr p)] at hs
    obtain ⟨N₁, ip₁, r₁⟩ := ih (body_mem pr p) κ rfl ip
    exact ⟨_, ip₁, hs.relatesInSteps.trans r₁⟩
  | @call n s j i o out hret hF =>
    intro hc κ hκ ip
    subst hκ
    have hF0 := (Exec.call (body := pr.body) (Ret := nlRet x) (i := i) hret hF).fits_start
    cases j with
    | guess =>
      obtain ⟨b, rfl⟩ : ∃ b, out = [b] := by
        simp only [nlRet] at hret
        match out, hret with
        | [b], _ => exact ⟨b, rfl⟩
      have ho : (s o).length < B := by have := hF.2 o; simp at this; omega
      have hs := (step_guess (pr := pr) (K := K) (x := x) (ip := ip) (B := B) (Dl := Dl) (s := s)
          (κ := κ)
        ⟨_, hc⟩ rfl ho _).2 ⟨b, rfl⟩
      have hp := step_pushB_none (pr := pr) (K := K) (x := x) (ip := ip) (κ := κ) hw hD hF0.2
        hF0.1 o b ho
      exact ⟨_, ip, (RelatesInSteps.single hs).trans hp.relatesInSteps⟩
    | read =>
      simp only [nlRet] at hret
      subst hret
      have ho : (s o).length + 2 ≤ B := by
        have := hF.2 o; rw [symBits_eq] at this; simp at this; omega
      obtain ⟨m, ip', hdp⟩ := step_read (pr := pr) (K := K) (x := x) (κ := κ) hw hD hF0.2 hF0.1 i o
        ip ⟨_, hc⟩ rfl ho
      rw [List.reverse_reverse]
      exact ⟨_, ip', hdp.relatesInSteps⟩

/-! ### Windows -/

/-- **Command boundaries.** -/
def IsBndCfg (B : ℕ) (Dl : List Bool) (a : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R
    (SubCmd pr) K) x) : Prop :=
  ∃ (s : Regs R) (κ : List (SubCmd pr)) (ip : Fin (x.length + 2)), Fits B κ.length s ∧
    (a = bndCfg x B Dl .ret s κ ip ∨ ∃ c, a = bndCfg x B Dl (.exec c) s κ ip)

/-- **Runs from command boundaries stay in the window.** -/
private theorem inWin_of_bndCfg :
    ∀ N (a e : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R (SubCmd pr) K) x), IsBndCfg B Dl a →
      RelatesInSteps (nlMachine pr K).Step a e N → InWin w e := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro a e ⟨s, κ, ip, hF, ha⟩ h
  have hF2 := hF.2
  have hk := hF.1
  -- a deterministic stretch to another boundary
  have next : ∀ m (b : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R (SubCmd pr) K) x),
      0 < m → IsBndCfg B Dl b →
      DetRun pr K w m a b → InWin w e := by
    intro m b hm hb hdp
    rcases hdp.split h with ⟨-, hwe, -⟩ | ⟨h1, h2⟩
    · exact hwe
    · exact ih (N - m) (by omega) b e hb h2
  have stuckW : (∀ c', ¬ (nlMachine pr K).Step a c') → InWin w e := by
    intro hs
    rw [relatesInSteps_of_stuck hs h]
    rcases ha with rfl | ⟨c, rfl⟩ <;> exact inWin_bndCfg hw hD hF _ _
  rcases ha with rfl | ⟨c, rfl⟩
  · cases κ with
    | nil =>
      rcases (step_ret_nil (pr := pr) (K := K) (x := x) (ip := ip) hw hD hF2).split h with
        ⟨-, hwe, -⟩ | ⟨h1, h2⟩
      · exact hwe
      · rw [relatesInSteps_halted (by simp [cfgOf]) h2]
        exact inWin_cfgOf (stdHeads_bound (fun r' => by have := hF2 r'; simp [regLens]; omega)
            (by simp)
          (by omega) hw hD)
    | cons c κ =>
      exact next 1 _ (by omega) ⟨s, κ, ip, hF.mono (by simp), .inr ⟨c, rfl⟩⟩
        (step_ret_cons hw hD hF2 c hk)
  · have hc := c.2
    rcases hcv : c.val with _ | ⟨r, b⟩ | r | ⟨c₁, c₂⟩ | ⟨r, cn, cf, ct⟩ | ⟨r, onF, onT, b⟩ | p |
      ⟨j, i, o⟩
    · exact next 1 _ (by omega) ⟨s, κ, ip, hF, .inl rfl⟩ (step_skip hw hD hF2 hk c hcv)
    · by_cases hr : (s r).length < B
      · refine next 2 _ (by omega) ⟨_, κ, ip, ?_, .inl rfl⟩ (step_push hw hD hF2 hk c hcv hr)
        simpa using fits_push (l := [b]) hk hF2 (o := r) (by simp; omega)
      · exact stuckW (no_step_push c hcv (by omega))
    · refine next 1 _ (by omega) ⟨_, κ, ip, ⟨hk, fun r' => ?_⟩, .inl rfl⟩
        (step_pop hw hD hF2 hk c hcv)
      by_cases h' : r' = r
      · subst h'; simp; have := hF2 r'; omega
      · rw [update_of_ne h']; exact hF2 r'
    · by_cases hκ : κ.length < B
      · exact next 2 _ (by omega) ⟨s, _, ip, ⟨by simp; omega, hF2⟩, .inr ⟨_, rfl⟩⟩
          (step_seq hw hD hF2 c hcv hκ)
      · exact stuckW (no_step_seq c hcv (by omega))
    · exact next 1 _ (by omega) ⟨s, κ, ip, hF, .inr ⟨_, rfl⟩⟩ (step_ifh hw hD hF2 hk c hcv)
    · by_cases hcond : loopOn onF onT (s r).head? = true
      · by_cases hκ : κ.length < B
        · exact next 2 _ (by omega) ⟨s, _, ip, ⟨by simp; omega, hF2⟩, .inr ⟨_, rfl⟩⟩
            (step_whl_true hw hD hF2 c hcv hcond hκ)
        · exact stuckW (no_step_whl hcv hcond (by omega))
      · exact next 1 _ (by omega) ⟨s, κ, ip, hF, .inl rfl⟩
          (step_whl_false hw hD hF2 hk c hcv (by simpa using hcond))
    · exact next 1 _ (by omega) ⟨s, κ, ip, hF, .inr ⟨_, rfl⟩⟩ (step_proc hw hD hF2 hk c hcv)
    · cases j with
      | guess =>
        by_cases ho : (s o).length < B
        · cases N with
          | zero =>
            rw [← h.zero]
            exact inWin_bndCfg hw hD hF _ _
          | succ N =>
            obtain ⟨c', hs, hr⟩ := h.succ'
            obtain ⟨b, rfl⟩ := (step_guess c hcv ho c').1 hs
            rcases (step_pushB_none hw hD hF2 hk o b ho).split hr with ⟨-, hwe, -⟩ | ⟨h1, h2⟩
            · exact hwe
            · exact ih (N - 1) (by omega) _ e
                ⟨_, κ, ip, fits_push hk hF2 (l := [b]) (by simp; omega), .inl rfl⟩ h2
        · exact stuckW (no_step_guess c hcv (by omega))
      | read =>
        by_cases ho : (s o).length + 2 ≤ B
        · obtain ⟨m, ip', hdp⟩ := step_read hw hD hF2 hk i o ip c hcv ho
          have hm : m ≠ 0 := by
            rintro rfl
            have := congrArg Cfg.state hdp.eq_of_zero
            simp [cfgOf] at this
          exact next m _ (by omega)
            ⟨_, κ, ip', fits_push hk hF2 (by rw [symBits_eq]; simp; omega), .inl rfl⟩ hdp
        · obtain ⟨m, e', hdp, hwe', -, hst⟩ := read_stuck hw hD hF2 hk i o ip c hcv (by omega)
          rcases hdp.split h with ⟨-, hwe, -⟩ | ⟨h1, h2⟩
          · exact hwe
          · rw [relatesInSteps_of_stuck hst h2]
            exact hwe'

omit hw hD in
private theorem init_eq_bnd (ip : Fin (x.length + 2)) :
    cfgOf x (some (.exec (toSubCmd pr pr.main))) ip (initTapes B Dl)
      (initHeads 1 ((Dl.length + 1 : ℕ) : ℤ)) [] =
      bndCfg x B Dl (K := K) (.exec (toSubCmd pr pr.main)) (fun _ => []) [] ip := by
  have hL : (initTapes B Dl : NLTape R (SubCmd pr) → List Bool) = stdTapes B Dl
      (fun _ => []) [] [] := by
    funext T; cases T <;> simp [initTapes, stdTapes]
  have hH : (initHeads 1 ((Dl.length + 1 : ℕ) : ℤ) : NLTape R (SubCmd pr) → ℤ) =
      stdHeads Dl (regLens (fun _ => [])) ([] : List (SubCmd pr)).length 0 := by
    funext T; cases T <;> simp [initHeads, stdHeads, regLens]
  rw [hL, hH]

end Bnd

/-! ### The interpreter on an input -/

/-- **Every reachable configuration lies in the window.** Every configuration the interpreter
reaches from its initial configuration on `x` has every work head within
`K * (⌊log₂ (|x| + 1)⌋ + 1) + ⌊log₂ (|x| + 1)⌋ + 3` cells of the origin. -/
theorem nlMachine_inWin (x : List Bool) :
    ∀ N (e : Cfg (nlTapes R (SubCmd pr)) Bool (NLState R (SubCmd pr) K) x),
      RelatesInSteps (nlMachine pr K).Step ((nlMachine pr K).initCfg x) e N →
      InWin (K * (Nat.log 2 (x.length + 1) + 1) + Nat.log 2 (x.length + 1) + 3) e := by
  intro N e h
  have hD := length_bits (show x.length + 1 ≠ 0 by omega)
  obtain ⟨m₀, h0⟩ := init_phase (pr := pr) (K := K) (x := x)
    (s := K * (Nat.log 2 (x.length + 1) + 1) + Nat.log 2 (x.length + 1) + 3) le_rfl
  rw [init_eq_bnd] at h0
  rcases h0.split h with ⟨-, hwe, -⟩ | ⟨-, h2⟩
  · exact hwe
  · exact inWin_of_bndCfg (by omega) (by omega) _ _ e
      ⟨fun _ => [], [], _, ⟨Nat.zero_le _, fun r => by simp⟩, .inr ⟨_, rfl⟩⟩ h2

/-- **Acceptance of the interpreter.** The interpreter has an accepting computation path on `x`
exactly when the main command of `pr`, started with every register empty, has a run within the
bound `K * (⌊log₂ (|x| + 1)⌋ + 1)` ending with top bit `true` in the result register. -/
theorem nlMachine_accepts_iff (x : List Bool) :
    (∃ p : (nlMachine pr K).ComputationPath x, p.last.Halted ∧ p.last.output = [true]) ↔
      ∃ s', Exec pr.body (nlRet x) (K * (Nat.log 2 (x.length + 1) + 1)) 0 pr.main
        (fun _ => []) s' ∧ (s' pr.res).head? = some true := by
  have hD := length_bits (show x.length + 1 ≠ 0 by omega)
  have hw : K * (Nat.log 2 (x.length + 1) + 1) + 2 ≤
      K * (Nat.log 2 (x.length + 1) + 1) + Nat.log 2 (x.length + 1) + 3 := by omega
  have hDw : (Nat.bits (x.length + 1)).length + 1 ≤
      K * (Nat.log 2 (x.length + 1) + 1) + Nat.log 2 (x.length + 1) + 3 := by omega
  obtain ⟨m₀, h0⟩ := init_phase (pr := pr) (K := K) (x := x)
    (s := K * (Nat.log 2 (x.length + 1) + 1) + Nat.log 2 (x.length + 1) + 3) le_rfl
  rw [init_eq_bnd, toSubCmd_val pr (main_mem pr)] at h0
  have hF0 : Fits (K * (Nat.log 2 (x.length + 1) + 1)) ([] : List (SubCmd pr)).length
      (fun _ : R => ([] : List Bool)) := ⟨Nat.zero_le _, fun r => by simp⟩
  constructor
  · rintro ⟨p, hh, ho⟩
    have hr : RelatesInSteps (nlMachine pr K).Step
        ((nlMachine pr K).initCfg x) p.last p.length := by
      have := relatesInSteps_get p.toRunPath p.length (by omega)
      rw [p.head_eq] at this
      exact this
    obtain ⟨-, h1⟩ := h0.split_halt hr hh
    obtain ⟨s', ip', N', -, hE, hR⟩ := nlMachine_sound hw hDw _ _ _ _ _ _ hF0 h1 hh
    obtain ⟨-, h2⟩ := (step_ret_nil hw hDw hE.fits_end.2).split_halt hR hh
    have hl := relatesInSteps_halted (by simp [cfgOf]) h2
    rw [hl] at ho
    refine ⟨s', hE, ?_⟩
    simpa [cfgOf] using ho
  · rintro ⟨s', hE, hres⟩
    obtain ⟨N, ip', hr⟩ := nlMachine_complete (K := K) hw hDw hE (main_mem pr) [] rfl
      ⟨x.length + 1, by omega⟩
    have hfin := step_ret_nil (pr := pr) (K := K) (ip := ip') hw hDw hE.fits_end.2
    obtain ⟨p, hp, hl⟩ := exists_runPath_of_relatesInSteps (h0.relatesInSteps.trans
        (hr.trans hfin.relatesInSteps))
    refine ⟨⟨p, hp⟩, ?_, ?_⟩
    · change p.last.Halted
      rw [hl]
      simp [cfgOf]
    · change p.last.output = [true]
      rw [hl]
      simp [cfgOf, hres]

end

end Cslib.Complexity.RegProgNL
