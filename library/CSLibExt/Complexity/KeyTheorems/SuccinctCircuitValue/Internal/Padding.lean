/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Computability.Complexity.CookLevin.Hardness
import CSLibExt.Computability.Machines.Turing.MultiTape.BinaryStackCompiler
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.ExtendTapes
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.InputFromTape
import Cslib.Computability.Machines.Turing.MultiTape.Plumbing.Sequential

/-!
# Exponential time by padding

A problem is in `EXP` if it is decided in polynomial time on words that are padded to exponential
length (`mem_EXP_of_padded`).
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete.Internal

open Cslib.Complexity.Classes Function
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory Turing Turing.MultiTapeTM

/-! ### A machine that writes a padded word -/

/-- The states of the machine that writes a padded word on its first tape: it copies the input
(`copy` and `bit`), counts on its second tape in binary (`back` moves to the lowest digit and
`carry` adds one) while each step appends a symbol to the first tape, and moves the heads to the
start (`fin`). -/
private inductive PadState
  | copy | bit | back | carry | fin
  deriving DecidableEq

private instance : Fintype PadState :=
  ⟨{.copy, .bit, .back, .carry, .fin}, fun q => by cases q <;> simp⟩

/-- The action that writes `v` on the first tape and moves its head by `d`, writes `w` on the second
tape, moves its head and the head of the input by `m`, and goes to the state `q`. -/
private def move (v : Option (Option Bool)) (d : SignType) (w : Option (Option Bool))
    (m : SignType) (q : Option PadState) : Action 2 Bool PadState :=
  ⟨m, ![(v, d), (w, m)], none, q⟩

/-- The transitions of the machine that writes a padded word. -/
private def padTr (q : PadState) (a : Option Bool) (s : Fin 2 → Option Bool) :
    Action 2 Bool PadState :=
  match q, a with
  | .copy, some _ => move (some (some true)) 1 none 0 (some .bit)
  | .copy, none => move (some (some false)) 1 none (-1) (some .back)
  | .bit, a => move (some a) 1 none 1 (some .copy)
  | .back, some _ => move (some (some false)) 1 none (-1) (some .back)
  | .back, none => move (some (some false)) 1 (some (some true)) 1 (some .carry)
  | .carry, some _ =>
    if s 1 = none then move (some (some false)) 1 (some (some true)) (-1) (some .back)
    else move (some (some false)) 1 (some none) 1 (some .carry)
  | .carry, none => move none (-1) none (-1) (some .fin)
  | .fin, some _ => move none (-1) none (-1) (some .fin)
  | .fin, none => if s 0 = none then move none 1 none 1 none else move none (-1) none 0 (some .fin)

/-- The machine that writes a padded word. -/
private def padTM : MultiTapeTM 2 Bool PadState := .ofTr .copy padTr

variable {x : List Bool}

/-- The configuration with the contents `A` and `B` of the tapes, whose heads are at the cells `z`
and `p - 1`, and with the input head at position `p`. -/
private def conf (x : List Bool) (q : Option PadState) (p : ℕ) (A : ℤ → Option Bool) (z : ℤ)
    (B : ℤ → Option Bool) : Cfg 2 Bool PadState x :=
  ⟨q, ⟨min p (x.length + 1), by omega⟩, ![A, B], ![z, (p : ℤ) - 1], []⟩

section Steps

variable {q : Option PadState} {A B : ℤ → Option Bool} {z : ℤ}

private theorem inputSymbol_zero : (conf x q 0 A z B).inputSymbol = none :=
  inputSymbol_eq_none_of_boundary (.inl (by simp [conf]))

private theorem inputSymbol_last : (conf x q (x.length + 1) A z B).inputSymbol = none :=
  inputSymbol_eq_none_of_boundary (.inr (by simp [conf]))

private theorem inputSymbol_succ {i : ℕ} (hi : i < x.length) :
    (conf x q (i + 1) A z B).inputSymbol = some x[i] :=
  inputSymbolInner i (by simp [conf]; omega) hi

private theorem step_conf {q : PadState} {a : Option Bool} {p : ℕ} (p' : ℕ)
    {v w : Option (Option Bool)} {d m : SignType} {q' : Option PadState}
    (ha : (conf x (some q) p A z B).inputSymbol = a)
    (h : padTr q a ![A z, B (p - 1)] = move v d w m q') (hp : p ≤ x.length + 1)
    (hp' : p' ≤ x.length + 1) (hm : (p' : ℤ) = p + (m.cast : ℤ)) :
    padTM.step (conf x (some q) p A z B) =
      conf x q' p' (v.elim A (update A z)) (z + d.cast) (w.elim B (update B (p - 1))) := by
  have hs : (conf x (some q) p A z B).workTapeSymbols = ![A z, B (p - 1)] := by
    funext i
    fin_cases i <;> rfl
  rw [step_of_state rfl, padTM, tr_ofTr, ha, hs, h]
  refine Cfg.ext rfl (Fin.ext ?_) (funext fun i => ?_) (funext fun i => ?_) rfl
  · have := val_moveInputPos_eq (conf x (some q) p A z B).inputPos m
    simp only [Action.apply_inputPos, move]
    simp only [conf] at this ⊢
    omega
  · fin_cases i
    · cases v <;> rfl
    · cases w <;> rfl
  · fin_cases i
    · rfl
    · simp [conf, move, Action.apply]
      omega

end Steps

/-- A step that appends `b` to the word on the first tape. -/
private theorem step_append {q q' : PadState} {p : ℕ} (p' : ℕ) {l : List Bool}
    {B : ℤ → Option Bool} {a : Option Bool} {b : Bool} {w : Option (Option Bool)} {m : SignType}
    (ha : (conf x (some q) p (tapeOfList l) l.length B).inputSymbol = a)
    (h : padTr q a ![tapeOfList l l.length, B (p - 1)] = move (some (some b)) 1 w m (some q'))
    (hp : p ≤ x.length + 1) (hp' : p' ≤ x.length + 1) (hm : (p' : ℤ) = p + (m.cast : ℤ)) :
    padTM.runFrom (conf x (some q) p (tapeOfList l) l.length B) 1 =
      conf x (some q') p' (tapeOfList (l ++ [b])) (l ++ [b]).length
        (w.elim B (update B (p - 1))) := by
  refine (step_conf p' ha h hp hp' hm).trans ?_
  rw [tapeOfList_append_single]
  simp

/-- Copying the part `v` of the input and marking its end. -/
private theorem run_copy (v : List Bool) : ∀ (u l : List Bool) (B : ℤ → Option Bool), x = u ++ v →
    padTM.runFrom (conf x (some .copy) (u.length + 1) (tapeOfList l) l.length B)
      (2 * v.length + 1) =
      conf x (some .back) x.length (tapeOfList (l ++ delimit v)) (l ++ delimit v).length B := by
  induction v with
  | nil =>
    intro u l B hx
    obtain rfl : x = u := by simpa using hx
    exact step_append (q := .copy) (q' := .back) x.length (b := false) (w := none) (m := -1)
      inputSymbol_last rfl le_rfl (Nat.le_succ _) (by simp)
  | cons b v ih =>
    intro u l B hx
    have hl : u.length + 1 ≤ x.length := by simp [hx]
    have ha : ∀ {q : PadState} {A : ℤ → Option Bool} {z : ℤ} {B : ℤ → Option Bool},
        (conf x (some q) (u.length + 1) A z B).inputSymbol = some b := by
      intro q A z B
      rw [inputSymbol_succ hl]
      simp [hx]
    have h₁ := step_append (q := .copy) (q' := .bit) (p := u.length + 1) (u.length + 1) (l := l)
      (B := B) (b := true) (w := none) (m := 0) ha rfl (by omega) (by omega) (by simp)
    have h₂ := step_append (q := .bit) (q' := .copy) (p := u.length + 1) ((u ++ [b]).length + 1)
      (l := l ++ [true]) (B := B) (b := b) (w := none) (m := 1) ha rfl (by omega)
      (by simp; omega) (by simp)
    have h₃ := ih (u ++ [b]) (l ++ [true] ++ [b]) B (by simp [hx])
    rw [show 2 * (b :: v).length + 1 = 1 + (1 + (2 * v.length + 1)) by rw [List.length_cons]; omega,
      runFrom_add, h₁, runFrom_add]
    refine (congrArg (padTM.runFrom · (2 * v.length + 1)) h₂).trans (h₃.trans ?_)
    simp [delimit]

/-- In `s` steps, each of which appends `false` to the first tape, the machine goes from the state
`q`, the position `p` and the contents `B` of the second tape to `q'`, `p'` and `B'`. -/
private def Pads (x : List Bool) (s : ℕ) (q : PadState) (p : ℕ) (B : ℤ → Option Bool)
    (q' : PadState) (p' : ℕ) (B' : ℤ → Option Bool) : Prop :=
  ∀ l, padTM.runFrom (conf x (some q) p (tapeOfList l) l.length B) s =
    conf x (some q') p' (tapeOfList (l ++ List.replicate s false))
      (l ++ List.replicate s false).length B'

private theorem Pads.trans {s s' p p' p'' : ℕ} {q q' q'' : PadState} {B B' B'' : ℤ → Option Bool}
    (h : Pads x s q p B q' p' B') (h' : Pads x s' q' p' B' q'' p'' B'') :
    Pads x (s + s') q p B q'' p'' B'' := fun l => by
  rw [runFrom_add, h, h', List.append_assoc, ← List.replicate_add]

private theorem pads_zero {q : PadState} {p : ℕ} {B : ℤ → Option Bool} : Pads x 0 q p B q p B :=
  fun l => by simp [runFrom]

private theorem pads_step (q q' : PadState) (p p' : ℕ) (B : ℤ → Option Bool) {a : Option Bool}
    (w : Option (Option Bool)) (m : SignType)
    (ha : ∀ l : List Bool, (conf x (some q) p (tapeOfList l) l.length B).inputSymbol = a)
    (h : ∀ s, padTr q a ![s, B (p - 1)] = move (some (some false)) 1 w m (some q'))
    (hp : p ≤ x.length + 1) (hp' : p' ≤ x.length + 1) (hm : (p' : ℤ) = p + (m.cast : ℤ)) :
    Pads x 1 q p B q' p' (w.elim B (update B (p - 1))) :=
  fun l => step_append p' (ha l) (h _) hp hp' hm

/-- Moving to the lowest digit. -/
private theorem pads_back (B : ℤ → Option Bool) : ∀ p ≤ x.length,
    Pads x (p + 1) .back p B .carry 1 (update B (-1) (some true)) := by
  intro p
  induction p with
  | zero =>
    intro _
    simpa using pads_step (x := x) .back .carry 0 1 B (some (some true)) 1
      (fun _ => inputSymbol_zero) (fun _ => rfl) (by omega) (by omega) (by simp)
  | succ p ih =>
    intro hp
    rw [Nat.add_comm]
    have h := pads_step (x := x) .back .back (p + 1) p B none (-1) (fun _ => inputSymbol_succ hp)
      (fun _ => rfl) (by omega) (by omega) (by simp)
    exact h.trans (ih (by omega))

/-- The contents `B` with `true` in the cells `0, …, i - 1`. -/
private def ones (i : ℕ) (B : ℤ → Option Bool) (z : ℤ) : Option Bool :=
  if 0 ≤ z ∧ z < i then some true else B z

private theorem ones_zero (B : ℤ → Option Bool) : ones 0 B = B := by
  funext z
  simp only [ones]
  split_ifs <;> first | rfl | omega

private theorem ones_succ (i : ℕ) (B : ℤ → Option Bool) :
    ones (i + 1) B = ones i (update B i (some true)) := by
  funext z
  simp only [ones, update_apply]
  split_ifs <;> first | rfl | omega

/-- Adding one to a number whose lowest `i` digits are one. -/
private theorem pads_carry : ∀ i ≤ x.length, ∀ B : ℤ → Option Bool,
    (∀ z : ℤ, 0 ≤ z → z < i → B z = none) → Pads x i .carry 1 (ones i B) .carry (i + 1) B := by
  intro i
  induction i with
  | zero =>
    intro _ B _
    rw [ones_zero]
    exact pads_zero
  | succ i ih =>
    intro hi B hB
    have h₁ := ih (by omega) (update B i (some true)) fun z h₀ h => by
      rw [update_of_ne (by omega), hB z h₀ (by omega)]
    have h₂ := pads_step (x := x) .carry .carry (i + 1) (i + 1 + 1) (update B i (some true))
      (some none) 1 (fun _ => inputSymbol_succ hi) (by simp [padTr]) (by omega) (by omega) (by simp)
    have h₃ : update B (i : ℤ) none = B := update_eq_self_iff.mpr (hB i (by omega) (by omega)).symm
    rw [ones_succ]
    simpa [h₃] using h₁.trans h₂

/-- Counting from `0` to `2 ^ j - 1` with `j` digits. -/
private theorem pads_count : ∀ j ≤ x.length, ∀ B : ℤ → Option Bool, B (-1) = some true →
    (∀ z : ℤ, 0 ≤ z → z < j → B z = none) →
      ∃ t, t + 2 * j + 4 = 4 * 2 ^ j ∧ Pads x t .carry 1 B .carry 1 (ones j B) := by
  intro j
  induction j with
  | zero =>
    intro _ B _ _
    rw [ones_zero]
    exact ⟨0, rfl, pads_zero⟩
  | succ j ih =>
    intro hj B hm hB
    obtain ⟨t, ht, h₁⟩ := ih (by omega) B hm fun z h₀ h => hB z h₀ (by omega)
    have h₂ := pads_carry (x := x) j (by omega) B fun z h₀ h => hB z h₀ (by omega)
    have h₃ := pads_step (x := x) .carry .back (j + 1) j B (some (some true)) (-1)
      (fun _ => inputSymbol_succ hj) (by simp [padTr, hB j (by omega) (by omega)]) (by omega)
      (by omega) (by simp)
    rw [show ((j + 1 : ℕ) : ℤ) - 1 = j by omega] at h₃
    have hm' : update B j (some true) (-1) = some true := by rw [update_of_ne (by omega), hm]
    have h₄ := pads_back (x := x) (update B j (some true)) j (by omega)
    rw [show update (update B j (some true)) (-1) (some true) = update B j (some true) from
      update_eq_self_iff.mpr hm'.symm] at h₄
    obtain ⟨t', ht', h₅⟩ := ih (by omega) (update B j (some true)) hm' fun z h₀ h => by
      rw [update_of_ne (by omega), hB z h₀ (by omega)]
    refine ⟨_, ?_, ones_succ j B ▸ (h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅))))⟩
    rw [Nat.pow_succ]
    omega

/-- Moving the heads to the start. -/
private theorem run_fin (l : List Bool) (B : ℤ → Option Bool) :
    ∀ h ≤ l.length, ∀ p ≤ x.length, p ≤ h →
      padTM.runFrom (conf x (some .fin) p (tapeOfList l) (h - 1) B) (h + 1) =
        conf x none 1 (tapeOfList l) 0 B := by
  intro h
  induction h with
  | zero =>
    intro _ p _ hp
    obtain rfl : p = 0 := by omega
    have hs : tapeOfList l (-1) = none := (tapeOfList_eq_none_iff _ _).mpr (by omega)
    exact step_conf 1 (d := 1) (m := 1) (v := none) (w := none) inputSymbol_zero
      (by simp [padTr, hs]) (by omega) (by omega) (by simp)
  | succ h ih =>
    intro hl p hx hp
    have h₁ : padTM.step (conf x (some .fin) p (tapeOfList l) ((h + 1 : ℕ) - 1) B) =
        conf x (some .fin) (p - 1) (tapeOfList l) (h - 1) B := by
      rw [show ((h + 1 : ℕ) : ℤ) - 1 = h by omega]
      rcases p with _ | p
      · exact step_conf (q := .fin) (q' := some .fin) (A := tapeOfList l) (z := h) (B := B) 0
          (d := -1) (m := 0) (v := none) (w := none) inputSymbol_zero
          (by simp [padTr, show ¬ l.length ≤ h by omega]) (by omega) (by omega) (by simp)
      · exact step_conf p (d := -1) (m := -1) (v := none) (w := none) (inputSymbol_succ hx) rfl
          (by omega) (by omega) (by simp)
    rw [show h + 1 + 1 = 1 + (h + 1) by omega, runFrom_add]
    exact (congrArg (padTM.runFrom · (h + 1)) h₁).trans (ih (by omega) _ (by omega) (by omega))

/-- The machine writes a padded word and marks the cell before it on the second tape. -/
private theorem run_padTM (x : List Bool) : ∃ t m : ℕ, 2 ^ x.length ≤ m ∧ m ≤ 4 * 2 ^ x.length ∧
    t ≤ 22 * 2 ^ x.length ∧ padTM.runFrom (padTM.initCfg x) t =
      conf x none 1 (tapeOfList (delimit x ++ List.replicate m false)) 0
        (update (fun _ => none) (-1) (some true)) := by
  let B : ℤ → Option Bool := update (fun _ => none) (-1) (some true)
  have h₀ : padTM.initCfg x = conf x (some .copy) 1 (tapeOfList []) ([] : List Bool).length
      fun _ => none := by
    refine Cfg.ext rfl (Fin.ext (by simp [conf])) (funext fun i => ?_) (funext fun i => ?_) rfl
    · fin_cases i
      · simp [conf]
      · rfl
    · fin_cases i <;> rfl
  have h₁ := run_copy x [] [] (fun _ => none) (x := x) rfl
  have h₂ := pads_back (x := x) (fun _ => none) x.length le_rfl
  obtain ⟨t, ht, h₃⟩ := pads_count (x := x) x.length le_rfl B (by simp [B]) fun z h₀ _ => by
    simp [B, update_of_ne (show z ≠ -1 by omega)]
  have h₄ := pads_carry (x := x) x.length le_rfl B fun z h₀ _ => by
    simp [B, update_of_ne (show z ≠ -1 by omega)]
  have h₅ := h₂.trans (h₃.trans h₄) (delimit x)
  set m := x.length + 1 + (t + x.length)
  set l := delimit x ++ List.replicate m false with hl
  have hl' : l.length = 2 * x.length + 1 + m := by simp [hl, length_delimit]
  have h₆ : padTM.runFrom (conf x (some .carry) (x.length + 1) (tapeOfList l) l.length B) 1 = _ :=
    step_conf (q := .carry) (q' := some .fin) x.length (d := -1) (m := -1) (v := none)
      (w := none) inputSymbol_last rfl le_rfl (by omega) (by simp)
  have h₇ := run_fin (x := x) l B l.length le_rfl x.length le_rfl (by omega)
  have hn : x.length < 2 ^ x.length := Nat.lt_two_pow_self
  refine ⟨2 * x.length + 1 + (m + (1 + (l.length + 1))), m, by omega, by omega, by omega, ?_⟩
  rw [h₀, runFrom_add]
  refine (congrArg (padTM.runFrom · _) h₁).trans ?_
  rw [List.nil_append, runFrom_add, h₅, runFrom_add, h₆]
  exact h₇

/-! ### Exponential time -/

/-- The machine that writes a padded word ends where a machine that reads its input from a tape
starts. -/
private theorem embed_conf {k : ℕ} {S : Type} (T : MultiTapeTM k Bool S) (z : List Bool) :
    (embed (Fin.natAddEmb k) (conf x none 1 (tapeOfList z) 0 (update (fun _ => none) (-1)
      (some true))) (fun _ _ => none) fun _ => 0).withState (some T.q₀) =
        inCfg true (T.initCfg z) x := by
  set c := conf x none 1 (tapeOfList z) 0 (update (fun _ => none) (-1) (some true)) with hc
  have hr (j : Fin k) : Fin.castAdd 2 j ∉ Set.range (Fin.natAddEmb k) := by
    rintro ⟨i, hi⟩
    have := congrArg Fin.val hi
    simp at this
    omega
  have h₁ : (embed (Fin.natAddEmb k) c (fun _ _ => none) fun _ => 0).workTapes =
      (inCfg true (T.initCfg z) x).workTapes := by
    funext l
    induction l using Fin.addCases with
    | left j => rw [embed_workTapes_of_notMem_range _ _ _ _ (hr j), inCfg_workTapes_castAdd]; rfl
    | right i =>
      rw [← Fin.natAddEmb_apply, embed_workTapes_embed]
      fin_cases i <;> simp [conf, hc]
  have h₂ : (embed (Fin.natAddEmb k) c (fun _ _ => none) fun _ => 0).workTapePos =
      (inCfg true (T.initCfg z) x).workTapePos := by
    funext l
    induction l using Fin.addCases with
    | left j =>
      rw [embed_workTapePos_of_notMem_range _ _ _ _ (hr j), inCfg_workTapePos_castAdd]; rfl
    | right i =>
      rw [← Fin.natAddEmb_apply, embed_workTapePos_embed]
      fin_cases i <;> simp [conf, hc]
  exact Cfg.ext rfl (Fin.ext (by simp [conf, inCfg, hc])) h₁ h₂ rfl

/-- A machine that decides the padded word also decides the word, with the time for padding. -/
private theorem exists_decider {k : ℕ} {S : Type} (T : MultiTapeTM k Bool S) (τ : ℕ → ℕ)
    (hτ : ∀ z, T.RunsInTime z (τ z.length)) :
    ∃ P : MultiTapeTM (k + 2) Bool (PadState ⊕ S), ∀ x : List Bool, ∃ m, 2 ^ x.length ≤ m ∧
      m ≤ 4 * 2 ^ x.length ∧ (∀ b, T.Computes (delimit x ++ List.replicate m false) b →
        P.Computes x b) ∧ P.RunsInTime x (22 * 2 ^ x.length + τ (2 * x.length + 1 + m)) := by
  refine ⟨(padTM.extendTapes (Fin.natAddEmb k)).seq T.inputFromTape, fun x => ?_⟩
  obtain ⟨t, m, hm, hm', ht, hrun⟩ := run_padTM x
  refine ⟨m, hm, hm', ?_⟩
  set z := delimit x ++ List.replicate m false with hz
  have hzl : z.length = 2 * x.length + 1 + m := by simp [hz, length_delimit]
  obtain ⟨p₀, hh₀, hl₀, hlen₀, -⟩ := exists_runPath_extendTapes (Fin.natAddEmb k)
    (p := .ofDeterministic padTM (padTM.initCfg x) t) rfl [] (tapes := fun _ _ => none)
    (heads := fun _ => 0) (fun _ => rfl) fun _ => rfl
  have hl₀' := hl₀.trans (congrArg (embed (Fin.natAddEmb k) · (fun _ _ => none) fun _ => 0) hrun)
  let p₁ := (MultiTapeNTM.RunPath.ofDeterministic T (T.initCfg z) (τ z.length)).map
    (inCfgHom T true x)
  obtain ⟨p, hh, hl, hlen, -⟩ := exists_runPath_seq (p₀ := p₀) (p₁ := p₁) (by rw [hl₀']; rfl)
    (by rw [hl₀']; exact (embed_conf T z).symm)
  have hrun' := (runPath_last_eq_runFrom p).symm.trans hl
  rw [hh, hh₀] at hrun'
  have hc : (T.runFrom (T.initCfg z) (τ z.length)).state = none :=
    hτ z (.ofDeterministic T z (τ z.length)) le_rfl
  have hhalt : (((padTM.extendTapes (Fin.natAddEmb k)).seq T.inputFromTape).runFrom
      (((padTM.extendTapes (Fin.natAddEmb k)).seq T.inputFromTape).initCfg x) p.length).Halted :=
    (congrArg Cfg.state hrun').trans (congrArg (Option.map Sum.inr) hc)
  refine ⟨fun b hb => ⟨p.length, hhalt, (congrArg Cfg.output hrun').trans
    ((Cslib.Turing.MultiTapeTM.computes_iff_output_of_runsInTime (hτ z)).mp hb)⟩,
      (runsInTime_of_halted hhalt).mono (hlen.trans ?_)⟩
  rw [hlen₀, ← hzl]
  exact Nat.add_le_add_right ht _

private theorem mul_succ_le_pow (n d : ℕ) : n * (d + 1) ≤ n ^ (d + 2) + (d + 1) := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h₁ := (Nat.lt_two_pow_self (n := d + 1)).le.trans (Nat.pow_le_pow_left h (d + 1))
    have h₂ := Nat.mul_le_mul_left n h₁
    rw [← pow_succ'] at h₂
    exact h₂.trans (Nat.le_add_right _ _)

private theorem time_bound {n m c d : ℕ} (hm : m ≤ 4 * 2 ^ n) :
    22 * 2 ^ n + (2 * n + 1 + m + c) ^ d ≤
      (22 + (6 + c) ^ d) * 2 ^ (d + 1) * 2 ^ (n ^ (d + 2)) := by
  have hn : n < 2 ^ n := Nat.lt_two_pow_self
  have h₁ : 2 * n + 1 + m + c ≤ (6 + c) * 2 ^ n := by nlinarith [Nat.two_pow_pos n]
  have h₂ : 2 ^ (n * (d + 1)) ≤ 2 ^ (d + 1) * 2 ^ (n ^ (d + 2)) := by
    rw [← pow_add, Nat.add_comm (d + 1)]
    exact Nat.pow_le_pow_right two_pos (mul_succ_le_pow n d)
  have h₃ : 2 ^ n ≤ 2 ^ (n * (d + 1)) :=
    Nat.pow_le_pow_right two_pos (Nat.le_mul_of_pos_right n d.succ_pos)
  have h₄ : (2 ^ n) ^ d ≤ 2 ^ (n * (d + 1)) := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right two_pos (Nat.mul_le_mul_left n d.le_succ)
  calc 22 * 2 ^ n + (2 * n + 1 + m + c) ^ d
      ≤ 22 * 2 ^ n + (6 + c) ^ d * (2 ^ n) ^ d :=
        Nat.add_le_add_left ((Nat.pow_le_pow_left h₁ d).trans_eq (mul_pow ..)) _
    _ ≤ 22 * 2 ^ (n * (d + 1)) + (6 + c) ^ d * 2 ^ (n * (d + 1)) :=
        Nat.add_le_add (Nat.mul_le_mul_left _ h₃) (Nat.mul_le_mul_left _ h₄)
    _ ≤ (22 + (6 + c) ^ d) * (2 ^ (d + 1) * 2 ^ (n ^ (d + 2))) := by
        rw [← Nat.add_mul]
        exact Nat.mul_le_mul_left _ h₂
    _ = _ := (Nat.mul_assoc ..).symm

/-- A problem is in `EXP` if a polynomial-time test decides every word `x` from its delimited form
followed by any number `m ≥ 2 ^ |x|` of padding symbols. -/
public theorem mem_EXP_of_padded {L : DecisionProblem} {V : List Bool → Bool} (hV : IsPolyTime V)
    (h : ∀ (x : List Bool) (m : ℕ), 2 ^ x.length ≤ m →
      V (delimit x ++ List.replicate m false) = L x) : L ∈ EXP := by
  obtain ⟨mach⟩ := hV
  let M := TM2Composition.compComputable Cslib.Complexity.DenseSAT.EncodeBits.computable mach
  obtain ⟨k, N, A, T, hT⟩ := Cslib.Turing.MultiTapeTM.BinaryStackCompiler.compileBitDecider
    (f := V) M (by intro h; cases h)
  let q : Polynomial ℕ := .C A * M.time + 2 * (.X + 1) + 4
  obtain ⟨c, d, -, hq⟩ := Cslib.Complexity.CookLevin.Hardness.eval_le_pow q
  obtain ⟨P, hP⟩ := exists_decider T (fun n => (n + c) ^ d) fun z =>
    (hT z).2.mono ((hq z.length).trans' (by simp [q]))
  have ht : Cslib.Turing.MultiTapeTM.TimeBoundedBy P
      fun n => (22 + (6 + c) ^ d) * 2 ^ (d + 1) * 2 ^ (n ^ (d + 2)) + 0 := fun x => by
    obtain ⟨m, -, hm, -, h⟩ := hP x
    exact h.mono (time_bound hm)
  refine ⟨d + 2, Cslib.Turing.MultiTapeTM.mem_DTIME_iff.mpr
    ⟨_, 0, k + 2, PadState ⊕ Fin N, inferInstance, P, fun x => ?_, ht, _, ht.spaceBoundedBy⟩⟩
  obtain ⟨m, hm, -, hc, -⟩ := hP x
  have hL : Turing.MultiTapeTM.indicator (langOf L) x = L x := by
    by_cases hx : L x = true <;> simp [Turing.MultiTapeTM.indicator, langOf, hx]
  rw [hL, ← h x m hm]
  exact hc _ (hT _).1

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete.Internal
