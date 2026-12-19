/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.Encoding
public import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.NLToFOTC
public import CSLibExt.Computability.Complexity.Classes
public import Cslib.Foundations.Relation.RelatesInSteps
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Basic.Finite.Prod

/-! # Fixed-width log-space nondeterministic register machine library -/

@[expose] public section

namespace Cslib.Complexity.FOTC.Internal

open _root_.Turing
open Cslib.Complexity.Classes
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.FOTC

-- Section 1: Bit-level arithmetic helpers for fixed-width `m`-bit registers (`Fin (2 ^ m)`).

def carryAt (x j : ℕ) : Bool :=
  decide (∀ i < j, x.testBit i = true)

theorem carryAt_zero (x : ℕ) : carryAt x 0 = true := by
  simp [carryAt]

theorem carryAt_succ (x j : ℕ) :
    carryAt x (j + 1) = (carryAt x j && x.testBit j) := by
  unfold carryAt
  by_cases h1 : ∀ i < j, x.testBit i = true
  · by_cases h2 : x.testBit j = true
    · have hall : ∀ i < j + 1, x.testBit i = true := fun i hi => by
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · exact h1 i hlt
        · exact h2
      rw [decide_eq_true hall, decide_eq_true h1, h2]; rfl
    · have hnot : ¬ ∀ i < j + 1, x.testBit i = true := fun hall => h2 (hall j (Nat.lt_succ_self j))
      rw [decide_eq_false hnot, decide_eq_true h1, Bool.eq_false_iff.mpr h2]; rfl
  · have hnot : ¬ ∀ i < j + 1, x.testBit i = true := fun hall =>
      h1 fun i hi => hall i (Nat.lt_succ_of_lt hi)
    rw [decide_eq_false hnot, decide_eq_false h1]; rfl

private theorem carryAt_succ_div2 (x j : ℕ) (h0 : x.testBit 0 = true) :
    carryAt x (j + 1) = carryAt (x / 2) j := by
  unfold carryAt
  have hiff : (∀ i < j + 1, x.testBit i = true) ↔ ∀ i < j, (x / 2).testBit i = true := by
    constructor
    · intro hall i hi
      rw [← Nat.testBit_succ]
      exact hall (i + 1) (by omega)
    · intro hall i hi
      cases i with
      | zero => exact h0
      | succ i => rw [Nat.testBit_succ]; exact hall i (by omega)
  by_cases h : ∀ i < j, (x / 2).testBit i = true
  · rw [decide_eq_true (hiff.mpr h), decide_eq_true h]
  · rw [decide_eq_false (fun h' => h (hiff.mp h')), decide_eq_false h]

theorem testBit_add_one (x j : ℕ) :
    (x + 1).testBit j = xor (x.testBit j) (carryAt x j) := by
  induction j generalizing x with
  | zero =>
    rw [carryAt_zero, Bool.xor_true, Nat.testBit_zero, Nat.testBit_zero]
    have hmod : (x + 1) % 2 = 1 ↔ x % 2 = 0 := by omega
    by_cases h : x % 2 = 0
    · rw [decide_eq_true (hmod.mpr h), decide_eq_false (by omega)]; rfl
    · rw [decide_eq_false (fun h' => h (hmod.mp h')), decide_eq_true (by omega)]; rfl
  | succ j ih =>
    cases h0 : x.testBit 0 with
    | false =>
      have heven : x % 2 = 0 := by
        rw [Nat.testBit_zero, decide_eq_false_iff_not] at h0; omega
      have hdiv : (x + 1) / 2 = x / 2 := by omega
      have hc : carryAt x (j + 1) = false := by
        unfold carryAt
        rw [decide_eq_false_iff_not]
        intro hall
        have := hall 0 (by omega)
        rw [h0] at this; exact Bool.false_ne_true this
      rw [Nat.testBit_succ, hdiv, Nat.testBit_succ, hc, Bool.xor_false]
    | true =>
      have hodd : x % 2 = 1 := by
        rw [Nat.testBit_zero, decide_eq_true_iff] at h0; omega
      have hdiv : (x + 1) / 2 = x / 2 + 1 := by omega
      rw [Nat.testBit_succ, hdiv, Nat.testBit_succ, carryAt_succ_div2 x j h0]
      exact ih (x / 2)

theorem carryAt_eq_true_iff_of_lt {x m : ℕ} (hx : x < 2 ^ m) :
    carryAt x m = true ↔ x + 1 = 2 ^ m := by
  unfold carryAt
  rw [decide_eq_true_iff]
  constructor
  · intro hall
    apply Nat.eq_of_testBit_eq
    intro j
    rw [testBit_add_one, Nat.testBit_two_pow]
    by_cases hj : j < m
    · have hcj : carryAt x j = true := by
        unfold carryAt; rw [decide_eq_true_iff]; intro i hi; exact hall i (lt_trans hi hj)
      rw [hall j hj, hcj]; simp [Nat.ne_of_gt hj]
    · by_cases hjm : j = m
      · subst hjm
        have hcm : carryAt x j = true := by unfold carryAt; exact decide_eq_true hall
        rw [Nat.testBit_lt_two_pow hx, hcm]; simp
      · have hgt : m < j := by omega
        have hcm : carryAt x j = false := by
          unfold carryAt; rw [decide_eq_false_iff_not]
          intro h; have := h m hgt
          rw [Nat.testBit_lt_two_pow hx] at this; exact Bool.false_ne_true this
        rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))),
          hcm]; simp [Nat.ne_of_lt hgt]
  · intro heq i hi
    have hsub : x = 2 ^ m - 1 := by omega
    rw [hsub]
    have h2 : ∀ k, k < m → (2 ^ m - 1).testBit k = true := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ihk =>
        intro hkm
        have hck : carryAt (2 ^ m - 1) k = true := by
          unfold carryAt; rw [decide_eq_true_iff]
          intro r hr; exact ihk r hr (lt_trans hr hkm)
        have h0 : (2 ^ m).testBit k = false := by
          rw [Nat.testBit_two_pow]; simp [Nat.ne_of_gt hkm]
        have hstep := testBit_add_one (2 ^ m - 1) k
        rw [Nat.sub_add_cancel (Nat.one_le_pow m 2 (by omega)), h0, hck] at hstep
        cases hb : (2 ^ m - 1).testBit k <;> simp [hb] at hstep ⊢
    exact h2 i hi

def ltScan (x y : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 =>
    if x.testBit j == y.testBit j then ltScan x y j else y.testBit j

theorem ltScan_eq_decide_lt (x y j : ℕ) :
    ltScan x y j = decide (x % 2 ^ j < y % 2 ^ j) := by
  induction j with
  | zero => simp [ltScan, Nat.mod_one]
  | succ j ih =>
    have hmod : ∀ z : ℕ, z % 2 ^ (j + 1) = z % 2 ^ j + (z.testBit j).toNat * 2 ^ j := fun z => by
      have h1 := Nat.div_add_mod z (2 ^ j)
      have h2 := Nat.div_add_mod (z / 2 ^ j) 2
      have h3 : z % 2 ^ (j + 1) = z % 2 ^ j + ((z / 2 ^ j) % 2) * 2 ^ j := by
        have hltZ := Nat.mod_lt z (Nat.pow_pos (a := 2) (n := j) (by omega))
        have hltB := Nat.mod_lt (z / 2 ^ j) (by omega : 0 < 2)
        have hmul : ((z / 2 ^ j) % 2) * 2 ^ j ≤ 2 ^ j := by
          by_cases h0 : (z / 2 ^ j) % 2 = 0
          · simp [h0]
          · have h1' : (z / 2 ^ j) % 2 = 1 := by omega
            simp [h1']
        have hlt : z % 2 ^ j + ((z / 2 ^ j) % 2) * 2 ^ j < 2 ^ (j + 1) := by
          rw [Nat.pow_succ']; omega
        have heq : z = 2 ^ (j + 1) * ((z / 2 ^ j) / 2) +
            (z % 2 ^ j + ((z / 2 ^ j) % 2) * 2 ^ j) := by
          rw [Nat.pow_succ]
          calc z = 2 ^ j * (z / 2 ^ j) + z % 2 ^ j := h1.symm
            _ = 2 ^ j * (2 * ((z / 2 ^ j) / 2) + (z / 2 ^ j) % 2) + z % 2 ^ j := by rw [h2]
            _ = 2 ^ j * 2 * ((z / 2 ^ j) / 2) + (z % 2 ^ j + ((z / 2 ^ j) % 2) * 2 ^ j) := by
                ring
        conv_lhs => rw [heq]
        rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
      rw [h3, Nat.testBit_eq_decide_div_mod_eq]
      have := Nat.mod_lt (z / 2 ^ j) (by omega : 0 < 2)
      by_cases hb : (z / 2 ^ j) % 2 = 1
      · simp [hb]
      · simp [hb]; omega
    have hltX := Nat.mod_lt x (Nat.pow_pos (a := 2) (n := j) (by omega))
    have hltY := Nat.mod_lt y (Nat.pow_pos (a := 2) (n := j) (by omega))
    simp only [ltScan, ih, hmod x, hmod y]
    cases hx : x.testBit j <;> cases hy : y.testBit j <;> simp <;> omega

private theorem nat_size_le_log_add_one (n : ℕ) : n.size ≤ Nat.log 2 (n + 1) + 1 :=
  Nat.size_le.mpr (lt_of_le_of_lt (Nat.le_succ n) (Nat.lt_pow_succ_log_self (by omega) (n + 1)))

-- Section 2: Fixed-width nondeterministic register machine DSL and abstract semantics.

inductive RegInst (R : ℕ) (L : Type) where
  | accept
  | reject
  | zero (r : Fin R) (next : L)
  | inc (r : Fin R) (ok overflow : L)
  | copy (src dst : Fin R) (next : L)
  | eq (r₁ r₂ : Fin R) (yes no : L)
  | lt (r₁ r₂ : Fin R) (yes no : L)
  | guess (r : Fin R) (next : L)
  | inMoveLeft (next : L)
  | inMoveRight (next : L)
  | inBranch (onNone onFalse onTrue : L)
  | parseN (r : Fin R) (ok : L)

def RegInst.map {R : ℕ} {L₁ L₂ : Type} (f : L₁ → L₂) : RegInst R L₁ → RegInst R L₂
  | .accept => .accept
  | .reject => .reject
  | .zero r next => .zero r (f next)
  | .inc r ok ov => .inc r (f ok) (f ov)
  | .copy s d next => .copy s d (f next)
  | .eq r₁ r₂ y n => .eq r₁ r₂ (f y) (f n)
  | .lt r₁ r₂ y n => .lt r₁ r₂ (f y) (f n)
  | .guess r next => .guess r (f next)
  | .inMoveLeft next => .inMoveLeft (f next)
  | .inMoveRight next => .inMoveRight (f next)
  | .inBranch nn nf nt => .inBranch (f nn) (f nf) (f nt)
  | .parseN r ok => .parseN r (f ok)

structure RegProg (R : ℕ) (L : Type) where
  start : L
  inst : L → RegInst R L

structure RegCfg (R : ℕ) (L : Type) (x : List Bool) where
  label : L
  inPos : Fin (x.length + 2)
  regs : Fin R → Fin (2 ^ x.length.size)

def parseNOutcome (x : List Bool) (pos : Fin (x.length + 2)) (m : ℕ) :
    Option (Fin (x.length + 2) × Fin (2 ^ m)) :=
  let rec go (fuel : ℕ) (p : ℕ) (bits : List Bool) : Option (ℕ × List Bool) :=
    match fuel with
    | 0 => none
    | fuel + 1 =>
      match x[p]? with
      | none => none
      | some false => some (p + 1, bits)
      | some true =>
        match x[p + 1]? with
        | none => none
        | some b =>
          if bits.length < m then go fuel (p + 2) (bits ++ [b]) else none
  if pos.val = 0 then none
  else
    match go (x.length + 1) (pos.val - 1) [] with
    | none => none
    | some (p', bits) =>
      let n := Computability.decodeNat bits
      if hsz : n.size ≤ m then
        if hp : p' + 1 < x.length + 2 then
          some (⟨p' + 1, hp⟩, ⟨n, Nat.size_le.mp hsz⟩)
        else none
      else none

inductive RegStep {R : ℕ} {L : Type} (P : RegProg R L) (x : List Bool) :
    RegCfg R L x → RegCfg R L x → Prop where
  | zero {c r next} (hi : P.inst c.label = .zero r next) :
      RegStep P x c ⟨next, c.inPos, Function.update c.regs r ⟨0, Nat.pow_pos (by omega)⟩⟩
  | incOk {c r ok ov} (hi : P.inst c.label = .inc r ok ov)
      (hlt : (c.regs r).val + 1 < 2 ^ x.length.size) :
      RegStep P x c ⟨ok, c.inPos, Function.update c.regs r ⟨(c.regs r).val + 1, hlt⟩⟩
  | incOv {c r ok ov} (hi : P.inst c.label = .inc r ok ov)
      (hov : (c.regs r).val + 1 = 2 ^ x.length.size) :
      RegStep P x c ⟨ov, c.inPos, Function.update c.regs r ⟨0, Nat.pow_pos (by omega)⟩⟩
  | copy {c src dst next} (hi : P.inst c.label = .copy src dst next) :
      RegStep P x c ⟨next, c.inPos, Function.update c.regs dst (c.regs src)⟩
  | eqYes {c r₁ r₂ yes no} (hi : P.inst c.label = .eq r₁ r₂ yes no)
      (heq : c.regs r₁ = c.regs r₂) :
      RegStep P x c ⟨yes, c.inPos, c.regs⟩
  | eqNo {c r₁ r₂ yes no} (hi : P.inst c.label = .eq r₁ r₂ yes no)
      (hne : c.regs r₁ ≠ c.regs r₂) :
      RegStep P x c ⟨no, c.inPos, c.regs⟩
  | ltYes {c r₁ r₂ yes no} (hi : P.inst c.label = .lt r₁ r₂ yes no)
      (hlt : (c.regs r₁).val < (c.regs r₂).val) :
      RegStep P x c ⟨yes, c.inPos, c.regs⟩
  | ltNo {c r₁ r₂ yes no} (hi : P.inst c.label = .lt r₁ r₂ yes no)
      (hge : ¬ (c.regs r₁).val < (c.regs r₂).val) :
      RegStep P x c ⟨no, c.inPos, c.regs⟩
  | guess {c r next} (hi : P.inst c.label = .guess r next) (v : Fin (2 ^ x.length.size)) :
      RegStep P x c ⟨next, c.inPos, Function.update c.regs r v⟩
  | inMoveLeft {c next} (hi : P.inst c.label = .inMoveLeft next) :
      RegStep P x c ⟨next, moveInputPos c.inPos .neg, c.regs⟩
  | inMoveRight {c next} (hi : P.inst c.label = .inMoveRight next) :
      RegStep P x c ⟨next, moveInputPos c.inPos .pos, c.regs⟩
  | inBranchNone {c nn nf nt} (hi : P.inst c.label = .inBranch nn nf nt)
      (hs : inputTapeAt x c.inPos.val = none) :
      RegStep P x c ⟨nn, c.inPos, c.regs⟩
  | inBranchFalse {c nn nf nt} (hi : P.inst c.label = .inBranch nn nf nt)
      (hs : inputTapeAt x c.inPos.val = some false) :
      RegStep P x c ⟨nf, c.inPos, c.regs⟩
  | inBranchTrue {c nn nf nt} (hi : P.inst c.label = .inBranch nn nf nt)
      (hs : inputTapeAt x c.inPos.val = some true) :
      RegStep P x c ⟨nt, c.inPos, c.regs⟩
  | parseNOk {c r ok pos' v} (hi : P.inst c.label = .parseN r ok)
      (hp : parseNOutcome x c.inPos x.length.size = some (pos', v)) :
      RegStep P x c ⟨ok, pos', Function.update c.regs r v⟩

def regInitCfg {R : ℕ} {L : Type} (P : RegProg R L) (x : List Bool) : RegCfg R L x :=
  ⟨P.start, 1, fun _ => ⟨0, Nat.pow_pos (by omega)⟩⟩

def RegAccepts {R : ℕ} {L : Type} (P : RegProg R L) (x : List Bool) : Prop :=
  x ≠ [] ∧ ∃ c, Relation.ReflTransGen (RegStep P x) (regInitCfg P x) c ∧ P.inst c.label = .accept

-- Section 3: Compiler from `RegProg` to `MultiTapeNTM`.

inductive CompState (R : ℕ) (L : Type) where
  | initScan
  | initInc
  | initIncRew
  | initInRew
  | initFmtRight
  | initFmtLeft
  | exec (l : L)
  | zeroRun (r : Fin R) (next : L)
  | incRun (r : Fin R) (carry : Bool) (ok overflow : L)
  | copyRun (src dst : Fin R) (next : L)
  | eqRun (r₁ r₂ : Fin R) (acc : Bool) (yes no : L)
  | ltRun (r₁ r₂ : Fin R) (acc : Bool) (yes no : L)
  | guessRun (r : Fin R) (next : L)
  | parseTag (r : Fin R) (last : Option Bool) (ok : L)
  | parseBit (r : Fin R) (ok : L)
  | parseFinish (r : Fin R) (needOne : Bool) (ok : L)
  | parseClear (r : Fin R) (ok : L)
  | rew1 (r : Fin R) (dst : L)
  | rew2 (r₁ r₂ : Fin R) (dst : L)

instance finite_compState {R : ℕ} {L : Type} [Finite L] : Finite (CompState R L) := by
  let S :=
    Fin 6 ⊕ L ⊕ (Fin R × L) ⊕ (Fin R × Bool × L × L) ⊕ (Fin R × Fin R × L) ⊕
    (Fin R × Fin R × Bool × L × L) ⊕ (Fin R × Fin R × Bool × L × L) ⊕ (Fin R × L) ⊕
    (Fin R × Option Bool × L) ⊕ (Fin R × L) ⊕ (Fin R × Bool × L) ⊕ (Fin R × L) ⊕
    (Fin R × L) ⊕ (Fin R × Fin R × L)
  let g : S → CompState R L
    | .inl ⟨0, _⟩ => .initScan
    | .inl ⟨1, _⟩ => .initInc
    | .inl ⟨2, _⟩ => .initIncRew
    | .inl ⟨3, _⟩ => .initInRew
    | .inl ⟨4, _⟩ => .initFmtRight
    | .inl ⟨5, _⟩ => .initFmtLeft
    | .inr (.inl l) => .exec l
    | .inr (.inr (.inl (r, l))) => .zeroRun r l
    | .inr (.inr (.inr (.inl (r, c, o, v)))) => .incRun r c o v
    | .inr (.inr (.inr (.inr (.inl (s, d, l))))) => .copyRun s d l
    | .inr (.inr (.inr (.inr (.inr (.inl (a, b, c, y, n)))))) => .eqRun a b c y n
    | .inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b, c, y, n))))))) => .ltRun a b c y n
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, l)))))))) => .guessRun r l
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, b, l))))))))) => .parseTag r b l
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, l)))))))))) => .parseBit r l
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, b, l))))))))))) =>
      .parseFinish r b l
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, l)))))))))))) =>
      .parseClear r l
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl
        (r, l))))))))))))) => .rew1 r l
    | .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
        (a, b, l))))))))))))) => .rew2 a b l
  refine Finite.of_surjective g fun q => ?_
  cases q with
  | initScan => exact ⟨.inl ⟨0, by omega⟩, rfl⟩
  | initInc => exact ⟨.inl ⟨1, by omega⟩, rfl⟩
  | initIncRew => exact ⟨.inl ⟨2, by omega⟩, rfl⟩
  | initInRew => exact ⟨.inl ⟨3, by omega⟩, rfl⟩
  | initFmtRight => exact ⟨.inl ⟨4, by omega⟩, rfl⟩
  | initFmtLeft => exact ⟨.inl ⟨5, by omega⟩, rfl⟩
  | exec l => exact ⟨.inr (.inl l), rfl⟩
  | zeroRun r l => exact ⟨.inr (.inr (.inl (r, l))), rfl⟩
  | incRun r c o v => exact ⟨.inr (.inr (.inr (.inl (r, c, o, v)))), rfl⟩
  | copyRun s d l => exact ⟨.inr (.inr (.inr (.inr (.inl (s, d, l))))), rfl⟩
  | eqRun a b c y n => exact ⟨.inr (.inr (.inr (.inr (.inr (.inl (a, b, c, y, n)))))), rfl⟩
  | ltRun a b c y n => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inl (a, b, c, y, n))))))), rfl⟩
  | guessRun r l => exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, l)))))))), rfl⟩
  | parseTag r b l =>
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, b, l))))))))), rfl⟩
  | parseBit r l =>
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl (r, l)))))))))), rfl⟩
  | parseFinish r b l =>
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl (r, b, l))))))))))), rfl⟩
  | parseClear r l =>
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl (r, l)))))))))))), rfl⟩
  | rew1 r l =>
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (.inl (r, l))))))))))))), rfl⟩
  | rew2 a b l =>
    exact ⟨.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr
      (a, b, l))))))))))))), rfl⟩

def workStay {R : ℕ} : Fin R → Option (Option Bool) × SignType :=
  fun _ => (none, 0)

def workOne {R : ℕ} (r : Fin R) (a : Option (Option Bool) × SignType) :
    Fin R → Option (Option Bool) × SignType :=
  Function.update workStay r a

def workTwo {R : ℕ} (r₁ r₂ : Fin R) (a₁ a₂ : Option (Option Bool) × SignType) :
    Fin R → Option (Option Bool) × SignType :=
  fun r => if r = r₂ then a₂ else if r = r₁ then a₁ else (none, 0)

def stayAct {R : ℕ} {Q : Type} (q : Option Q) : Action R Bool Q :=
  ⟨0, workStay, none, q⟩

def compileDet {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) :
    CompState R L → Option Bool → (Fin R → Option Bool) → Action R Bool (CompState R L)
  | .initScan, none, w =>
    match w ⟨0, hR⟩ with
    | none => stayAct none
    | some _ => ⟨.neg, workStay, none, some .initInRew⟩
  | .initScan, some _, _ => ⟨.pos, workStay, none, some .initInc⟩
  | .initInc, _, w =>
    match w ⟨0, hR⟩ with
    | some true => ⟨0, workOne ⟨0, hR⟩ (some (some false), .pos), none, some .initInc⟩
    | _ => ⟨0, workOne ⟨0, hR⟩ (some (some true), .neg), none, some .initIncRew⟩
  | .initIncRew, _, w =>
    match w ⟨0, hR⟩ with
    | some _ => ⟨0, workOne ⟨0, hR⟩ (none, .neg), none, some .initIncRew⟩
    | none => ⟨0, workOne ⟨0, hR⟩ (none, .pos), none, some .initScan⟩
  | .initInRew, some _, _ => ⟨.neg, workStay, none, some .initInRew⟩
  | .initInRew, none, _ => ⟨.pos, workStay, none, some .initFmtRight⟩
  | .initFmtRight, _, w =>
    match w ⟨0, hR⟩ with
    | some _ =>
      ⟨0, fun r => if r = ⟨0, hR⟩ then (none, .pos) else (some (some false), .pos),
        none, some .initFmtRight⟩
    | none => ⟨0, fun _ => (none, .neg), none, some .initFmtLeft⟩
  | .initFmtLeft, _, w =>
    match w ⟨0, hR⟩ with
    | some _ =>
      ⟨0, fun r => if r = ⟨0, hR⟩ then (some (some false), .neg) else (none, .neg),
        none, some .initFmtLeft⟩
    | none => ⟨0, fun _ => (none, .pos), none, some (.exec P.start)⟩
  | .exec l, inp, _ =>
    match P.inst l with
    | .accept => ⟨0, workStay, some true, none⟩
    | .reject => stayAct none
    | .zero r next => stayAct (some (.zeroRun r next))
    | .inc r ok ov => stayAct (some (.incRun r true ok ov))
    | .copy s d next => stayAct (some (.copyRun s d next))
    | .eq r₁ r₂ y n => stayAct (some (.eqRun r₁ r₂ true y n))
    | .lt r₁ r₂ y n => stayAct (some (.ltRun r₁ r₂ false y n))
    | .guess r next => stayAct (some (.guessRun r next))
    | .inMoveLeft next => ⟨.neg, workStay, none, some (.exec next)⟩
    | .inMoveRight next => ⟨.pos, workStay, none, some (.exec next)⟩
    | .inBranch nn nf nt =>
      match inp with
      | none => stayAct (some (.exec nn))
      | some false => stayAct (some (.exec nf))
      | some true => stayAct (some (.exec nt))
    | .parseN r ok => stayAct (some (.parseTag r none ok))
  | .zeroRun r next, _, w =>
    match w r with
    | some _ => ⟨0, workOne r (some (some false), .pos), none, some (.zeroRun r next)⟩
    | none => ⟨0, workOne r (none, .neg), none, some (.rew1 r next)⟩
  | .incRun r c ok ov, _, w =>
    match w r with
    | some b =>
      ⟨0, workOne r (some (some (xor b c)), .pos), none, some (.incRun r (c && b) ok ov)⟩
    | none =>
      ⟨0, workOne r (none, .neg), none, some (.rew1 r (if c then ov else ok))⟩
  | .copyRun s d next, _, w =>
    match w s with
    | some b =>
      ⟨0, workTwo s d (none, .pos) (some (some b), .pos), none, some (.copyRun s d next)⟩
    | none => ⟨0, workTwo s d (none, .neg) (none, .neg), none, some (.rew2 s d next)⟩
  | .eqRun r₁ r₂ acc y n, _, w =>
    match w r₁, w r₂ with
    | some b₁, some b₂ =>
      ⟨0, workTwo r₁ r₂ (none, .pos) (none, .pos), none,
        some (.eqRun r₁ r₂ (acc && (b₁ == b₂)) y n)⟩
    | _, _ =>
      ⟨0, workTwo r₁ r₂ (none, .neg) (none, .neg), none, some (.rew2 r₁ r₂ (if acc then y else n))⟩
  | .ltRun r₁ r₂ acc y n, _, w =>
    match w r₁, w r₂ with
    | some b₁, some b₂ =>
      let acc' := if b₁ == b₂ then acc else b₂
      ⟨0, workTwo r₁ r₂ (none, .pos) (none, .pos), none, some (.ltRun r₁ r₂ acc' y n)⟩
    | _, _ =>
      ⟨0, workTwo r₁ r₂ (none, .neg) (none, .neg), none, some (.rew2 r₁ r₂ (if acc then y else n))⟩
  | .guessRun r next, _, _ =>
    ⟨0, workOne r (none, .neg), none, some (.rew1 r next)⟩
  | .parseTag r last ok, inp, _ =>
    match inp with
    | none => stayAct none
    | some false => ⟨.pos, workStay, none, some (.parseFinish r (last == some false) ok)⟩
    | some true => ⟨.pos, workStay, none, some (.parseBit r ok)⟩
  | .parseBit r ok, inp, w =>
    match inp, w r with
    | some b, some _ =>
      ⟨.pos, workOne r (some (some b), .pos), none, some (.parseTag r (some b) ok)⟩
    | _, _ => stayAct none
  | .parseFinish r needOne ok, _, w =>
    if needOne then
      match w r with
      | some _ => ⟨0, workOne r (some (some true), .pos), none, some (.parseClear r ok)⟩
      | none => stayAct none
    else stayAct (some (.parseClear r ok))
  | .parseClear r ok, _, w =>
    match w r with
    | some _ => ⟨0, workOne r (some (some false), .pos), none, some (.parseClear r ok)⟩
    | none => ⟨0, workOne r (none, .neg), none, some (.rew1 r ok)⟩
  | .rew1 r dst, _, w =>
    match w r with
    | some _ => ⟨0, workOne r (none, .neg), none, some (.rew1 r dst)⟩
    | none => ⟨0, workOne r (none, .pos), none, some (.exec dst)⟩
  | .rew2 r₁ r₂ dst, _, w =>
    match w r₁ with
    | some _ => ⟨0, workTwo r₁ r₂ (none, .neg) (none, .neg), none, some (.rew2 r₁ r₂ dst)⟩
    | none => ⟨0, workTwo r₁ r₂ (none, .pos) (none, .pos), none, some (.exec dst)⟩

def compile {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) :
    MultiTapeNTM R Bool (CompState R L) where
  q₀ := .initScan
  Tr q inp w a :=
    match q with
    | .guessRun r next =>
      match w r with
      | some _ =>
        ∃ b : Bool, a = ⟨0, workOne r (some (some b), .pos), none, some (.guessRun r next)⟩
      | none => a = ⟨0, workOne r (none, .neg), none, some (.rew1 r next)⟩
    | _ => a = compileDet hR P q inp w

-- Section 4: Tape representation invariants and `O(log |x|)` space bound.

def TapeShape (m : ℕ) (tape : ℤ → Option Bool) : Prop :=
  ∀ z : ℤ, (tape z).isSome ↔ 0 ≤ z ∧ z < (m : ℤ)

theorem workTwo_fst_none {R : ℕ} (r₁ r₂ : Fin R) (m₁ m₂ : SignType) (r' : Fin R) :
    (workTwo r₁ r₂ (none, m₁) (none, m₂) r').1 = none := by
  unfold workTwo; split_ifs <;> rfl

theorem workOne_fst_none {R : ℕ} (r : Fin R) (m : SignType) (r' : Fin R) :
    (workOne r (none, m) r').1 = none := by
  unfold workOne workStay
  by_cases h : r' = r
  · subst h; simp
  · simp [Function.update_of_ne h]

def BinTape (n : ℕ) (tape : ℤ → Option Bool) : Prop :=
  ∀ z : ℤ, tape z =
    if 0 ≤ z ∧ z < (n.size : ℤ) then some (n.testBit z.toNat) else none

def TapeHolds (m : ℕ) (v : Fin (2 ^ m)) (tape : ℤ → Option Bool) : Prop :=
  ∀ z : ℤ, tape z =
    if 0 ≤ z ∧ z < (m : ℤ) then some (v.val.testBit z.toNat) else none

def ReadyCfg {R : ℕ} {L : Type} {x : List Bool} (regs : Fin R → Fin (2 ^ x.length.size))
    (c : Cfg R Bool (CompState R L) x) : Prop :=
  (∀ r : Fin R, TapeHolds x.length.size (regs r) (c.workTapes r) ∧ c.workTapePos r = 0) ∧
    c.output = []

private def InitIncInv {R : ℕ} {L : Type} (x : List Bool) (count j : ℕ)
    (c : Cfg R Bool (CompState R L) x) (hR : 0 < R) : Prop :=
  count < x.length ∧ j ≤ count.size ∧ c.inputPos.val = count + 2 ∧
  c.workTapePos ⟨0, hR⟩ = (j : ℤ) ∧
  (∀ i < j, count.testBit i = true) ∧
  (∀ z : ℤ, c.workTapes ⟨0, hR⟩ z =
    if 0 ≤ z ∧ z < (j : ℤ) then some false
    else if (j : ℤ) ≤ z ∧ z < (count.size : ℤ) then some (count.testBit z.toNat)
    else none) ∧
  (∀ r : Fin R, r ≠ ⟨0, hR⟩ → c.workTapePos r = 0 ∧ ∀ z, c.workTapes r z = none)

private def Phase2Shape {R : ℕ} {L : Type} {x : List Bool} (m : ℕ)
    (c : Cfg R Bool (CompState R L) x) : Prop :=
  0 < m ∧ (∀ r : Fin R, TapeShape m (c.workTapes r)) ∧
  match c.state with
  | some (.exec _) => ∀ r, c.workTapePos r = 0
  | some (.zeroRun r _) | some (.incRun r _ _ _) | some (.guessRun r _)
  | some (.parseTag r _ _) | some (.parseBit r _) | some (.parseFinish r _ _)
  | some (.parseClear r _) =>
      0 ≤ c.workTapePos r ∧ c.workTapePos r ≤ (m : ℤ) ∧ ∀ r' ≠ r, c.workTapePos r' = 0
  | some (.copyRun s d _) | some (.eqRun s d _ _ _) | some (.ltRun s d _ _ _) =>
      0 ≤ c.workTapePos s ∧ c.workTapePos s ≤ (m : ℤ) ∧
      c.workTapePos d = c.workTapePos s ∧ ∀ r', r' ≠ s → r' ≠ d → c.workTapePos r' = 0
  | some (.rew1 r _) =>
      -1 ≤ c.workTapePos r ∧ c.workTapePos r < (m : ℤ) ∧ ∀ r' ≠ r, c.workTapePos r' = 0
  | some (.rew2 r₁ r₂ _) =>
      -1 ≤ c.workTapePos r₁ ∧ c.workTapePos r₁ < (m : ℤ) ∧
      c.workTapePos r₂ = c.workTapePos r₁ ∧ ∀ r', r' ≠ r₁ → r' ≠ r₂ → c.workTapePos r' = 0
  | _ => ∀ r, -1 ≤ c.workTapePos r ∧ c.workTapePos r ≤ (m : ℤ)

private def MicroInv {R : ℕ} {L : Type} {x : List Bool} (hR : 0 < R)
    (c : Cfg R Bool (CompState R L) x) : Prop :=
  match c.state with
  | none => ∀ r : Fin R, c.workTapePos r ∈ window x.length.size
  | some .initScan =>
    ∃ count ≤ x.length, c.inputPos.val = count + 1 ∧
      BinTape count (c.workTapes ⟨0, hR⟩) ∧ c.workTapePos ⟨0, hR⟩ = 0 ∧
      (∀ r : Fin R, r ≠ ⟨0, hR⟩ → c.workTapePos r = 0 ∧ ∀ z, c.workTapes r z = none)
  | some .initInc => ∃ count j, InitIncInv x count j c hR
  | some .initIncRew =>
    ∃ count ≤ x.length, 0 < count ∧ c.inputPos.val = count + 1 ∧
      BinTape count (c.workTapes ⟨0, hR⟩) ∧
      -1 ≤ c.workTapePos ⟨0, hR⟩ ∧ c.workTapePos ⟨0, hR⟩ < (count.size : ℤ) ∧
      (∀ r : Fin R, r ≠ ⟨0, hR⟩ → c.workTapePos r = 0 ∧ ∀ z, c.workTapes r z = none)
  | some .initInRew =>
    0 < x.length ∧ BinTape x.length (c.workTapes ⟨0, hR⟩) ∧
      (∀ r : Fin R, c.workTapePos r = 0) ∧
      (∀ r : Fin R, r ≠ ⟨0, hR⟩ → ∀ z, c.workTapes r z = none)
  | some .initFmtRight =>
    ∃ j : ℕ, j ≤ x.length.size ∧ 0 < x.length ∧
      BinTape x.length (c.workTapes ⟨0, hR⟩) ∧
      (∀ r : Fin R, c.workTapePos r = (j : ℤ)) ∧
      (∀ r : Fin R, r ≠ ⟨0, hR⟩ → ∀ z : ℤ, c.workTapes r z =
        if 0 ≤ z ∧ z < (j : ℤ) then some false else none)
  | some .initFmtLeft =>
    0 < x.length ∧
      (∃ j : ℤ, -1 ≤ j ∧ j < (x.length.size : ℤ) ∧
        (∀ r : Fin R, c.workTapePos r = j) ∧
        TapeShape x.length.size (c.workTapes ⟨0, hR⟩) ∧
        (∀ r : Fin R, r ≠ ⟨0, hR⟩ → TapeShape x.length.size (c.workTapes r)))
  | some _ => Phase2Shape x.length.size c

private theorem microInv_inWindow {R : ℕ} {L : Type} {x : List Bool} (hR : 0 < R)
    {c : Cfg R Bool (CompState R L) x} (h : MicroInv hR c) (r : Fin R) :
    c.workTapePos r ∈ window x.length.size := by
  have hle_size : ∀ k ≤ x.length, k.size ≤ x.length.size := fun k hk =>
    Nat.size_le.mpr (lt_of_le_of_lt hk (Nat.size_le.mp (le_refl _)))
  rcases hq : c.state with _ | q
  · simp only [MicroInv, hq] at h; exact h r
  · cases q with
    | initScan =>
      simp only [MicroInv, hq] at h
      obtain ⟨_, _, _, _, h0, hrest⟩ := h
      by_cases hr : r = ⟨0, hR⟩
      · subst hr; rw [h0]; simp [window]
      · rw [(hrest r hr).1]; simp [window]
    | initInc =>
      simp only [MicroInv, hq] at h
      obtain ⟨count, j, hlt, hj, _, h0, _, _, hrest⟩ := h
      by_cases hr : r = ⟨0, hR⟩
      · subst hr
        have hsz : count.size ≤ x.length.size := hle_size count (le_of_lt hlt)
        rw [h0, mem_window]; omega
      · rw [(hrest r hr).1]; simp [window]
    | initIncRew =>
      simp only [MicroInv, hq] at h
      obtain ⟨count, hle, hpos, _, _, hlo, hhi, hrest⟩ := h
      by_cases hr : r = ⟨0, hR⟩
      · subst hr
        have hsz : count.size ≤ x.length.size := hle_size count hle
        have hsp : 0 < count.size := Nat.size_pos.mpr hpos
        rw [mem_window]; omega
      · rw [(hrest r hr).1]; simp [window]
    | initInRew =>
      simp only [MicroInv, hq] at h
      rw [h.2.2.1 r]; simp [window]
    | initFmtRight =>
      simp only [MicroInv, hq] at h
      obtain ⟨j, hj, _, _, hpos, _⟩ := h
      rw [hpos r, mem_window]; omega
    | initFmtLeft =>
      simp only [MicroInv, hq] at h
      obtain ⟨hxp, j, hlo, hhi, hpos, _, _⟩ := h
      have hsp : 0 < x.length.size := Nat.size_pos.mpr hxp
      rw [hpos r, mem_window]; omega
    | exec _ =>
      simp only [MicroInv, Phase2Shape, hq] at h
      rw [h.2.2 r]; simp [window]
    | zeroRun r₀ _ | incRun r₀ _ _ _ | guessRun r₀ _ | parseTag r₀ _ _ | parseBit r₀ _
    | parseFinish r₀ _ _ | parseClear r₀ _ | rew1 r₀ _ =>
      simp only [MicroInv, Phase2Shape, hq] at h
      obtain ⟨_, _, hlo, hhi, hoth⟩ := h
      rw [mem_window]
      by_cases hr : r = r₀
      · subst hr; omega
      · rw [hoth r hr]; omega
    | copyRun r₁ r₂ _ | eqRun r₁ r₂ _ _ _ | ltRun r₁ r₂ _ _ _ | rew2 r₁ r₂ _ =>
      simp only [MicroInv, Phase2Shape, hq] at h
      obtain ⟨_, _, hlo, hhi, heq, hoth⟩ := h
      rw [mem_window]
      by_cases hr1 : r = r₁
      · subst hr1; omega
      · by_cases hr2 : r = r₂
        · subst hr2; omega
        · rw [hoth r hr1 hr2]; omega

private theorem tapeShape_update_of_isSome {m : ℕ} {tape : ℤ → Option Bool}
    (ht : TapeShape m tape) {z : ℤ} (hz : (tape z).isSome) (b : Bool) :
    TapeShape m (Function.update tape z (some b)) := by
  intro w
  by_cases h : w = z
  · subst h; simp [(ht w).mp hz]
  · simp [Function.update_of_ne h, ht w]

private theorem binTape_inc_at {count j : ℕ} {tape : ℤ → Option Bool}
    (hj : j ≤ count.size) (hall : ∀ i < j, count.testBit i = true)
    (ht : ∀ z : ℤ, tape z =
      if 0 ≤ z ∧ z < (j : ℤ) then some false
      else if (j : ℤ) ≤ z ∧ z < (count.size : ℤ) then some (count.testBit z.toNat)
      else none)
    (hj_false : j = count.size ∨ count.testBit j = false) :
    BinTape (count + 1) (Function.update tape (j : ℤ) (some true)) := by
  have hcarryLt : ∀ i ≤ j, carryAt count i = true := fun i hi => by
    unfold carryAt; rw [decide_eq_true_iff]; intro k hk; exact hall k (lt_of_lt_of_le hk hi)
  have hcarryGt : ∀ i > j, carryAt count i = false := fun i hi => by
    unfold carryAt; rw [decide_eq_false_iff_not]
    intro h
    have hbj := h j hi
    rcases hj_false with rfl | hbf
    · have := Nat.testBit_lt_two_pow (Nat.size_le.mp (le_refl count.size))
      rw [this] at hbj; exact Bool.false_ne_true hbj
    · rw [hbf] at hbj; exact Bool.false_ne_true hbj
  have hsz : (count + 1).size = if j = count.size then count.size + 1 else count.size := by
    by_cases hjeq : j = count.size
    · rw [ite_eq_left hjeq]
      have hpow : count + 1 = 2 ^ count.size := by
        rw [← carryAt_eq_true_iff_of_lt (Nat.size_le.mp (le_refl count.size))]
        exact hjeq ▸ hcarryLt j (le_refl j)
      rw [hpow, Nat.size_pow]
    · rw [ite_eq_right hjeq]
      have hlt : count + 1 < 2 ^ count.size := by
        have hle := Nat.size_le.mp (le_refl count.size)
        have hne : count + 1 ≠ 2 ^ count.size := by
          intro heq
          have := (carryAt_eq_true_iff_of_lt hle).mpr heq
          have hgt : count.size > j := by omega
          rw [hcarryGt count.size hgt] at this; exact Bool.false_ne_true this
        omega
      have hle1 : (count + 1).size ≤ count.size := Nat.size_le.mpr hlt
      have hle2 : count.size ≤ (count + 1).size :=
        Nat.size_le.mpr (lt_of_le_of_lt (Nat.le_succ count) (Nat.size_le.mp (le_refl _)))
      omega
  intro z
  by_cases hzj : z = (j : ℤ)
  · subst hzj
    rw [Function.update_self]
    have hltz : (0 : ℤ) ≤ j ∧ (j : ℤ) < ((count + 1).size : ℤ) := by
      rw [hsz]; split_ifs <;> omega
    rw [ite_eq_left hltz]
    congr 1
    simp only [Int.toNat_natCast, testBit_add_one, hcarryLt j (le_refl j)]
    rcases hj_false with rfl | hbf
    · rw [Nat.testBit_lt_two_pow (Nat.size_le.mp (le_refl count.size))]; rfl
    · rw [hbf]; rfl
  · rw [Function.update_of_ne hzj, ht z]
    by_cases hz0 : 0 ≤ z
    · by_cases hzlt : z < (j : ℤ)
      · have hltz : 0 ≤ z ∧ z < ((count + 1).size : ℤ) := by rw [hsz]; split_ifs <;> omega
        rw [ite_eq_left ⟨hz0, hzlt⟩, ite_eq_left hltz]
        congr 1
        have hltNat : z.toNat < j := by omega
        rw [testBit_add_one, hall z.toNat hltNat, hcarryLt z.toNat (le_of_lt hltNat)]; rfl
      · by_cases hzsz : z < (count.size : ℤ)
        · have hltz : 0 ≤ z ∧ z < ((count + 1).size : ℤ) := by rw [hsz]; split_ifs <;> omega
          have hgtNat : z.toNat > j := by omega
          rw [ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_left hltz]
          congr 1
          rw [testBit_add_one, hcarryGt z.toNat hgtNat, Bool.xor_false]
        · have hgez : ¬ (0 ≤ z ∧ z < ((count + 1).size : ℤ)) := by
            rw [hsz]; split_ifs <;> omega
          rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right hgez]
    · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

private theorem microInv_step {R : ℕ} {L : Type} {x : List Bool} (hR : 0 < R)
    (P : RegProg R L) {c c' : Cfg R Bool (CompState R L) x}
    (hinv : MicroInv hR c) (hstep : (compile hR P).Step c c') :
    MicroInv hR c' := by
  have hle_size : ∀ k ≤ x.length, k.size ≤ x.length.size := fun k hk =>
    Nat.size_le.mpr (lt_of_le_of_lt hk (Nat.size_le.mp (le_refl _)))
  rcases hq : c.state with _ | q
  · have heq := (MultiTapeNTM.step_of_halt hq).mp hstep
    rw [heq]; exact hinv
  · simp only [MultiTapeNTM.Step, hq] at hstep
    obtain ⟨act, hTr, rfl⟩ := hstep
    cases q with
    | initScan =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, hq] at hinv
      obtain ⟨count, hle, hinp, hbin, hpos0, hrest⟩ := hinv
      cases hsym : c.inputSymbol with
      | none =>
        have hcnt : count = x.length := by
          by_contra hne
          have hlt : count < x.length := by omega
          have h1 := inputSymbolInner (cfg := c) count (by omega) hlt
          rw [hsym] at h1; cases h1
        subst hcnt
        cases hw0 : c.workTapeSymbols ⟨0, hR⟩ with
        | none =>
          simp only [compileDet, hw0, stayAct, Action.apply, MicroInv]
          intro r
          by_cases hr : r = ⟨0, hR⟩
          · subst hr; simp [workStay, hpos0, window]
          · simp [workStay, (hrest r hr).1, window]
        | some b =>
          have hpos_x : 0 < x.length := by
            have h1 := hbin 0
            rw [Cfg.workTapeSymbols, hpos0] at hw0
            rw [hw0] at h1
            split_ifs at h1 with h0
            by_contra hx0
            have hx : x.length = 0 := by omega
            rw [hx] at h0; simp at h0
          simp only [compileDet, hw0, Action.apply, MicroInv]
          refine ⟨hpos_x, hbin, fun r => ?_, fun r hr => (hrest r hr).2⟩
          by_cases hr : r = ⟨0, hR⟩
          · subst hr; simp [workStay, hpos0]
          · simp [workStay, (hrest r hr).1]
      | some b =>
        have hlt : count < x.length := by
          by_contra hge
          have heq : count = x.length := by omega
          have h1 := inputSymbol_eq_none_of_boundary (cfg := c) (Or.inr (by omega))
          rw [hsym] at h1; cases h1
        simp only [compileDet, Action.apply, MicroInv, InitIncInv, workStay]
        refine ⟨count, 0, hlt, Nat.zero_le _, ?_, by simp [hpos0],
          fun _ hi => absurd hi (Nat.not_lt_zero _), fun z => ?_, fun r hr => by
            simp [(hrest r hr).1, (hrest r hr).2]⟩
        · rw [moveInputPos_pos_of_ne_right _ (by omega)]; simp; omega
        · rw [hbin z]; split_ifs <;> try rfl
          all_goals omega
    | initInc =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, hq, InitIncInv] at hinv
      obtain ⟨count, j, hlt, hj, hinp, hpos0, hall, htape0, hrest⟩ := hinv
      have hsym0 : c.workTapeSymbols ⟨0, hR⟩ =
          if j < count.size then some (count.testBit j) else none := by
        rw [Cfg.workTapeSymbols, hpos0, htape0 (j : ℤ)]
        split_ifs <;> simp_all
      cases hw0 : c.workTapeSymbols ⟨0, hR⟩ with
      | none =>
        have hjeq : j = count.size := by
          rw [hw0] at hsym0
          split_ifs at hsym0 with h1
          omega
        have hbin' := binTape_inc_at hj hall htape0 (Or.inl hjeq)
        have hsz' : (count + 1).size = count.size + 1 := by
          have h1 := hbin' count.size
          have h2 : Function.update (c.workTapes ⟨0, hR⟩) (j : ℤ) (some true) (count.size : ℤ) =
              some true := by rw [← hjeq, Function.update_self]
          rw [h2] at h1
          have hge : count.size < (count + 1).size := by
            split_ifs at h1 with hlt'
            omega
          have hle1 : (count + 1).size ≤ count.size + 1 := by
            apply Nat.size_le.mpr
            have := Nat.size_le.mp (le_refl count.size)
            rw [Nat.pow_succ']; omega
          omega
        simp only [compileDet, hw0, Action.apply, MicroInv, workOne, Function.update_self,
          SignType.cast]
        refine ⟨count + 1, by omega, by omega, by simpa using hinp, hpos0 ▸ hbin',
          by omega, by omega, fun r hr => by
            simp [workStay, Function.update_of_ne hr, (hrest r hr).1, (hrest r hr).2]⟩
      | some b =>
        have hjlt : j < count.size := by
          rw [hw0] at hsym0
          split_ifs at hsym0 with h1
          exact h1
        have hbit : count.testBit j = b := by
          rw [hw0, ite_eq_left hjlt] at hsym0; exact (Option.some.inj hsym0).symm
        cases b with
        | false =>
          have hbin' := binTape_inc_at hj hall htape0 (Or.inr hbit)
          have hsz' : 0 < (count + 1).size := Nat.size_pos.mpr (by omega)
          have hle_sz : count.size ≤ (count + 1).size :=
            Nat.size_le.mpr (lt_of_le_of_lt (Nat.le_succ count) (Nat.size_le.mp (le_refl _)))
          simp only [compileDet, hw0, Action.apply, MicroInv, workOne, Function.update_self,
            SignType.cast]
          refine ⟨count + 1, by omega, by omega, by simpa using hinp, hpos0 ▸ hbin',
            by omega, by omega, fun r hr => by
              simp [workStay, Function.update_of_ne hr, (hrest r hr).1, (hrest r hr).2]⟩
        | true =>
          simp only [compileDet, hw0, Action.apply, MicroInv, InitIncInv, workOne,
            Function.update_self]
          refine ⟨count, j + 1, hlt, by omega, by simpa using hinp, by simp [hpos0],
            fun i hi => ?_, fun z => ?_, fun r hr => by
              simp [workStay, Function.update_of_ne hr, (hrest r hr).1, (hrest r hr).2]⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | rfl
            · exact hall i hlt'
            · exact hbit
          · by_cases hz : z = (j : ℤ)
            · subst hz; simp [hpos0]
            · rw [hpos0, Function.update_of_ne hz, htape0 z]
              split_ifs <;> try rfl
              all_goals omega
    | initIncRew =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, hq] at hinv
      obtain ⟨count, hle, hpos, hinp, hbin, hlo, hhi, hrest⟩ := hinv
      cases hw0 : c.workTapeSymbols ⟨0, hR⟩ with
      | some b =>
        have hnn : 0 ≤ c.workTapePos ⟨0, hR⟩ := by
          have h1 := hbin (c.workTapePos ⟨0, hR⟩)
          rw [Cfg.workTapeSymbols] at hw0; rw [hw0] at h1
          split_ifs at h1 with h0
          exact h0.1
        simp only [compileDet, hw0, Action.apply, MicroInv, workOne, Function.update_self,
          SignType.cast, moveInputPos_zero]
        refine ⟨count, hle, hpos, hinp, hbin, by omega, by omega,
          fun r hr => by simp [workStay, Function.update_of_ne hr, (hrest r hr).1, (hrest r hr).2]⟩
      | none =>
        have hneg : c.workTapePos ⟨0, hR⟩ = -1 := by
          have h1 := hbin (c.workTapePos ⟨0, hR⟩)
          rw [Cfg.workTapeSymbols] at hw0; rw [hw0] at h1
          split_ifs at h1 with h0
          omega
        simp only [compileDet, hw0, Action.apply, MicroInv, workOne, Function.update_self,
          SignType.cast, moveInputPos_zero]
        refine ⟨count, hle, hinp, hbin, by simp [hneg],
          fun r hr => by simp [workStay, Function.update_of_ne hr, (hrest r hr).1, (hrest r hr).2]⟩
    | initInRew =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, hq] at hinv
      obtain ⟨hpos, hbin, hposAll, hrest⟩ := hinv
      cases hsym : c.inputSymbol with
      | some b =>
        simp only [compileDet, Action.apply, MicroInv, workStay]
        exact ⟨hpos, hbin, fun r => by simp [hposAll r], hrest⟩
      | none =>
        simp only [compileDet, Action.apply, MicroInv, workStay]
        refine ⟨0, Nat.zero_le _, hpos, hbin, fun r => by simp [hposAll r], fun r hr z => ?_⟩
        rw [hrest r hr z]; split_ifs <;> [omega; rfl]
    | initFmtRight =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, hq] at hinv
      obtain ⟨j, hj, hpos, hbin, hposAll, hrest⟩ := hinv
      have hsym0 : c.workTapeSymbols ⟨0, hR⟩ =
          if j < x.length.size then some (x.length.testBit j) else none := by
        rw [Cfg.workTapeSymbols, hposAll ⟨0, hR⟩, hbin (j : ℤ)]
        split_ifs <;> simp_all
      cases hw0 : c.workTapeSymbols ⟨0, hR⟩ with
      | some b =>
        have hjlt : j < x.length.size := by
          rw [hw0] at hsym0
          split_ifs at hsym0 with h1
          exact h1
        simp only [compileDet, hw0, Action.apply, MicroInv]
        refine ⟨j + 1, by omega, hpos, by simpa using hbin, fun r => ?_, fun r hr z => ?_⟩
        · by_cases hr0 : r = ⟨0, hR⟩
          · subst hr0; simp [hposAll ⟨0, hR⟩]
          · simp [hr0, hposAll r]
        · simp only [hr, ↓reduceIte, hposAll r]
          by_cases hz : z = (j : ℤ)
          · subst hz; simp
          · rw [Function.update_of_ne hz, hrest r hr z]; split_ifs <;> try rfl
            all_goals omega
      | none =>
        have hjeq : j = x.length.size := by
          rw [hw0] at hsym0
          split_ifs at hsym0 with h1
          omega
        have hszPos : 0 < x.length.size := Nat.size_pos.mpr hpos
        simp only [compileDet, hw0, Action.apply, MicroInv, SignType.cast]
        refine ⟨hpos, (x.length.size : ℤ) - 1, by omega, by omega,
          fun r => by rw [hposAll r, hjeq]; omega, fun z => ?_, fun r hr z => ?_⟩
        · rw [hbin z]; split_ifs <;> simp_all
        · rw [hrest r hr z, hjeq]; split_ifs <;> simp_all
    | initFmtLeft =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, hq] at hinv
      obtain ⟨hpos, j, hlo, hhi, hposAll, hsh0, hshRest⟩ := hinv
      have hszPos : 0 < x.length.size := Nat.size_pos.mpr hpos
      cases hw0 : c.workTapeSymbols ⟨0, hR⟩ with
      | some b =>
        rw [Cfg.workTapeSymbols, hposAll ⟨0, hR⟩] at hw0
        have hnn : 0 ≤ j := ((hsh0 j).mp (by simp [hw0])).1
        simp only [compileDet, Cfg.workTapeSymbols, hposAll ⟨0, hR⟩, hw0, Action.apply, MicroInv]
        refine ⟨hpos, j - 1, by omega, by omega, fun r => ?_, ?_, fun r hr => ?_⟩
        · by_cases hr0 : r = ⟨0, hR⟩
          · subst hr0; simp [hposAll ⟨0, hR⟩]; omega
          · simp [hr0, hposAll r]; omega
        · simp only [↓reduceIte]
          exact tapeShape_update_of_isSome hsh0 (by rw [hsh0]; exact ⟨hnn, hhi⟩) false
        · simp only [hr, ↓reduceIte]; exact hshRest r hr
      | none =>
        rw [Cfg.workTapeSymbols, hposAll ⟨0, hR⟩] at hw0
        have hneg : j = -1 := by
          by_contra hne
          have his : (c.workTapes ⟨0, hR⟩ j).isSome := (hsh0 j).mpr ⟨by omega, hhi⟩
          simp [hw0] at his
        simp only [compileDet, Cfg.workTapeSymbols, hposAll ⟨0, hR⟩, hw0, Action.apply, MicroInv,
          Phase2Shape, SignType.cast]
        refine ⟨hszPos, fun r => ?_, fun r => by rw [hposAll r, hneg]; omega⟩
        by_cases hr0 : r = ⟨0, hR⟩
        · subst hr0; exact hsh0
        · exact hshRest r hr0
    | exec l =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, Phase2Shape, hq] at hinv
      obtain ⟨hm, hshape, hpos0⟩ := hinv
      cases hi : P.inst l with
      | accept =>
        simp only [compileDet, hi, Action.apply, MicroInv, workStay]
        intro r; rw [hpos0 r]; simp [window]
      | reject =>
        simp only [compileDet, hi, stayAct, Action.apply, MicroInv, workStay]
        intro r; rw [hpos0 r]; simp [window]
      | inBranch nn nf nt =>
        cases hsym : c.inputSymbol with
        | none =>
          simp only [compileDet, hi, stayAct, Action.apply, MicroInv, Phase2Shape, workStay]
          exact ⟨hm, hshape, fun r => by simp [hpos0 r]⟩
        | some b =>
          cases b <;>
          · simp only [compileDet, hi, stayAct, Action.apply, MicroInv, Phase2Shape, workStay]
            exact ⟨hm, hshape, fun r => by simp [hpos0 r]⟩
      | _ =>
        simp only [compileDet, hi, stayAct, Action.apply, MicroInv, Phase2Shape, workStay]
        refine ⟨hm, hshape, ?_⟩
        simp [hpos0]
    | zeroRun r next =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, Phase2Shape, hq] at hinv
      obtain ⟨hm, hshape, hlo, hhi, hoth⟩ := hinv
      cases hw : c.workTapeSymbols r with
      | some b =>
        rw [Cfg.workTapeSymbols] at hw
        have hlt : c.workTapePos r < (x.length.size : ℤ) :=
          ((hshape r _).mp (by simp [hw])).2
        simp only [compileDet, Cfg.workTapeSymbols, hw, Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => ?_, by simp [workOne]; omega, by simp [workOne]; omega,
          fun r' hne => by simp [workOne, Function.update_of_ne hne, workStay, hoth r' hne]⟩
        by_cases heq : r' = r
        · subst heq; simp only [workOne, Function.update_self]
          exact tapeShape_update_of_isSome (hshape r') (by simp [hw]) false
        · simp only [workOne, Function.update_of_ne heq, workStay]; exact hshape r'
      | none =>
        rw [Cfg.workTapeSymbols] at hw
        have hge : c.workTapePos r = (x.length.size : ℤ) := by
          have hnot := mt (hshape r (c.workTapePos r)).mpr (by simp [hw]); omega
        simp only [compileDet, Cfg.workTapeSymbols, hw, Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => by simp [workOne_fst_none, hshape r'],
          by simp [workOne]; omega, by simp [workOne]; omega,
          fun r' hne => by simp [workOne, Function.update_of_ne hne, workStay, hoth r' hne]⟩
    | incRun r b ok ov =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, Phase2Shape, hq] at hinv
      obtain ⟨hm, hshape, hlo, hhi, hoth⟩ := hinv
      cases hw : c.workTapeSymbols r with
      | some bit =>
        rw [Cfg.workTapeSymbols] at hw
        have hlt : c.workTapePos r < (x.length.size : ℤ) :=
          ((hshape r _).mp (by simp [hw])).2
        simp only [compileDet, Cfg.workTapeSymbols, hw, Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => ?_, by simp [workOne]; omega, by simp [workOne]; omega,
          fun r' hne => by simp [workOne, Function.update_of_ne hne, workStay, hoth r' hne]⟩
        by_cases heq : r' = r
        · subst heq; simp only [workOne, Function.update_self]
          exact tapeShape_update_of_isSome (hshape r') (by simp [hw]) _
        · simp only [workOne, Function.update_of_ne heq, workStay]; exact hshape r'
      | none =>
        rw [Cfg.workTapeSymbols] at hw
        have hge : c.workTapePos r = (x.length.size : ℤ) := by
          have hnot := mt (hshape r (c.workTapePos r)).mpr (by simp [hw]); omega
        simp only [compileDet, Cfg.workTapeSymbols, hw, Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => by simp [workOne_fst_none, hshape r'],
          by simp [workOne]; omega, by simp [workOne]; omega,
          fun r' hne => by simp [workOne, Function.update_of_ne hne, workStay, hoth r' hne]⟩
    | copyRun s d next =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, Phase2Shape, hq] at hinv
      obtain ⟨hm, hshape, hlo, hhi, heqp, hoth⟩ := hinv
      cases hw : c.workTapeSymbols s with
      | some bit =>
        rw [Cfg.workTapeSymbols] at hw
        have hlt : c.workTapePos s < (x.length.size : ℤ) :=
          ((hshape s _).mp (by simp [hw])).2
        simp only [compileDet, Cfg.workTapeSymbols, hw, Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => ?_,
          by by_cases hsd : s = d <;> simp [workTwo, hsd] <;> omega,
          by by_cases hsd : s = d <;> simp [workTwo, hsd] <;> omega,
          by by_cases hsd : s = d <;> simp [workTwo, hsd, heqp],
          fun r' h1 h2 => by simp [workTwo, h1, h2, hoth r' h1 h2]⟩
        by_cases hd : r' = d
        · subst hd; simp only [workTwo, ↓reduceIte]
          exact tapeShape_update_of_isSome (hshape r') (by rw [hshape r', heqp]; omega) _
        · by_cases hs : r' = s
          · subst hs; simp only [workTwo, hd, ↓reduceIte]; exact hshape r'
          · simp only [workTwo, hd, hs, ↓reduceIte]; exact hshape r'
      | none =>
        rw [Cfg.workTapeSymbols] at hw
        have hge : c.workTapePos s = (x.length.size : ℤ) := by
          have hnot := mt (hshape s (c.workTapePos s)).mpr (by simp [hw]); omega
        simp only [compileDet, Cfg.workTapeSymbols, hw, Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => by simp [workTwo_fst_none, hshape r'],
          by by_cases hsd : s = d <;> simp [workTwo, hsd] <;> omega,
          by by_cases hsd : s = d <;> simp [workTwo, hsd] <;> omega,
          by by_cases hsd : s = d <;> simp [workTwo, hsd, heqp],
          fun r' h1 h2 => by simp [workTwo, h1, h2, hoth r' h1 h2]⟩
    | eqRun r₁ r₂ acc y n =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, Phase2Shape, hq] at hinv
      obtain ⟨hm, hshape, hlo, hhi, heqp, hoth⟩ := hinv
      cases hw1 : c.workTapeSymbols r₁ <;> cases hw2 : c.workTapeSymbols r₂
      · rw [Cfg.workTapeSymbols] at hw1
        have hge : c.workTapePos r₁ = (x.length.size : ℤ) := by
          have hnot := mt (hshape r₁ (c.workTapePos r₁)).mpr (by simp [hw1]); omega
        simp only [compileDet, Cfg.workTapeSymbols, hw1, Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => by simp [workTwo_fst_none, hshape r'],
          by by_cases h12 : r₁ = r₂ <;> simp [workTwo, h12] <;> omega,
          by by_cases h12 : r₁ = r₂ <;> simp [workTwo, h12] <;> omega,
          by by_cases h12 : r₁ = r₂ <;> simp [workTwo, h12, heqp],
          fun r' h1 h2 => by simp [workTwo, h1, h2, hoth r' h1 h2]⟩
      · exfalso
        rw [Cfg.workTapeSymbols] at hw1 hw2
        have h1 := (hshape r₂ (c.workTapePos r₂)).mp (by simp [hw2])
        rw [heqp] at h1
        have h2 := (hshape r₁ (c.workTapePos r₁)).mpr h1
        rw [hw1] at h2; cases h2
      · exfalso
        rw [Cfg.workTapeSymbols] at hw1 hw2
        have h1 := (hshape r₁ (c.workTapePos r₁)).mp (by simp [hw1])
        rw [← heqp] at h1
        have h2 := (hshape r₂ (c.workTapePos r₂)).mpr h1
        rw [hw2] at h2; cases h2
      · rw [Cfg.workTapeSymbols] at hw1 hw2
        have hlt : c.workTapePos r₁ < (x.length.size : ℤ) :=
          ((hshape r₁ _).mp (by simp [hw1])).2
        simp only [compileDet, Cfg.workTapeSymbols, hw1, hw2, Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => by simp [workTwo_fst_none, hshape r'],
          by by_cases h12 : r₁ = r₂ <;> simp [workTwo, h12] <;> omega,
          by by_cases h12 : r₁ = r₂ <;> simp [workTwo, h12] <;> omega,
          by by_cases h12 : r₁ = r₂ <;> simp [workTwo, h12, heqp],
          fun r' h1 h2 => by simp [workTwo, h1, h2, hoth r' h1 h2]⟩
    | ltRun r₁ r₂ acc y n =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, Phase2Shape, hq] at hinv
      obtain ⟨hm, hshape, hlo, hhi, heqp, hoth⟩ := hinv
      cases hw1 : c.workTapeSymbols r₁ <;> cases hw2 : c.workTapeSymbols r₂
      · rw [Cfg.workTapeSymbols] at hw1
        have hge : c.workTapePos r₁ = (x.length.size : ℤ) := by
          have hnot := mt (hshape r₁ (c.workTapePos r₁)).mpr (by simp [hw1]); omega
        simp only [compileDet, Cfg.workTapeSymbols, hw1, Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => by simp [workTwo_fst_none, hshape r'],
          by by_cases h12 : r₁ = r₂ <;> simp [workTwo, h12] <;> omega,
          by by_cases h12 : r₁ = r₂ <;> simp [workTwo, h12] <;> omega,
          by by_cases h12 : r₁ = r₂ <;> simp [workTwo, h12, heqp],
          fun r' h1 h2 => by simp [workTwo, h1, h2, hoth r' h1 h2]⟩
      · exfalso
        rw [Cfg.workTapeSymbols] at hw1 hw2
        have h1 := (hshape r₂ (c.workTapePos r₂)).mp (by simp [hw2])
        rw [heqp] at h1
        have h2 := (hshape r₁ (c.workTapePos r₁)).mpr h1
        rw [hw1] at h2; cases h2
      · exfalso
        rw [Cfg.workTapeSymbols] at hw1 hw2
        have h1 := (hshape r₁ (c.workTapePos r₁)).mp (by simp [hw1])
        rw [← heqp] at h1
        have h2 := (hshape r₂ (c.workTapePos r₂)).mpr h1
        rw [hw2] at h2; cases h2
      · rw [Cfg.workTapeSymbols] at hw1 hw2
        have hlt : c.workTapePos r₁ < (x.length.size : ℤ) :=
          ((hshape r₁ _).mp (by simp [hw1])).2
        simp only [compileDet, Cfg.workTapeSymbols, hw1, hw2, Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => by simp [workTwo_fst_none, hshape r'],
          by by_cases h12 : r₁ = r₂ <;> simp [workTwo, h12] <;> omega,
          by by_cases h12 : r₁ = r₂ <;> simp [workTwo, h12] <;> omega,
          by by_cases h12 : r₁ = r₂ <;> simp [workTwo, h12, heqp],
          fun r' h1 h2 => by simp [workTwo, h1, h2, hoth r' h1 h2]⟩
    | guessRun r next =>
      simp only [MicroInv, Phase2Shape, hq] at hinv
      obtain ⟨hm, hshape, hlo, hhi, hoth⟩ := hinv
      simp only [compile] at hTr
      cases hw : c.workTapeSymbols r with
      | some _ =>
        rw [hw] at hTr
        obtain ⟨b, rfl⟩ := hTr
        rw [Cfg.workTapeSymbols] at hw
        have hlt : c.workTapePos r < (x.length.size : ℤ) :=
          ((hshape r _).mp (by simp [hw])).2
        simp only [Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => ?_, by simp [workOne]; omega, by simp [workOne]; omega,
          fun r' hne => by simp [workOne, Function.update_of_ne hne, workStay, hoth r' hne]⟩
        by_cases heq : r' = r
        · subst heq; simp only [workOne, Function.update_self]
          exact tapeShape_update_of_isSome (hshape r') (by simp [hw]) b
        · simp only [workOne, Function.update_of_ne heq, workStay]; exact hshape r'
      | none =>
        rw [hw] at hTr; subst hTr
        rw [Cfg.workTapeSymbols] at hw
        have hge : c.workTapePos r = (x.length.size : ℤ) := by
          have hnot := mt (hshape r (c.workTapePos r)).mpr (by simp [hw]); omega
        simp only [Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => by simp [workOne_fst_none, hshape r'],
          by simp [workOne]; omega, by simp [workOne]; omega,
          fun r' hne => by simp [workOne, Function.update_of_ne hne, workStay, hoth r' hne]⟩
    | parseTag r last ok =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, Phase2Shape, hq] at hinv
      obtain ⟨hm, hshape, hlo, hhi, hoth⟩ := hinv
      cases hsym : c.inputSymbol with
      | none =>
        simp only [compileDet, stayAct, Action.apply, MicroInv, workStay]
        intro r'; by_cases hr : r' = r
        · subst hr; rw [mem_window]; simp; omega
        · simp [hoth r' hr, window]
      | some b =>
        cases b with
        | false =>
          simp only [compileDet, Action.apply, MicroInv, Phase2Shape, workStay]
          exact ⟨hm, hshape, by simpa using hlo, by simpa using hhi,
            fun r' hne => by simp [hoth r' hne]⟩
        | true =>
          simp only [compileDet, Action.apply, MicroInv, Phase2Shape, workStay]
          exact ⟨hm, hshape, by simpa using hlo, by simpa using hhi,
            fun r' hne => by simp [hoth r' hne]⟩
    | parseBit r ok =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, Phase2Shape, hq] at hinv
      obtain ⟨hm, hshape, hlo, hhi, hoth⟩ := hinv
      cases hsym : c.inputSymbol <;> cases hw : c.workTapeSymbols r
      · simp only [compileDet, stayAct, Action.apply, MicroInv, workStay]
        intro r'; by_cases hr : r' = r
        · subst hr; rw [mem_window]; simp; omega
        · simp [hoth r' hr, window]
      · simp only [compileDet, stayAct, Action.apply, MicroInv, workStay]
        intro r'; by_cases hr : r' = r
        · subst hr; rw [mem_window]; simp; omega
        · simp [hoth r' hr, window]
      · simp only [compileDet, hw, stayAct, Action.apply, MicroInv, workStay]
        intro r'; by_cases hr : r' = r
        · subst hr; rw [mem_window]; simp; omega
        · simp [hoth r' hr, window]
      · rw [Cfg.workTapeSymbols] at hw
        have hlt : c.workTapePos r < (x.length.size : ℤ) :=
          ((hshape r _).mp (by simp [hw])).2
        simp only [compileDet, Cfg.workTapeSymbols, hw, Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => ?_, by simp [workOne]; omega, by simp [workOne]; omega,
          fun r' hne => by simp [workOne, Function.update_of_ne hne, workStay, hoth r' hne]⟩
        by_cases heq : r' = r
        · subst heq; simp only [workOne, Function.update_self]
          exact tapeShape_update_of_isSome (hshape r') (by simp [hw]) _
        · simp only [workOne, Function.update_of_ne heq, workStay]; exact hshape r'
    | parseFinish r needOne ok =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, Phase2Shape, hq] at hinv
      obtain ⟨hm, hshape, hlo, hhi, hoth⟩ := hinv
      cases needOne with
      | false =>
        simp only [compileDet, Bool.false_eq_true, ↓reduceIte, stayAct, Action.apply, MicroInv,
          Phase2Shape, workStay]
        exact ⟨hm, hshape, by simpa using hlo, by simpa using hhi,
          fun r' hne => by simp [hoth r' hne]⟩
      | true =>
        cases hw : c.workTapeSymbols r with
        | none =>
          simp only [compileDet, ↓reduceIte, hw, stayAct, Action.apply, MicroInv, workStay]
          intro r'; by_cases hr : r' = r
          · subst hr; rw [mem_window]; simp; omega
          · simp [hoth r' hr, window]
        | some _ =>
          rw [Cfg.workTapeSymbols] at hw
          have hlt : c.workTapePos r < (x.length.size : ℤ) :=
            ((hshape r _).mp (by simp [hw])).2
          simp only [compileDet, ↓reduceIte, Cfg.workTapeSymbols, hw, Action.apply, MicroInv,
            Phase2Shape]
          refine ⟨hm, fun r' => ?_, by simp [workOne]; omega, by simp [workOne]; omega,
            fun r' hne => by simp [workOne, Function.update_of_ne hne, workStay, hoth r' hne]⟩
          by_cases heq : r' = r
          · subst heq; simp only [workOne, Function.update_self]
            exact tapeShape_update_of_isSome (hshape r') (by simp [hw]) _
          · simp only [workOne, Function.update_of_ne heq, workStay]; exact hshape r'
    | parseClear r ok =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, Phase2Shape, hq] at hinv
      obtain ⟨hm, hshape, hlo, hhi, hoth⟩ := hinv
      cases hw : c.workTapeSymbols r with
      | some _ =>
        rw [Cfg.workTapeSymbols] at hw
        have hlt : c.workTapePos r < (x.length.size : ℤ) :=
          ((hshape r _).mp (by simp [hw])).2
        simp only [compileDet, Cfg.workTapeSymbols, hw, Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => ?_, by simp [workOne]; omega, by simp [workOne]; omega,
          fun r' hne => by simp [workOne, Function.update_of_ne hne, workStay, hoth r' hne]⟩
        by_cases heq : r' = r
        · subst heq; simp only [workOne, Function.update_self]
          exact tapeShape_update_of_isSome (hshape r') (by simp [hw]) _
        · simp only [workOne, Function.update_of_ne heq, workStay]; exact hshape r'
      | none =>
        rw [Cfg.workTapeSymbols] at hw
        have hge : c.workTapePos r = (x.length.size : ℤ) := by
          have hnot := mt (hshape r (c.workTapePos r)).mpr (by simp [hw]); omega
        simp only [compileDet, Cfg.workTapeSymbols, hw, Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => by simp [workOne_fst_none, hshape r'],
          by simp [workOne]; omega, by simp [workOne]; omega,
          fun r' hne => by simp [workOne, Function.update_of_ne hne, workStay, hoth r' hne]⟩
    | rew1 r dst =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, Phase2Shape, hq] at hinv
      obtain ⟨hm, hshape, hlo, hhi, hoth⟩ := hinv
      cases hw : c.workTapeSymbols r with
      | some _ =>
        rw [Cfg.workTapeSymbols] at hw
        have hnn : 0 ≤ c.workTapePos r := ((hshape r _).mp (by simp [hw])).1
        simp only [compileDet, Cfg.workTapeSymbols, hw, Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => by simp [workOne_fst_none, hshape r'],
          by simp [workOne]; omega, by simp [workOne]; omega,
          fun r' hne => by simp [workOne, Function.update_of_ne hne, workStay, hoth r' hne]⟩
      | none =>
        rw [Cfg.workTapeSymbols] at hw
        have hneg : c.workTapePos r = -1 := by
          have hnot := mt (hshape r (c.workTapePos r)).mpr (by simp [hw]); omega
        simp only [compileDet, Cfg.workTapeSymbols, hw, Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => by simp [workOne_fst_none, hshape r'], fun r' => ?_⟩
        by_cases heq : r' = r
        · subst heq; simp [workOne, hneg]
        · simp [workOne, Function.update_of_ne heq, workStay, hoth r' heq]
    | rew2 r₁ r₂ dst =>
      simp only [compile] at hTr; subst hTr
      simp only [MicroInv, Phase2Shape, hq] at hinv
      obtain ⟨hm, hshape, hlo, hhi, heqp, hoth⟩ := hinv
      cases hw : c.workTapeSymbols r₁ with
      | some _ =>
        rw [Cfg.workTapeSymbols] at hw
        have hnn : 0 ≤ c.workTapePos r₁ := ((hshape r₁ _).mp (by simp [hw])).1
        simp only [compileDet, Cfg.workTapeSymbols, hw, Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => by simp [workTwo_fst_none, hshape r'],
          by by_cases h12 : r₁ = r₂ <;> simp [workTwo, h12] <;> omega,
          by by_cases h12 : r₁ = r₂ <;> simp [workTwo, h12] <;> omega,
          by by_cases h12 : r₁ = r₂ <;> simp [workTwo, h12, heqp],
          fun r' h1 h2 => by simp [workTwo, h1, h2, hoth r' h1 h2]⟩
      | none =>
        rw [Cfg.workTapeSymbols] at hw
        have hneg : c.workTapePos r₁ = -1 := by
          have hnot := mt (hshape r₁ (c.workTapePos r₁)).mpr (by simp [hw]); omega
        simp only [compileDet, Cfg.workTapeSymbols, hw, Action.apply, MicroInv, Phase2Shape]
        refine ⟨hm, fun r' => by simp [workTwo_fst_none, hshape r'], fun r' => ?_⟩
        by_cases h2 : r' = r₂
        · subst h2; simp [workTwo, heqp, hneg]
        · by_cases h1 : r' = r₁
          · subst h1; simp [workTwo, h2, hneg]
          · simp [workTwo, h1, h2, hoth r' h1 h2]

theorem compile_runsInSpace {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) (x : List Bool) :
    (compile hR P).RunsInSpace x (2 * R * Nat.log 2 (x.length + 1) + 3 * R) := by
  intro p
  have hinvAll : ∀ c ∈ p.toRunPath, MicroInv hR c := by
    obtain ⟨rp, hhead⟩ := p
    dsimp only
    induction rp using RelSeries.inductionOn' with
    | singleton c =>
      intro c' hc'
      have hcc : c' = c := by obtain ⟨_, rfl⟩ := hc'; rfl
      rw [hcc]
      have hhc : c = (compile hR P).initCfg x := hhead
      rw [hhc]
      simp only [MultiTapeNTM.initCfg, Cfg.init, compile, MicroInv]
      refine ⟨0, Nat.zero_le _, by simp, fun z => by simp, trivial,
        fun _ _ => ⟨trivial, fun _ => trivial⟩⟩
    | snoc q c hstep ih =>
      have hqHead : q.head = (compile hR P).initCfg x := by simpa using hhead
      intro c' hc'
      simp only [RelSeries.mem_snoc] at hc'
      rcases hc' with hmem | rfl
      · exact ih hqHead c' hmem
      · exact microInv_step hR P (ih hqHead q.last (RelSeries.last_mem _)) hstep
  have hwin : MultiTapeNTM.RunPath.InWindow p.toRunPath x.length.size := fun c hc r =>
    microInv_inWindow hR (hinvAll c hc) r
  have hsp : p.space ≤ R * (2 * x.length.size + 1) := MultiTapeNTM.RunPath.InWindow.space_le hwin
  have hlog : x.length.size ≤ Nat.log 2 (x.length + 1) + 1 := nat_size_le_log_add_one x.length
  calc p.space ≤ R * (2 * x.length.size + 1) := hsp
    _ ≤ R * (2 * (Nat.log 2 (x.length + 1) + 1) + 1) :=
        Nat.mul_le_mul_left R (by omega)
    _ = 2 * R * Nat.log 2 (x.length + 1) + 3 * R := by ring

-- Section 5: Exact simulation equivalence (`compile_accepts_iff`) and `mem_NL_of_regProg`.

theorem relatesInSteps_of_halted {R : ℕ} {Q : Type} {M : MultiTapeNTM R Bool Q}
    {x : List Bool} {n : ℕ} {c₁ c₂ : Cfg R Bool Q x} (hh : c₁.Halted)
    (h : Relation.RelatesInSteps M.Step c₁ c₂ n) : c₂ = c₁ := by
  induction h with
  | refl => rfl
  | tail _ _ _ _ hs ih =>
    subst ih
    exact (MultiTapeNTM.step_of_halt hh).mp hs

theorem relatesInSteps_head_cases {α : Type*} {r : α → α → Prop} {a b : α} {n : ℕ}
    (h : Relation.RelatesInSteps r a b n) :
    (n = 0 ∧ a = b) ∨ ∃ c m, n = m + 1 ∧ r a c ∧ Relation.RelatesInSteps r c b m :=
  h.head_induction_on (Or.inl ⟨rfl, rfl⟩) (fun h1 h2 _ => Or.inr ⟨_, _, rfl, h1, h2⟩)

theorem exists_runPath_iff_exists_relatesInSteps {R : ℕ} {Q : Type}
    (M : MultiTapeNTM R Bool Q) (x : List Bool) (c₁ c₂ : Cfg R Bool Q x) :
    (∃ p : M.RunPath x, p.head = c₁ ∧ p.last = c₂) ↔
      ∃ n, Relation.RelatesInSteps M.Step c₁ c₂ n := by
  constructor
  · rintro ⟨p, rfl, rfl⟩
    induction p using RelSeries.inductionOn' with
    | singleton c => exact ⟨0, Relation.RelatesInSteps.refl c⟩
    | snoc q c hs ih =>
      obtain ⟨n, hn⟩ := ih
      have hlast : (q.snoc c hs).last = c := RelSeries.last_snoc _ _ _
      rw [hlast]
      exact ⟨n + 1, Relation.RelatesInSteps.tail _ _ _ _ hn hs⟩
  · rintro ⟨n, hn⟩
    induction hn with
    | refl => exact ⟨RelSeries.singleton _ _, rfl, rfl⟩
    | tail _ c _ _ hs ih =>
      obtain ⟨p, hh, hl⟩ := ih
      refine ⟨p.snoc c (hl.symm ▸ hs), by simp [hh], RelSeries.last_snoc _ _ _⟩

inductive DetPath {R : ℕ} {Q : Type} (M : MultiTapeNTM R Bool Q) (x : List Bool) :
    ℕ → Cfg R Bool Q x → Cfg R Bool Q x → Prop where
  | zero (c) : DetPath M x 0 c c
  | succ {n c₁ c₂ c₃} :
      (∀ c', M.Step c₁ c' ↔ c' = c₂) → ¬c₁.Halted → c₁.output = [] →
      DetPath M x n c₂ c₃ → DetPath M x (n + 1) c₁ c₃

theorem detPath_one {R : ℕ} {Q : Type} {M : MultiTapeNTM R Bool Q} {x : List Bool}
    {c₁ c₂ : Cfg R Bool Q x} (hdet : ∀ c', M.Step c₁ c' ↔ c' = c₂)
    (hn : ¬c₁.Halted) (ho : c₁.output = []) : DetPath M x 1 c₁ c₂ :=
  DetPath.succ hdet hn ho (DetPath.zero c₂)

theorem detPath_trans {R : ℕ} {Q : Type} {M : MultiTapeNTM R Bool Q} {x : List Bool}
    {k₁ k₂ : ℕ} {c₁ c₂ c₃ : Cfg R Bool Q x}
    (h₁ : DetPath M x k₁ c₁ c₂) (h₂ : DetPath M x k₂ c₂ c₃) : DetPath M x (k₁ + k₂) c₁ c₃ := by
  induction h₁ with
  | zero => simpa using h₂
  | succ hd hn ho _ ih =>
    rw [Nat.succ_add]
    exact DetPath.succ hd hn ho (ih h₂)

theorem detPath_toRelatesInSteps {R : ℕ} {Q : Type} {M : MultiTapeNTM R Bool Q}
    {x : List Bool} {k : ℕ} {c₁ c₂ : Cfg R Bool Q x} (h : DetPath M x k c₁ c₂) :
    Relation.RelatesInSteps M.Step c₁ c₂ k := by
  induction h with
  | zero c => exact Relation.RelatesInSteps.refl c
  | succ hd _ _ _ ih => exact ih.head _ _ _ _ ((hd _).mpr rfl)

theorem detPath_strip {R : ℕ} {Q : Type} {M : MultiTapeNTM R Bool Q} {x : List Bool}
    {k n : ℕ} {c₁ c₂ c_f : Cfg R Bool Q x}
    (hd : DetPath M x k c₁ c₂) (hs : Relation.RelatesInSteps M.Step c₁ c_f n)
    (hh : c_f.Halted) : k ≤ n ∧ Relation.RelatesInSteps M.Step c₂ c_f (n - k) := by
  induction hd generalizing n with
  | zero => exact ⟨Nat.zero_le n, hs⟩
  | succ hdet hn _ _ ih =>
    rcases relatesInSteps_head_cases hs with ⟨rfl, rfl⟩ | ⟨c', m, rfl, h1, h2⟩
    · exact absurd hh hn
    · have heq := (hdet c').mp h1
      subst heq
      obtain ⟨hle, hrem⟩ := ih h2
      exact ⟨Nat.succ_le_succ hle, by simpa [Nat.succ_sub_succ] using hrem⟩

theorem detStep_of_ne_guess {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L)
    {x : List Bool} {c : Cfg R Bool (CompState R L) x} {q : CompState R L}
    (hq : c.state = some q) (hne : ∀ r next, q ≠ .guessRun r next) :
    ∀ c', (compile hR P).Step c c' ↔
      c' = (compileDet hR P q c.inputSymbol c.workTapeSymbols).apply c := by
  intro c'
  simp only [MultiTapeNTM.Step, hq, compile]
  cases q with
  | guessRun r next => exact absurd rfl (hne r next)
  | _ => simp

private theorem detPath_initInc {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) {x : List Bool}
    (count j : ℕ) (c : Cfg R Bool (CompState R L) x)
    (hq : c.state = some .initInc) (ho : c.output = [])
    (hinv : InitIncInv x count j c hR) :
    ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c c' ∧
      c'.state = some .initScan ∧ c'.inputPos = c.inputPos ∧ c'.output = [] ∧
      BinTape (count + 1) (c'.workTapes ⟨0, hR⟩) ∧ c'.workTapePos ⟨0, hR⟩ = 0 ∧
      (∀ r : Fin R, r ≠ ⟨0, hR⟩ → c'.workTapePos r = 0 ∧ ∀ z, c'.workTapes r z = none) := by
  have hrew : ∀ (c₁ : Cfg R Bool (CompState R L) x) (pos : ℤ),
      c₁.state = some .initIncRew → c₁.output = [] →
      BinTape (count + 1) (c₁.workTapes ⟨0, hR⟩) →
      c₁.workTapePos ⟨0, hR⟩ = pos → -1 ≤ pos → pos < ((count + 1).size : ℤ) →
      (∀ r : Fin R, r ≠ ⟨0, hR⟩ → c₁.workTapePos r = 0 ∧ ∀ z, c₁.workTapes r z = none) →
      ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c₁ c' ∧
        c'.state = some .initScan ∧ c'.inputPos = c₁.inputPos ∧ c'.output = [] ∧
        BinTape (count + 1) (c'.workTapes ⟨0, hR⟩) ∧ c'.workTapePos ⟨0, hR⟩ = 0 ∧
        (∀ r : Fin R, r ≠ ⟨0, hR⟩ → c'.workTapePos r = 0 ∧ ∀ z, c'.workTapes r z = none) := by
    intro c₁ pos hq1 ho1 hbin1 hpos1 hlo1 hhi1 hrest1
    have hloop : ∀ (d : ℕ) (c₁ : Cfg R Bool (CompState R L) x),
        c₁.state = some .initIncRew → c₁.output = [] →
        BinTape (count + 1) (c₁.workTapes ⟨0, hR⟩) →
        c₁.workTapePos ⟨0, hR⟩ = (d : ℤ) - 1 → (d : ℤ) - 1 < ((count + 1).size : ℤ) →
        (∀ r : Fin R, r ≠ ⟨0, hR⟩ → c₁.workTapePos r = 0 ∧ ∀ z, c₁.workTapes r z = none) →
        ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c₁ c' ∧
          c'.state = some .initScan ∧ c'.inputPos = c₁.inputPos ∧ c'.output = [] ∧
          BinTape (count + 1) (c'.workTapes ⟨0, hR⟩) ∧ c'.workTapePos ⟨0, hR⟩ = 0 ∧
          (∀ r : Fin R, r ≠ ⟨0, hR⟩ → c'.workTapePos r = 0 ∧ ∀ z, c'.workTapes r z = none) := by
      intro d
      induction d with
      | zero =>
        intro c₁ hq1 ho1 hbin1 hpos1 _ hrest1
        have hw0 : c₁.workTapeSymbols ⟨0, hR⟩ = none := by
          rw [Cfg.workTapeSymbols, hpos1, hbin1]; simp
        have hstep :=
          detPath_one (detStep_of_ne_guess hR P hq1 (by simp)) (by simp [Cfg.Halted, hq1]) ho1
        refine ⟨1, _, by omega, hstep, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · simp [compileDet, hw0, Action.apply]
        · simp [compileDet, hw0, Action.apply]
        · simp [compileDet, hw0, Action.apply, ho1]
        · simpa [compileDet, hw0, Action.apply, workOne] using hbin1
        · simp [compileDet, hw0, Action.apply, workOne, hpos1]
        · intro r hr
          simp [compileDet, hw0, Action.apply, workOne, Function.update_of_ne hr, workStay,
            (hrest1 r hr).1, (hrest1 r hr).2]
      | succ d ih =>
        intro c₁ hq1 ho1 hbin1 hpos1 hhi1 hrest1
        have hw0 : c₁.workTapeSymbols ⟨0, hR⟩ = some ((count + 1).testBit d) := by
          rw [Cfg.workTapeSymbols, hpos1, hbin1]
          rw [ite_eq_left (by omega)]
          have : ((d + 1 : ℕ) - 1 : ℤ).toNat = d := by omega
          rw [this]
        have hstep :=
          detPath_one (detStep_of_ne_guess hR P hq1 (by simp)) (by simp [Cfg.Halted, hq1]) ho1
        set c₂ := (compileDet hR P .initIncRew c₁.inputSymbol c₁.workTapeSymbols).apply c₁
        have hq2 : c₂.state = some .initIncRew := by simp [c₂, compileDet, hw0, Action.apply]
        have ho2 : c₂.output = [] := by simp [c₂, compileDet, hw0, Action.apply, ho1]
        have hbin2 : BinTape (count + 1) (c₂.workTapes ⟨0, hR⟩) := by
          simpa [c₂, compileDet, hw0, Action.apply, workOne] using hbin1
        have hpos2 : c₂.workTapePos ⟨0, hR⟩ = (d : ℤ) - 1 := by
          simp [c₂, compileDet, hw0, Action.apply, workOne, hpos1]; omega
        have hrest2 : ∀ r : Fin R, r ≠ ⟨0, hR⟩ →
          c₂.workTapePos r = 0 ∧ ∀ z, c₂.workTapes r z = none := by
          intro r hr
          simp [c₂, compileDet, hw0, Action.apply, workOne, Function.update_of_ne hr, workStay,
            (hrest1 r hr).1, (hrest1 r hr).2]
        obtain ⟨k, c', _, hp, hqs, hinps, hos, hbins, hpos0, hrests⟩ :=
          ih c₂ hq2 ho2 hbin2 hpos2 (by omega) hrest2
        refine ⟨1 + k, c', by omega, detPath_trans hstep hp, hqs, ?_, hos, hbins, hpos0, hrests⟩
        rw [hinps]; simp [c₂, compileDet, hw0, Action.apply]
    have hd' : (pos + 1).toNat = (pos + 1).toNat := rfl
    exact hloop (pos + 1).toNat c₁ hq1 ho1 hbin1 (by omega) (by omega) hrest1
  -- Walk right in `initInc` by induction on `count.size - j`.
  have hwalk : ∀ (rem j : ℕ) (c : Cfg R Bool (CompState R L) x),
      count.size - j = rem → c.state = some .initInc → c.output = [] →
      InitIncInv x count j c hR →
      ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c c' ∧
        c'.state = some .initScan ∧ c'.inputPos = c.inputPos ∧ c'.output = [] ∧
        BinTape (count + 1) (c'.workTapes ⟨0, hR⟩) ∧ c'.workTapePos ⟨0, hR⟩ = 0 ∧
        (∀ r : Fin R, r ≠ ⟨0, hR⟩ → c'.workTapePos r = 0 ∧ ∀ z, c'.workTapes r z = none) := by
    intro rem
    induction rem with
    | zero =>
      intro j c hrem hq ho ⟨hlt, hj, hinp, hpos0, hall, htape0, hrest⟩
      have hjeq : j = count.size := by omega
      have hw0 : c.workTapeSymbols ⟨0, hR⟩ = none := by
        rw [Cfg.workTapeSymbols, hpos0, htape0 (j : ℤ)]; split_ifs <;> [omega; omega; rfl]
      have hbin' := binTape_inc_at hj hall htape0 (Or.inl hjeq)
      have hsz' : (count + 1).size = count.size + 1 := by
        have h1 := hbin' count.size
        have h2 : Function.update (c.workTapes ⟨0, hR⟩) (j : ℤ) (some true) (count.size : ℤ) =
            some true := by rw [← hjeq, Function.update_self]
        rw [h2] at h1
        have hge : count.size < (count + 1).size := by split_ifs at h1 with h1'; omega
        have hle1 : (count + 1).size ≤ count.size + 1 := by
          apply Nat.size_le.mpr
          have := Nat.size_le.mp (le_refl count.size); rw [Nat.pow_succ']; omega
        omega
      have hstep :=
        detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) ho
      set c₁ := (compileDet hR P .initInc c.inputSymbol c.workTapeSymbols).apply c
      have hq1 : c₁.state = some .initIncRew := by simp [c₁, compileDet, hw0, Action.apply]
      have ho1 : c₁.output = [] := by simp [c₁, compileDet, hw0, Action.apply, ho]
      have hbin1 : BinTape (count + 1) (c₁.workTapes ⟨0, hR⟩) := by
        simpa [c₁, compileDet, hw0, Action.apply, workOne, hpos0] using hbin'
      have hpos1 : c₁.workTapePos ⟨0, hR⟩ = (j : ℤ) - 1 := by
        simp [c₁, compileDet, hw0, Action.apply, workOne, hpos0]; omega
      have hrest1 : ∀ r : Fin R, r ≠ ⟨0, hR⟩ →
        c₁.workTapePos r = 0 ∧ ∀ z, c₁.workTapes r z = none := by
        intro r hr
        simp [c₁, compileDet, hw0, Action.apply, workOne, Function.update_of_ne hr, workStay,
          (hrest r hr).1, (hrest r hr).2]
      obtain ⟨k, c', _, hp, hqs, hinps, hos, hbins, hpos0', hrests⟩ :=
        hrew c₁ ((j : ℤ) - 1) hq1 ho1 hbin1 hpos1 (by omega) (by omega) hrest1
      refine ⟨1 + k, c', by omega, detPath_trans hstep hp, hqs, ?_, hos, hbins, hpos0', hrests⟩
      rw [hinps]; simp [c₁, compileDet, hw0, Action.apply]
    | succ rem ih =>
      intro j c hrem hq ho ⟨hlt, hj, hinp, hpos0, hall, htape0, hrest⟩
      have hjlt : j < count.size := by omega
      have hw0 : c.workTapeSymbols ⟨0, hR⟩ = some (count.testBit j) := by
        rw [Cfg.workTapeSymbols, hpos0, htape0 (j : ℤ)]
        rw [ite_eq_right (by omega), ite_eq_left (by omega)]; simp
      cases hb : count.testBit j with
      | false =>
        rw [hb] at hw0
        have hbin' := binTape_inc_at hj hall htape0 (Or.inr hb)
        have hsz' : count.size ≤ (count + 1).size :=
          Nat.size_le.mpr (lt_of_le_of_lt (Nat.le_succ count) (Nat.size_le.mp (le_refl _)))
        have hstep :=
          detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) ho
        set c₁ := (compileDet hR P .initInc c.inputSymbol c.workTapeSymbols).apply c
        have hq1 : c₁.state = some .initIncRew := by simp [c₁, compileDet, hw0, Action.apply]
        have ho1 : c₁.output = [] := by simp [c₁, compileDet, hw0, Action.apply, ho]
        have hbin1 : BinTape (count + 1) (c₁.workTapes ⟨0, hR⟩) := by
          simpa [c₁, compileDet, hw0, Action.apply, workOne, hpos0] using hbin'
        have hpos1 : c₁.workTapePos ⟨0, hR⟩ = (j : ℤ) - 1 := by
          simp [c₁, compileDet, hw0, Action.apply, workOne, hpos0]; omega
        have hrest1 : ∀ r : Fin R, r ≠ ⟨0, hR⟩ →
          c₁.workTapePos r = 0 ∧ ∀ z, c₁.workTapes r z = none := by
          intro r hr
          simp [c₁, compileDet, hw0, Action.apply, workOne, Function.update_of_ne hr, workStay,
            (hrest r hr).1, (hrest r hr).2]
        obtain ⟨k, c', _, hp, hqs, hinps, hos, hbins, hpos0', hrests⟩ :=
          hrew c₁ ((j : ℤ) - 1) hq1 ho1 hbin1 hpos1 (by omega) (by omega) hrest1
        refine ⟨1 + k, c', by omega, detPath_trans hstep hp, hqs, ?_, hos, hbins, hpos0', hrests⟩
        rw [hinps]; simp [c₁, compileDet, hw0, Action.apply]
      | true =>
        rw [hb] at hw0
        have hstep :=
          detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) ho
        set c₁ := (compileDet hR P .initInc c.inputSymbol c.workTapeSymbols).apply c
        have hq1 : c₁.state = some .initInc := by simp [c₁, compileDet, hw0, Action.apply]
        have ho1 : c₁.output = [] := by simp [c₁, compileDet, hw0, Action.apply, ho]
        have hinv1 : InitIncInv x count (j + 1) c₁ hR := by
          refine ⟨hlt, by omega, by simp [c₁, compileDet, hw0, Action.apply, hinp],
            by simp [c₁, compileDet, hw0, Action.apply, workOne, hpos0],
            fun i hi => ?_, fun z => ?_, fun r hr => by
              simp [c₁, compileDet, hw0, Action.apply, workOne, Function.update_of_ne hr, workStay,
                (hrest r hr).1, (hrest r hr).2]⟩
          · rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt' | rfl
            · exact hall i hlt'
            · exact hb
          · simp only [c₁, compileDet, hw0, Action.apply, workOne, Function.update_self, hpos0]
            by_cases hz : z = (j : ℤ)
            · subst hz; simp
            · rw [Function.update_of_ne hz, htape0 z]; split_ifs <;> try rfl
              all_goals omega
        obtain ⟨k, c', _, hp, hqs, hinps, hos, hbins, hpos0', hrests⟩ :=
          ih (j + 1) c₁ (by omega) hq1 ho1 hinv1
        refine ⟨1 + k, c', by omega, detPath_trans hstep hp, hqs, ?_, hos, hbins, hpos0', hrests⟩
        rw [hinps]; simp [c₁, compileDet, hw0, Action.apply]
  exact hwalk (count.size - j) j c rfl hq ho hinv

theorem detPath_init_empty {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) :
    ∃ c', DetPath (compile hR P) [] 1 ((compile hR P).initCfg []) c' ∧
      c'.Halted ∧ c'.output = [] := by
  set c0 := (compile hR P).initCfg []
  have hq : c0.state = some .initScan := rfl
  have hsym : c0.inputSymbol = none :=
    inputSymbol_eq_none_of_boundary (cfg :=
      c0) (Or.inr (by simp [c0, MultiTapeNTM.initCfg, Cfg.init]))
  have hw0 : c0.workTapeSymbols ⟨0, hR⟩ = none := rfl
  refine ⟨(compileDet hR P .initScan c0.inputSymbol c0.workTapeSymbols).apply c0,
    detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) rfl,
    by simp [compileDet, hsym, hw0, stayAct, Action.apply, Cfg.Halted],
    by simp only [compileDet, hsym, hw0, stayAct, Action.apply]; rfl⟩

theorem detPath_init_nonempty {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L)
    {x : List Bool} (hx : x ≠ []) :
    ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧
      DetPath (compile hR P) x k ((compile hR P).initCfg x) c' ∧
      c'.state = some (.exec P.start) ∧ c'.inputPos = 1 ∧
      ReadyCfg (fun _ => ⟨0, Nat.pow_pos (by omega)⟩) c' := by
  have hxpos : 0 < x.length := List.length_pos_of_ne_nil hx
  have hszPos : 0 < x.length.size := Nat.size_pos.mpr hxpos
  -- Phase 1a: scan `0 .. x.length` in `initScan`.
  have hscan : ∀ (count : ℕ), count ≤ x.length →
      ∃ (k : ℕ) (c : Cfg R Bool (CompState R L) x),
        DetPath (compile hR P) x k ((compile hR P).initCfg x) c ∧
        c.state = some .initScan ∧ c.inputPos.val = count + 1 ∧ c.output = [] ∧
        BinTape count (c.workTapes ⟨0, hR⟩) ∧ c.workTapePos ⟨0, hR⟩ = 0 ∧
        (∀ r : Fin R, r ≠ ⟨0, hR⟩ → c.workTapePos r = 0 ∧ ∀ z, c.workTapes r z = none) := by
    intro count
    induction count with
    | zero =>
      intro _
      refine ⟨0, (compile hR P).initCfg x, DetPath.zero _, rfl, by simp, rfl,
        fun z => by simp, rfl, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩
    | succ count ih =>
      intro hle
      obtain ⟨k1, c1, hp1, hq1, hinp1, ho1, hbin1, hpos1, hrest1⟩ := ih (by omega)
      have hsym1 : c1.inputSymbol = some x[count] :=
        inputSymbolInner (cfg := c1) count (by omega) (by omega)
      have hstep1 :=
        detPath_one (detStep_of_ne_guess hR P hq1 (by simp)) (by simp [Cfg.Halted, hq1]) ho1
      set c2 := (compileDet hR P .initScan c1.inputSymbol c1.workTapeSymbols).apply c1
      have hq2 : c2.state = some .initInc := by simp [c2, compileDet, hsym1, Action.apply]
      have ho2 : c2.output = [] := by simp [c2, compileDet, hsym1, Action.apply, ho1]
      have hinp2 : c2.inputPos.val = count + 2 := by
        simp only [c2, compileDet, hsym1, Action.apply]
        rw [moveInputPos_pos_of_ne_right _ (by omega)]; simp; omega
      have hinv2 : InitIncInv x count 0 c2 hR := by
        refine ⟨by omega, Nat.zero_le _, hinp2,
          by simp [c2, compileDet, hsym1, Action.apply, workStay, hpos1],
          fun _ hi => absurd hi (Nat.not_lt_zero _), fun z => ?_, fun r hr => by
            simp [c2, compileDet, hsym1, Action.apply, workStay, (hrest1 r hr).1, (hrest1 r hr).2]⟩
        simp only [c2, compileDet, hsym1, Action.apply, workStay]
        rw [hbin1 z]; split_ifs <;> try rfl
        all_goals omega
      obtain ⟨k2, c3, _, hp2, hq3, hinp3, ho3, hbin3, hpos3, hrest3⟩ :=
        detPath_initInc hR P count 0 c2 hq2 ho2 hinv2
      exact ⟨k1 + 1 + k2, c3, detPath_trans (detPath_trans hp1 hstep1) hp2,
        hq3, by rw [hinp3, hinp2], ho3, hbin3, hpos3, hrest3⟩
  obtain ⟨k1, c1, hp1, hq1, hinp1, ho1, hbin1, hpos1, hrest1⟩ := hscan x.length (le_refl _)
  have hsym1 : c1.inputSymbol = none :=
    inputSymbol_eq_none_of_boundary (cfg := c1) (Or.inr hinp1)
  have hw1 : c1.workTapeSymbols ⟨0, hR⟩ = some (x.length.testBit 0) := by
    rw [Cfg.workTapeSymbols, hpos1, hbin1 0]; rw [ite_eq_left (by omega)]; rfl
  have hstep1 :=
    detPath_one (detStep_of_ne_guess hR P hq1 (by simp)) (by simp [Cfg.Halted, hq1]) ho1
  set c2 := (compileDet hR P .initScan c1.inputSymbol c1.workTapeSymbols).apply c1
  -- Phase 1b: rewind input head in `initInRew` from `x.length` down to `0` then `+1` to `1`.
  have hinRew : ∀ (p : ℕ) (c : Cfg R Bool (CompState R L) x),
      p ≤ x.length → c.state = some .initInRew → c.inputPos.val = p → c.output = [] →
      BinTape x.length (c.workTapes ⟨0, hR⟩) → (∀ r, c.workTapePos r = 0) →
      (∀ r : Fin R, r ≠ ⟨0, hR⟩ → ∀ z, c.workTapes r z = none) →
      ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c c' ∧
        c'.state = some .initFmtRight ∧ c'.inputPos = 1 ∧ c'.output = [] ∧
        BinTape x.length (c'.workTapes ⟨0, hR⟩) ∧ (∀ r, c'.workTapePos r = 0) ∧
        (∀ r : Fin R, r ≠ ⟨0, hR⟩ → ∀ z, c'.workTapes r z = none) := by
    intro p
    induction p with
    | zero =>
      intro c _ hq hinp ho hbin hpos hrest
      have hsym : c.inputSymbol = none := inputSymbol_eq_none_of_boundary (cfg := c) (Or.inl hinp)
      have hst := detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) ho
      refine ⟨1, _, by omega, hst, by simp [compileDet, hsym, Action.apply], ?_,
        by simp [compileDet, hsym, Action.apply, ho],
        by simpa [compileDet, hsym, Action.apply, workStay] using hbin,
        fun r => by simp [compileDet, hsym, Action.apply, workStay, hpos r],
        fun r hr z => by simpa [compileDet, hsym, Action.apply, workStay] using hrest r hr z⟩
      simp only [compileDet, hsym, Action.apply]
      rw [moveInputPos_pos_of_ne_right _ (by omega)]; apply Fin.ext; simp [hinp]
    | succ p ih =>
      intro c hle hq hinp ho hbin hpos hrest
      have hsym : c.inputSymbol = some x[p] := inputSymbolInner (cfg := c) p (by omega) (by omega)
      have hst := detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) ho
      set cn := (compileDet hR P .initInRew c.inputSymbol c.workTapeSymbols).apply c
      have hinpn : cn.inputPos.val = p := by
        simp only [cn, compileDet, hsym, Action.apply]
        rw [moveInputPos_neg_of_ne_left _ (fun h => by
          have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega)]
        simp [hinp]
      obtain ⟨k, c', _, hp, hqs, hinps, hos, hbins, hposs, hrests⟩ :=
        ih cn (by omega) (by simp [cn, compileDet, hsym, Action.apply]) hinpn
          (by simp [cn, compileDet, hsym, Action.apply, ho])
          (by simpa [cn, compileDet, hsym, Action.apply, workStay] using hbin)
          (fun r => by simp [cn, compileDet, hsym, Action.apply, workStay, hpos r])
          (fun r hr z => by simpa [cn, compileDet, hsym, Action.apply, workStay] using hrest r hr z)
      exact ⟨1 + k, c', by omega, detPath_trans hst hp, hqs, hinps, hos, hbins, hposs, hrests⟩
  have hc2pos : c2.inputPos.val = x.length := by
    simp only [c2, compileDet, hsym1, hw1, Action.apply]
    rw [moveInputPos_neg_of_ne_left _ (fun h => by
      have := congrArg Fin.val h; simp only [Fin.val_zero] at this; omega)]
    simp [hinp1]
  have hc2wpos : ∀ r, c2.workTapePos r = 0 := fun r => by
    by_cases hr : r = ⟨0, hR⟩
    · subst hr; simp [c2, compileDet, hsym1, hw1, Action.apply, workStay, hpos1]
    · simp [c2, compileDet, hsym1, hw1, Action.apply, workStay, (hrest1 r hr).1]
  obtain ⟨k2, c3, _, hp2, hq3, hinp3, ho3, hbin3, hpos3, hrest3⟩ :=
    hinRew x.length c2 (le_refl _) (by simp [c2, compileDet, hsym1, hw1, Action.apply]) hc2pos
      (by simp [c2, compileDet, hsym1, hw1, Action.apply, ho1])
      (by simpa [c2, compileDet, hsym1, hw1, Action.apply, workStay] using hbin1)
      hc2wpos
      (fun r hr z => by simpa [c2, compileDet, hsym1, hw1, Action.apply,
        workStay] using (hrest1 r hr).2 z)
  -- Phase 1c: format right (`0 .. m`) then format left (`m - 1 .. -1` -> `0`).
  have hfmtR : ∀ (rem j : ℕ) (c : Cfg R Bool (CompState R L) x),
      x.length.size - j = rem → j ≤ x.length.size →
      c.state = some .initFmtRight → c.inputPos = 1 → c.output = [] →
      BinTape x.length (c.workTapes ⟨0, hR⟩) → (∀ r, c.workTapePos r = (j : ℤ)) →
      (∀ r : Fin R, r ≠ ⟨0, hR⟩ → ∀ z : ℤ, c.workTapes r z =
        if 0 ≤ z ∧ z < (j : ℤ) then some false else none) →
      ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c c' ∧
        c'.state = some .initFmtLeft ∧ c'.inputPos = 1 ∧ c'.output = [] ∧
        BinTape x.length (c'.workTapes ⟨0, hR⟩) ∧
        (∀ r, c'.workTapePos r = (x.length.size : ℤ) - 1) ∧
        (∀ r : Fin R, r ≠ ⟨0, hR⟩ →
          TapeHolds x.length.size ⟨0, Nat.pow_pos (by omega)⟩ (c'.workTapes r)) := by
    intro rem
    induction rem with
    | zero =>
      intro j c hrem hj hq hinp ho hbin hpos hrest
      have hjeq : j = x.length.size := by omega
      have hw0 : c.workTapeSymbols ⟨0, hR⟩ = none := by
        rw [Cfg.workTapeSymbols, hpos ⟨0, hR⟩, hbin (j : ℤ), ite_eq_right (by omega)]
      have hst := detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) ho
      refine ⟨1, _, by omega, hst, by simp [compileDet, hw0, Action.apply],
        by simp [compileDet, hw0, Action.apply, hinp],
        by simp [compileDet, hw0, Action.apply, ho],
        by simpa [compileDet, hw0, Action.apply] using hbin,
        fun r => by simp [compileDet, hw0, Action.apply, hpos r, hjeq]; omega,
        fun r hr z => by
          simp only [compileDet, hw0, Action.apply, hrest r hr z, hjeq, Nat.zero_testBit]⟩
    | succ rem ih =>
      intro j c hrem hj hq hinp ho hbin hpos hrest
      have hjlt : j < x.length.size := by omega
      have hw0 : c.workTapeSymbols ⟨0, hR⟩ = some (x.length.testBit j) := by
        rw [Cfg.workTapeSymbols, hpos ⟨0, hR⟩, hbin (j : ℤ), ite_eq_left (by omega)]; simp
      have hst := detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) ho
      set cn := (compileDet hR P .initFmtRight c.inputSymbol c.workTapeSymbols).apply c
      obtain ⟨k, c', _, hp, hqs, hinps, hos, hbins, hposs, hrests⟩ :=
        ih (j + 1) cn (by omega) (by omega)
          (by simp [cn, compileDet, hw0, Action.apply])
          (by simp [cn, compileDet, hw0, Action.apply, hinp])
          (by simp [cn, compileDet, hw0, Action.apply, ho])
          (by simpa [cn, compileDet, hw0, Action.apply] using hbin)
          (fun r => by
            by_cases hr : r = ⟨0, hR⟩
            · subst hr; simp [cn, compileDet, hw0, Action.apply, hpos ⟨0, hR⟩]
            · simp [cn, compileDet, hw0, Action.apply, hr, hpos r])
          (fun r hr z => by
            simp only [cn, compileDet, hw0, Action.apply, hr, ↓reduceIte, hpos r]
            by_cases hz : z = (j : ℤ)
            · subst hz; simp
            · rw [Function.update_of_ne hz, hrest r hr z]; split_ifs <;> try rfl
              all_goals omega)
      exact ⟨1 + k, c', by omega, detPath_trans hst hp, hqs, hinps, hos, hbins, hposs, hrests⟩
  obtain ⟨k3, c4, _, hp3, hq4, hinp4, ho4, hbin4, hpos4, hrest4⟩ :=
    hfmtR x.length.size 0 c3 (by omega) (Nat.zero_le _) hq3 hinp3 ho3 hbin3 hpos3
      (fun r hr z => by rw [hrest3 r hr z]; split_ifs <;> [omega; rfl])
  have hfmtL : ∀ (d : ℕ) (c : Cfg R Bool (CompState R L) x),
      d ≤ x.length.size → c.state = some .initFmtLeft → c.inputPos = 1 → c.output = [] →
      (∀ r, c.workTapePos r = (d : ℤ) - 1) →
      (∀ z : ℤ, c.workTapes ⟨0, hR⟩ z =
        if 0 ≤ z ∧ z < (d : ℤ) then some (x.length.testBit z.toNat)
        else if (d : ℤ) ≤ z ∧ z < (x.length.size : ℤ) then some false else none) →
      (∀ r : Fin R, r ≠ ⟨0, hR⟩ →
        TapeHolds x.length.size ⟨0, Nat.pow_pos (by omega)⟩ (c.workTapes r)) →
      ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c c' ∧
        c'.state = some (.exec P.start) ∧ c'.inputPos = 1 ∧
        ReadyCfg (fun _ => ⟨0, Nat.pow_pos (by omega)⟩) c' := by
    intro d
    induction d with
    | zero =>
      intro c _ hq hinp ho hpos ht0 hrest
      have hw0 : c.workTapeSymbols ⟨0, hR⟩ = none := by
        rw [Cfg.workTapeSymbols, hpos ⟨0, hR⟩, ht0]; simp
      have hst := detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) ho
      refine ⟨1, _, by omega, hst, by simp [compileDet, hw0, Action.apply],
        by simp [compileDet, hw0, Action.apply, hinp], ⟨fun r => ⟨?_, ?_⟩, ?_⟩⟩
      · by_cases hr : r = ⟨0, hR⟩
        · subst hr
          intro z
          simp only [compileDet, hw0, Action.apply, ht0 z, Nat.zero_testBit]
          split_ifs <;> try rfl
          all_goals omega
        · intro z; simpa [compileDet, hw0, Action.apply] using hrest r hr z
      · simp [compileDet, hw0, Action.apply, hpos r]
      · simp [compileDet, hw0, Action.apply, ho]
    | succ d ih =>
      intro c hle hq hinp ho hpos ht0 hrest
      have hw0 : c.workTapeSymbols ⟨0, hR⟩ = some (x.length.testBit d) := by
        rw [Cfg.workTapeSymbols, hpos ⟨0, hR⟩, ht0]
        rw [ite_eq_left (by omega)]
        have : ((d + 1 : ℕ) - 1 : ℤ).toNat = d := by omega
        rw [this]
      have hst := detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) ho
      set cn := (compileDet hR P .initFmtLeft c.inputSymbol c.workTapeSymbols).apply c
      obtain ⟨k, c', _, hp, hqs, hinps, hready⟩ :=
        ih cn (by omega)
          (by simp [cn, compileDet, hw0, Action.apply])
          (by simp [cn, compileDet, hw0, Action.apply, hinp])
          (by simp [cn, compileDet, hw0, Action.apply, ho])
          (fun r => by
            by_cases hr : r = ⟨0, hR⟩
            · subst hr; simp [cn, compileDet, hw0, Action.apply, hpos ⟨0, hR⟩]; omega
            · simp [cn, compileDet, hw0, Action.apply, hr, hpos r]; omega)
          (fun z => by
            simp only [cn, compileDet, hw0, Action.apply, ↓reduceIte, hpos ⟨0, hR⟩]
            by_cases hz : z = (d : ℤ)
            · subst hz
              have heq : (↑(d + 1) - 1 : ℤ) = (d : ℤ) := by omega
              rw [heq, Function.update_self]; split_ifs <;> [omega; rfl; omega]
            · have hne : z ≠ (↑(d + 1) - 1 : ℤ) := by omega
              rw [Function.update_of_ne hne, ht0 z]; split_ifs <;> try rfl
              all_goals omega)
          (fun r hr z => by
            simp only [cn, compileDet, hw0, Action.apply, hr, ↓reduceIte]; exact hrest r hr z)
      exact ⟨1 + k, c', by omega, detPath_trans hst hp, hqs, hinps, hready⟩
  obtain ⟨k4, c5, hk4, hp4, hq5, hinp5, hready5⟩ :=
    hfmtL x.length.size c4 (le_refl _) hq4 hinp4 ho4 hpos4
      (fun z => by rw [hbin4 z]; split_ifs <;> [rfl; omega; rfl]) hrest4
  exact ⟨k1 + 1 + k2 + k3 + k4, c5, by omega,
    detPath_trans (detPath_trans (detPath_trans (detPath_trans hp1 hstep1) hp2) hp3) hp4,
    hq5, hinp5, hready5⟩

-- Shared rewind lemmas (`rew1` and `rew2`) and macro-step lemmas for all 12 instructions.

theorem detPath_rew1 {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) {x : List Bool}
    (r : Fin R) (dst : L) (regs : Fin R → Fin (2 ^ x.length.size)) (d : ℕ)
    (hd : d ≤ x.length.size) (c : Cfg R Bool (CompState R L) x)
    (hq : c.state = some (.rew1 r dst)) (ho : c.output = [])
    (ht : ∀ r', TapeHolds x.length.size (regs r') (c.workTapes r'))
    (hp : c.workTapePos r = (d : ℤ) - 1) (hoth : ∀ r' ≠ r, c.workTapePos r' = 0) :
    ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c c' ∧
      c'.state = some (.exec dst) ∧ c'.inputPos = c.inputPos ∧ ReadyCfg regs c' := by
  induction d generalizing c with
  | zero =>
    have hw : c.workTapeSymbols r = none := by
      rw [Cfg.workTapeSymbols, hp, ht r]; simp
    have hst := detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) ho
    refine ⟨1, _, by omega, hst, by simp [compileDet, hw, Action.apply],
      by simp [compileDet, hw, Action.apply], ⟨fun r' => ⟨?_, ?_⟩, ?_⟩⟩
    · simp only [compileDet, hw, Action.apply, workOne_fst_none]; exact ht r'
    · by_cases heq : r' = r
      · subst heq; simp [compileDet, hw, Action.apply, workOne, hp]
      · simp [compileDet, hw, Action.apply, workOne, Function.update_of_ne heq, workStay,
        hoth r' heq]
    · simp [compileDet, hw, Action.apply, ho]
  | succ d ih =>
    have hw : c.workTapeSymbols r = some ((regs r).val.testBit d) := by
      rw [Cfg.workTapeSymbols, hp, ht r, ite_eq_left (by omega)]
      have : ((d + 1 : ℕ) - 1 : ℤ).toNat = d := by omega
      rw [this]
    have hst := detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) ho
    set cn := (compileDet hR P (.rew1 r dst) c.inputSymbol c.workTapeSymbols).apply c
    obtain ⟨k, c', _, hp', hq', hinp', hready⟩ :=
      ih (by omega) cn
        (by simp [cn, compileDet, hw, Action.apply])
        (by simp [cn, compileDet, hw, Action.apply, ho])
        (fun r' => by simp only [cn, compileDet, hw, Action.apply, workOne_fst_none]; exact ht r')
        (by simp [cn, compileDet, hw, Action.apply, workOne, hp]; omega)
        (fun r' hne => by
          simp [cn, compileDet, hw, Action.apply, workOne, Function.update_of_ne hne, workStay,
            hoth r' hne])
    refine ⟨1 + k, c', by omega, detPath_trans hst hp', hq', ?_, hready⟩
    rw [hinp']; simp [cn, compileDet, hw, Action.apply]

theorem detPath_rew2 {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) {x : List Bool}
    (r₁ r₂ : Fin R) (dst : L) (regs : Fin R → Fin (2 ^ x.length.size)) (d : ℕ)
    (hd : d ≤ x.length.size) (c : Cfg R Bool (CompState R L) x)
    (hq : c.state = some (.rew2 r₁ r₂ dst)) (ho : c.output = [])
    (ht : ∀ r', TapeHolds x.length.size (regs r') (c.workTapes r'))
    (hp1 : c.workTapePos r₁ = (d : ℤ) - 1) (hp2 : c.workTapePos r₂ = (d : ℤ) - 1)
    (hoth : ∀ r', r' ≠ r₁ → r' ≠ r₂ → c.workTapePos r' = 0) :
    ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c c' ∧
      c'.state = some (.exec dst) ∧ c'.inputPos = c.inputPos ∧ ReadyCfg regs c' := by
  induction d generalizing c with
  | zero =>
    have hw : c.workTapeSymbols r₁ = none := by
      rw [Cfg.workTapeSymbols, hp1, ht r₁]; simp
    have hst := detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) ho
    refine ⟨1, _, by omega, hst, by simp [compileDet, hw, Action.apply],
      by simp [compileDet, hw, Action.apply], ⟨fun r' => ⟨?_, ?_⟩, ?_⟩⟩
    · simp only [compileDet, hw, Action.apply, workTwo_fst_none]; exact ht r'
    · by_cases h2 : r' = r₂
      · subst h2; simp [compileDet, hw, Action.apply, workTwo, hp2]
      · by_cases h1 : r' = r₁
        · subst h1; simp [compileDet, hw, Action.apply, workTwo, h2, hp1]
        · simp [compileDet, hw, Action.apply, workTwo, h1, h2, hoth r' h1 h2]
    · simp [compileDet, hw, Action.apply, ho]
  | succ d ih =>
    have hw : c.workTapeSymbols r₁ = some ((regs r₁).val.testBit d) := by
      rw [Cfg.workTapeSymbols, hp1, ht r₁, ite_eq_left (by omega)]
      have : ((d + 1 : ℕ) - 1 : ℤ).toNat = d := by omega
      rw [this]
    have hst := detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) ho
    set cn := (compileDet hR P (.rew2 r₁ r₂ dst) c.inputSymbol c.workTapeSymbols).apply c
    obtain ⟨k, c', _, hp', hq', hinp', hready⟩ :=
      ih (by omega) cn
        (by simp [cn, compileDet, hw, Action.apply])
        (by simp [cn, compileDet, hw, Action.apply, ho])
        (fun r' => by simp only [cn, compileDet, hw, Action.apply, workTwo_fst_none]; exact ht r')
        (by by_cases h12 : r₁ = r₂
            · subst h12; simp [cn, compileDet, hw, Action.apply, workTwo, hp1]; omega
            · simp [cn, compileDet, hw, Action.apply, workTwo, h12, hp1]; omega)
        (by simp [cn, compileDet, hw, Action.apply, workTwo, hp2]; omega)
        (fun r' h1 h2 => by
          simp [cn, compileDet, hw, Action.apply, workTwo, h1, h2, hoth r' h1 h2])
    refine ⟨1 + k, c', by omega, detPath_trans hst hp', hq', ?_, hready⟩
    rw [hinp']; simp [cn, compileDet, hw, Action.apply]


end Cslib.Complexity.FOTC.Internal
