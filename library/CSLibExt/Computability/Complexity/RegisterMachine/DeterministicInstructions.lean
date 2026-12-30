/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.LogSpaceLib

/-! # Deterministic tape segments for fixed-width register instructions

In a program with at least one register, clearing, incrementing, copying, and the two unsigned
comparisons take a ready tape configuration to a ready successor in a positive number of
deterministic steps. The input head stays put; increment selects its overflow exit when the sum
does not fit.
-/

@[expose] public section

namespace Cslib.Complexity.FOTC.Internal

open _root_.Turing
open Cslib.Complexity.Classes
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.FOTC

/-- **Clearing a compiled register.** At a ready instruction boundary, a clear instruction has a
positive-length deterministic computation back to a ready boundary, with the selected
register zeroed, the other registers preserved, and the input head unchanged. -/
theorem detPath_zero {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) {x : List Bool}
    (l next : L) (r : Fin R) (hi : P.inst l = .zero r next)
    (regs : Fin R → Fin (2 ^ x.length.size)) (c : Cfg R Bool (CompState R L) x)
    (hq : c.state = some (.exec l)) (hready : ReadyCfg regs c) :
    ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c c' ∧
      c'.state = some (.exec next) ∧ c'.inputPos = c.inputPos ∧
      ReadyCfg (Function.update regs r ⟨0, Nat.pow_pos (by omega)⟩) c' := by
  have hst0 := detPath_one (detStep_of_ne_guess hR P hq (by simp))
    (by simp [Cfg.Halted, hq]) hready.2
  set c0 := (compileDet hR P (.exec l) c.inputSymbol c.workTapeSymbols).apply c
  have hloop : ∀ (rem j : ℕ) (c₁ : Cfg R Bool (CompState R L) x),
      x.length.size - j = rem → j ≤ x.length.size →
      c₁.state = some (.zeroRun r next) → c₁.output = [] →
      c₁.workTapePos r = (j : ℤ) → (∀ r' ≠ r, c₁.workTapePos r' = 0) →
      (∀ r' ≠ r, TapeHolds x.length.size (regs r') (c₁.workTapes r')) →
      (∀ z : ℤ, c₁.workTapes r z =
        if 0 ≤ z ∧ z < (j : ℤ) then some false
        else if (j : ℤ) ≤ z ∧ z < (x.length.size : ℤ) then some ((regs r).val.testBit z.toNat)
        else none) →
      ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c₁ c' ∧
        c'.state = some (.exec next) ∧ c'.inputPos = c₁.inputPos ∧
        ReadyCfg (Function.update regs r ⟨0, Nat.pow_pos (by omega)⟩) c' := by
    intro rem
    induction rem with
    | zero =>
      intro j c₁ hrem hj hq1 ho1 hp1 hoth1 htoth1 htr1
      have hjeq : j = x.length.size := by omega
      have hw : c₁.workTapeSymbols r = none := by
        rw [Cfg.workTapeSymbols, hp1, htr1]; split_ifs <;> [omega; omega; rfl]
      have hst :=
        detPath_one (detStep_of_ne_guess hR P hq1 (by simp)) (by simp [Cfg.Halted, hq1]) ho1
      set c₂ := (compileDet hR P (.zeroRun r next) c₁.inputSymbol c₁.workTapeSymbols).apply c₁
      obtain ⟨k, c', _, hrew, hqf, hinpf, hrf⟩ :=
        detPath_rew1 hR P r next (Function.update regs r ⟨0, Nat.pow_pos (by omega)⟩)
          x.length.size (le_refl _) c₂
          (by simp [c₂, compileDet, hw, Action.apply])
          (by simp [c₂, compileDet, hw, Action.apply, ho1])
          (fun r' => by
            simp only [c₂, compileDet, hw, Action.apply, workOne_fst_none]
            by_cases heq : r' = r
            · subst heq
              rw [Function.update_self]
              intro z; rw [htr1 z, hjeq]; simp only [Nat.zero_testBit]
              split_ifs <;> [rfl; omega; rfl]
            · rw [Function.update_of_ne heq]; exact htoth1 r' heq)
          (by simp [c₂, compileDet, hw, Action.apply, workOne, hp1, hjeq]; omega)
          (fun r' hne => by
            simp [c₂, compileDet, hw, Action.apply, workOne, Function.update_of_ne hne, workStay,
              hoth1 r' hne])
      refine ⟨1 + k, c', by omega, detPath_trans hst hrew, hqf, ?_, hrf⟩
      rw [hinpf]; simp [c₂, compileDet, hw, Action.apply]
    | succ rem ih =>
      intro j c₁ hrem hj hq1 ho1 hp1 hoth1 htoth1 htr1
      have hw : c₁.workTapeSymbols r = some ((regs r).val.testBit j) := by
        rw [Cfg.workTapeSymbols, hp1, htr1, ite_eq_right (by omega), ite_eq_left (by omega)]; simp
      have hst :=
        detPath_one (detStep_of_ne_guess hR P hq1 (by simp)) (by simp [Cfg.Halted, hq1]) ho1
      set c₂ := (compileDet hR P (.zeroRun r next) c₁.inputSymbol c₁.workTapeSymbols).apply c₁
      obtain ⟨k, c', _, hp', hqf, hinpf, hrf⟩ :=
        ih (j + 1) c₂ (by omega) (by omega)
          (by simp [c₂, compileDet, hw, Action.apply])
          (by simp [c₂, compileDet, hw, Action.apply, ho1])
          (by simp [c₂, compileDet, hw, Action.apply, workOne, hp1])
          (fun r' hne => by
            simp [c₂, compileDet, hw, Action.apply, workOne, Function.update_of_ne hne, workStay,
              hoth1 r' hne])
          (fun r' hne => by
            simp only [c₂, compileDet, hw, Action.apply, workOne, Function.update_of_ne hne,
              workStay]
            exact htoth1 r' hne)
          (fun z => by
            simp only [c₂, compileDet, hw, Action.apply, workOne, Function.update_self, hp1]
            by_cases hz : z = (j : ℤ)
            · subst hz; simp
            · rw [Function.update_of_ne hz, htr1 z]; split_ifs <;> try rfl
              all_goals omega)
      refine ⟨1 + k, c', by omega, detPath_trans hst hp', hqf, ?_, hrf⟩
      rw [hinpf]; simp [c₂, compileDet, hw, Action.apply]
  obtain ⟨k, c', _, hp', hqf, hinpf, hrf⟩ :=
    hloop x.length.size 0 c0 (by omega) (Nat.zero_le _)
      (by simp [c0, compileDet, hi, stayAct, Action.apply])
      (by simp [c0, compileDet, hi, stayAct, Action.apply, hready.2])
      (by simp [c0, compileDet, hi, stayAct, Action.apply, workStay, (hready.1 r).2])
      (fun r' _ => by simp [c0, compileDet, hi, stayAct, Action.apply, workStay, (hready.1 r').2])
      (fun r' _ => by
        simp only [c0, compileDet, hi, stayAct, Action.apply, workStay]; exact (hready.1 r').1)
      (fun z => by
        simp only [c0, compileDet, hi, stayAct, Action.apply, workStay]
        rw [(hready.1 r).1 z]; split_ifs <;> try rfl
        all_goals omega)
  refine ⟨1 + k, c', by omega, detPath_trans hst0 hp', hqf, ?_, hrf⟩
  rw [hinpf]; simp [c0, compileDet, hi, stayAct, Action.apply]

/-- **Incrementing a compiled register.** A ready increment instruction adds one modulo the
register capacity, taking the overflow exit exactly on wraparound. A positive-length
deterministic tape segment realizes this update and preserves the input head. -/
theorem detPath_inc {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) {x : List Bool}
    (l ok ov : L) (r : Fin R) (hi : P.inst l = .inc r ok ov)
    (regs : Fin R → Fin (2 ^ x.length.size)) (c : Cfg R Bool (CompState R L) x)
    (hq : c.state = some (.exec l)) (hready : ReadyCfg regs c) :
    let v' : Fin (2 ^ x.length.size) :=
      if hlt : (regs r).val + 1 < 2 ^ x.length.size then ⟨(regs r).val + 1, hlt⟩
      else ⟨0, Nat.pow_pos (by omega)⟩
    let dst : L := if (regs r).val + 1 < 2 ^ x.length.size then ok else ov
    ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c c' ∧
      c'.state = some (.exec dst) ∧ c'.inputPos = c.inputPos ∧
      ReadyCfg (Function.update regs r v') c' := by
  dsimp only
  let m := x.length.size
  set v' : Fin (2 ^ m) :=
    if hlt : (regs r).val + 1 < 2 ^ m then ⟨(regs r).val + 1, hlt⟩
    else ⟨0, Nat.pow_pos (by omega)⟩
  set dst : L := if (regs r).val + 1 < 2 ^ m then ok else ov
  have hvbit : ∀ j < m, v'.val.testBit j = ((regs r).val + 1).testBit j := fun j hj => by
    by_cases hlt : (regs r).val + 1 < 2 ^ m
    · simp [v', hlt]
    · have his : (regs r).val < 2 ^ m := (regs r).isLt
      have heq : (regs r).val + 1 = 2 ^ m := by omega
      have h0 : v'.val = 0 := by simp [v', hlt]
      rw [h0, heq, Nat.zero_testBit, Nat.testBit_two_pow]
      simp [Nat.ne_of_gt hj]
  have hdst : (if carryAt (regs r).val m then ov else ok) = dst := by
    have his : (regs r).val < 2 ^ m := (regs r).isLt
    by_cases hlt : (regs r).val + 1 < 2 ^ m
    · have hcf : carryAt (regs r).val m = false := by
        cases hc : carryAt (regs r).val m
        · rfl
        · have heq := (carryAt_eq_true_iff_of_lt his).mp hc; omega
      simp [dst, hlt, hcf]
    · have heq : (regs r).val + 1 = 2 ^ m := by omega
      have hct : carryAt (regs r).val m = true :=
        (carryAt_eq_true_iff_of_lt his).mpr heq
      simp [dst, hlt, hct]
  have hst0 :=
    detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) hready.2
  set c0 := (compileDet hR P (.exec l) c.inputSymbol c.workTapeSymbols).apply c
  have hloop : ∀ (rem j : ℕ) (c₁ : Cfg R Bool (CompState R L) x),
      m - j = rem → j ≤ m →
      c₁.state = some (.incRun r (carryAt (regs r).val j) ok ov) → c₁.output = [] →
      c₁.workTapePos r = (j : ℤ) → (∀ r' ≠ r, c₁.workTapePos r' = 0) →
      (∀ r' ≠ r, TapeHolds m (regs r') (c₁.workTapes r')) →
      (∀ z : ℤ, c₁.workTapes r z =
        if 0 ≤ z ∧ z < (j : ℤ) then some (((regs r).val + 1).testBit z.toNat)
        else if (j : ℤ) ≤ z ∧ z < (m : ℤ) then some ((regs r).val.testBit z.toNat)
        else none) →
      ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c₁ c' ∧
        c'.state = some (.exec dst) ∧ c'.inputPos = c₁.inputPos ∧
        ReadyCfg (Function.update regs r v') c' := by
    intro rem
    induction rem with
    | zero =>
      intro j c₁ hrem hj hq1 ho1 hp1 hoth1 htoth1 htr1
      have hjeq : j = m := by omega
      have hw : c₁.workTapeSymbols r = none := by
        rw [Cfg.workTapeSymbols, hp1, htr1]; split_ifs <;> [omega; omega; rfl]
      have hst :=
        detPath_one (detStep_of_ne_guess hR P hq1 (by simp)) (by simp [Cfg.Halted, hq1]) ho1
      set c₂ := (compileDet hR P (.incRun r (carryAt (regs r).val j) ok ov)
        c₁.inputSymbol c₁.workTapeSymbols).apply c₁
      obtain ⟨k, c', _, hrew, hqf, hinpf, hrf⟩ :=
        detPath_rew1 hR P r dst (Function.update regs r v') m (le_refl _) c₂
          (by simp [c₂, compileDet, hw, Action.apply, hjeq, hdst])
          (by simp [c₂, compileDet, hw, Action.apply, ho1])
          (fun r' => by
            simp only [c₂, compileDet, hw, Action.apply, workOne_fst_none]
            by_cases heq : r' = r
            · subst heq
              rw [Function.update_self]
              intro z; rw [htr1 z, hjeq]
              split_ifs with h1 h2
              · congr 1; exact (hvbit z.toNat (by omega)).symm
              · omega
              · rfl
            · rw [Function.update_of_ne heq]; exact htoth1 r' heq)
          (by simp [c₂, compileDet, hw, Action.apply, workOne, hp1, hjeq]; omega)
          (fun r' hne => by
            simp [c₂, compileDet, hw, Action.apply, workOne, Function.update_of_ne hne, workStay,
              hoth1 r' hne])
      refine ⟨1 + k, c', by omega, detPath_trans hst hrew, hqf, ?_, hrf⟩
      rw [hinpf]; simp [c₂, compileDet, hw, Action.apply]
    | succ rem ih =>
      intro j c₁ hrem hj hq1 ho1 hp1 hoth1 htoth1 htr1
      have hw : c₁.workTapeSymbols r = some ((regs r).val.testBit j) := by
        rw [Cfg.workTapeSymbols, hp1, htr1, ite_eq_right (by omega), ite_eq_left (by omega)]; simp
      have hst :=
        detPath_one (detStep_of_ne_guess hR P hq1 (by simp)) (by simp [Cfg.Halted, hq1]) ho1
      set c₂ := (compileDet hR P (.incRun r (carryAt (regs r).val j) ok ov)
        c₁.inputSymbol c₁.workTapeSymbols).apply c₁
      obtain ⟨k, c', _, hp', hqf, hinpf, hrf⟩ :=
        ih (j + 1) c₂ (by omega) (by omega)
          (by simp [c₂, compileDet, hw, Action.apply, carryAt_succ])
          (by simp [c₂, compileDet, hw, Action.apply, ho1])
          (by simp [c₂, compileDet, hw, Action.apply, workOne, hp1])
          (fun r' hne => by
            simp [c₂, compileDet, hw, Action.apply, workOne, Function.update_of_ne hne, workStay,
              hoth1 r' hne])
          (fun r' hne => by
            simp only [c₂, compileDet, hw, Action.apply, workOne, Function.update_of_ne hne,
              workStay]
            exact htoth1 r' hne)
          (fun z => by
            simp only [c₂, compileDet, hw, Action.apply, workOne, Function.update_self, hp1]
            by_cases hz : z = (j : ℤ)
            · subst hz; simp [testBit_add_one]
            · rw [Function.update_of_ne hz, htr1 z]; split_ifs <;> try rfl
              all_goals omega)
      refine ⟨1 + k, c', by omega, detPath_trans hst hp', hqf, ?_, hrf⟩
      rw [hinpf]; simp [c₂, compileDet, hw, Action.apply]
  obtain ⟨k, c', _, hp', hqf, hinpf, hrf⟩ :=
    hloop m 0 c0 (by omega) (Nat.zero_le _)
      (by simp [c0, compileDet, hi, stayAct, Action.apply, carryAt_zero])
      (by simp [c0, compileDet, hi, stayAct, Action.apply, hready.2])
      (by simp [c0, compileDet, hi, stayAct, Action.apply, workStay, (hready.1 r).2])
      (fun r' _ => by simp [c0, compileDet, hi, stayAct, Action.apply, workStay, (hready.1 r').2])
      (fun r' _ => by
        simp only [c0, compileDet, hi, stayAct, Action.apply, workStay]; exact (hready.1 r').1)
      (fun z => by
        simp only [c0, compileDet, hi, stayAct, Action.apply, workStay]
        rw [(hready.1 r).1 z]; split_ifs <;> try rfl
        all_goals omega)
  refine ⟨1 + k, c', by omega, detPath_trans hst0 hp', hqf, ?_, hrf⟩
  rw [hinpf]; simp [c0, compileDet, hi, stayAct, Action.apply]

/-- **Copying a compiled register.** From a ready boundary the copy instruction transfers the
source value to the destination, leaving the input head and other registers unchanged and
reaching the next ready boundary by deterministic transitions. -/
theorem detPath_copy {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) {x : List Bool}
    (l next : L) (src dst : Fin R) (hi : P.inst l = .copy src dst next)
    (regs : Fin R → Fin (2 ^ x.length.size)) (c : Cfg R Bool (CompState R L) x)
    (hq : c.state = some (.exec l)) (hready : ReadyCfg regs c) :
    ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c c' ∧
      c'.state = some (.exec next) ∧ c'.inputPos = c.inputPos ∧
      ReadyCfg (Function.update regs dst (regs src)) c' := by
  let m := x.length.size
  have hst0 :=
    detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) hready.2
  set c0 := (compileDet hR P (.exec l) c.inputSymbol c.workTapeSymbols).apply c
  have hloop : ∀ (rem j : ℕ) (c₁ : Cfg R Bool (CompState R L) x),
      m - j = rem → j ≤ m →
      c₁.state = some (.copyRun src dst next) → c₁.output = [] →
      c₁.workTapePos src = (j : ℤ) → c₁.workTapePos dst = (j : ℤ) →
      (∀ r', r' ≠ src → r' ≠ dst → c₁.workTapePos r' = 0) →
      (∀ r' ≠ dst, TapeHolds m (regs r') (c₁.workTapes r')) →
      (∀ z : ℤ, c₁.workTapes dst z =
        if 0 ≤ z ∧ z < (j : ℤ) then some ((regs src).val.testBit z.toNat)
        else if (j : ℤ) ≤ z ∧ z < (m : ℤ) then some ((regs dst).val.testBit z.toNat)
        else none) →
      ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c₁ c' ∧
        c'.state = some (.exec next) ∧ c'.inputPos = c₁.inputPos ∧
        ReadyCfg (Function.update regs dst (regs src)) c' := by
    intro rem
    induction rem with
    | zero =>
      intro j c₁ hrem hj hq1 ho1 hps hpd hoth htoth htd
      have hjeq : j = m := by omega
      have hw : c₁.workTapeSymbols src = none := by
        rw [Cfg.workTapeSymbols, hps]
        by_cases hsd : src = dst
        · subst hsd; rw [htd]; split_ifs <;> [omega; omega; rfl]
        · rw [htoth src hsd]; simp [hjeq]
      have hst :=
        detPath_one (detStep_of_ne_guess hR P hq1 (by simp)) (by simp [Cfg.Halted, hq1]) ho1
      set c₂ := (compileDet hR P (.copyRun src dst next) c₁.inputSymbol c₁.workTapeSymbols).apply c₁
      obtain ⟨k, c', _, hrew, hqf, hinpf, hrf⟩ :=
        detPath_rew2 hR P src dst next (Function.update regs dst (regs src)) m (le_refl _) c₂
          (by simp [c₂, compileDet, hw, Action.apply])
          (by simp [c₂, compileDet, hw, Action.apply, ho1])
          (fun r' => by
            simp only [c₂, compileDet, hw, Action.apply, workTwo_fst_none]
            by_cases heq : r' = dst
            · subst heq; rw [Function.update_self]
              intro z; rw [htd z, hjeq]; split_ifs <;> [rfl; omega; rfl]
            · rw [Function.update_of_ne heq]; exact htoth r' heq)
          (by by_cases hsd : src = dst
              · subst hsd; simp [c₂, compileDet, hw, Action.apply, workTwo, hps, hjeq]; omega
              · simp [c₂, compileDet, hw, Action.apply, workTwo, hsd, hps, hjeq]; omega)
          (by simp [c₂, compileDet, hw, Action.apply, workTwo, hpd, hjeq]; omega)
          (fun r' h1 h2 => by
            simp [c₂, compileDet, hw, Action.apply, workTwo, h1, h2, hoth r' h1 h2])
      refine ⟨1 + k, c', by omega, detPath_trans hst hrew, hqf, ?_, hrf⟩
      rw [hinpf]; simp [c₂, compileDet, hw, Action.apply]
    | succ rem ih =>
      intro j c₁ hrem hj hq1 ho1 hps hpd hoth htoth htd
      have hw : c₁.workTapeSymbols src = some ((regs src).val.testBit j) := by
        rw [Cfg.workTapeSymbols, hps]
        by_cases hsd : src = dst
        · subst hsd; rw [htd, ite_eq_right (by omega), ite_eq_left (by omega)]; simp
        · rw [htoth src hsd, ite_eq_left (by omega)]; simp
      have hst :=
        detPath_one (detStep_of_ne_guess hR P hq1 (by simp)) (by simp [Cfg.Halted, hq1]) ho1
      set c₂ := (compileDet hR P (.copyRun src dst next) c₁.inputSymbol c₁.workTapeSymbols).apply c₁
      obtain ⟨k, c', _, hp', hqf, hinpf, hrf⟩ :=
        ih (j + 1) c₂ (by omega) (by omega)
          (by simp [c₂, compileDet, hw, Action.apply])
          (by simp [c₂, compileDet, hw, Action.apply, ho1])
          (by by_cases hsd : src = dst
              · subst hsd; simp [c₂, compileDet, hw, Action.apply, workTwo, hps]
              · simp [c₂, compileDet, hw, Action.apply, workTwo, hsd, hps])
          (by simp [c₂, compileDet, hw, Action.apply, workTwo, hpd])
          (fun r' h1 h2 => by
            simp [c₂, compileDet, hw, Action.apply, workTwo, h1, h2, hoth r' h1 h2])
          (fun r' hne => by
            by_cases hs : r' = src
            · subst hs; simp only [c₂, compileDet, hw, Action.apply, workTwo, hne, ↓reduceIte]
              exact htoth r' hne
            · simp only [c₂, compileDet, hw, Action.apply, workTwo, hne, hs, ↓reduceIte]
              exact htoth r' hne)
          (fun z => by
            simp only [c₂, compileDet, hw, Action.apply, workTwo, ↓reduceIte, hpd]
            by_cases hz : z = (j : ℤ)
            · subst hz; simp
            · rw [Function.update_of_ne hz, htd z]; split_ifs <;> try rfl
              all_goals omega)
      refine ⟨1 + k, c', by omega, detPath_trans hst hp', hqf, ?_, hrf⟩
      rw [hinpf]; simp [c₂, compileDet, hw, Action.apply]
  obtain ⟨k, c', _, hp', hqf, hinpf, hrf⟩ :=
    hloop m 0 c0 (by omega) (Nat.zero_le _)
      (by simp [c0, compileDet, hi, stayAct, Action.apply])
      (by simp [c0, compileDet, hi, stayAct, Action.apply, hready.2])
      (by simp [c0, compileDet, hi, stayAct, Action.apply, workStay, (hready.1 src).2])
      (by simp [c0, compileDet, hi, stayAct, Action.apply, workStay, (hready.1 dst).2])
      (fun r' _ _ => by simp [c0, compileDet, hi, stayAct, Action.apply, workStay, (hready.1 r').2])
      (fun r' _ => by
        simp only [c0, compileDet, hi, stayAct, Action.apply, workStay]; exact (hready.1 r').1)
      (fun z => by
        simp only [c0, compileDet, hi, stayAct, Action.apply, workStay]
        rw [(hready.1 dst).1 z]; split_ifs <;> try rfl
        all_goals omega)
  refine ⟨1 + k, c', by omega, detPath_trans hst0 hp', hqf, ?_, hrf⟩
  rw [hinpf]; simp [c0, compileDet, hi, stayAct, Action.apply]

/-- **Equality branch on compiled registers.** Starting with ready registers, the equality test
takes the positive exit exactly when the two values agree. It restores the ready registers
and input position at the destination. -/
theorem detPath_eq {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) {x : List Bool}
    (l yes no : L) (r₁ r₂ : Fin R) (hi : P.inst l = .eq r₁ r₂ yes no)
    (regs : Fin R → Fin (2 ^ x.length.size)) (c : Cfg R Bool (CompState R L) x)
    (hq : c.state = some (.exec l)) (hready : ReadyCfg regs c) :
    let dst : L := if regs r₁ = regs r₂ then yes else no
    ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c c' ∧
      c'.state = some (.exec dst) ∧ c'.inputPos = c.inputPos ∧ ReadyCfg regs c' := by
  dsimp only
  let m := x.length.size
  set dst : L := if regs r₁ = regs r₂ then yes else no
  let eqPref : ℕ → Bool :=
    fun j => decide (∀ i < j, (regs r₁).val.testBit i = (regs r₂).val.testBit i)
  have heq0 : eqPref 0 = true := by simp [eqPref]
  have heqSucc : ∀ j,
    eqPref (j + 1) = (eqPref j && ((regs r₁).val.testBit j == (regs r₂).val.testBit j)) :=
    fun j => by
      dsimp only [eqPref]
      by_cases h1 : ∀ i < j, (regs r₁).val.testBit i = (regs r₂).val.testBit i
      · by_cases h2 : (regs r₁).val.testBit j = (regs r₂).val.testBit j
        · have hall : ∀ i < j + 1, (regs r₁).val.testBit i = (regs r₂).val.testBit i :=
          fun i hi => by
            rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
            · exact h1 i hlt
            · exact h2
          rw [decide_eq_true hall, decide_eq_true h1, h2]; simp
        · have hnot : ¬ ∀ i < j + 1, (regs r₁).val.testBit i = (regs r₂).val.testBit i :=
            fun hall => h2 (hall j (Nat.lt_succ_self j))
          rw [decide_eq_false hnot, decide_eq_true h1]; simp [h2]
      · have hnot : ¬ ∀ i < j + 1, (regs r₁).val.testBit i = (regs r₂).val.testBit i :=
          fun hall => h1 fun i hi => hall i (Nat.lt_succ_of_lt hi)
        rw [decide_eq_false hnot, decide_eq_false h1]; rfl
  have heqM : (if eqPref m then yes else no) = dst := by
    have hiff : (∀ i < m, (regs r₁).val.testBit i = (regs r₂).val.testBit i) ↔ regs r₁ = regs r₂ :=
      by
      constructor
      · intro hall
        apply Fin.ext; apply Nat.eq_of_testBit_eq; intro i
        by_cases him : i < m
        · exact hall i him
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (regs r₁).isLt (Nat.pow_le_pow_right (by omega)
          (by omega))),
            Nat.testBit_lt_two_pow (lt_of_lt_of_le (regs r₂).isLt (Nat.pow_le_pow_right (by omega)
              (by omega)))]
      · intro h i _; rw [h]
    by_cases he : regs r₁ = regs r₂
    · simp [dst, eqPref, he]
    · simp [dst, eqPref, he, show ¬ ∀ i < m, (regs r₁).val.testBit i = (regs r₂).val.testBit i from
        fun h => he (hiff.mp h)]
  have hst0 :=
    detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) hready.2
  set c0 := (compileDet hR P (.exec l) c.inputSymbol c.workTapeSymbols).apply c
  have hloop : ∀ (rem j : ℕ) (c₁ : Cfg R Bool (CompState R L) x),
      m - j = rem → j ≤ m →
      c₁.state = some (.eqRun r₁ r₂ (eqPref j) yes no) → c₁.output = [] →
      c₁.workTapePos r₁ = (j : ℤ) → c₁.workTapePos r₂ = (j : ℤ) →
      (∀ r', r' ≠ r₁ → r' ≠ r₂ → c₁.workTapePos r' = 0) →
      (∀ r', TapeHolds m (regs r') (c₁.workTapes r')) →
      ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c₁ c' ∧
        c'.state = some (.exec dst) ∧ c'.inputPos = c₁.inputPos ∧ ReadyCfg regs c' := by
    intro rem
    induction rem with
    | zero =>
      intro j c₁ hrem hj hq1 ho1 hp1 hp2 hoth ht
      have hjeq : j = m := by omega
      have hw1 : c₁.workTapeSymbols r₁ = none :=
        by rw [Cfg.workTapeSymbols, hp1, ht r₁]; simp [hjeq]
      have hw2 : c₁.workTapeSymbols r₂ = none :=
        by rw [Cfg.workTapeSymbols, hp2, ht r₂]; simp [hjeq]
      have hst :=
        detPath_one (detStep_of_ne_guess hR P hq1 (by simp)) (by simp [Cfg.Halted, hq1]) ho1
      set c₂ :=
        (compileDet hR P (.eqRun r₁ r₂
          (eqPref j) yes no) c₁.inputSymbol c₁.workTapeSymbols).apply c₁
      obtain ⟨k, c', _, hrew, hqf, hinpf, hrf⟩ :=
        detPath_rew2 hR P r₁ r₂ dst regs m (le_refl _) c₂
          (by simp [c₂, compileDet, hw1, hw2, Action.apply, hjeq, heqM])
          (by simp [c₂, compileDet, hw1, hw2, Action.apply, ho1])
          (fun r' => by simp only [c₂, compileDet, hw1, hw2, Action.apply,
            workTwo_fst_none]; exact ht r')
          (by by_cases h12 : r₁ = r₂
              · subst h12; simp [c₂, compileDet, hw1, Action.apply, workTwo, hp1, hjeq]; omega
              · simp [c₂, compileDet, hw1, hw2, Action.apply, workTwo, h12, hp1, hjeq]; omega)
          (by simp [c₂, compileDet, hw1, hw2, Action.apply, workTwo, hp2, hjeq]; omega)
          (fun r' h1 h2 => by
            simp [c₂, compileDet, hw1, hw2, Action.apply, workTwo, h1, h2, hoth r' h1 h2])
      refine ⟨1 + k, c', by omega, detPath_trans hst hrew, hqf, ?_, hrf⟩
      rw [hinpf]; simp [c₂, compileDet, hw1, hw2, Action.apply]
    | succ rem ih =>
      intro j c₁ hrem hj hq1 ho1 hp1 hp2 hoth ht
      have hw1 : c₁.workTapeSymbols r₁ = some ((regs r₁).val.testBit j) := by
        rw [Cfg.workTapeSymbols, hp1, ht r₁, ite_eq_left (by omega)]; simp
      have hw2 : c₁.workTapeSymbols r₂ = some ((regs r₂).val.testBit j) := by
        rw [Cfg.workTapeSymbols, hp2, ht r₂, ite_eq_left (by omega)]; simp
      have hst :=
        detPath_one (detStep_of_ne_guess hR P hq1 (by simp)) (by simp [Cfg.Halted, hq1]) ho1
      set c₂ :=
        (compileDet hR P (.eqRun r₁ r₂
          (eqPref j) yes no) c₁.inputSymbol c₁.workTapeSymbols).apply c₁
      obtain ⟨k, c', _, hp', hqf, hinpf, hrf⟩ :=
        ih (j + 1) c₂ (by omega) (by omega)
          (by simp [c₂, compileDet, hw1, hw2, Action.apply, heqSucc])
          (by simp [c₂, compileDet, hw1, hw2, Action.apply, ho1])
          (by by_cases h12 : r₁ = r₂
              · subst h12; simp [c₂, compileDet, hw1, Action.apply, workTwo, hp1]
              · simp [c₂, compileDet, hw1, hw2, Action.apply, workTwo, h12, hp1])
          (by simp [c₂, compileDet, hw1, hw2, Action.apply, workTwo, hp2])
          (fun r' h1 h2 => by
            simp [c₂, compileDet, hw1, hw2, Action.apply, workTwo, h1, h2, hoth r' h1 h2])
          (fun r' => by simp only [c₂, compileDet, hw1, hw2, Action.apply,
            workTwo_fst_none]; exact ht r')
      refine ⟨1 + k, c', by omega, detPath_trans hst hp', hqf, ?_, hrf⟩
      rw [hinpf]; simp [c₂, compileDet, hw1, hw2, Action.apply]
  obtain ⟨k, c', _, hp', hqf, hinpf, hrf⟩ :=
    hloop m 0 c0 (by omega) (Nat.zero_le _)
      (by simp [c0, compileDet, hi, stayAct, Action.apply, heq0])
      (by simp [c0, compileDet, hi, stayAct, Action.apply, hready.2])
      (by simp [c0, compileDet, hi, stayAct, Action.apply, workStay, (hready.1 r₁).2])
      (by simp [c0, compileDet, hi, stayAct, Action.apply, workStay, (hready.1 r₂).2])
      (fun r' _ _ => by simp [c0, compileDet, hi, stayAct, Action.apply, workStay, (hready.1 r').2])
      (fun r' => by
        simp only [c0, compileDet, hi, stayAct, Action.apply, workStay]; exact (hready.1 r').1)
  refine ⟨1 + k, c', by omega, detPath_trans hst0 hp', hqf, ?_, hrf⟩
  rw [hinpf]; simp [c0, compileDet, hi, stayAct, Action.apply]

/-- **Order branch on compiled registers.** Starting with ready registers, the order test takes
the positive exit exactly when the first value is strictly smaller. It restores the ready
registers and input position at the destination. -/
theorem detPath_lt {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) {x : List Bool}
    (l yes no : L) (r₁ r₂ : Fin R) (hi : P.inst l = .lt r₁ r₂ yes no)
    (regs : Fin R → Fin (2 ^ x.length.size)) (c : Cfg R Bool (CompState R L) x)
    (hq : c.state = some (.exec l)) (hready : ReadyCfg regs c) :
    let dst : L := if (regs r₁).val < (regs r₂).val then yes else no
    ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c c' ∧
      c'.state = some (.exec dst) ∧ c'.inputPos = c.inputPos ∧ ReadyCfg regs c' := by
  dsimp only
  let m := x.length.size
  set dst : L := if (regs r₁).val < (regs r₂).val then yes else no
  have hltM : (if ltScan (regs r₁).val (regs r₂).val m then yes else no) = dst := by
    rw [ltScan_eq_decide_lt, Nat.mod_eq_of_lt (regs r₁).isLt, Nat.mod_eq_of_lt (regs r₂).isLt]
    by_cases h : (regs r₁).val < (regs r₂).val <;> simp [dst, h]
  have hst0 :=
    detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) hready.2
  set c0 := (compileDet hR P (.exec l) c.inputSymbol c.workTapeSymbols).apply c
  have hloop : ∀ (rem j : ℕ) (c₁ : Cfg R Bool (CompState R L) x),
      m - j = rem → j ≤ m →
      c₁.state = some (.ltRun r₁ r₂ (ltScan (regs r₁).val (regs r₂).val j) yes no) →
      c₁.output = [] → c₁.workTapePos r₁ = (j : ℤ) → c₁.workTapePos r₂ = (j : ℤ) →
      (∀ r', r' ≠ r₁ → r' ≠ r₂ → c₁.workTapePos r' = 0) →
      (∀ r', TapeHolds m (regs r') (c₁.workTapes r')) →
      ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c₁ c' ∧
        c'.state = some (.exec dst) ∧ c'.inputPos = c₁.inputPos ∧ ReadyCfg regs c' := by
    intro rem
    induction rem with
    | zero =>
      intro j c₁ hrem hj hq1 ho1 hp1 hp2 hoth ht
      have hjeq : j = m := by omega
      have hw1 : c₁.workTapeSymbols r₁ = none :=
        by rw [Cfg.workTapeSymbols, hp1, ht r₁]; simp [hjeq]
      have hw2 : c₁.workTapeSymbols r₂ = none :=
        by rw [Cfg.workTapeSymbols, hp2, ht r₂]; simp [hjeq]
      have hst :=
        detPath_one (detStep_of_ne_guess hR P hq1 (by simp)) (by simp [Cfg.Halted, hq1]) ho1
      set c₂ := (compileDet hR P (.ltRun r₁ r₂ (ltScan (regs r₁).val (regs r₂).val j) yes no)
        c₁.inputSymbol c₁.workTapeSymbols).apply c₁
      obtain ⟨k, c', _, hrew, hqf, hinpf, hrf⟩ :=
        detPath_rew2 hR P r₁ r₂ dst regs m (le_refl _) c₂
          (by simp [c₂, compileDet, hw1, hw2, Action.apply, hjeq, hltM])
          (by simp [c₂, compileDet, hw1, hw2, Action.apply, ho1])
          (fun r' => by simp only [c₂, compileDet, hw1, hw2, Action.apply,
            workTwo_fst_none]; exact ht r')
          (by by_cases h12 : r₁ = r₂
              · subst h12; simp [c₂, compileDet, hw1, Action.apply, workTwo, hp1, hjeq]; omega
              · simp [c₂, compileDet, hw1, hw2, Action.apply, workTwo, h12, hp1, hjeq]; omega)
          (by simp [c₂, compileDet, hw1, hw2, Action.apply, workTwo, hp2, hjeq]; omega)
          (fun r' h1 h2 => by
            simp [c₂, compileDet, hw1, hw2, Action.apply, workTwo, h1, h2, hoth r' h1 h2])
      refine ⟨1 + k, c', by omega, detPath_trans hst hrew, hqf, ?_, hrf⟩
      rw [hinpf]; simp [c₂, compileDet, hw1, hw2, Action.apply]
    | succ rem ih =>
      intro j c₁ hrem hj hq1 ho1 hp1 hp2 hoth ht
      have hw1 : c₁.workTapeSymbols r₁ = some ((regs r₁).val.testBit j) := by
        rw [Cfg.workTapeSymbols, hp1, ht r₁, ite_eq_left (by omega)]; simp
      have hw2 : c₁.workTapeSymbols r₂ = some ((regs r₂).val.testBit j) := by
        rw [Cfg.workTapeSymbols, hp2, ht r₂, ite_eq_left (by omega)]; simp
      have hst :=
        detPath_one (detStep_of_ne_guess hR P hq1 (by simp)) (by simp [Cfg.Halted, hq1]) ho1
      set c₂ := (compileDet hR P (.ltRun r₁ r₂ (ltScan (regs r₁).val (regs r₂).val j) yes no)
        c₁.inputSymbol c₁.workTapeSymbols).apply c₁
      obtain ⟨k, c', _, hp', hqf, hinpf, hrf⟩ :=
        ih (j + 1) c₂ (by omega) (by omega)
          (by simp [c₂, compileDet, hw1, hw2, Action.apply, ltScan])
          (by simp [c₂, compileDet, hw1, hw2, Action.apply, ho1])
          (by by_cases h12 : r₁ = r₂
              · subst h12; simp [c₂, compileDet, hw1, Action.apply, workTwo, hp1]
              · simp [c₂, compileDet, hw1, hw2, Action.apply, workTwo, h12, hp1])
          (by simp [c₂, compileDet, hw1, hw2, Action.apply, workTwo, hp2])
          (fun r' h1 h2 => by
            simp [c₂, compileDet, hw1, hw2, Action.apply, workTwo, h1, h2, hoth r' h1 h2])
          (fun r' => by simp only [c₂, compileDet, hw1, hw2, Action.apply,
            workTwo_fst_none]; exact ht r')
      refine ⟨1 + k, c', by omega, detPath_trans hst hp', hqf, ?_, hrf⟩
      rw [hinpf]; simp [c₂, compileDet, hw1, hw2, Action.apply]
  obtain ⟨k, c', _, hp', hqf, hinpf, hrf⟩ :=
    hloop m 0 c0 (by omega) (Nat.zero_le _)
      (by simp [c0, compileDet, hi, stayAct, Action.apply, ltScan])
      (by simp [c0, compileDet, hi, stayAct, Action.apply, hready.2])
      (by simp [c0, compileDet, hi, stayAct, Action.apply, workStay, (hready.1 r₁).2])
      (by simp [c0, compileDet, hi, stayAct, Action.apply, workStay, (hready.1 r₂).2])
      (fun r' _ _ => by simp [c0, compileDet, hi, stayAct, Action.apply, workStay, (hready.1 r').2])
      (fun r' => by
        simp only [c0, compileDet, hi, stayAct, Action.apply, workStay]; exact (hready.1 r').1)
  refine ⟨1 + k, c', by omega, detPath_trans hst0 hp', hqf, ?_, hrf⟩
  rw [hinpf]; simp [c0, compileDet, hi, stayAct, Action.apply]

end Cslib.Complexity.FOTC.Internal
