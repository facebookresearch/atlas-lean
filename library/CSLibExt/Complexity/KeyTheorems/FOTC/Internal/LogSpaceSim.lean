/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.KeyTheorems.FOTC.Internal.LogSpaceLib

/-! # Simulation equivalence and NL membership for fixed-width register programs -/

@[expose] public section

namespace Cslib.Complexity.FOTC.Internal

open _root_.Turing
open Cslib.Complexity.Classes
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.FOTC

private theorem detPath_zero {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) {x : List Bool}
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

private theorem detPath_inc {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) {x : List Bool}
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
        · have := (carryAt_eq_true_iff_of_lt his).mp hc; omega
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

private theorem detPath_copy {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) {x : List Bool}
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

private theorem detPath_eq {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) {x : List Bool}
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

private theorem detPath_lt {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) {x : List Bool}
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

private theorem guess_fwd {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) {x : List Bool}
    (l next : L) (r : Fin R) (hi : P.inst l = .guess r next)
    (regs : Fin R → Fin (2 ^ x.length.size)) (v : Fin (2 ^ x.length.size))
    (c : Cfg R Bool (CompState R L) x)
    (hq : c.state = some (.exec l)) (hready : ReadyCfg regs c) :
    ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x),
      Relation.RelatesInSteps (compile hR P).Step c c' k ∧
      c'.state = some (.exec next) ∧ c'.inputPos = c.inputPos ∧
      ReadyCfg (Function.update regs r v) c' := by
  let m := x.length.size
  have hst0 := detPath_toRelatesInSteps
    (detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) hready.2)
  set c0 := (compileDet hR P (.exec l) c.inputSymbol c.workTapeSymbols).apply c
  have hloop : ∀ (rem j : ℕ) (c₁ : Cfg R Bool (CompState R L) x),
      m - j = rem → j ≤ m →
      c₁.state = some (.guessRun r next) → c₁.output = [] →
      c₁.workTapePos r = (j : ℤ) → (∀ r' ≠ r, c₁.workTapePos r' = 0) →
      (∀ r' ≠ r, TapeHolds m (regs r') (c₁.workTapes r')) →
      (∀ z : ℤ, c₁.workTapes r z =
        if 0 ≤ z ∧ z < (j : ℤ) then some (v.val.testBit z.toNat)
        else if (j : ℤ) ≤ z ∧ z < (m : ℤ) then some ((regs r).val.testBit z.toNat)
        else none) →
      ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x),
        Relation.RelatesInSteps (compile hR P).Step c₁ c' k ∧
        c'.state = some (.exec next) ∧ c'.inputPos = c₁.inputPos ∧
        ReadyCfg (Function.update regs r v) c' := by
    intro rem
    induction rem with
    | zero =>
      intro j c₁ hrem hj hq1 ho1 hp1 hoth htoth htr
      have hjeq : j = m := by omega
      have hw : c₁.workTapeSymbols r = none := by
        rw [Cfg.workTapeSymbols, hp1, htr]; split_ifs <;> [omega; omega; rfl]
      set act : Action R Bool (CompState R L) :=
        ⟨0, workOne r (none, .neg), none, some (.rew1 r next)⟩
      have hstep1 : (compile hR P).Step c₁ (act.apply c₁) := by
        simp only [MultiTapeNTM.Step, hq1, compile, hw]
        exact ⟨act, rfl, rfl⟩
      set c₂ := act.apply c₁
      obtain ⟨k, c', _, hrew, hqf, hinpf, hrf⟩ :=
        detPath_rew1 hR P r next (Function.update regs r v) m (le_refl _) c₂
          (by simp [c₂, act, Action.apply])
          (by simp [c₂, act, Action.apply, ho1])
          (fun r' => by
            simp only [c₂, act, Action.apply, workOne_fst_none]
            by_cases heq : r' = r
            · subst heq; rw [Function.update_self]
              intro z; rw [htr z, hjeq]; split_ifs <;> [rfl; omega; rfl]
            · rw [Function.update_of_ne heq]; exact htoth r' heq)
          (by simp [c₂, act, Action.apply, workOne, hp1, hjeq]; omega)
          (fun r' hne => by
            simp [c₂, act, Action.apply, workOne, Function.update_of_ne hne, workStay, hoth r' hne])
      refine ⟨k + 1, c', (detPath_toRelatesInSteps hrew).head _ _ _ _ hstep1, hqf, ?_, hrf⟩
      rw [hinpf]; simp [c₂, act, Action.apply]
    | succ rem ih =>
      intro j c₁ hrem hj hq1 ho1 hp1 hoth htoth htr
      have hw : c₁.workTapeSymbols r = some ((regs r).val.testBit j) := by
        rw [Cfg.workTapeSymbols, hp1, htr, ite_eq_right (by omega), ite_eq_left (by omega)]; simp
      set act : Action R Bool (CompState R L) :=
        ⟨0, workOne r (some (some (v.val.testBit j)), .pos), none, some (.guessRun r next)⟩
      have hstep1 : (compile hR P).Step c₁ (act.apply c₁) := by
        simp only [MultiTapeNTM.Step, hq1, compile, hw]
        exact ⟨act, ⟨v.val.testBit j, rfl⟩, rfl⟩
      set c₂ := act.apply c₁
      obtain ⟨k, c', hp', hqf, hinpf, hrf⟩ :=
        ih (j + 1) c₂ (by omega) (by omega)
          (by simp [c₂, act, Action.apply])
          (by simp [c₂, act, Action.apply, ho1])
          (by simp [c₂, act, Action.apply, workOne, hp1])
          (fun r' hne => by
            simp [c₂, act, Action.apply, workOne, Function.update_of_ne hne, workStay, hoth r' hne])
          (fun r' hne => by
            simp only [c₂, act, Action.apply, workOne, Function.update_of_ne hne, workStay]
            exact htoth r' hne)
          (fun z => by
            simp only [c₂, act, Action.apply, workOne, Function.update_self, hp1]
            by_cases hz : z = (j : ℤ)
            · subst hz; simp
            · rw [Function.update_of_ne hz, htr z]; split_ifs <;> try rfl
              all_goals omega)
      refine ⟨k + 1, c', hp'.head _ _ _ _ hstep1, hqf, ?_, hrf⟩
      rw [hinpf]; simp [c₂, act, Action.apply]
  obtain ⟨k, c', hp', hqf, hinpf, hrf⟩ :=
    hloop m 0 c0 (by omega) (Nat.zero_le _)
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
  refine ⟨1 + k, c', hst0.trans hp', hqf, ?_, hrf⟩
  rw [hinpf]; simp [c0, compileDet, hi, stayAct, Action.apply]

private theorem guess_bwd {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) {x : List Bool}
    (l next : L) (r : Fin R) (hi : P.inst l = .guess r next)
    (regs : Fin R → Fin (2 ^ x.length.size)) (n : ℕ)
    (c c_f : Cfg R Bool (CompState R L) x)
    (hq : c.state = some (.exec l)) (hready : ReadyCfg regs c)
    (hs : Relation.RelatesInSteps (compile hR P).Step c c_f n) (hh : c_f.Halted) :
    ∃ (v : Fin (2 ^ x.length.size)) (c' : Cfg R Bool (CompState R L) x) (n' : ℕ),
      n' < n ∧ Relation.RelatesInSteps (compile hR P).Step c' c_f n' ∧
      c'.state = some (.exec next) ∧ c'.inputPos = c.inputPos ∧
      ReadyCfg (Function.update regs r v) c' := by
  let m := x.length.size
  have hst0 :=
    detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) hready.2
  obtain ⟨h1le, hs0⟩ := detPath_strip hst0 hs hh
  set c0 := (compileDet hR P (.exec l) c.inputSymbol c.workTapeSymbols).apply c
  have hloop : ∀ (rem j : ℕ) (bits : ℕ → Bool) (c₁ : Cfg R Bool (CompState R L) x) (n₁ : ℕ),
      m - j = rem → j ≤ m →
      c₁.state = some (.guessRun r next) → c₁.output = [] →
      c₁.workTapePos r = (j : ℤ) → (∀ r' ≠ r, c₁.workTapePos r' = 0) →
      (∀ r' ≠ r, TapeHolds m (regs r') (c₁.workTapes r')) →
      (∀ z : ℤ, c₁.workTapes r z =
        if 0 ≤ z ∧ z < (j : ℤ) then some (bits z.toNat)
        else if (j : ℤ) ≤ z ∧ z < (m : ℤ) then some ((regs r).val.testBit z.toNat)
        else none) →
      Relation.RelatesInSteps (compile hR P).Step c₁ c_f n₁ →
      ∃ (v : Fin (2 ^ m)) (c' : Cfg R Bool (CompState R L) x) (n' : ℕ),
        n' ≤ n₁ ∧ Relation.RelatesInSteps (compile hR P).Step c' c_f n' ∧
        c'.state = some (.exec next) ∧ c'.inputPos = c₁.inputPos ∧
        ReadyCfg (Function.update regs r v) c' := by
    intro rem
    induction rem with
    | zero =>
      intro j bits c₁ n₁ hrem hj hq1 ho1 hp1 hoth htoth htr hs1
      have hjeq : j = m := by omega
      have hw : c₁.workTapeSymbols r = none := by
        rw [Cfg.workTapeSymbols, hp1, htr]; split_ifs <;> [omega; omega; rfl]
      set v : Fin (2 ^ m) := ⟨Nat.ofBits (fun i : Fin m => bits i.val), Nat.ofBits_lt_two_pow _⟩
      set act : Action R Bool (CompState R L) :=
        ⟨0, workOne r (none, .neg), none, some (.rew1 r next)⟩
      have hdet1 : ∀ c', (compile hR P).Step c₁ c' ↔ c' = act.apply c₁ := fun c' => by
        simp only [MultiTapeNTM.Step, hq1, compile, hw]; simp [act]
      have hd1 := detPath_one hdet1 (by simp [Cfg.Halted, hq1]) ho1
      set c₂ := act.apply c₁
      obtain ⟨k, c', _, hrew, hqf, hinpf, hrf⟩ :=
        detPath_rew1 hR P r next (Function.update regs r v) m (le_refl _) c₂
          (by simp [c₂, act, Action.apply])
          (by simp [c₂, act, Action.apply, ho1])
          (fun r' => by
            simp only [c₂, act, Action.apply, workOne_fst_none]
            by_cases heq : r' = r
            · subst heq; rw [Function.update_self]
              intro z; rw [htr z, hjeq]
              split_ifs with h1 h2
              · congr 1
                have hzlt : z.toNat < m := by omega
                simp [v, Nat.testBit_ofBits_lt _ _ hzlt]
              · omega
              · rfl
            · rw [Function.update_of_ne heq]; exact htoth r' heq)
          (by simp [c₂, act, Action.apply, workOne, hp1, hjeq]; omega)
          (fun r' hne => by
            simp [c₂, act, Action.apply, workOne, Function.update_of_ne hne, workStay, hoth r' hne])
      obtain ⟨_, hrem'⟩ := detPath_strip (detPath_trans hd1 hrew) hs1 hh
      refine ⟨v, c', n₁ - (1 + k), Nat.sub_le _ _, hrem', hqf, ?_, hrf⟩
      rw [hinpf]; simp [c₂, act, Action.apply]
    | succ rem ih =>
      intro j bits c₁ n₁ hrem hj hq1 ho1 hp1 hoth htoth htr hs1
      have hw : c₁.workTapeSymbols r = some ((regs r).val.testBit j) := by
        rw [Cfg.workTapeSymbols, hp1, htr, ite_eq_right (by omega), ite_eq_left (by omega)]; simp
      rcases relatesInSteps_head_cases hs1 with ⟨rfl, rfl⟩ | ⟨c₂, n₂, rfl, hstep1, hrest⟩
      · exact absurd hh (by simp [Cfg.Halted, hq1])
      · simp only [MultiTapeNTM.Step, hq1, compile, hw] at hstep1
        obtain ⟨act, ⟨b, rfl⟩, rfl⟩ := hstep1
        set c₂ := (⟨0, workOne r (some (some b), .pos), none,
          some (.guessRun r next)⟩ : Action R Bool (CompState R L)).apply c₁
        let bits' : ℕ → Bool := Function.update bits j b
        obtain ⟨v, c', n', hle', hrem', hqf, hinpf, hrf⟩ :=
          ih (j + 1) bits' c₂ n₂ (by omega) (by omega)
            (by simp [c₂, Action.apply])
            (by simp [c₂, Action.apply, ho1])
            (by simp [c₂, Action.apply, workOne, hp1])
            (fun r' hne => by
              simp [c₂, Action.apply, workOne, Function.update_of_ne hne, workStay, hoth r' hne])
            (fun r' hne => by
              simp only [c₂, Action.apply, workOne, Function.update_of_ne hne, workStay]
              exact htoth r' hne)
            (fun z => by
              simp only [c₂, Action.apply, workOne, Function.update_self, hp1]
              by_cases hz : z = (j : ℤ)
              · subst hz; simp [bits']
              · rw [Function.update_of_ne hz, htr z]
                by_cases hlt1 : 0 ≤ z ∧ z < (j : ℤ)
                · rw [ite_eq_left hlt1,
                    ite_eq_left (show 0 ≤ z ∧ z < ((j + 1 : ℕ) : ℤ) by omega)]
                  congr 1; exact (Function.update_of_ne (show z.toNat ≠ j by omega) b bits).symm
                · rw [ite_eq_right hlt1,
                    ite_eq_right (show ¬ (0 ≤ z ∧ z < ((j + 1 : ℕ) : ℤ)) by omega)]
                  by_cases hlt2 : (j : ℤ) ≤ z ∧ z < (m : ℤ)
                  · rw [ite_eq_left hlt2,
                      ite_eq_left (show ((j + 1 : ℕ) : ℤ) ≤ z ∧ z < (m : ℤ) by omega)]
                  · rw [ite_eq_right hlt2,
                      ite_eq_right (show ¬ (((j + 1 : ℕ) : ℤ) ≤ z ∧ z < (m : ℤ)) by omega)])
            hrest
        refine ⟨v, c', n', by omega, hrem', hqf, ?_, hrf⟩
        rw [hinpf]; simp [c₂, Action.apply]
  obtain ⟨v, c', n', hle', hrem', hqf, hinpf, hrf⟩ :=
    hloop m 0 (fun _ => false) c0 (n - 1) (by omega) (Nat.zero_le _)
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
      hs0
  refine ⟨v, c', n', by omega, hrem', hqf, ?_, hrf⟩
  rw [hinpf]; simp [c0, compileDet, hi, stayAct, Action.apply]

private theorem testBit_decodeNat_of_bits (bits : List Bool) (i : ℕ) :
    (Computability.decodeNat bits).testBit i =
      if i < bits.length then bits[i]?.getD false
      else if i = bits.length ∧ bits.getLast? = some false then true
      else false := by
  have hnorm := FramedCNF.normalizeNat_eq_encode_decode bits
  unfold FramedCNF.normalizeNat at hnorm
  have hlen : (Computability.encodeNat (Computability.decodeNat bits)).length =
      (Computability.decodeNat bits).size := MetaMathlibExt.BinaryNatEncoding.length_encodeNat _
  by_cases hi : i < (Computability.decodeNat bits).size
  · have he := encodeNat_getElem_eq_testBit (Computability.decodeNat bits) i (by omega)
    rw [← he]
    by_cases hf : bits.getLast? = some false
    · rw [ite_eq_left hf] at hnorm
      have hlen' : bits.length + 1 = (Computability.decodeNat bits).size := by
        have := congrArg List.length hnorm
        simp only [List.length_append, List.length_singleton, hlen] at this; exact this
      have hltApp : i < (bits ++ [true]).length := by simp; omega
      have hget : (Computability.encodeNat (Computability.decodeNat bits))[i]'(by omega) =
          (bits ++ [true])[i]'hltApp := by
        have hopt := congrArg (fun l => l[i]?) hnorm
        rw [List.getElem?_eq_getElem hltApp, List.getElem?_eq_getElem (by omega)] at hopt
        exact (Option.some.inj hopt).symm
      rw [hget]
      by_cases hil : i < bits.length
      · rw [List.getElem_append_left hil, ite_eq_left hil, List.getElem?_eq_getElem hil]; rfl
      · have hieq : i = bits.length := by omega
        subst hieq
        rw [List.getElem_append_right (le_refl _), ite_eq_right (by omega),
          ite_eq_left ⟨rfl, hf⟩]; simp
    · rw [ite_eq_right hf] at hnorm
      have hlen' : bits.length = (Computability.decodeNat bits).size := by
        have := congrArg List.length hnorm; rw [hlen] at this; exact this
      have hil : i < bits.length := by omega
      have hget : (Computability.encodeNat (Computability.decodeNat bits))[i]'(by omega) =
          bits[i]'hil := by
        have hopt := congrArg (fun l => l[i]?) hnorm
        rw [List.getElem?_eq_getElem hil, List.getElem?_eq_getElem (by omega)] at hopt
        exact (Option.some.inj hopt).symm
      rw [hget, ite_eq_left hil, List.getElem?_eq_getElem hil]; rfl
  · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (Nat.size_le.mp (le_refl _))
      (Nat.pow_le_pow_right (by omega) (by omega)))]
    have hlen2 := congrArg List.length hnorm
    rw [hlen] at hlen2
    by_cases hf : bits.getLast? = some false
    · rw [ite_eq_left hf, List.length_append, List.length_singleton] at hlen2
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]
    · rw [ite_eq_right hf] at hlen2
      rw [ite_eq_right (by omega), ite_eq_right (by simp [hf])]

private theorem detPath_parseN {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) {x : List Bool}
    (l ok : L) (r : Fin R) (hi : P.inst l = .parseN r ok)
    (regs : Fin R → Fin (2 ^ x.length.size)) (c : Cfg R Bool (CompState R L) x)
    (hq : c.state = some (.exec l)) (hready : ReadyCfg regs c) :
    match parseNOutcome x c.inputPos x.length.size with
    | some (pos', v) =>
        ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c c' ∧
          c'.state = some (.exec ok) ∧ c'.inputPos = pos' ∧
          ReadyCfg (Function.update regs r v) c'
    | none =>
        ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c c' ∧
          c'.Halted ∧ c'.output = [] := by
  let m := x.length.size
  have hst0 :=
    detPath_one (detStep_of_ne_guess hR P hq (by simp)) (by simp [Cfg.Halted, hq]) hready.2
  set c0 := (compileDet hR P (.exec l) c.inputSymbol c.workTapeSymbols).apply c
  have hclear : ∀ (rem j : ℕ) (v : Fin (2 ^ m)) (c₁ : Cfg R Bool (CompState R L) x),
      m - j = rem → j ≤ m → c₁.state = some (.parseClear r ok) → c₁.output = [] →
      c₁.workTapePos r = (j : ℤ) → (∀ r' ≠ r, c₁.workTapePos r' = 0) →
      (∀ r' ≠ r, TapeHolds m (regs r') (c₁.workTapes r')) →
      (∀ i ≥ j, v.val.testBit i = false) →
      (∀ z : ℤ, c₁.workTapes r z =
        if 0 ≤ z ∧ z < (j : ℤ) then some (v.val.testBit z.toNat)
        else if (j : ℤ) ≤ z ∧ z < (m : ℤ) then some ((regs r).val.testBit z.toNat)
        else none) →
      ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c₁ c' ∧
        c'.state = some (.exec ok) ∧ c'.inputPos = c₁.inputPos ∧
        ReadyCfg (Function.update regs r v) c' := by
    intro rem
    induction rem with
    | zero =>
      intro j v c₁ hrem hj hq1 ho1 hp1 hoth htoth hv0 htr
      have hjeq : j = m := by omega
      have hw : c₁.workTapeSymbols r = none := by
        rw [Cfg.workTapeSymbols, hp1, htr]; split_ifs <;> [omega; omega; rfl]
      have hst :=
        detPath_one (detStep_of_ne_guess hR P hq1 (by simp)) (by simp [Cfg.Halted, hq1]) ho1
      set c₂ := (compileDet hR P (.parseClear r ok) c₁.inputSymbol c₁.workTapeSymbols).apply c₁
      obtain ⟨k, c', _, hrew, hqf, hinpf, hrf⟩ :=
        detPath_rew1 hR P r ok (Function.update regs r v) m (le_refl _) c₂
          (by simp [c₂, compileDet, hw, Action.apply])
          (by simp [c₂, compileDet, hw, Action.apply, ho1])
          (fun r' => by
            simp only [c₂, compileDet, hw, Action.apply, workOne_fst_none]
            by_cases heq : r' = r
            · subst heq; rw [Function.update_self]
              intro z; rw [htr z, hjeq]; split_ifs <;> [rfl; omega; rfl]
            · rw [Function.update_of_ne heq]; exact htoth r' heq)
          (by simp [c₂, compileDet, hw, Action.apply, workOne, hp1, hjeq]; omega)
          (fun r' hne => by
            simp [c₂, compileDet, hw, Action.apply, workOne, Function.update_of_ne hne, workStay,
              hoth r' hne])
      refine ⟨1 + k, c', by omega, detPath_trans hst hrew, hqf, ?_, hrf⟩
      rw [hinpf]; simp [c₂, compileDet, hw, Action.apply]
    | succ rem ih =>
      intro j v c₁ hrem hj hq1 ho1 hp1 hoth htoth hv0 htr
      have hw : c₁.workTapeSymbols r = some ((regs r).val.testBit j) := by
        rw [Cfg.workTapeSymbols, hp1, htr, ite_eq_right (by omega), ite_eq_left (by omega)]; simp
      have hst :=
        detPath_one (detStep_of_ne_guess hR P hq1 (by simp)) (by simp [Cfg.Halted, hq1]) ho1
      set c₂ := (compileDet hR P (.parseClear r ok) c₁.inputSymbol c₁.workTapeSymbols).apply c₁
      obtain ⟨k, c', _, hp', hqf, hinpf, hrf⟩ :=
        ih (j + 1) v c₂ (by omega) (by omega)
          (by simp [c₂, compileDet, hw, Action.apply])
          (by simp [c₂, compileDet, hw, Action.apply, ho1])
          (by simp [c₂, compileDet, hw, Action.apply, workOne, hp1])
          (fun r' hne => by
            simp [c₂, compileDet, hw, Action.apply, workOne, Function.update_of_ne hne, workStay,
              hoth r' hne])
          (fun r' hne => by
            simp only [c₂, compileDet, hw, Action.apply, workOne, Function.update_of_ne hne,
              workStay]
            exact htoth r' hne)
          (fun i hi => hv0 i (by omega))
          (fun z => by
            simp only [c₂, compileDet, hw, Action.apply, workOne, Function.update_self, hp1]
            by_cases hz : z = (j : ℤ)
            · subst hz; simp [hv0 j (le_refl j)]
            · rw [Function.update_of_ne hz, htr z]; split_ifs <;> try rfl
              all_goals omega)
      refine ⟨1 + k, c', by omega, detPath_trans hst hp', hqf, ?_, hrf⟩
      rw [hinpf]; simp [c₂, compileDet, hw, Action.apply]
  have hgo : ∀ (fuel p : ℕ) (bits : List Bool) (c₁ : Cfg R Bool (CompState R L) x),
      x.length - p < fuel → p ≤ x.length → bits.length ≤ m →
      c₁.state = some (.parseTag r bits.getLast? ok) → c₁.output = [] →
      c₁.inputPos.val = p + 1 → c₁.workTapePos r = (bits.length : ℤ) →
      (∀ r' ≠ r, c₁.workTapePos r' = 0) →
      (∀ r' ≠ r, TapeHolds m (regs r') (c₁.workTapes r')) →
      (∀ z : ℤ, c₁.workTapes r z =
        if 0 ≤ z ∧ z < (bits.length : ℤ) then some (bits[z.toNat]?.getD false)
        else if (bits.length : ℤ) ≤ z ∧ z < (m : ℤ) then some ((regs r).val.testBit z.toNat)
        else none) →
      match parseNOutcome.go x m fuel p bits with
      | none =>
          ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧ DetPath (compile hR P) x k c₁ c' ∧
            c'.Halted ∧ c'.output = []
      | some (p', bits') =>
          let n := Computability.decodeNat bits'
          if hsz : n.size ≤ m then
            ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧
              DetPath (compile hR P) x k c₁ c' ∧
              c'.state = some (.exec ok) ∧ c'.inputPos.val = p' + 1 ∧
              ReadyCfg (Function.update regs r ⟨n, Nat.size_le.mp hsz⟩) c'
          else
            ∃ (k : ℕ) (c' : Cfg R Bool (CompState R L) x), 0 < k ∧
              DetPath (compile hR P) x k c₁ c' ∧
              c'.Halted ∧ c'.output = [] := by
    intro fuel
    induction fuel with
    | zero => intro p _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
    | succ fuel ih =>
      intro p bits c₁ hfuel hp hbm hq1 ho1 hinp1 hpr1 hoth1 htoth1 htr1
      simp only [parseNOutcome.go]
      by_cases hpx : p < x.length
      · have hxget : x[p]? = some x[p] := List.getElem?_eq_getElem hpx
        have hsym : c₁.inputSymbol = some x[p] := inputSymbolInner (cfg := c₁) p (by omega) hpx
        rw [hxget]
        cases hxb : x[p] with
        | false =>
          rw [hxb] at hsym
          have hst1 := detPath_one (detStep_of_ne_guess hR P hq1 (by simp))
            (by simp [Cfg.Halted, hq1]) ho1
          set c₂ := (compileDet hR P (.parseTag r bits.getLast? ok) c₁.inputSymbol
            c₁.workTapeSymbols).apply c₁
          have hq2 : c₂.state = some (.parseFinish r (bits.getLast? == some false) ok) := by
            simp [c₂, compileDet, hsym, Action.apply]
          have ho2 : c₂.output = [] := by simp [c₂, compileDet, hsym, Action.apply, ho1]
          have hinp2 : c₂.inputPos.val = p + 2 := by
            simp only [c₂, compileDet, hsym, Action.apply]
            rw [moveInputPos_pos_of_ne_right _ (by omega)]; simp [hinp1]
          have hc2wt : c₂.workTapes = c₁.workTapes := by
            funext r'; simp [c₂, compileDet, hsym, Action.apply, workStay]
          have hc2wp : c₂.workTapePos = c₁.workTapePos := by
            funext r'; simp [c₂, compileDet, hsym, Action.apply, workStay]
          have hnormLen : (Computability.decodeNat bits).size =
              if bits.getLast? = some false then bits.length + 1 else bits.length := by
            have := congrArg List.length (FramedCNF.normalizeNat_eq_encode_decode bits)
            rw [MetaMathlibExt.BinaryNatEncoding.length_encodeNat] at this
            unfold FramedCNF.normalizeNat at this
            by_cases hf0 : bits.getLast? = some false
            · rw [ite_eq_left hf0] at this ⊢
              simp only [List.length_append, List.length_singleton] at this; omega
            · rw [ite_eq_right hf0] at this ⊢; omega
          dsimp only
          by_cases hf : bits.getLast? = some false
          · have hbeq : (bits.getLast? == some false) = true := by simp [hf]
            rw [hbeq] at hq2
            by_cases hsz : (Computability.decodeNat bits).size ≤ m
            · rw [dite_eq_left hsz]
              have hblt : bits.length < m := by rw [hnormLen, ite_eq_left hf] at hsz; omega
              have hw2 : c₂.workTapeSymbols r = some ((regs r).val.testBit bits.length) := by
                rw [Cfg.workTapeSymbols, hc2wt, hc2wp, hpr1, htr1, ite_eq_right (by omega),
                  ite_eq_left (by omega)]; simp
              have hst2 := detPath_one (detStep_of_ne_guess hR P hq2 (by simp))
                (by simp [Cfg.Halted, hq2]) ho2
              set c₃ := (compileDet hR P (.parseFinish r true ok) c₂.inputSymbol
                c₂.workTapeSymbols).apply c₂
              set v : Fin (2 ^ m) := ⟨Computability.decodeNat bits, Nat.size_le.mp hsz⟩
              obtain ⟨k, c', _, hcl, hqf, hinpf, hrf⟩ :=
                hclear (m - (bits.length + 1)) (bits.length + 1) v c₃ rfl (by omega)
                  (by simp [c₃, compileDet, hw2, Action.apply])
                  (by simp [c₃, compileDet, hw2, Action.apply, ho2])
                  (by simp [c₃, compileDet, hw2, Action.apply, workOne, hc2wp, hpr1])
                  (fun r' hne => by
                    simp [c₃, compileDet, hw2, Action.apply, workOne, Function.update_of_ne hne,
                      workStay, hc2wp, hoth1 r' hne])
                  (fun r' hne => by
                    simp only [c₃, compileDet, ↓reduceIte, hw2, Action.apply, workOne,
                      Function.update_of_ne hne, workStay, hc2wt]; exact htoth1 r' hne)
                  (fun i hi => by
                    simp only [v, testBit_decodeNat_of_bits]
                    rw [ite_eq_right (by omega), ite_eq_right (by omega)])
                  (fun z => by
                    simp only [c₃, compileDet, ↓reduceIte, hw2, Action.apply, workOne,
                      Function.update_self, hc2wt, hc2wp, hpr1]
                    by_cases hz : z = (bits.length : ℤ)
                    · subst hz; simp [v, testBit_decodeNat_of_bits, hf]
                    · rw [Function.update_of_ne hz, htr1 z]
                      by_cases h1 : 0 ≤ z ∧ z < (bits.length : ℤ)
                      · rw [ite_eq_left h1,
                          ite_eq_left (show 0 ≤ z ∧ z < ((bits.length + 1 : ℕ) : ℤ) by omega)]
                        congr 1
                        simp [v, testBit_decodeNat_of_bits, show z.toNat < bits.length by omega]
                      · rw [ite_eq_right h1,
                          ite_eq_right (show ¬ (0 ≤ z ∧ z < ((bits.length + 1 : ℕ) : ℤ)) by omega)]
                        by_cases h2 : (bits.length : ℤ) ≤ z ∧ z < (m : ℤ)
                        · rw [ite_eq_left h2,
                            ite_eq_left (show ((bits.length + 1 : ℕ) : ℤ) ≤ z ∧
                              z < (m : ℤ) by omega)]
                        · rw [ite_eq_right h2,
                            ite_eq_right (show ¬ (((bits.length + 1 : ℕ) : ℤ) ≤ z ∧
                              z < (m : ℤ)) by omega)])
              refine ⟨1 + 1 + k, c', by omega, detPath_trans (detPath_trans hst1 hst2) hcl, hqf,
                ?_, hrf⟩
              rw [hinpf]; simp [c₃, compileDet, hw2, Action.apply, hinp2]
            · rw [dite_eq_right hsz]
              have hbeqM : bits.length = m := by rw [hnormLen, ite_eq_left hf] at hsz; omega
              have hw2 : c₂.workTapeSymbols r = none := by
                rw [Cfg.workTapeSymbols, hc2wt, hc2wp, hpr1, htr1, hbeqM]
                split_ifs <;> [omega; omega; rfl]
              have hst2 := detPath_one (detStep_of_ne_guess hR P hq2 (by simp))
                (by simp [Cfg.Halted, hq2]) ho2
              refine ⟨1 + 1, _, by omega, detPath_trans hst1 hst2,
                by simp [compileDet, hw2, stayAct, Action.apply, Cfg.Halted],
                by simp [compileDet, hw2, stayAct, Action.apply, ho2]⟩
          · have hsz : (Computability.decodeNat bits).size ≤ m := by
              rw [hnormLen, ite_eq_right hf]; exact hbm
            rw [dite_eq_left hsz]
            have hbf : (bits.getLast? == some false) = false := by
              cases hg : bits.getLast? with
              | none => rfl
              | some b => cases b <;> simp_all
            rw [hbf] at hq2
            have hst2 := detPath_one (detStep_of_ne_guess hR P hq2 (by simp))
              (by simp [Cfg.Halted, hq2]) ho2
            set c₃ := (compileDet hR P (.parseFinish r false ok) c₂.inputSymbol
              c₂.workTapeSymbols).apply c₂
            set v : Fin (2 ^ m) := ⟨Computability.decodeNat bits, Nat.size_le.mp hsz⟩
            obtain ⟨k, c', _, hcl, hqf, hinpf, hrf⟩ :=
              hclear (m - bits.length) bits.length v c₃ rfl hbm
                (by simp [c₃, compileDet, stayAct, Action.apply])
                (by simp [c₃, compileDet, stayAct, Action.apply, ho2])
                (by simp [c₃, compileDet, stayAct, Action.apply, workStay, hc2wp, hpr1])
                (fun r' hne => by
                  simp [c₃, compileDet, stayAct, Action.apply, workStay, hc2wp, hoth1 r' hne])
                (fun r' hne => by
                  simp only [c₃, compileDet, Bool.false_eq_true, ↓reduceIte, stayAct, Action.apply,
                    workStay, hc2wt]
                  exact htoth1 r' hne)
                (fun i hi => by
                  simp only [v, testBit_decodeNat_of_bits]
                  rw [ite_eq_right (by omega), ite_eq_right (by simp [hf])])
                (fun z => by
                  simp only [c₃, compileDet, Bool.false_eq_true, ↓reduceIte, stayAct, Action.apply,
                    workStay, hc2wt]
                  rw [htr1 z]
                  split_ifs with h1
                  · congr 1; simp [v, testBit_decodeNat_of_bits,
                    show z.toNat < bits.length by omega]
                  · rfl
                  · rfl)
            refine ⟨1 + 1 + k, c', by omega, detPath_trans (detPath_trans hst1 hst2) hcl, hqf, ?_,
              hrf⟩
            rw [hinpf]; simp [c₃, compileDet, stayAct, Action.apply, hinp2]
        | true =>
          rw [hxb] at hsym
          have hst1 := detPath_one (detStep_of_ne_guess hR P hq1 (by simp))
            (by simp [Cfg.Halted, hq1]) ho1
          set c₂ := (compileDet hR P (.parseTag r bits.getLast? ok) c₁.inputSymbol
            c₁.workTapeSymbols).apply c₁
          have hq2 : c₂.state = some (.parseBit r ok) :=
            by simp [c₂, compileDet, hsym, Action.apply]
          have ho2 : c₂.output = [] := by simp [c₂, compileDet, hsym, Action.apply, ho1]
          have hinp2 : c₂.inputPos.val = p + 2 := by
            simp only [c₂, compileDet, hsym, Action.apply]
            rw [moveInputPos_pos_of_ne_right _ (by omega)]; simp [hinp1]
          have hc2wt : c₂.workTapes = c₁.workTapes := by
            funext r'; simp [c₂, compileDet, hsym, Action.apply, workStay]
          have hc2wp : c₂.workTapePos = c₁.workTapePos := by
            funext r'; simp [c₂, compileDet, hsym, Action.apply, workStay]
          by_cases hp1x : p + 1 < x.length
          · have hxget1 : x[p + 1]? = some x[p + 1] := List.getElem?_eq_getElem hp1x
            have hsym2 : c₂.inputSymbol = some x[p + 1] :=
              inputSymbolInner (cfg := c₂) (p + 1) (by omega) hp1x
            rw [hxget1]
            dsimp only
            by_cases hblt : bits.length < m
            · rw [ite_eq_left hblt]
              have hw2 : c₂.workTapeSymbols r = some ((regs r).val.testBit bits.length) := by
                rw [Cfg.workTapeSymbols, hc2wt, hc2wp, hpr1, htr1, ite_eq_right (by omega),
                  ite_eq_left (by omega)]; simp
              have hst2 := detPath_one (detStep_of_ne_guess hR P hq2 (by simp))
                (by simp [Cfg.Halted, hq2]) ho2
              set c₃ :=
                (compileDet hR P (.parseBit r ok) c₂.inputSymbol c₂.workTapeSymbols).apply c₂
              have hlast' : (bits ++ [x[p + 1]]).getLast? = some x[p + 1] := by simp
              have hlen' : (bits ++ [x[p + 1]]).length = bits.length + 1 := by simp
              have hrec := ih (p + 2) (bits ++ [x[p + 1]]) c₃ (by omega) (by omega) (by omega)
                (by simp [c₃, compileDet, hsym2, hw2, Action.apply, hlast'])
                (by simp [c₃, compileDet, hsym2, hw2, Action.apply, ho2])
                (by
                  simp only [c₃, compileDet, hsym2, hw2, Action.apply]
                  rw [moveInputPos_pos_of_ne_right _ (by omega)]; simp [hinp2])
                (by
                  simp [c₃, compileDet, hsym2, hw2, Action.apply, workOne, hc2wp, hpr1, hlen'])
                (fun r' hne => by
                  simp [c₃, compileDet, hsym2, hw2, Action.apply, workOne,
                    Function.update_of_ne hne,
                    workStay, hc2wp, hoth1 r' hne])
                (fun r' hne => by
                  simp only [c₃, compileDet, hsym2, hw2, Action.apply, workOne,
                    Function.update_of_ne hne, workStay, hc2wt]
                  exact htoth1 r' hne)
                (fun z => by
                  simp only [c₃, compileDet, hsym2, hw2, Action.apply, workOne,
                    Function.update_self,
                    hc2wt, hc2wp, hpr1, hlen']
                  by_cases hz : z = (bits.length : ℤ)
                  · subst hz; simp
                  · rw [Function.update_of_ne hz, htr1 z]
                    by_cases h1 : 0 ≤ z ∧ z < (bits.length : ℤ)
                    · rw [ite_eq_left h1,
                        ite_eq_left (show 0 ≤ z ∧ z < ((bits.length + 1 : ℕ) : ℤ) by omega)]
                      congr 1; rw [List.getElem?_append_left (by omega)]
                    · rw [ite_eq_right h1,
                        ite_eq_right (show ¬ (0 ≤ z ∧ z < ((bits.length + 1 : ℕ) : ℤ)) by omega)]
                      by_cases h2 : (bits.length : ℤ) ≤ z ∧ z < (m : ℤ)
                      · rw [ite_eq_left h2,
                          ite_eq_left (show ((bits.length + 1 : ℕ) : ℤ) ≤ z ∧ z < (m : ℤ) by omega)]
                      · rw [ite_eq_right h2,
                          ite_eq_right (show ¬ (((bits.length + 1 : ℕ) : ℤ) ≤ z ∧
                            z < (m : ℤ)) by omega)])
              cases hres : parseNOutcome.go x m fuel (p + 2) (bits ++ [x[p + 1]]) with
              | none =>
                rw [hres] at hrec
                obtain ⟨k, c', _, hp', hh', ho'⟩ := hrec
                exact ⟨1 + 1 + k, c', by omega, detPath_trans (detPath_trans hst1 hst2) hp', hh',
                  ho'⟩
              | some pair =>
                rw [hres] at hrec
                dsimp only at hrec ⊢
                by_cases hsz : (Computability.decodeNat pair.2).size ≤ m
                · rw [dite_eq_left hsz] at hrec ⊢
                  obtain ⟨k, c', _, hp', hqf, hinpf, hrf⟩ := hrec
                  exact ⟨1 + 1 + k, c', by omega, detPath_trans (detPath_trans hst1 hst2) hp',
                    hqf, hinpf, hrf⟩
                · rw [dite_eq_right hsz] at hrec ⊢
                  obtain ⟨k, c', _, hp', hh', ho'⟩ := hrec
                  exact ⟨1 + 1 + k, c', by omega, detPath_trans (detPath_trans hst1 hst2) hp',
                    hh', ho'⟩
            · rw [ite_eq_right hblt]
              have hbeqM : bits.length = m := by omega
              have hw2 : c₂.workTapeSymbols r = none := by
                rw [Cfg.workTapeSymbols, hc2wt, hc2wp, hpr1, htr1, hbeqM]
                split_ifs <;> [omega; omega; rfl]
              have hst2 := detPath_one (detStep_of_ne_guess hR P hq2 (by simp))
                (by simp [Cfg.Halted, hq2]) ho2
              refine ⟨1 + 1, _, by omega, detPath_trans hst1 hst2,
                by simp [compileDet, hsym2, hw2, stayAct, Action.apply, Cfg.Halted],
                by simp [compileDet, hsym2, hw2, stayAct, Action.apply, ho2]⟩
          · have hxget1 : x[p + 1]? = none := List.getElem?_eq_none (by omega)
            have hsym2 : c₂.inputSymbol = none :=
              inputSymbol_eq_none_of_boundary (cfg := c₂) (Or.inr (by omega))
            rw [hxget1]
            have hst2 := detPath_one (detStep_of_ne_guess hR P hq2 (by simp))
              (by simp [Cfg.Halted, hq2]) ho2
            refine ⟨1 + 1, _, by omega, detPath_trans hst1 hst2,
              by simp [compileDet, hsym2, stayAct, Action.apply, Cfg.Halted],
              by simp [compileDet, hsym2, stayAct, Action.apply, ho2]⟩
      · have hxget : x[p]? = none := List.getElem?_eq_none (by omega)
        have hsym : c₁.inputSymbol = none :=
          inputSymbol_eq_none_of_boundary (cfg := c₁) (Or.inr (by omega))
        rw [hxget]
        have hst1 := detPath_one (detStep_of_ne_guess hR P hq1 (by simp))
          (by simp [Cfg.Halted, hq1]) ho1
        refine ⟨1, _, by omega, hst1,
          by simp [compileDet, hsym, stayAct, Action.apply, Cfg.Halted],
          by simp [compileDet, hsym, stayAct, Action.apply, ho1]⟩
  unfold parseNOutcome
  by_cases hp0 : c.inputPos.val = 0
  · rw [ite_eq_left hp0]
    have hsym0 : c0.inputSymbol = none :=
      inputSymbol_eq_none_of_boundary (cfg := c0) (Or.inl (by
        simp [c0, compileDet, hi, stayAct, Action.apply, hp0]))
    have hq0 : c0.state = some (.parseTag r none ok) := by
      simp [c0, compileDet, hi, stayAct, Action.apply]
    have ho0 : c0.output = [] := by simp [c0, compileDet, hi, stayAct, Action.apply, hready.2]
    have hst1 :=
      detPath_one (detStep_of_ne_guess hR P hq0 (by simp)) (by simp [Cfg.Halted, hq0]) ho0
    exact ⟨1 + 1, _, by omega, detPath_trans hst0 hst1,
      by simp [compileDet, hsym0, stayAct, Action.apply, Cfg.Halted],
      by simp [compileDet, hsym0, stayAct, Action.apply, ho0]⟩
  · rw [ite_eq_right hp0]
    have hpLe : c.inputPos.val - 1 ≤ x.length := by have := c.inputPos.isLt; omega
    have hrec := hgo (x.length + 1) (c.inputPos.val - 1) [] c0 (by omega) hpLe (Nat.zero_le _)
      (by simp [c0, compileDet, hi, stayAct, Action.apply])
      (by simp [c0, compileDet, hi, stayAct, Action.apply, hready.2])
      (by simp [c0, compileDet, hi, stayAct, Action.apply]; omega)
      (by simp [c0, compileDet, hi, stayAct, Action.apply, workStay, (hready.1 r).2])
      (fun r' _ => by simp [c0, compileDet, hi, stayAct, Action.apply, workStay, (hready.1 r').2])
      (fun r' _ => by
        simp only [c0, compileDet, hi, stayAct, Action.apply, workStay]; exact (hready.1 r').1)
      (fun z => by
        simp only [c0, compileDet, hi, stayAct, Action.apply, workStay, List.length_nil,
          Nat.cast_zero]
        rw [(hready.1 r).1 z]; split_ifs <;> try rfl
        all_goals omega)
    cases hres : parseNOutcome.go x m (x.length + 1) (c.inputPos.val - 1) [] with
    | none =>
      rw [hres] at hrec
      obtain ⟨k, c', _, hp', hh', ho'⟩ := hrec
      exact ⟨1 + k, c', by omega, detPath_trans hst0 hp', hh', ho'⟩
    | some pair =>
      rcases pair with ⟨p', bits'⟩
      rw [hres] at hrec
      dsimp only at hrec ⊢
      by_cases hsz : (Computability.decodeNat bits').size ≤ m
      · rw [dite_eq_left hsz] at hrec ⊢
        obtain ⟨k, c', _, hp', hqf, hinpf, hrf⟩ := hrec
        have hp'lt : p' + 1 < x.length + 2 := by rw [← hinpf]; exact c'.inputPos.isLt
        rw [dite_eq_left hp'lt]
        exact ⟨1 + k, c', by omega, detPath_trans hst0 hp', hqf, Fin.ext hinpf, hrf⟩
      · rw [dite_eq_right hsz] at hrec ⊢
        obtain ⟨k, c', _, hp', hh', ho'⟩ := hrec
        exact ⟨1 + k, c', by omega, detPath_trans hst0 hp', hh', ho'⟩

-- Main acceptance equivalence and `NL` membership bridge.

theorem compile_accepts_iff {R : ℕ} {L : Type} (hR : 0 < R) (P : RegProg R L) (x : List Bool) :
    (∃ p : (compile hR P).ComputationPath x, p.last.Halted ∧ p.last.output = [true]) ↔
      RegAccepts P x := by
  have hcomp_iff : (∃ p : (compile hR P).ComputationPath x, p.last.Halted ∧
    p.last.output = [true]) ↔
      ∃ (n : ℕ) (c_f : Cfg R Bool (CompState R L) x),
        Relation.RelatesInSteps (compile hR P).Step ((compile hR P).initCfg x) c_f n ∧
        c_f.Halted ∧ c_f.output = [true] := by
    constructor
    · rintro ⟨p, hh, ho⟩
      obtain ⟨n, hn⟩ := (exists_runPath_iff_exists_relatesInSteps _ _ _ _).mp
        ⟨p.toRunPath, p.head_eq, rfl⟩
      exact ⟨n, p.last, hn, hh, ho⟩
    · rintro ⟨n, c_f, hn, hh, ho⟩
      obtain ⟨rp, hhead, hlast⟩ := (exists_runPath_iff_exists_relatesInSteps _ _ _ _).mpr ⟨n, hn⟩
      exact ⟨⟨rp, hhead⟩, hlast.symm ▸ hh, hlast.symm ▸ ho⟩
  rw [hcomp_iff]
  constructor
  · rintro ⟨n, c_f, hsteps, hh, ho⟩
    by_cases hx : x = []
    · subst hx
      obtain ⟨c', hd, hch, hco⟩ := detPath_init_empty hR P
      obtain ⟨_, hrem⟩ := detPath_strip hd hsteps hh
      have heq := relatesInSteps_of_halted hch hrem
      rw [heq, hco] at ho; cases ho
    · obtain ⟨k0, c0, _, hd0, hq0, hinp0, hready0⟩ := detPath_init_nonempty hR P hx
      obtain ⟨_, hrem0⟩ := detPath_strip hd0 hsteps hh
      refine ⟨hx, ?_⟩
      have hsim : ∀ (n' : ℕ) (rc : RegCfg R L x) (c : Cfg R Bool (CompState R L) x),
          c.state = some (.exec rc.label) → c.inputPos = rc.inPos → ReadyCfg rc.regs c →
          Relation.RelatesInSteps (compile hR P).Step c c_f n' →
          ∃ rc', Relation.ReflTransGen (RegStep P x) rc rc' ∧ P.inst rc'.label = .accept := by
        intro n'
        induction n' using Nat.strong_induction_on with
        | _ n' ih =>
          intro rc c hq hinp hready hrun
          cases hi : P.inst rc.label with
          | accept => exact ⟨rc, Relation.ReflTransGen.refl, hi⟩
          | reject =>
            have hd := detPath_one (detStep_of_ne_guess hR P hq (by simp))
              (by simp [Cfg.Halted, hq]) hready.2
            obtain ⟨_, hrem⟩ := detPath_strip hd hrun hh
            have hh' : ((compileDet hR P
              (.exec rc.label) c.inputSymbol c.workTapeSymbols).apply c).Halted := by
              simp [compileDet, hi, stayAct, Action.apply, Cfg.Halted]
            have ho' : ((compileDet hR P
              (.exec rc.label) c.inputSymbol c.workTapeSymbols).apply c).output = [] := by
              simp [compileDet, hi, stayAct, Action.apply, hready.2]
            have heq := relatesInSteps_of_halted hh' hrem
            rw [heq, ho'] at ho; cases ho
          | zero r next =>
            obtain ⟨k, c', hk, hd, hq', hinp', hready'⟩ :=
              detPath_zero hR P rc.label next r hi rc.regs c hq hready
            obtain ⟨hle, hrem⟩ := detPath_strip hd hrun hh
            obtain ⟨rc', hrt, hacc⟩ := ih (n' - k) (by omega)
              ⟨next, rc.inPos, Function.update rc.regs r ⟨0, Nat.pow_pos (by omega)⟩⟩ c'
              hq' (hinp'.trans hinp) hready' hrem
            exact ⟨rc', Relation.ReflTransGen.head (RegStep.zero hi) hrt, hacc⟩
          | inc r ok ov =>
            obtain ⟨k, c', hk, hd, hq', hinp', hready'⟩ :=
              detPath_inc hR P rc.label ok ov r hi rc.regs c hq hready
            obtain ⟨hle, hrem⟩ := detPath_strip hd hrun hh
            by_cases hlt : (rc.regs r).val + 1 < 2 ^ x.length.size
            · simp only [hlt, ↓reduceIte, ↓reduceDIte] at hq' hready'
              obtain ⟨rc', hrt, hacc⟩ := ih (n' - k) (by omega)
                ⟨ok, rc.inPos, Function.update rc.regs r ⟨(rc.regs r).val + 1, hlt⟩⟩ c'
                hq' (hinp'.trans hinp) hready' hrem
              exact ⟨rc', Relation.ReflTransGen.head (RegStep.incOk hi hlt) hrt, hacc⟩
            · have hov : (rc.regs r).val + 1 = 2 ^ x.length.size := by
                have := (rc.regs r).isLt; omega
              simp only [hlt, ↓reduceIte, ↓reduceDIte] at hq' hready'
              obtain ⟨rc', hrt, hacc⟩ := ih (n' - k) (by omega)
                ⟨ov, rc.inPos, Function.update rc.regs r ⟨0, Nat.pow_pos (by omega)⟩⟩ c'
                hq' (hinp'.trans hinp) hready' hrem
              exact ⟨rc', Relation.ReflTransGen.head (RegStep.incOv hi hov) hrt, hacc⟩
          | copy s d next =>
            obtain ⟨k, c', hk, hd, hq', hinp', hready'⟩ :=
              detPath_copy hR P rc.label next s d hi rc.regs c hq hready
            obtain ⟨hle, hrem⟩ := detPath_strip hd hrun hh
            obtain ⟨rc', hrt, hacc⟩ := ih (n' - k) (by omega)
              ⟨next, rc.inPos, Function.update rc.regs d (rc.regs s)⟩ c'
              hq' (hinp'.trans hinp) hready' hrem
            exact ⟨rc', Relation.ReflTransGen.head (RegStep.copy hi) hrt, hacc⟩
          | eq r₁ r₂ yes no =>
            obtain ⟨k, c', hk, hd, hq', hinp', hready'⟩ :=
              detPath_eq hR P rc.label yes no r₁ r₂ hi rc.regs c hq hready
            obtain ⟨hle, hrem⟩ := detPath_strip hd hrun hh
            by_cases he : rc.regs r₁ = rc.regs r₂
            · simp only [he, ↓reduceIte] at hq'
              obtain ⟨rc', hrt, hacc⟩ := ih (n' - k) (by omega)
                ⟨yes, rc.inPos, rc.regs⟩ c' hq' (hinp'.trans hinp) hready' hrem
              exact ⟨rc', Relation.ReflTransGen.head (RegStep.eqYes hi he) hrt, hacc⟩
            · simp only [he, ↓reduceIte] at hq'
              obtain ⟨rc', hrt, hacc⟩ := ih (n' - k) (by omega)
                ⟨no, rc.inPos, rc.regs⟩ c' hq' (hinp'.trans hinp) hready' hrem
              exact ⟨rc', Relation.ReflTransGen.head (RegStep.eqNo hi he) hrt, hacc⟩
          | lt r₁ r₂ yes no =>
            obtain ⟨k, c', hk, hd, hq', hinp', hready'⟩ :=
              detPath_lt hR P rc.label yes no r₁ r₂ hi rc.regs c hq hready
            obtain ⟨hle, hrem⟩ := detPath_strip hd hrun hh
            by_cases hl : (rc.regs r₁).val < (rc.regs r₂).val
            · simp only [hl, ↓reduceIte] at hq'
              obtain ⟨rc', hrt, hacc⟩ := ih (n' - k) (by omega)
                ⟨yes, rc.inPos, rc.regs⟩ c' hq' (hinp'.trans hinp) hready' hrem
              exact ⟨rc', Relation.ReflTransGen.head (RegStep.ltYes hi hl) hrt, hacc⟩
            · simp only [hl, ↓reduceIte] at hq'
              obtain ⟨rc', hrt, hacc⟩ := ih (n' - k) (by omega)
                ⟨no, rc.inPos, rc.regs⟩ c' hq' (hinp'.trans hinp) hready' hrem
              exact ⟨rc', Relation.ReflTransGen.head (RegStep.ltNo hi hl) hrt, hacc⟩
          | guess r next =>
            obtain ⟨v, c', m', hlt', hrem, hq', hinp', hready'⟩ :=
              guess_bwd hR P rc.label next r hi rc.regs n' c c_f hq hready hrun hh
            obtain ⟨rc', hrt, hacc⟩ := ih m' hlt'
              ⟨next, rc.inPos, Function.update rc.regs r v⟩ c' hq' (hinp'.trans hinp) hready' hrem
            exact ⟨rc', Relation.ReflTransGen.head (RegStep.guess hi v) hrt, hacc⟩
          | inMoveLeft next =>
            have hd := detPath_one (detStep_of_ne_guess hR P hq (by simp))
              (by simp [Cfg.Halted, hq]) hready.2
            obtain ⟨hle, hrem⟩ := detPath_strip hd hrun hh
            set c' := (compileDet hR P (.exec rc.label) c.inputSymbol c.workTapeSymbols).apply c
            obtain ⟨rc', hrt, hacc⟩ := ih (n' - 1) (by omega)
              ⟨next, moveInputPos rc.inPos .neg, rc.regs⟩ c'
              (by simp [c', compileDet, hi, Action.apply])
              (by simp [c', compileDet, hi, Action.apply, hinp])
              ⟨fun r => by simp [c', compileDet, hi, Action.apply, workStay, (hready.1 r).1,
                (hready.1 r).2],
                by simp [c', compileDet, hi, Action.apply, hready.2]⟩
              hrem
            exact ⟨rc', Relation.ReflTransGen.head (RegStep.inMoveLeft hi) hrt, hacc⟩
          | inMoveRight next =>
            have hd := detPath_one (detStep_of_ne_guess hR P hq (by simp))
              (by simp [Cfg.Halted, hq]) hready.2
            obtain ⟨hle, hrem⟩ := detPath_strip hd hrun hh
            set c' := (compileDet hR P (.exec rc.label) c.inputSymbol c.workTapeSymbols).apply c
            obtain ⟨rc', hrt, hacc⟩ := ih (n' - 1) (by omega)
              ⟨next, moveInputPos rc.inPos .pos, rc.regs⟩ c'
              (by simp [c', compileDet, hi, Action.apply])
              (by simp [c', compileDet, hi, Action.apply, hinp])
              ⟨fun r => by simp [c', compileDet, hi, Action.apply, workStay, (hready.1 r).1,
                (hready.1 r).2],
                by simp [c', compileDet, hi, Action.apply, hready.2]⟩
              hrem
            exact ⟨rc', Relation.ReflTransGen.head (RegStep.inMoveRight hi) hrt, hacc⟩
          | inBranch nn nf nt =>
            have hsymEq : c.inputSymbol = inputTapeAt x rc.inPos.val := by
              rw [← inputTapeAt_eq_inputSymbol, hinp]
            have hd := detPath_one (detStep_of_ne_guess hR P hq (by simp))
              (by simp [Cfg.Halted, hq]) hready.2
            obtain ⟨hle, hrem⟩ := detPath_strip hd hrun hh
            set c' := (compileDet hR P (.exec rc.label) c.inputSymbol c.workTapeSymbols).apply c
            cases hs : inputTapeAt x rc.inPos.val with
            | none =>
              have hsc : c.inputSymbol = none := hsymEq.trans hs
              obtain ⟨rc', hrt, hacc⟩ := ih (n' - 1) (by omega)
                ⟨nn, rc.inPos, rc.regs⟩ c'
                (by simp [c', compileDet, hi, hsc, stayAct, Action.apply])
                (by simp [c', compileDet, hi, hsc, stayAct, Action.apply, hinp])
                ⟨fun r => by simp [c', compileDet, hi, hsc, stayAct, Action.apply, workStay,
                    (hready.1 r).1, (hready.1 r).2],
                  by simp [c', compileDet, hi, hsc, stayAct, Action.apply, hready.2]⟩
                hrem
              exact ⟨rc', Relation.ReflTransGen.head (RegStep.inBranchNone hi hs) hrt, hacc⟩
            | some b =>
              cases b with
              | false =>
                have hsc : c.inputSymbol = some false := hsymEq.trans hs
                obtain ⟨rc', hrt, hacc⟩ := ih (n' - 1) (by omega)
                  ⟨nf, rc.inPos, rc.regs⟩ c'
                  (by simp [c', compileDet, hi, hsc, stayAct, Action.apply])
                  (by simp [c', compileDet, hi, hsc, stayAct, Action.apply, hinp])
                  ⟨fun r => by simp [c', compileDet, hi, hsc, stayAct, Action.apply, workStay,
                      (hready.1 r).1, (hready.1 r).2],
                    by simp [c', compileDet, hi, hsc, stayAct, Action.apply, hready.2]⟩
                  hrem
                exact ⟨rc', Relation.ReflTransGen.head (RegStep.inBranchFalse hi hs) hrt, hacc⟩
              | true =>
                have hsc : c.inputSymbol = some true := hsymEq.trans hs
                obtain ⟨rc', hrt, hacc⟩ := ih (n' - 1) (by omega)
                  ⟨nt, rc.inPos, rc.regs⟩ c'
                  (by simp [c', compileDet, hi, hsc, stayAct, Action.apply])
                  (by simp [c', compileDet, hi, hsc, stayAct, Action.apply, hinp])
                  ⟨fun r => by simp [c', compileDet, hi, hsc, stayAct, Action.apply, workStay,
                      (hready.1 r).1, (hready.1 r).2],
                    by simp [c', compileDet, hi, hsc, stayAct, Action.apply, hready.2]⟩
                  hrem
                exact ⟨rc', Relation.ReflTransGen.head (RegStep.inBranchTrue hi hs) hrt, hacc⟩
          | parseN r ok =>
            have hpn := detPath_parseN hR P rc.label ok r hi rc.regs c hq hready
            rw [hinp] at hpn
            cases hp : parseNOutcome x rc.inPos x.length.size with
            | none =>
              rw [hp] at hpn
              obtain ⟨k, c', _, hd, hh', ho'⟩ := hpn
              obtain ⟨_, hrem⟩ := detPath_strip hd hrun hh
              have heq := relatesInSteps_of_halted hh' hrem
              rw [heq, ho'] at ho; cases ho
            | some pair =>
              rcases pair with ⟨pos', v⟩
              rw [hp] at hpn
              obtain ⟨k, c', hk, hd, hq', hinp', hready'⟩ := hpn
              obtain ⟨hle, hrem⟩ := detPath_strip hd hrun hh
              obtain ⟨rc', hrt, hacc⟩ := ih (n' - k) (by omega)
                ⟨ok, pos', Function.update rc.regs r v⟩ c' hq' hinp' hready' hrem
              exact ⟨rc', Relation.ReflTransGen.head (RegStep.parseNOk hi hp) hrt, hacc⟩
      exact hsim (n - k0) (regInitCfg P x) c0 hq0 hinp0 hready0 hrem0
  · rintro ⟨hx, rc_end, hreach, hacc⟩
    obtain ⟨k0, c0, _, hd0, hq0, hinp0, hready0⟩ := detPath_init_nonempty hR P hx
    have hstepFwd : ∀ {rc₁ rc₂ : RegCfg R L x}, RegStep P x rc₁ rc₂ →
        ∀ c₁ : Cfg R Bool (CompState R L) x,
          c₁.state = some (.exec rc₁.label) → c₁.inputPos = rc₁.inPos → ReadyCfg rc₁.regs c₁ →
          ∃ (k : ℕ) (c₂ : Cfg R Bool (CompState R L) x),
            Relation.RelatesInSteps (compile hR P).Step c₁ c₂ k ∧
            c₂.state = some (.exec rc₂.label) ∧ c₂.inputPos = rc₂.inPos ∧ ReadyCfg rc₂.regs c₂ := by
      intro rc₁ rc₂ hst c₁ hq1 hinp1 hr1
      cases hst with
      | zero hi =>
        obtain ⟨k, c₂, _, hd, hq2, hinp2, hr2⟩ := detPath_zero hR P _ _ _ hi rc₁.regs c₁ hq1 hr1
        exact ⟨k, c₂, detPath_toRelatesInSteps hd, hq2, hinp2.trans hinp1, hr2⟩
      | incOk hi hlt =>
        obtain ⟨k, c₂, _, hd, hq2, hinp2, hr2⟩ := detPath_inc hR P _ _ _ _ hi rc₁.regs c₁ hq1 hr1
        simp only [hlt, ↓reduceIte, ↓reduceDIte] at hq2 hr2
        exact ⟨k, c₂, detPath_toRelatesInSteps hd, hq2, hinp2.trans hinp1, hr2⟩
      | @incOv r _ _ hi hov =>
        obtain ⟨k, c₂, _, hd, hq2, hinp2, hr2⟩ := detPath_inc hR P _ _ _ r hi rc₁.regs c₁ hq1 hr1
        have hnot : ¬ ((rc₁.regs r).val + 1 < 2 ^ x.length.size) := by omega
        simp only [hnot, ↓reduceIte, ↓reduceDIte] at hq2 hr2
        exact ⟨k, c₂, detPath_toRelatesInSteps hd, hq2, hinp2.trans hinp1, hr2⟩
      | copy hi =>
        obtain ⟨k, c₂, _, hd, hq2, hinp2, hr2⟩ := detPath_copy hR P _ _ _ _ hi rc₁.regs c₁ hq1 hr1
        exact ⟨k, c₂, detPath_toRelatesInSteps hd, hq2, hinp2.trans hinp1, hr2⟩
      | eqYes hi he =>
        obtain ⟨k, c₂, _, hd, hq2, hinp2, hr2⟩ := detPath_eq hR P _ _ _ _ _ hi rc₁.regs c₁ hq1 hr1
        simp only [he, ↓reduceIte] at hq2
        exact ⟨k, c₂, detPath_toRelatesInSteps hd, hq2, hinp2.trans hinp1, hr2⟩
      | eqNo hi hne =>
        obtain ⟨k, c₂, _, hd, hq2, hinp2, hr2⟩ := detPath_eq hR P _ _ _ _ _ hi rc₁.regs c₁ hq1 hr1
        simp only [hne, ↓reduceIte] at hq2
        exact ⟨k, c₂, detPath_toRelatesInSteps hd, hq2, hinp2.trans hinp1, hr2⟩
      | ltYes hi hl =>
        obtain ⟨k, c₂, _, hd, hq2, hinp2, hr2⟩ := detPath_lt hR P _ _ _ _ _ hi rc₁.regs c₁ hq1 hr1
        simp only [hl, ↓reduceIte] at hq2
        exact ⟨k, c₂, detPath_toRelatesInSteps hd, hq2, hinp2.trans hinp1, hr2⟩
      | ltNo hi hge =>
        obtain ⟨k, c₂, _, hd, hq2, hinp2, hr2⟩ := detPath_lt hR P _ _ _ _ _ hi rc₁.regs c₁ hq1 hr1
        simp only [hge, ↓reduceIte] at hq2
        exact ⟨k, c₂, detPath_toRelatesInSteps hd, hq2, hinp2.trans hinp1, hr2⟩
      | guess hi v =>
        obtain ⟨k, c₂, hp, hq2, hinp2, hr2⟩ := guess_fwd hR P _ _ _ hi rc₁.regs v c₁ hq1 hr1
        exact ⟨k, c₂, hp, hq2, hinp2.trans hinp1, hr2⟩
      | inMoveLeft hi =>
        have hd := detPath_one (detStep_of_ne_guess hR P hq1 (by simp))
          (by simp [Cfg.Halted, hq1]) hr1.2
        exact ⟨1, _, detPath_toRelatesInSteps hd,
          by simp [compileDet, hi, Action.apply],
          by simp [compileDet, hi, Action.apply, hinp1],
          ⟨fun r => by simp [compileDet, hi, Action.apply, workStay, (hr1.1 r).1, (hr1.1 r).2],
            by simp [compileDet, hi, Action.apply, hr1.2]⟩⟩
      | inMoveRight hi =>
        have hd := detPath_one (detStep_of_ne_guess hR P hq1 (by simp))
          (by simp [Cfg.Halted, hq1]) hr1.2
        exact ⟨1, _, detPath_toRelatesInSteps hd,
          by simp [compileDet, hi, Action.apply],
          by simp [compileDet, hi, Action.apply, hinp1],
          ⟨fun r => by simp [compileDet, hi, Action.apply, workStay, (hr1.1 r).1, (hr1.1 r).2],
            by simp [compileDet, hi, Action.apply, hr1.2]⟩⟩
      | inBranchNone hi hs =>
        have hsc : c₁.inputSymbol = none := by rw [← inputTapeAt_eq_inputSymbol, hinp1, hs]
        have hd := detPath_one (detStep_of_ne_guess hR P hq1 (by simp))
          (by simp [Cfg.Halted, hq1]) hr1.2
        exact ⟨1, _, detPath_toRelatesInSteps hd,
          by simp [compileDet, hi, hsc, stayAct, Action.apply],
          by simp [compileDet, hi, hsc, stayAct, Action.apply, hinp1],
          ⟨fun r => by simp [compileDet, hi, hsc, stayAct, Action.apply, workStay,
              (hr1.1 r).1, (hr1.1 r).2],
            by simp [compileDet, hi, hsc, stayAct, Action.apply, hr1.2]⟩⟩
      | inBranchFalse hi hs =>
        have hsc : c₁.inputSymbol = some false := by rw [← inputTapeAt_eq_inputSymbol, hinp1, hs]
        have hd := detPath_one (detStep_of_ne_guess hR P hq1 (by simp))
          (by simp [Cfg.Halted, hq1]) hr1.2
        exact ⟨1, _, detPath_toRelatesInSteps hd,
          by simp [compileDet, hi, hsc, stayAct, Action.apply],
          by simp [compileDet, hi, hsc, stayAct, Action.apply, hinp1],
          ⟨fun r => by simp [compileDet, hi, hsc, stayAct, Action.apply, workStay,
              (hr1.1 r).1, (hr1.1 r).2],
            by simp [compileDet, hi, hsc, stayAct, Action.apply, hr1.2]⟩⟩
      | inBranchTrue hi hs =>
        have hsc : c₁.inputSymbol = some true := by rw [← inputTapeAt_eq_inputSymbol, hinp1, hs]
        have hd := detPath_one (detStep_of_ne_guess hR P hq1 (by simp))
          (by simp [Cfg.Halted, hq1]) hr1.2
        exact ⟨1, _, detPath_toRelatesInSteps hd,
          by simp [compileDet, hi, hsc, stayAct, Action.apply],
          by simp [compileDet, hi, hsc, stayAct, Action.apply, hinp1],
          ⟨fun r => by simp [compileDet, hi, hsc, stayAct, Action.apply, workStay,
              (hr1.1 r).1, (hr1.1 r).2],
            by simp [compileDet, hi, hsc, stayAct, Action.apply, hr1.2]⟩⟩
      | parseNOk hi hp =>
        have hpn := detPath_parseN hR P _ _ _ hi rc₁.regs c₁ hq1 hr1
        rw [hinp1, hp] at hpn
        obtain ⟨k, c₂, _, hd, hq2, hinp2, hr2⟩ := hpn
        exact ⟨k, c₂, detPath_toRelatesInSteps hd, hq2, hinp2, hr2⟩
    have hreachFwd : ∃ (k : ℕ) (c_end : Cfg R Bool (CompState R L) x),
        Relation.RelatesInSteps (compile hR P).Step c0 c_end k ∧
        c_end.state = some (.exec rc_end.label) ∧ c_end.inputPos = rc_end.inPos ∧
        ReadyCfg rc_end.regs c_end := by
      clear hacc
      induction hreach with
      | refl => exact ⟨0, c0, Relation.RelatesInSteps.refl c0, hq0, hinp0, hready0⟩
      | tail _ hst ih =>
        obtain ⟨k1, c1, hp1, hq1, hinp1, hr1⟩ := ih
        obtain ⟨k2, c2, hp2, hq2, hinp2, hr2⟩ := hstepFwd hst c1 hq1 hinp1 hr1
        exact ⟨k1 + k2, c2, hp1.trans hp2, hq2, hinp2, hr2⟩
    obtain ⟨k1, c_end, hp1, hq_end, _, hr_end⟩ := hreachFwd
    have hstepAcc := detPath_toRelatesInSteps
      (detPath_one (detStep_of_ne_guess hR P hq_end (by simp))
        (by simp [Cfg.Halted, hq_end]) hr_end.2)
    refine ⟨k0 + k1 + 1, _, (detPath_toRelatesInSteps hd0).trans (hp1.trans hstepAcc),
      by simp [compileDet, hacc, Action.apply, Cfg.Halted],
      by simp [compileDet, hacc, Action.apply, hr_end.2]⟩

theorem mem_NL_of_regProg {R : ℕ} {L : Type} [Finite L] (hR : 0 < R) (P : RegProg R L)
    (D : MetaMathlibExt.ComplexityTheory.DecisionProblem)
    (hiff : ∀ x, D x = true ↔ RegAccepts P x) : D ∈ NL := by
  refine ⟨3 * R, 1, 0, R, CompState R L, inferInstance, compile hR P, fun x p => ?_, fun x => ?_⟩
  · have hsp := compile_runsInSpace hR P x p
    calc p.space ≤ 2 * R * Nat.log 2 (x.length + 1) + 3 * R := hsp
      _ ≤ 1 * (3 * R * Nat.log 2 (x.length + 1) + 3 * R) + 0 := by
          have : 2 * R * Nat.log 2 (x.length + 1) ≤ 3 * R * Nat.log 2 (x.length + 1) :=
            Nat.mul_le_mul_right _ (by omega)
          omega
  · simp only [langOf, Set.mem_ofPred_eq, hiff x]
    exact (compile_accepts_iff hR P x).symm

end Cslib.Complexity.FOTC.Internal
