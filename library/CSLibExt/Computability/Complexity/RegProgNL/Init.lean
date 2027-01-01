/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.RegProgNL.Machine
import Mathlib.Tactic.Ring

/-!
# The start phase of the log-space interpreter

From its initial configuration the interpreter `Cslib.Complexity.RegProgNL.nlMachine` counts the
input
in binary on the tape `dig`, ending with `Nat.bits (n + 1)` there, `n` the input length, and then
lays a ruler of `K` marks per bit of that counter on every ruler tape, that is
`B = K * (⌊log₂ (n + 1)⌋ + 1)` marks. It then starts the main command with every register and the
continuation stack empty. The whole phase is deterministic and keeps every head in
`[0, B + ⌊log₂ (n + 1)⌋ + 3]`.

## Main results

- `Cslib.Complexity.RegProgNL.init_phase`: the start phase as a deterministic stretch.
-/

@[expose] public section

namespace Cslib.Complexity.RegProgNL

open _root_.Turing Function Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

noncomputable section

variable {R C : Type}

/-- **Tape contents during the start phase.** `m` marks on every ruler tape, `Dl` on `dig`, every
other tape blank. -/
def initTapes (m : ℕ) (Dl : List Bool) : NLTape R C → List Bool
  | .regM _ => List.replicate m true
  | .kapM => List.replicate m true
  | .dig => Dl
  | _ => []

/-- **Head positions during the start phase.** The ruler heads on `mh`, the `dig` head on `dh`,
every other head on cell `0`. -/
def initHeads (mh dh : ℤ) : NLTape R C → ℤ
  | .regM _ => mh
  | .kapM => mh
  | .dig => dh
  | _ => 0

/-- **The number of leading `true` bits.** -/
def leadingOnes : List Bool → ℕ
  | true :: l => leadingOnes l + 1
  | _ => 0

private theorem leadingOnes_le_length_incBits (l : List Bool) : leadingOnes l ≤
    (incBits l).length := by
  induction l with
  | nil => simp [leadingOnes]
  | cons b l ih => cases b <;> simp [leadingOnes, incBits, ih]

private theorem length_le_length_incBits (l : List Bool) : l.length ≤ (incBits l).length := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [incBits, ih]

variable [Fintype R] [DecidableEq R] {P : Type} [DecidableEq P] [Fintype P]
  {pr : Prog R NLOracle P} {K : ℕ} {x : List Bool} {s : ℕ}

private theorem initCfg_eq :
    (nlMachine pr K).initCfg x = cfgOf x (some .iStart) 1 (initTapes 0 []) (initHeads 0 0) [] := by
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext i z
    simp only [MultiTapeNTM.initCfg, Cfg.init, cfgOf]
    cases nlTapeIdx.symm i <;> simp [initTapes, tapeOf_nil]
  · funext i
    simp only [MultiTapeNTM.initCfg, Cfg.init, cfgOf]
    cases nlTapeIdx.symm i <;> simp [initHeads]

/-! ### Counting the input -/

private theorem init_start :
    DetRun pr K s 1 ((nlMachine pr K).initCfg x) (cfgOf x (some .iCount) 1 (initTapes 0 [])
        (initHeads 1 1) []) := by
  rw [initCfg_eq]
  refine detStep (fun T => by cases T <;> simp [initHeads]) rfl (fun T => rfl) (fun T => ?_)
    rfl (by simp) (by simp)
  cases T <;> simp [initHeads, moveGroup, NLTape.isRuler]

/-- The increment scan: from cell `|pre| + 1` of `pre ++ l` it writes `incBits l` and stops on
the cell before the written `true`. -/
private theorem init_inc (last : Bool) (ip : Fin (x.length + 2)) (hs : 1 ≤ s) :
    ∀ (l pre : List Bool), pre.length + l.length + 1 ≤ s →
      DetRun pr K s (leadingOnes l + 1)
        (cfgOf x (some (.iInc last)) ip (initTapes 0 (pre ++ l)) (initHeads 1
            ((pre.length + 1 : ℕ) : ℤ))
          [])
        (cfgOf x (some (.iRet last)) ip (initTapes 0 (pre ++ incBits l))
          (initHeads 1 ((pre.length + leadingOnes l : ℕ) : ℤ)) []) := by
  intro l
  induction l with
  | nil =>
    intro pre hl
    simp only [List.length_nil, Nat.add_zero] at hl
    have hr : tapeOf pre ((pre.length : ℤ) + 1) = none := tapeOf_of_gt (by omega)
    refine detStep (t := ⟨0, opOn .dig (some (some true), -1), none, some (.iRet last)⟩)
      (fun T => by cases T <;> simp [initHeads] <;> omega) (by simp [nlTrans, initTapes,
          initHeads, hr])
      (fun T => ?_) (fun T => ?_) rfl (by simp) (by simp)
    · cases T <;> simp [opOn, writeCell, initTapes, initHeads, incBits, update_tapeOf_append]
    · cases T <;> simp [opOn, initHeads, leadingOnes]
  | cons b l ih =>
    intro pre hl
    simp only [List.length_cons] at hl
    have hr : tapeOf (pre ++ b :: l) ((pre.length : ℤ) + 1) = some b := tapeOf_append_cons _ _ _
    cases b with
    | false =>
      refine detStep (t := ⟨0, opOn .dig (some (some true), -1), none, some (.iRet last)⟩)
        (fun T => by cases T <;> simp [initHeads] <;> omega) (by simp [nlTrans, initTapes,
            initHeads, hr])
        (fun T => ?_) (fun T => ?_) rfl (by simp) (by simp)
      · cases T <;> simp [opOn, writeCell, initTapes, initHeads, incBits, update_tapeOf_mid]
      · cases T <;> simp [opOn, initHeads, leadingOnes]
    | true =>
      have h1 := ih (pre ++ [false]) (by simp; omega)
      have h0 : DetRun pr K s 1
          (cfgOf x (some (.iInc last)) ip (initTapes 0 (pre ++ true :: l))
            (initHeads 1 ((pre.length + 1 : ℕ) : ℤ)) [])
          (cfgOf x (some (.iInc last)) ip (initTapes 0 (pre ++ [false] ++ l))
            (initHeads 1 (((pre ++ [false]).length + 1 : ℕ) : ℤ)) []) := by
        refine detStep (t := ⟨0, opOn .dig (some (some false), 1), none, some (.iInc last)⟩)
          (fun T => by cases T <;> simp [initHeads] <;> omega) (by simp [nlTrans, initTapes,
              initHeads, hr])
          (fun T => ?_) (fun T => ?_) rfl (by simp) (by simp)
        · cases T <;> simp [opOn, writeCell, initTapes, initHeads, update_tapeOf_mid]
        · cases T <;> simp [opOn, initHeads]
      have e1 : leadingOnes (true :: l) + 1 = 1 +
          (leadingOnes l + 1) := by simp only [leadingOnes]; omega
      have e2 : pre ++ incBits (true :: l) = pre ++ [false] ++ incBits l := by simp [incBits]
      have e3 : pre.length + leadingOnes (true :: l) = (pre ++ [false]).length + leadingOnes l := by
        simp only [leadingOnes, List.length_append, List.length_singleton]; omega
      rw [e1, e2, e3]
      exact h0.trans h1

/-- The return scan: from cell `h ≤ |Dl|` back to cell `1`. -/
private theorem init_ret (last : Bool) (ip : Fin (x.length + 2)) (Dl : List Bool)
    (hs : Dl.length + 1 ≤ s) :
    ∀ h : ℕ, h ≤ Dl.length →
      DetRun pr K s (h + 1) (cfgOf x (some (.iRet last)) ip (initTapes 0 Dl) (initHeads 1
          (h : ℤ)) [])
        (cfgOf x (some (if last then .iRul 0 else .iCount)) ip (initTapes 0 Dl)
            (initHeads 1 1) []) := by
  intro h
  induction h with
  | zero =>
    intro _
    have hr : tapeOf Dl 0 = none := tapeOf_of_nonpos le_rfl
    refine detStep (t := ⟨0, opOn .dig (none, 1), none, some (if last then .iRul 0 else .iCount)⟩)
      (fun T => by cases T <;> simp [initHeads] <;> omega) (by simp [nlTrans, initTapes,
          initHeads, hr])
      (fun T => by cases T <;> simp [opOn, writeCell]) (fun T => ?_) rfl (by simp) (by simp)
    cases T <;> simp [opOn, initHeads]
  | succ h ih =>
    intro hh
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
      (tapeOf_isSome.2 ⟨by omega, by omega⟩ : (tapeOf Dl ((h : ℤ) + 1)).isSome)
    have h0 : DetRun pr K s 1 (cfgOf x (some (.iRet last)) ip (initTapes 0 Dl) (initHeads 1
        ((h + 1 : ℕ) : ℤ)) [])
        (cfgOf x (some (.iRet last)) ip (initTapes 0 Dl) (initHeads 1 (h : ℤ)) []) := by
      refine detStep (t := ⟨0, opOn .dig (none, -1), none, some (.iRet last)⟩)
        (fun T => by cases T <;> simp [initHeads] <;> omega) (by simp [nlTrans, initTapes,
            initHeads, hb])
        (fun T => by cases T <;> simp [opOn, writeCell]) (fun T => ?_) rfl (by simp) (by simp)
      cases T <;> simp [opOn, initHeads]
    rw [show h + 1 + 1 = 1 + (h + 1) by omega]
    exact h0.trans (ih (by omega))

/-- The counting loop: from input cell `j + 1` with `Nat.bits j` on `dig` to the ruler phase with
`Nat.bits (n + 1)` on `dig`. -/
private theorem init_count (hs : Nat.log 2 (x.length + 1) + 2 ≤ s) :
    ∀ d j (hj : j ≤ x.length), x.length - j = d →
      ∃ m, DetRun pr K s m
        (cfgOf x (some .iCount) ⟨j + 1, by omega⟩ (initTapes 0 (Nat.bits j)) (initHeads 1 1) [])
        (cfgOf x (some (.iRul 0)) ⟨x.length + 1, by omega⟩ (initTapes 0 (Nat.bits (x.length + 1)))
          (initHeads 1 1) []) := by
  have hs1 : 1 ≤ s := by omega
  intro d
  induction d with
  | zero =>
    intro j hj hd
    have hj' : j = x.length := by omega
    subst hj'
    have hl := length_bits_le (show x.length ≤ x.length + 1 by omega)
    have hl1 := length_bits_le (le_refl (x.length + 1))
    have h0 : DetRun pr K s 1
        (cfgOf x (some .iCount) ⟨x.length + 1, by omega⟩ (initTapes 0 (Nat.bits x.length))
            (initHeads 1 1) [])
        (cfgOf x (some (.iInc true)) ⟨x.length + 1, by omega⟩
          (initTapes 0 ([] ++ Nat.bits x.length))
          (initHeads 1 ((([] : List Bool).length + 1 : ℕ) : ℤ)) []) := by
      refine detStep (t := ⟨0, noTapeOps, none, some (.iInc true)⟩)
        (fun T => by cases T <;> simp [initHeads] <;> omega) (by simp [nlTrans, inputAtPos_last])
        (fun T => rfl) (fun T => ?_) rfl (by simp) (by simp)
      cases T <;> simp [noTapeOps, initHeads]
    have hb : ([] : List Bool).length + (Nat.bits x.length).length + 1 ≤ s := by
      simp only [List.length_nil]; omega
    have h1 : DetRun pr K s _
        (cfgOf x (some (.iInc true)) ⟨x.length + 1, by omega⟩
          (initTapes 0 ([] ++ Nat.bits x.length))
          (initHeads 1 ((([] : List Bool).length + 1 : ℕ) : ℤ)) [])
        (cfgOf x (some (.iRet true)) ⟨x.length + 1, by omega⟩
          (initTapes 0 ([] ++ incBits (Nat.bits x.length)))
          (initHeads 1 ((([] : List Bool).length + leadingOnes (Nat.bits x.length) : ℕ) : ℤ)) []) :=
      init_inc true _ hs1 (Nat.bits x.length) [] hb
    have h2 := init_ret (pr := pr) (K := K) (x := x) (s := s) true ⟨x.length + 1, by omega⟩
      (Nat.bits (x.length + 1)) (by omega) (leadingOnes (Nat.bits x.length))
      (by rw [← incBits_bits]; exact leadingOnes_le_length_incBits _)
    rw [List.nil_append, incBits_bits] at h1
    simp only [List.length_nil, Nat.zero_add] at h1
    exact ⟨_, h0.trans (h1.trans h2)⟩
  | succ d ih =>
    intro j hj hd
    have hjn : j < x.length := by omega
    have hl := length_bits_le (show j ≤ x.length + 1 by omega)
    have hl1 := length_bits_le (show j + 1 ≤ x.length + 1 by omega)
    have h0 : DetRun pr K s 1
        (cfgOf x (some .iCount) ⟨j + 1, by omega⟩ (initTapes 0 (Nat.bits j)) (initHeads 1 1) [])
        (cfgOf x (some (.iInc false)) ⟨j + 1 + 1, by omega⟩ (initTapes 0 ([] ++ Nat.bits j))
          (initHeads 1 ((([] : List Bool).length + 1 : ℕ) : ℤ)) []) := by
      refine detStep (t := ⟨1, noTapeOps, none, some (.iInc false)⟩)
        (fun T => by cases T <;> simp [initHeads] <;> omega) (by simp [nlTrans,
            inputAtPos_of_lt hjn])
        (fun T => rfl) (fun T => ?_) rfl (moveInputPos_one _ _) (by simp)
      cases T <;> simp [noTapeOps, initHeads]
    have hb : ([] : List Bool).length + (Nat.bits j).length + 1 ≤ s := by
      simp only [List.length_nil]; omega
    have h1 : DetRun pr K s _
        (cfgOf x (some (.iInc false)) ⟨j + 1 + 1, by omega⟩ (initTapes 0 ([] ++ Nat.bits j))
          (initHeads 1 ((([] : List Bool).length + 1 : ℕ) : ℤ)) [])
        (cfgOf x (some (.iRet false)) ⟨j + 1 + 1, by omega⟩
          (initTapes 0 ([] ++ incBits (Nat.bits j)))
          (initHeads 1 ((([] : List Bool).length + leadingOnes (Nat.bits j) : ℕ) : ℤ)) []) :=
      init_inc false _ hs1 (Nat.bits j) [] hb
    have h2 := init_ret (pr := pr) (K := K) (x := x) (s := s) false ⟨j + 1 + 1, by omega⟩
      (Nat.bits (j + 1)) (by omega) (leadingOnes (Nat.bits j))
      (by rw [← incBits_bits]; exact leadingOnes_le_length_incBits _)
    rw [List.nil_append, incBits_bits] at h1
    simp only [List.length_nil, Nat.zero_add] at h1
    obtain ⟨m, h3⟩ := ih (j + 1) (by omega) (by omega)
    exact ⟨_, h0.trans (h1.trans (h2.trans h3))⟩

/-! ### Laying the rulers -/

/-- Writing the marks for one bit of the counter. -/
private theorem init_rul_inner (ip : Fin (x.length + 2)) (Dl : List Bool) (e : ℕ)
    (he : e < Dl.length)
    (hs : K * Dl.length + 1 ≤ s) (hs' : Dl.length + 1 ≤ s) :
    ∀ d t (ht : t ≤ K), K - t = d →
      ∃ m, DetRun pr K s m
        (cfgOf x (some (.iRul ⟨t, by omega⟩)) ip (initTapes (K * e + t) Dl)
          (initHeads ((K * e + t + 1 : ℕ) : ℤ) ((e + 1 : ℕ) : ℤ)) [])
        (cfgOf x (some (.iRul 0)) ip (initTapes (K * (e + 1)) Dl)
          (initHeads ((K * (e + 1) + 1 : ℕ) : ℤ) ((e + 1 + 1 : ℕ) : ℤ)) []) := by
  have hKe : K * e + K ≤ K * Dl.length := by
    rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ he
  obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1
    (tapeOf_isSome.2 ⟨by omega, by omega⟩ : (tapeOf Dl ((e : ℤ) + 1)).isSome)
  intro d
  induction d with
  | zero =>
    intro t ht hd
    have htK : t = K := by omega
    subst htK
    refine ⟨1, detStep (t := ⟨0, opOn .dig (none, 1), none, some (.iRul 0)⟩)
      (fun T => by cases T <;> simp [initHeads] <;> omega) (by simp [nlTrans, initTapes,
          initHeads, hb])
      (fun T => ?_) (fun T => ?_) rfl (by simp) (by simp)⟩
    · cases T <;> simp [opOn, writeCell, initTapes, Nat.mul_succ]
    · cases T <;> simp [opOn, initHeads, Nat.mul_succ]
  | succ d ih =>
    intro t ht hd
    have htK : t < K := by omega
    have h0 : DetRun pr K s 1
        (cfgOf x (some (.iRul ⟨t, by omega⟩)) ip (initTapes (K * e + t) Dl)
          (initHeads ((K * e + t + 1 : ℕ) : ℤ) ((e + 1 : ℕ) : ℤ)) [])
        (cfgOf x (some (.iRul ⟨t + 1, by omega⟩)) ip (initTapes (K * e + (t + 1)) Dl)
          (initHeads ((K * e + (t + 1) + 1 : ℕ) : ℤ) ((e + 1 : ℕ) : ℤ)) []) := by
      refine detStep (t := ⟨0, fun T => (if T.isRuler then some (some true) else none,
          if T.isRuler then 1 else 0), none,
          some (.iRul ⟨t + 1, by omega⟩)⟩)
        (fun T => by cases T <;> simp [initHeads] <;> omega) (by simp [nlTrans, initTapes,
            initHeads, hb, htK])
        (fun T => ?_) (fun T => ?_) rfl (by simp) (by simp)
      · have hm : ((List.replicate (K * e + t) true).length : ℤ) + 1 =
            ((K * e + t + 1 : ℕ) : ℤ) := by simp
        have hu := update_tapeOf_append (List.replicate (K * e + t) true) true
        rw [hm, ← List.replicate_succ'] at hu
        cases T <;> first | rfl | exact hu
      · cases T <;> simp [NLTape.isRuler, initHeads] <;> ring
    obtain ⟨m, h1⟩ := ih (t + 1) htK (by omega)
    exact ⟨_, h0.trans h1⟩

private theorem init_rul (ip : Fin (x.length + 2)) (Dl : List Bool)
    (hs : K * Dl.length + 1 ≤ s) (hs' : Dl.length + 1 ≤ s) :
    ∀ d e, e ≤ Dl.length → Dl.length - e = d →
      ∃ m, DetRun pr K s m
        (cfgOf x (some (.iRul 0)) ip (initTapes (K * e) Dl)
          (initHeads ((K * e + 1 : ℕ) : ℤ) ((e + 1 : ℕ) : ℤ)) [])
        (cfgOf x (some .iRw) ip (initTapes (K * Dl.length) Dl)
          (initHeads ((K * Dl.length : ℕ) : ℤ) ((Dl.length + 1 : ℕ) : ℤ)) []) := by
  intro d
  induction d with
  | zero =>
    intro e he hd
    have heD : e = Dl.length := by omega
    subst heD
    have hr : tapeOf Dl ((Dl.length : ℤ) + 1) = none := tapeOf_of_gt (by omega)
    refine ⟨1, detStep (t := ⟨0, moveGroup NLTape.isRuler (-1), none, some .iRw⟩)
      (fun T => by cases T <;> simp [initHeads] <;> omega) (by simp [nlTrans, initTapes,
          initHeads, hr])
      (fun T => rfl) (fun T => ?_) rfl (by simp) (by simp)⟩
    cases T <;> simp [moveGroup, NLTape.isRuler, initHeads]
  | succ d ih =>
    intro e he hd
    have heD : e < Dl.length := by omega
    obtain ⟨m₁, h₁⟩ := init_rul_inner (pr := pr) (s := s) ip Dl e heD hs hs' K 0 (Nat.zero_le _)
      (by omega)
    obtain ⟨m₂, h₂⟩ := ih (e + 1) (by omega) (by omega)
    simp only [Nat.add_zero] at h₁
    exact ⟨_, h₁.trans h₂⟩

/-- Rewinding the rulers to cell `1`. -/
private theorem init_rw (ip : Fin (x.length + 2)) (Dl : List Bool) (m : ℕ) (hs : m + 1 ≤ s)
    (hs' : Dl.length + 1 ≤ s) :
    ∀ h : ℕ, h ≤ m →
      DetRun pr K s (h + 1)
        (cfgOf x (some .iRw) ip (initTapes m Dl) (initHeads (h : ℤ) ((Dl.length + 1 : ℕ) : ℤ)) [])
        (cfgOf x (some (.exec (toSubCmd pr pr.main))) ip (initTapes m Dl)
          (initHeads 1 ((Dl.length + 1 : ℕ) : ℤ)) []) := by
  intro h
  induction h with
  | zero =>
    intro _
    have hr : tapeOf (List.replicate m true) 0 = none := tapeOf_of_nonpos le_rfl
    refine detStep (t := ⟨0, moveGroup NLTape.isRuler 1, none, some (.exec (toSubCmd pr pr.main))⟩)
      (fun T => by cases T <;> simp [initHeads]; omega) (by simp [nlTrans, initTapes, initHeads,
          hr])
      (fun T => rfl) (fun T => ?_) rfl (by simp) (by simp)
    cases T <;> simp [moveGroup, NLTape.isRuler, initHeads]
  | succ h ih =>
    intro hh
    have hr : tapeOf (List.replicate m true) ((h : ℤ) + 1) = some true := by
      rw [tapeOf_replicate]; simp only [ite_eq_left_iff, not_and, not_le]; omega
    have h0 : DetRun pr K s 1
        (cfgOf x (some .iRw) ip (initTapes m Dl) (initHeads ((h + 1 : ℕ) : ℤ)
            ((Dl.length + 1 : ℕ) : ℤ)) [])
        (cfgOf x (some .iRw) ip (initTapes m Dl) (initHeads (h : ℤ)
            ((Dl.length + 1 : ℕ) : ℤ)) []) := by
      refine detStep (t := ⟨0, moveGroup NLTape.isRuler (-1), none, some .iRw⟩)
        (fun T => by cases T <;> simp [initHeads] <;> omega) (by simp [nlTrans, initTapes,
            initHeads, hr])
        (fun T => rfl) (fun T => ?_) rfl (by simp) (by simp)
      cases T <;> simp [moveGroup, NLTape.isRuler, initHeads]
    rw [show h + 1 + 1 = 1 + (h + 1) by omega]
    exact h0.trans (ih (by omega))

/-- **The start phase.** With `B = K * (⌊log₂ (n + 1)⌋ + 1)` and a window radius
`s ≥ B + ⌊log₂ (n + 1)⌋ + 3`, the interpreter runs deterministically from its initial
configuration to the start of the main command, with `B` marks on every ruler tape, the rulers
at cell `1`, `Nat.bits (n + 1)` on `dig` with its head just after it, and every other tape blank
with its head on cell `0`. -/
theorem init_phase
    (hs : K * (Nat.log 2 (x.length + 1) + 1) + Nat.log 2 (x.length + 1) + 3 ≤ s) :
    ∃ m, DetRun pr K s m ((nlMachine pr K).initCfg x)
      (cfgOf x (some (.exec (toSubCmd pr pr.main))) ⟨x.length + 1, by omega⟩
        (initTapes (K * (Nat.log 2 (x.length + 1) + 1)) (Nat.bits (x.length + 1)))
        (initHeads 1 (((Nat.bits (x.length + 1)).length + 1 : ℕ) : ℤ)) []) := by
  have hD := length_bits (show x.length + 1 ≠ 0 by omega)
  have h0 := init_start (pr := pr) (K := K) (x := x) (s := s)
  obtain ⟨m₁, h₁⟩ := init_count (pr := pr) (K := K) (x := x) (s := s) (by omega) x.length 0
    (Nat.zero_le _) (by omega)
  obtain ⟨m₂, h₂⟩ := init_rul (pr := pr) (K := K) (x := x) (s := s) ⟨x.length + 1, by omega⟩
    (Nat.bits (x.length + 1)) (by rw [hD]; omega) (by rw [hD]; omega) _ 0 (Nat.zero_le _) rfl
  have h₃ := init_rw (pr := pr) (K := K) (x := x) (s := s) ⟨x.length + 1, by omega⟩
    (Nat.bits (x.length + 1)) (K * (Nat.bits (x.length + 1)).length) (by rw [hD]; omega)
    (by rw [hD]; omega) _ le_rfl
  simp only [Nat.mul_zero, Nat.zero_add, Nat.cast_one, Nat.zero_bits] at h₁ h₂
  rw [← hD]
  exact ⟨_, h0.trans (h₁.trans (h₂.trans h₃))⟩

end

end Cslib.Complexity.RegProgNL
