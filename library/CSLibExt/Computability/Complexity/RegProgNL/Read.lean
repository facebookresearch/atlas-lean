/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Complexity.RegProgNL.Steps

/-!
# `read` calls of the log-space interpreter

A call `call read i o` makes the interpreter `Cslib.Complexity.RegProgNL.nlMachine` move its input
head
to the position addressed by register `i` and push the two-bit code of the symbol there onto
register `o`. It rewinds the input head to cell `0`, copies register `i` (least significant bit
on top) onto the scratch tape `cnt`, and then decrements that copy until it reaches zero, moving
the input head one cell to the right for every decrement. The scratch tape is blanked again, and
register `i` is left as it was if `i ≠ o`; a call `call read i i` pushes the code onto the register
that held the address.

## Main results

- `Cslib.Complexity.RegProgNL.step_read`: a `read` call as a deterministic stretch.
- `Cslib.Complexity.RegProgNL.read_stuck`: a `read` call whose answer does not fit has no
  continuation.
-/

@[expose] public section

namespace Cslib.Complexity.RegProgNL

open _root_.Turing Function Cslib.Complexity.InteractiveProofs.IPSubsetPSPACE

noncomputable section

private theorem decBits_of_addrVal_eq_zero {l : List Bool} (h : addrVal l = 0) :
    decBits l = List.replicate l.length true := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · simp only [addrVal, Bool.toNat_false, Nat.zero_add, mul_eq_zero, OfNat.ofNat_ne_zero,
        false_or] at h
      simp [decBits, ih h, List.replicate_succ]
    · simp [addrVal] at h

private theorem inputAtPos_min (x : List Bool) (p : ℕ) :
    inputAtPos x ⟨min p (x.length + 1), by omega⟩ = inputTapeAt x p := by
  simp only [inputAtPos, inputTapeAt]
  by_cases hp : p ≤ x.length + 1
  · rw [Nat.min_eq_left hp]
  · rw [Nat.min_eq_right (by omega)]
    simp only [show x.length + 1 ≠ 0 by omega, ↓reduceIte, show p ≠ 0 by omega,
      Nat.add_sub_cancel]
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]

variable {R C : Type} [DecidableEq C] [Fintype R] [DecidableEq R] [Fintype C] {P : Type}
  [DecidableEq P] [Fintype P] {pr : Prog R NLOracle P} {K : ℕ} {x : List Bool}
  {B w : ℕ} {Dl : List Bool} {s : Regs R} {κ : List (SubCmd pr)}

/-- The input cell `0`. -/
abbrev inputStart (x : List Bool) : Fin (x.length + 2) := ⟨0, by omega⟩

variable (hw : B + 2 ≤ w) (hD : Dl.length + 1 ≤ w) (hF : ∀ r', (s r').length ≤ B)
  (hk : κ.length ≤ B) (i o : R)

include hw hD hF hk

/-- Rewinding the input head. -/
private theorem read_rewind :
    ∀ q (hq : q ≤ x.length),
      DetRun pr K w (q + 1) (nlCfg x B Dl (some (.rA i o)) ⟨q, by omega⟩ s κ
          (regLens s) κ.length [] 0 [])
        (nlCfg x B Dl (some (.rB1 i o)) (inputStart x) s κ (regLens s) κ.length [] 1 []) := by
  have hb := fun ch (h : ch ≤ 1) => stdHeads_bound (C := SubCmd pr) (Dl := Dl) (hr := regLens s)
    (kh := κ.length) (ch := ch) (fun r' => by have := hF r'; simp [regLens]; omega) hk
        (by omega) hw hD
  intro q
  induction q with
  | zero =>
    intro _
    exact detStep (t := ⟨0, opOn .cnt (none, 1), none, some (.rB1 i o)⟩) (hb 0 (by omega))
      (by simp [nlTrans, inputAtPos]) (fun T => by cases T <;> simp [opOn, writeCell])
      (fun T => by cases T <;> simp [opOn, stdHeads]) rfl (by simp) (by simp)
  | succ q ih =>
    intro hq
    have h0 : DetRun pr K w 1
        (nlCfg x B Dl (some (.rA i o)) ⟨q + 1, by omega⟩ s κ (regLens s) κ.length [] 0 [])
        (nlCfg x B Dl (some (.rA i o)) ⟨q, by omega⟩ s κ (regLens s) κ.length [] 0 []) :=
      detStep (t := ⟨-1, noTapeOps, none, some (.rA i o)⟩) (hb 0 (by omega))
        (by simp [nlTrans, inputAtPos_of_lt (show q < x.length by omega)]) (fun T => rfl)
        (fun T => by simp [noTapeOps]) rfl (moveInputPos_negOne _ _) (by simp)
    rw [show q + 1 + 1 = 1 + (q + 1) by omega]
    exact h0.trans (ih (by omega))

/-- Copying register `i` onto the scratch tape, least significant bit first. -/
private theorem read_copy (hi : (s i).length ≤ B) :
    ∀ z, z ≤ (s i).length →
      DetRun pr K w (z + 1)
        (nlCfg x B Dl (some (.rB1 i o)) (inputStart x) s κ (update (regLens s) i z) κ.length
          ((s i).take ((s i).length - z)) ((s i).length - z + 1) [])
        (nlCfg x B Dl (some (.rB3 i o)) (inputStart x) s κ (update (regLens s) i 1) κ.length (s i)
          ((s i).length + 1) []) := by
  have hb := fun z (hz : z ≤ (s i).length + 1) ch (h : ch ≤ (s i).length + 1) =>
    stdHeads_bound (C := SubCmd pr) (Dl := Dl) (hr := update (regLens s) i z)
    (kh := κ.length) (ch := ch) (fun r' => by
      by_cases h : r' = i
      · subst h; simp; omega
      · have := hF r'; simp [regLens, update_of_ne h]; omega) hk (by omega) hw hD
  intro z
  induction z with
  | zero =>
    intro _
    have hr : tapeOf (stdTapes B Dl s κ ((s i).take ((s i).length - 0)) (.reg i))
        (stdHeads (C := SubCmd pr) Dl (update (regLens s) i 0) κ.length ((s i).length - 0 + 1)
            (.reg i)) =
          none := by
      simp [stdTapes, stdHeads, tapeOf_of_nonpos]
    refine detStep (t := ⟨0, moveReg i 1, none, some (.rB3 i o)⟩) (hb 0 (by omega) _ (by omega))
      (by simp only [nlTrans, hr]) (fun T => ?_) (fun T => ?_) rfl (by simp) (by simp)
    · cases T <;> simp [writeCell, stdTapes, moveReg]
    · cases T with
      | reg r' =>
        by_cases h : r' = i
        · subst h; simp [moveReg, stdHeads]
        · simp [moveReg, stdHeads, h]
      | regM r' =>
        by_cases h : r' = i
        · subst h; simp [moveReg, stdHeads]
        · simp [moveReg, stdHeads, h]
      | _ => simp [moveReg, stdHeads]
  | succ z ih =>
    intro hz
    set m := (s i).length with hm
    have hzm : z < (s i).length := by omega
    have hr : tapeOf (stdTapes B Dl s κ ((s i).take (m - (z + 1))) (.reg i))
        (stdHeads (C := SubCmd pr) Dl (update (regLens s) i (z + 1)) κ.length (m - (z + 1) + 1)
            (.reg i)) =
          some ((s i)[m - 1 - z]'(by omega)) := by
      simp only [stdTapes, stdHeads, update_self]
      rw [tapeOf_of_le (by omega) (by simp; omega)]
      simp only [Option.some.injEq]
      rw [List.getElem_reverse]
      congr 1
      omega
    have htake : (s i).take (m - (z + 1)) ++ [(s i)[m - 1 - z]'(by omega)] =
        (s i).take (m - z) := by
      rw [show m - z = m - 1 - z + 1 by omega, List.take_add_one, List.getElem?_eq_getElem]
      · rw [show m - (z + 1) = m - 1 - z by omega]; rfl
    have hlen : ((s i).take (m - (z + 1))).length = m - (z + 1) := by
      simp; omega
    have h0 : DetRun pr K w 1
        (nlCfg x B Dl (some (.rB1 i o)) (inputStart x) s κ (update (regLens s) i (z + 1)) κ.length
          ((s i).take (m - (z + 1))) (m - (z + 1) + 1) [])
        (nlCfg x B Dl (some (.rB1 i o)) (inputStart x) s κ (update (regLens s) i z) κ.length
          ((s i).take (m - z)) (m - z + 1) []) := by
      refine detStep (t := ⟨0, fun T => (if T = .cnt then some (some ((s i)[m - 1 - z]'(by omega)))
          else none, if T = .cnt then 1 else if T = .reg i ∨ T = .regM i then -1 else 0), none,
          some (.rB1 i o)⟩) (hb (z + 1) (by omega) _ (by omega)) (by simp only [nlTrans, hr])
        (fun T => ?_) (fun T => ?_) rfl (by simp) (by simp)
      · cases T with
        | cnt =>
          have := update_tapeOf_append ((s i).take (m - (z + 1))) ((s i)[m - 1 - z]'(by omega))
          rw [hlen, htake] at this
          simp only [writeCell, stdTapes, stdHeads, ↓reduceIte]
          exact_mod_cast this
        | _ => simp [writeCell, stdTapes]
      · cases T with
        | reg r' =>
          by_cases h : r' = i
          · subst h; simp [stdHeads]
          · simp [stdHeads, h]
        | regM r' =>
          by_cases h : r' = i
          · subst h; simp [stdHeads]
          · simp [stdHeads, h]
        | cnt => simp [stdHeads]; omega
        | _ => simp [stdHeads]
    rw [show z + 1 + 1 = 1 + (z + 1) by omega]
    exact h0.trans (ih (by omega))

/-- Returning the head of register `i` to its top bit. -/
private theorem read_back (hi : (s i).length ≤ B) :
    ∀ d z, 1 ≤ z → z ≤ (s i).length + 1 → (s i).length + 1 - z = d →
      DetRun pr K w (d + 1)
        (nlCfg x B Dl (some (.rB3 i o)) (inputStart x) s κ (update (regLens s) i z) κ.length (s i)
          ((s i).length + 1) [])
        (nlCfg x B Dl (some (.rD0 i o)) (inputStart x) s κ (regLens s) κ.length (s i)
            (s i).length []) := by
  have hb := fun z (hz : z ≤ (s i).length + 1) =>
    stdHeads_bound (C := SubCmd pr) (Dl := Dl) (hr := update (regLens s) i z)
    (kh := κ.length) (ch := (s i).length + 1) (fun r' => by
      by_cases h : r' = i
      · subst h; simp; omega
      · have := hF r'; simp [regLens, update_of_ne h]; omega) hk (by omega) hw hD
  intro d
  induction d with
  | zero =>
    intro z hz1 hz2 hd
    have hz : z = (s i).length + 1 := by omega
    subst hz
    have hr : tapeOf (stdTapes B Dl s κ (s i) (.reg i))
        (stdHeads (C := SubCmd pr) Dl (update (regLens s) i ((s i).length + 1)) κ.length
          ((s i).length + 1) (.reg i)) = none := by
      simp only [stdTapes, stdHeads, update_self]
      exact tapeOf_of_gt (by simp)
    refine detStep (t := ⟨0, fun T => (none, if T = .reg i ∨ T = .regM i ∨ T = .cnt then -1 else 0),
        none, some (.rD0 i o)⟩) (hb _ le_rfl) (by simp only [nlTrans, hr]) (fun T => rfl)
      (fun T => ?_) rfl (by simp) (by simp)
    cases T with
    | reg r' =>
      by_cases h : r' = i
      · subst h; simp [stdHeads, regLens]
      · simp [stdHeads, h]
    | regM r' =>
      by_cases h : r' = i
      · subst h; simp [stdHeads, regLens]
      · simp [stdHeads, h]
    | cnt => simp [stdHeads]
    | _ => simp [stdHeads]
  | succ d ih =>
    intro z hz1 hz2 hd
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.1
      (tapeOf_isSome.2 ⟨by omega, by simp; omega⟩ : (tapeOf (s i).reverse (z : ℤ)).isSome)
    have hr : tapeOf (stdTapes B Dl s κ (s i) (.reg i))
        (stdHeads (C := SubCmd pr) Dl (update (regLens s) i z) κ.length ((s i).length + 1)
            (.reg i)) =
          some b := by
      simp only [stdTapes, stdHeads, update_self]; exact hb'
    have h0 : DetRun pr K w 1
        (nlCfg x B Dl (some (.rB3 i o)) (inputStart x) s κ (update (regLens s) i z) κ.length (s i)
          ((s i).length + 1) [])
        (nlCfg x B Dl (some (.rB3 i o)) (inputStart x) s κ (update (regLens s) i (z + 1)) κ.length
            (s i)
          ((s i).length + 1) []) := by
      refine detStep (t := ⟨0, moveReg i 1, none, some (.rB3 i o)⟩) (hb _ (by omega))
        (by simp only [nlTrans, hr]) (fun T => rfl) (fun T => ?_) rfl (by simp) (by simp)
      cases T with
      | reg r' =>
        by_cases h : r' = i
        · subst h; simp [moveReg, stdHeads]
        · simp [moveReg, stdHeads, h]
      | regM r' =>
        by_cases h : r' = i
        · subst h; simp [moveReg, stdHeads]
        · simp [moveReg, stdHeads, h]
      | _ => simp [moveReg, stdHeads]
    rw [show d + 1 + 1 = 1 + (d + 1) by omega]
    exact h0.trans (ih (z + 1) (by omega) (by omega) (by omega))

variable {i o}

/-- Returning the scratch head to cell `1`. -/
private theorem read_left (ip : Fin (x.length + 2)) (l : List Bool) (hl : l.length ≤ B) :
    ∀ h, h ≤ l.length →
      DetRun pr K w (h + 1) (nlCfg x B Dl (some (.rD0 i o)) ip s κ (regLens s) κ.length l h [])
        (nlCfg x B Dl (some (.rD1 i o)) ip s κ (regLens s) κ.length l 1 []) := by
  have hb := fun ch (h : ch ≤ l.length + 1) =>
    stdHeads_bound (C := SubCmd pr) (Dl := Dl) (hr := regLens s)
    (kh := κ.length) (ch := ch) (fun r' => by have := hF r'; simp [regLens]; omega) hk
        (by omega) hw hD
  intro h
  induction h with
  | zero =>
    intro _
    have hr : tapeOf (stdTapes B Dl s κ l .cnt) (stdHeads (C := SubCmd pr) Dl
        (regLens s) κ.length 0 .cnt) =
        none := by simp [stdTapes, stdHeads, tapeOf_of_nonpos]
    exact detStep (t := ⟨0, opOn .cnt (none, 1), none, some (.rD1 i o)⟩) (hb 0 (by omega))
      (by simp only [nlTrans, hr]) (fun T => by cases T <;> simp [opOn, writeCell])
      (fun T => by cases T <;> simp [opOn, stdHeads]) rfl (by simp) (by simp)
  | succ h ih =>
    intro hh
    obtain ⟨b, hb'⟩ := Option.isSome_iff_exists.1
      (tapeOf_isSome.2 ⟨by omega, by omega⟩ : (tapeOf l ((h : ℤ) + 1)).isSome)
    have hr : tapeOf (stdTapes B Dl s κ l .cnt) (stdHeads (C := SubCmd pr) Dl (regLens s) κ.length
        (h + 1) .cnt) =
        some b := by simp only [stdTapes, stdHeads]; push_cast; exact hb'
    have h0 : DetRun pr K w 1 (nlCfg x B Dl (some (.rD0 i o)) ip s κ (regLens s) κ.length l
        (h + 1) [])
        (nlCfg x B Dl (some (.rD0 i o)) ip s κ (regLens s) κ.length l h []) :=
      detStep (t := ⟨0, opOn .cnt (none, -1), none, some (.rD0 i o)⟩) (hb _ (by omega))
        (by simp only [nlTrans, hr]) (fun T => by cases T <;> simp [opOn, writeCell])
        (fun T => by cases T <;> simp [opOn, stdHeads]) rfl (by simp) (by simp)
    rw [show h + 1 + 1 = 1 + (h + 1) by omega]
    exact h0.trans (ih (by omega))

/-- One decrement of a nonzero counter: the scan stops at the first set bit, clears it and moves
the input head right. -/
private theorem read_dec_pos (ip : Fin (x.length + 2)) :
    ∀ (l pre : List Bool), (pre ++ l).length ≤ B → addrVal l ≠ 0 →
      ∃ m k, k ≤ l.length ∧ DetRun pr K w m
        (nlCfg x B Dl (some (.rD1 i o)) ip s κ (regLens s) κ.length (pre ++ l) (pre.length + 1) [])
        (nlCfg x B Dl (some (.rD0 i o)) (moveInputPos ip 1) s κ (regLens s) κ.length
          (pre ++ decBits l) (pre.length + k) []) := by
  intro l
  induction l with
  | nil => intro pre _ h; simp [addrVal] at h
  | cons b l ih =>
    intro pre hl hv
    have hb := fun ch (h : ch ≤ (pre ++ b :: l).length + 1) =>
      stdHeads_bound (C := SubCmd pr) (Dl := Dl) (hr := regLens s)
      (kh := κ.length) (ch := ch) (fun r' => by have := hF r'; simp [regLens]; omega) hk
      (by omega) hw hD
    have hr : tapeOf (stdTapes B Dl s κ (pre ++ b :: l) .cnt)
        (stdHeads (C := SubCmd pr) Dl (regLens s) κ.length (pre.length + 1) .cnt) = some b := by
      simp only [stdTapes, stdHeads]; push_cast; exact tapeOf_append_cons _ _ _
    cases b with
    | true =>
      refine ⟨1, 0, Nat.zero_le _,
        detStep (t := ⟨1, opOn .cnt (some (some false), -1), none, some (.rD0 i o)⟩)
          (hb _ (by simp)) (by simp only [nlTrans, hr]) (fun T => ?_) (fun T => ?_) rfl rfl
          (by simp)⟩
      · cases T with
        | cnt =>
          simp only [opOn, writeCell, stdTapes, stdHeads, ↓reduceIte, decBits]
          push_cast
          exact update_tapeOf_mid pre l true false
        | _ => simp [opOn, writeCell, stdTapes]
      · cases T <;> simp [opOn, stdHeads]
    | false =>
      have hv' : addrVal l ≠ 0 := by simp [addrVal] at hv; omega
      obtain ⟨m, k, hk', h1⟩ := ih (pre ++ [true]) (by simpa using hl) hv'
      have h0 : DetRun pr K w 1
          (nlCfg x B Dl (some (.rD1 i o)) ip s κ (regLens s) κ.length (pre ++ false :: l)
            (pre.length + 1) [])
          (nlCfg x B Dl (some (.rD1 i o)) ip s κ (regLens s) κ.length (pre ++ [true] ++ l)
            ((pre ++ [true]).length + 1) []) := by
        refine detStep (t := ⟨0, opOn .cnt (some (some true), 1), none, some (.rD1 i o)⟩)
          (hb _ (by simp)) (by simp only [nlTrans, hr]) (fun T => ?_) (fun T => ?_) rfl (by simp)
          (by simp)
        · cases T with
          | cnt =>
            simp only [opOn, writeCell, stdTapes, stdHeads, ↓reduceIte, List.append_assoc,
                List.singleton_append]
            push_cast
            exact update_tapeOf_mid pre l false true
          | _ => simp [opOn, writeCell, stdTapes]
        · cases T <;> simp [opOn, stdHeads]
      refine ⟨1 + m, k + 1, by simp; omega, ?_⟩
      have e1 : pre ++ decBits (false :: l) = pre ++ [true] ++ decBits l := by simp [decBits]
      have e2 : pre.length + (k + 1) = (pre ++ [true]).length + k := by simp; omega
      rw [e1, e2]
      exact h0.trans h1

/-- The final scan of a zero counter sets every bit and stops after the last one. -/
private theorem read_dec_zero (ip : Fin (x.length + 2)) :
    ∀ (l pre : List Bool), (pre ++ l).length ≤ B → addrVal l = 0 →
      DetRun pr K w (l.length + 1)
        (nlCfg x B Dl (some (.rD1 i o)) ip s κ (regLens s) κ.length (pre ++ l) (pre.length + 1) [])
        (nlCfg x B Dl (some (.rE1 i o)) ip s κ (regLens s) κ.length (pre ++ decBits l)
          (pre.length + l.length) []) := by
  intro l
  induction l with
  | nil =>
    intro pre hl _
    have hb := stdHeads_bound (C := SubCmd pr) (Dl := Dl) (hr := regLens s)
      (kh := κ.length) (ch := pre.length + 1) (fun r' => by have := hF r'; simp [regLens]; omega) hk
      (by simp at hl; omega) hw hD
    have hr : tapeOf (stdTapes B Dl s κ (pre ++ []) .cnt)
        (stdHeads (C := SubCmd pr) Dl (regLens s) κ.length (pre.length + 1) .cnt) = none := by
      simp only [stdTapes, stdHeads]; push_cast; exact tapeOf_of_gt (by simp)
    exact detStep (t := ⟨0, opOn .cnt (none, -1), none, some (.rE1 i o)⟩) hb
      (by simp only [nlTrans, hr]) (fun T => by cases T <;> simp [opOn, writeCell, stdTapes,
          decBits])
      (fun T => by cases T <;> simp [opOn, stdHeads]) rfl (by simp) (by simp)
  | cons b l ih =>
    intro pre hl hv
    cases b with
    | true => simp [addrVal] at hv
    | false =>
      have hv' : addrVal l = 0 := by simp [addrVal] at hv; omega
      have hb := stdHeads_bound (C := SubCmd pr) (Dl := Dl) (hr := regLens s)
        (kh := κ.length) (ch := pre.length + 1)
            (fun r' => by have := hF r'; simp [regLens]; omega) hk
        (by simp at hl; omega) hw hD
      have hr : tapeOf (stdTapes B Dl s κ (pre ++ false :: l) .cnt)
          (stdHeads (C := SubCmd pr) Dl (regLens s) κ.length
              (pre.length + 1) .cnt) = some false := by
        simp only [stdTapes, stdHeads]; push_cast; exact tapeOf_append_cons _ _ _
      have h0 : DetRun pr K w 1
          (nlCfg x B Dl (some (.rD1 i o)) ip s κ (regLens s) κ.length (pre ++ false :: l)
            (pre.length + 1) [])
          (nlCfg x B Dl (some (.rD1 i o)) ip s κ (regLens s) κ.length (pre ++ [true] ++ l)
            ((pre ++ [true]).length + 1) []) := by
        refine detStep (t := ⟨0, opOn .cnt (some (some true), 1), none, some (.rD1 i o)⟩) hb
          (by simp only [nlTrans, hr]) (fun T => ?_) (fun T => ?_) rfl (by simp) (by simp)
        · cases T with
          | cnt =>
            simp only [opOn, writeCell, stdTapes, stdHeads, ↓reduceIte, List.append_assoc,
                List.singleton_append]
            push_cast
            exact update_tapeOf_mid pre l false true
          | _ => simp [opOn, writeCell, stdTapes]
        · cases T <;> simp [opOn, stdHeads]
      have h1 := ih (pre ++ [true]) (by simpa using hl) hv'
      have e0 : (false :: l).length + 1 = 1 + (l.length + 1) := by simp; omega
      have e1 : pre ++ decBits (false :: l) = pre ++ [true] ++ decBits l := by simp [decBits]
      have e2 : pre.length + (false :: l).length = (pre ++ [true]).length + l.length := by
        simp; omega
      rw [e0, e1, e2]
      exact h0.trans h1

/-- The decrement loop: it moves the input head right once per unit of the counter. -/
private theorem read_dec :
    ∀ v (l : List Bool) (ip : Fin (x.length + 2)), addrVal l = v → l.length ≤ B →
      ∃ m, DetRun pr K w m (nlCfg x B Dl (some (.rD1 i o)) ip s κ (regLens s) κ.length l 1 [])
        (nlCfg x B Dl (some (.rE1 i o)) ⟨min (ip.val + v) (x.length + 1), by omega⟩ s κ (regLens s)
          κ.length (List.replicate l.length true) l.length []) := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    intro l ip hv hl
    rcases Nat.eq_zero_or_pos v with rfl | hpos
    · have h := read_dec_zero (pr := pr) (K := K) (x := x) hw hD hF hk (i := i) (o := o) ip l []
        (by simpa using hl) hv
      simp only [List.nil_append, List.length_nil, Nat.zero_add] at h
      rw [decBits_of_addrVal_eq_zero hv] at h
      have e : (⟨min (ip.val + 0) (x.length + 1), by omega⟩ : Fin (x.length + 2)) = ip :=
        Fin.ext (by have := ip.isLt; simp; omega)
      rw [e]
      exact ⟨_, h⟩
    · obtain ⟨m₁, k, hk', h1⟩ := read_dec_pos (pr := pr) (K := K) (x := x) hw hD hF hk (i := i)
        (o := o) ip l []
        (by simpa using hl) (by omega)
      simp only [List.nil_append, List.length_nil, Nat.zero_add] at h1
      have hlen := length_decBits l
      have h2 := read_left (pr := pr) (K := K) (x := x) hw hD hF hk (i := i) (o := o)
          (moveInputPos ip 1) (decBits l)
        (by omega) k (by omega)
      obtain ⟨m₃, h3⟩ := ih (v - 1) (by omega) (decBits l) (moveInputPos ip 1)
        (by rw [addrVal_decBits (by omega), hv]) (by omega)
      have hm := val_moveInputPos_eq ip 1
      simp only [SignType.coe_one] at hm
      have e : (⟨min ((moveInputPos ip 1).val + (v - 1)) (x.length + 1), by omega⟩ :
          Fin (x.length + 2)) = ⟨min (ip.val + v) (x.length + 1), by omega⟩ :=
        Fin.ext (by simp only; omega)
      rw [e, hlen] at h3
      exact ⟨_, h1.trans (h2.trans h3)⟩

/-- Blanking the scratch tape. -/
private theorem read_erase (ip : Fin (x.length + 2)) :
    ∀ h, h ≤ B →
      DetRun pr K w h (nlCfg x B Dl (some (.rE1 i o)) ip s κ (regLens s) κ.length
          (List.replicate h true) h [])
        (nlCfg x B Dl (some (.rE1 i o)) ip s κ (regLens s) κ.length [] 0 []) := by
  intro h
  induction h with
  | zero => intro _; exact DetPath.zero _
  | succ h ih =>
    intro hh
    have hb := stdHeads_bound (C := SubCmd pr) (Dl := Dl) (hr := regLens s)
      (kh := κ.length) (ch := h + 1) (fun r' => by have := hF r'; simp [regLens]; omega) hk
      (by omega) hw hD
    have hr : tapeOf (stdTapes B Dl s κ (List.replicate (h + 1) true) .cnt)
        (stdHeads (C := SubCmd pr) Dl (regLens s) κ.length (h + 1) .cnt) = some true := by
      simp only [stdTapes, stdHeads, tapeOf_replicate]; push_cast; simp
    have h0 : DetRun pr K w 1
        (nlCfg x B Dl (some (.rE1 i o)) ip s κ (regLens s) κ.length (List.replicate (h + 1) true)
          (h + 1) [])
        (nlCfg x B Dl (some (.rE1 i o)) ip s κ (regLens s) κ.length
            (List.replicate h true) h []) := by
      refine detStep (t := ⟨0, opOn .cnt (some none, -1), none, some (.rE1 i o)⟩) hb
        (by simp only [nlTrans, hr]) (fun T => ?_) (fun T => ?_) rfl (by simp) (by simp)
      · cases T with
        | cnt =>
          have := update_tapeOf_dropLast (List.replicate (h + 1) true)
          simp only [List.length_replicate, List.dropLast_replicate, Nat.add_sub_cancel] at this
          simp only [opOn, writeCell, stdTapes, stdHeads, ↓reduceIte]
          exact this
        | _ => simp [opOn, writeCell, stdTapes]
      · cases T <;> simp [opOn, stdHeads]
    have h1 := h0.trans (ih (by omega))
    rw [Nat.add_comm 1 h] at h1
    exact h1

variable (i o)

/-- The part of a `read` call before the answer is pushed. -/
private theorem read_prefix (ip : Fin (x.length + 2)) (c : SubCmd pr)
    (hc : c.val = .call .read i o) :
    ∃ m, DetRun pr K w m (bndCfg x B Dl (.exec c) s κ ip)
      (nlCfg x B Dl (some (.rE1 i o)) ⟨min (addrVal (s i)) (x.length + 1), by omega⟩ s κ (regLens s)
        κ.length [] 0 []) := by
  have hb := stdHeads_bound (C := SubCmd pr) (Dl := Dl) (hr := regLens s)
    (kh := κ.length) (ch := 0) (fun r' => by have := hF r'; simp [regLens]; omega) hk
    (by omega) hw hD
  have hi := hF i
  set q := (moveInputPos ip (-1)).val with hq
  have hqn : q ≤ x.length := by
    have h1 := val_moveInputPos_eq ip (-1)
    have h2 := ip.isLt
    simp only [SignType.coe_neg, SignType.coe_one] at h1
    omega
  have h0 : DetRun pr K w 1 (bndCfg x B Dl (.exec c) s κ ip)
      (nlCfg x B Dl (some (.rA i o)) ⟨q, by omega⟩ s κ (regLens s) κ.length [] 0 []) :=
    detStep (t := ⟨-1, noTapeOps, none, some (.rA i o)⟩) hb (by simp only [nlTrans, nlExecTrans,
        hc])
      (fun T => rfl) (fun T => by simp [noTapeOps]) rfl (Fin.ext rfl) (by simp)
  have h1 := read_rewind (pr := pr) (K := K) (x := x) hw hD hF hk i o q hqn
  have h2 := read_copy (pr := pr) (K := K) (x := x) hw hD hF hk i o hi (s i).length le_rfl
  have hl : update (regLens s) i (s i).length = regLens s := update_eq_self_iff.2 rfl
  rw [hl, Nat.sub_self, List.take_zero, Nat.zero_add] at h2
  have h3 := read_back (pr := pr) (K := K) (x := x) hw hD hF hk i o hi _ 1 le_rfl (by omega) rfl
  have h4 := read_left (pr := pr) (K := K) (x := x) hw hD hF hk (i := i) (o := o) (inputStart x)
      (s i) hi
      (s i).length le_rfl
  obtain ⟨m₅, h5⟩ := read_dec (pr := pr) (K := K) (x := x) hw hD hF hk (i := i) (o := o) _ (s i)
      (inputStart x)
    rfl hi
  have e : (⟨min ((inputStart x).val + addrVal (s i)) (x.length + 1), by omega⟩ : Fin
      (x.length + 2)) =
      ⟨min (addrVal (s i)) (x.length + 1), by omega⟩ := Fin.ext (by simp)
  rw [e] at h5
  have h6 := read_erase (pr := pr) (K := K) (x := x) hw hD hF hk (i := i) (o := o)
    (⟨min (addrVal (s i)) (x.length + 1), by omega⟩ : Fin (x.length + 2)) (s i).length hi
  exact ⟨_, h0.trans (h1.trans (h2.trans (h3.trans (h4.trans (h5.trans h6)))))⟩

/-- **A `read` call.** If register `o` has room for the two-bit answer, a `read` call runs
deterministically to the command boundary after it, with the code of the input symbol at the
position addressed by register `i` pushed onto register `o`, presence bit on top. -/
theorem step_read (ip : Fin (x.length + 2)) (c : SubCmd pr) (hc : c.val = .call .read i o)
    (ho : (s o).length + 2 ≤ B) :
    ∃ m ip', DetRun pr K w m (bndCfg x B Dl (.exec c) s κ ip)
      (bndCfg x B Dl .ret (update s o (symBits (inputTapeAt x (addrVal (s i))) ++ s o)) κ ip') := by
  obtain ⟨m₁, h1⟩ := read_prefix (pr := pr) (K := K) hw hD hF hk i o ip c hc
  set ip' : Fin (x.length + 2) := ⟨min (addrVal (s i)) (x.length + 1), by omega⟩ with hip'
  set a := inputAtPos x ip' with ha
  have hb := stdHeads_bound (C := SubCmd pr) (Dl := Dl) (hr := regLens s)
    (kh := κ.length) (ch := 0) (fun r' => by have := hF r'; simp [regLens]; omega) hk
    (by omega) hw hD
  have hr : tapeOf (stdTapes B Dl s κ [] .cnt) (stdHeads (C := SubCmd pr) Dl
      (regLens s) κ.length 0 .cnt) =
      none := by simp [stdTapes, stdHeads, tapeOf_nil]
  have h2 : DetRun pr K w 1
      (nlCfg x B Dl (some (.rE1 i o)) ip' s κ (regLens s) κ.length [] 0 [])
      (nlCfg x B Dl (some (.pushB o (a.getD false) (some a.isSome))) ip' s κ
        (update (regLens s) o ((s o).length + 1)) κ.length [] 0 []) := by
    refine detStep (t := ⟨0, moveReg o 1, none, some (.pushB o (a.getD false) (some a.isSome))⟩) hb
      (by simp [nlTrans, hr, regM_read (hr := regLens s) o (show (s o).length < B by omega), ha])
      (fun T => rfl) (fun T => ?_) rfl (by simp) (by simp)
    cases T with
    | reg r' =>
      by_cases h : r' = o
      · subst h; simp [moveReg, stdHeads, regLens]
      · simp [moveReg, stdHeads, regLens, h]
    | regM r' =>
      by_cases h : r' = o
      · subst h; simp [moveReg, stdHeads, regLens]
      · simp [moveReg, stdHeads, regLens, h]
    | _ => simp [moveReg, stdHeads]
  have h3 := step_pushB_some (pr := pr) (K := K) (x := x) (ip := ip') hw hD hF hk o (a.getD false)
      a.isSome
    (by omega)
  have hF' : ∀ r', (update s o (a.getD false :: s o) r').length ≤ B := by
    intro r'
    by_cases h : r' = o
    · subst h; simp; omega
    · rw [update_of_ne h]; exact hF r'
  have h4 := step_pushB_none (pr := pr) (K := K) (x := x) (ip := ip') hw hD hF' hk o a.isSome
    (by simp; omega)
  simp only [update_self, List.length_cons, update_idem] at h4
  have e : update s o (symBits (inputTapeAt x (addrVal (s i))) ++ s o) =
      update s o (a.isSome :: a.getD false :: s o) := by
    rw [ha, hip', inputAtPos_min, symBits_eq]
    simp
  rw [e]
  exact ⟨_, ip', h1.trans (h2.trans (h3.trans h4))⟩

/-- **A `read` call without room.** If register `o` has no room for the two-bit answer, a `read`
call runs deterministically to a configuration with no successor. -/
theorem read_stuck (ip : Fin (x.length + 2)) (c : SubCmd pr) (hc : c.val = .call .read i o)
    (ho : B < (s o).length + 2) :
    ∃ m e, DetRun pr K w m (bndCfg x B Dl (.exec c) s κ ip) e ∧ InWin w e ∧ ¬ e.Halted ∧
      ∀ c', ¬ (nlMachine pr K).Step e c' := by
  obtain ⟨m₁, h1⟩ := read_prefix (pr := pr) (K := K) hw hD hF hk i o ip c hc
  set ip' : Fin (x.length + 2) := ⟨min (addrVal (s i)) (x.length + 1), by omega⟩ with hip'
  set a := inputAtPos x ip' with ha
  have hb := stdHeads_bound (C := SubCmd pr) (Dl := Dl) (hr := regLens s)
    (kh := κ.length) (ch := 0) (fun r' => by have := hF r'; simp [regLens]; omega) hk
    (by omega) hw hD
  have hr : tapeOf (stdTapes B Dl s κ [] .cnt) (stdHeads (C := SubCmd pr) Dl
      (regLens s) κ.length 0 .cnt) =
      none := by simp [stdTapes, stdHeads, tapeOf_nil]
  by_cases hfull : B ≤ (s o).length
  · refine ⟨m₁, _, h1, inWin_cfgOf hb, by simp [cfgOf], fun c' => not_step_of_nlTrans_eq_nil ?_ c'⟩
    simp [nlTrans, hr, regM_read_none (hr := regLens s) o hfull]
  · have h2 : DetRun pr K w 1
        (nlCfg x B Dl (some (.rE1 i o)) ip' s κ (regLens s) κ.length [] 0 [])
        (nlCfg x B Dl (some (.pushB o (a.getD false) (some a.isSome))) ip' s κ
          (update (regLens s) o ((s o).length + 1)) κ.length [] 0 []) := by
      refine detStep (t := ⟨0, moveReg o 1, none, some (.pushB o (a.getD false) (some a.isSome))⟩)
        hb (by simp [nlTrans, hr, regM_read (hr := regLens s) o (show (s o).length < B by omega),
            ha])
        (fun T => rfl) (fun T => ?_) rfl (by simp) (by simp)
      cases T with
      | reg r' =>
        by_cases h : r' = o
        · subst h; simp [moveReg, stdHeads, regLens]
        · simp [moveReg, stdHeads, regLens, h]
      | regM r' =>
        by_cases h : r' = o
        · subst h; simp [moveReg, stdHeads, regLens]
        · simp [moveReg, stdHeads, regLens, h]
      | _ => simp [moveReg, stdHeads]
    refine ⟨_, _, h1.trans h2, inWin_cfgOf (stdHeads_bound (fun r' => ?_) hk (by omega) hw hD),
      by simp [cfgOf], fun c' => no_pushB_some o _ _ (by omega) c'⟩
    by_cases h : r' = o
    · subst h; simp; omega
    · have := hF r'; simp [regLens, update_of_ne h]; omega

end

end Cslib.Complexity.RegProgNL
