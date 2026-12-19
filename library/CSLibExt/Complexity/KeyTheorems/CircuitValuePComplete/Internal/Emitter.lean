/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal.EmitterSub
import Mathlib.Tactic.FinCases

-- Log-space emitter for the single-tape Turing machine tableau circuit.
--
-- For any deterministic single-tape machine `tm : SingleTapeTM Symbol`, bit embedding
-- `ι : Bool → Symbol`, and width parameters `d ≥ 1`, `k₀ ≥ 2`, this module constructs an 8-stack
-- `LSStmt` program and proves `logSpaceComputable_reduction`, showing that
-- `w ↦ bitEncode (w.length, tmCircuit tm ι (widthOf d k₀ w.length) w.length, w)` is log-space
-- computable.

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal.Emitter

open _root_.Turing Function MetaMathlibExt BitstringEncoding Computability
open Cslib.Turing Cslib.Complexity.Classes
open LSProgram Tableau BinaryBits EmitterSub

-- Reduction function and width schedule

def widthOf (d k₀ n : ℕ) : ℕ :=
  d * (Nat.log 2 (n + 1) + 1) + k₀

noncomputable def reduction {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
    (tm : SingleTapeTM Symbol) (ι : Bool → Symbol) (d k₀ : ℕ) (w : List Bool) : List Bool :=
  bitEncode (w.length, tmCircuit tm ι (widthOf d k₀ w.length) w.length, w)

-- Emitter label type and finite-type witness

section Machine

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
variable (tm : SingleTapeTM Symbol) (ι : Bool → Symbol) (d k₀ : ℕ)

private inductive Lab (K G : ℕ) where
  -- Phase 1: measure `n`, emit `delimit (encodeNat n)`, build `sW`, pad `sN`, init `sT, sI, sJ`.
  | scanIn
  | scanInc (s : Fin 2)
  | emitNCopy (s : Fin 2)
  | emitNEmit (s : Fin 4)
  | wCopy (s : Fin 2)
  | wInc (s : Fin 2)
  | wDrain
  | wAddK0
  | padMove
  | padFill
  | padPush2
  | padRestN
  | padRestW
  | initFill
  | initRestW
  | initExtra
  -- Phase 2: row `t = 0`.
  | r0Head (inReg : Bool) (s : Fin 5)
  | r0HeadBranch (inReg : Bool)
  | r0Lt (inReg atHead : Bool) (s : Fin 4)
  | r0Branch (inReg atHead : Bool)
  | r0InG0Copy (atHead : Bool) (s : Fin 2)
  | r0InG0Emit (atHead : Bool) (s : Fin 4)
  | r0InG0End (atHead : Bool)
  | r0InG1 (atHead : Bool) (s : Fin 9)
  | r0InG1End (atHead : Bool)
  | r0InPrefPad (atHead : Bool) (r : Fin (K ^ 3 - 2 + 1))
  | r0InWire (atHead : Bool) (c : Fin (K + 1))
  | r0InWireIdx (atHead : Bool) (c : Fin K) (s : Fin 9)
  | r0InWireEnd (atHead : Bool) (c : Fin K)
  | r0InEndPad (atHead : Bool) (p : Fin (G - (K ^ 3 + K) + 1))
  | r0InIncJ (s : Fin 2)
  | r0Blank (inReg atHead : Bool) (o : Fin (G + 1))
  | r0CheckEnd (inReg : Bool) (s : Fin 3)
  | r0EndBranch (inReg : Bool)
  | r0IncI (inReg : Bool) (s : Fin 2)
  | r0ResetI (s : Fin 2)
  | r0IncT (s : Fin 2)
  -- Phase 3: rows `t = 1, ..., 2 ^ W`.
  | rpCheckZero (s : Fin 3)
  | rpZeroBranch
  | rpCheckMax (s : Fin 3)
  | rpMaxBranch
  | rpBlank (o : Fin (G + 1))
  | rpTripStart (idx : Fin (K ^ 3 + 1))
  | rpTripDecT (idx : Fin (K ^ 3)) (s : Fin 2)
  | rpTripDecI (idx : Fin (K ^ 3)) (s : Fin 2)
  | rpTripEmitL (idx : Fin (K ^ 3)) (s : Fin 9)
  | rpTripIncI1 (idx : Fin (K ^ 3)) (s : Fin 2)
  | rpTripEmitM (idx : Fin (K ^ 3)) (s : Fin 9)
  | rpTripIncI2 (idx : Fin (K ^ 3)) (s : Fin 2)
  | rpTripEmitR (idx : Fin (K ^ 3)) (s : Fin 9)
  | rpTripDecI2 (idx : Fin (K ^ 3)) (s : Fin 2)
  | rpTripIncT (idx : Fin (K ^ 3)) (s : Fin 2)
  | rpTripEnd (idx : Fin (K ^ 3))
  | rpWireStart (c : Fin (K + 1))
  | rpWireRef (c : Fin K) (m : Fin (K ^ 3 + 1))
  | rpWireEmit (c : Fin K) (m : Fin (K ^ 3)) (s : Fin 9)
  | rpEndPad (p : Fin (G - (K ^ 3 + K) + 1))
  | rpCheckEndI (s : Fin 3)
  | rpEndIBranch
  | rpIncI (s : Fin 2)
  | rpResetI (s : Fin 2)
  | rpCheckEndT (s : Fin 3)
  | rpEndTBranch
  | rpIncT (s : Fin 2)
  -- Phase 4: final gate, circuit terminator, rewind and emit `bitEncode w`.
  | finStart
  | finEmit (s : Fin 9)
  | finCheckI (s : Fin 3)
  | finEndBranch
  | finIncI (s : Fin 2)
  | finEnd
  | rewindIn
  | emitW

private def encLab {K G : ℕ} :
    Lab K G → Fin 8 × Fin 9 × Bool × Bool × Fin (G + K ^ 3 + K + 10) ×
      Fin (K ^ 3 + 10) × Fin 9
  | .scanIn => (0, 0, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .scanInc s => (0, 1, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .emitNCopy s => (0, 2, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .emitNEmit s => (0, 3, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .wCopy s => (0, 4, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .wInc s => (0, 5, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .wDrain => (0, 6, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .wAddK0 => (0, 7, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .padMove => (0, 8, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .padFill => (1, 0, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .padPush2 => (1, 1, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .padRestN => (1, 2, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .padRestW => (1, 3, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .initFill => (1, 4, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .initRestW => (1, 5, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .initExtra => (1, 6, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .r0Head b s => (1, 7, b, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .r0HeadBranch b => (1, 8, b, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .r0Lt b1 b2 s => (2, 0, b1, b2, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .r0Branch b1 b2 => (2, 1, b1, b2, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .r0InG0Copy b s => (2, 2, b, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .r0InG0Emit b s => (2, 3, b, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .r0InG0End b => (2, 4, b, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .r0InG1 b s => (2, 5, b, false, ⟨0, by omega⟩, ⟨0, by omega⟩, s)
  | .r0InG1End b => (2, 6, b, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .r0InPrefPad b r => (2, 7, b, false, ⟨r.val, by omega⟩, ⟨0, by omega⟩, 0)
  | .r0InWire b c => (2, 8, b, false, ⟨c.val, by omega⟩, ⟨0, by omega⟩, 0)
  | .r0InWireIdx b c s => (3, 0, b, false, ⟨c.val, by omega⟩, ⟨0, by omega⟩, s)
  | .r0InWireEnd b c => (3, 1, b, false, ⟨c.val, by omega⟩, ⟨0, by omega⟩, 0)
  | .r0InEndPad b p => (3, 2, b, false, ⟨p.val, by omega⟩, ⟨0, by omega⟩, 0)
  | .r0InIncJ s => (3, 3, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .r0Blank b1 b2 o => (3, 4, b1, b2, ⟨o.val, by omega⟩, ⟨0, by omega⟩, 0)
  | .r0CheckEnd b s => (3, 5, b, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .r0EndBranch b => (3, 6, b, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .r0IncI b s => (3, 7, b, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .r0ResetI s => (3, 8, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .r0IncT s => (4, 0, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .rpCheckZero s => (4, 1, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .rpZeroBranch => (4, 2, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .rpCheckMax s => (4, 3, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .rpMaxBranch => (4, 4, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .rpBlank o => (4, 5, false, false, ⟨o.val, by omega⟩, ⟨0, by omega⟩, 0)
  | .rpTripStart i => (4, 6, false, false, ⟨i.val, by omega⟩, ⟨0, by omega⟩, 0)
  | .rpTripDecT i s => (4, 7, false, false, ⟨i.val, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .rpTripDecI i s => (4, 8, false, false, ⟨i.val, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .rpTripEmitL i s => (5, 0, false, false, ⟨i.val, by omega⟩, ⟨0, by omega⟩, s)
  | .rpTripIncI1 i s => (5, 1, false, false, ⟨i.val, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .rpTripEmitM i s => (5, 2, false, false, ⟨i.val, by omega⟩, ⟨0, by omega⟩, s)
  | .rpTripIncI2 i s => (5, 3, false, false, ⟨i.val, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .rpTripEmitR i s => (5, 4, false, false, ⟨i.val, by omega⟩, ⟨0, by omega⟩, s)
  | .rpTripDecI2 i s => (5, 5, false, false, ⟨i.val, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .rpTripIncT i s => (5, 6, false, false, ⟨i.val, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .rpTripEnd i => (5, 7, false, false, ⟨i.val, by omega⟩, ⟨0, by omega⟩, 0)
  | .rpWireStart c => (5, 8, false, false, ⟨c.val, by omega⟩, ⟨0, by omega⟩, 0)
  | .rpWireRef c m => (6, 0, false, false, ⟨c.val, by omega⟩, ⟨m.val, by omega⟩, 0)
  | .rpWireEmit c m s => (6, 1, false, false, ⟨c.val, by omega⟩, ⟨m.val, by omega⟩, s)
  | .rpEndPad p => (6, 2, false, false, ⟨p.val, by omega⟩, ⟨0, by omega⟩, 0)
  | .rpCheckEndI s => (6, 3, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .rpEndIBranch => (6, 4, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .rpIncI s => (6, 5, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .rpResetI s => (6, 6, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .rpCheckEndT s => (6, 7, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .rpEndTBranch => (6, 8, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .rpIncT s => (7, 0, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .finStart => (7, 1, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .finEmit s => (7, 2, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, s)
  | .finCheckI s => (7, 3, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .finEndBranch => (7, 4, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .finIncI s => (7, 5, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, ⟨s.val, by omega⟩)
  | .finEnd => (7, 6, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .rewindIn => (7, 7, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)
  | .emitW => (7, 8, false, false, ⟨0, by omega⟩, ⟨0, by omega⟩, 0)

private def dec0 {K G : ℕ} (b : ℕ) (s : Fin 9) : Option (Lab K G) :=
  match b with
  | 0 => some .scanIn
  | 1 => if h : s.val < 2 then some (.scanInc ⟨s.val, h⟩) else none
  | 2 => if h : s.val < 2 then some (.emitNCopy ⟨s.val, h⟩) else none
  | 3 => if h : s.val < 4 then some (.emitNEmit ⟨s.val, h⟩) else none
  | 4 => if h : s.val < 2 then some (.wCopy ⟨s.val, h⟩) else none
  | 5 => if h : s.val < 2 then some (.wInc ⟨s.val, h⟩) else none
  | 6 => some .wDrain | 7 => some .wAddK0 | 8 => some .padMove | _ => none

private def dec1 {K G : ℕ} (b : ℕ) (b1 : Bool) (s : Fin 9) : Option (Lab K G) :=
  match b with
  | 0 => some .padFill | 1 => some .padPush2 | 2 => some .padRestN | 3 => some .padRestW
  | 4 => some .initFill | 5 => some .initRestW | 6 => some .initExtra
  | 7 => if h : s.val < 5 then some (.r0Head b1 ⟨s.val, h⟩) else none
  | 8 => some (.r0HeadBranch b1) | _ => none

private def dec2 {K G : ℕ} (b : ℕ) (b1 b2 : Bool) (x : Fin (G + K ^ 3 + K + 10)) (s : Fin 9) :
    Option (Lab K G) :=
  match b with
  | 0 => if h : s.val < 4 then some (.r0Lt b1 b2 ⟨s.val, h⟩) else none
  | 1 => some (.r0Branch b1 b2)
  | 2 => if h : s.val < 2 then some (.r0InG0Copy b1 ⟨s.val, h⟩) else none
  | 3 => if h : s.val < 4 then some (.r0InG0Emit b1 ⟨s.val, h⟩) else none
  | 4 => some (.r0InG0End b1) | 5 => some (.r0InG1 b1 s) | 6 => some (.r0InG1End b1)
  | 7 => if h : x.val < K ^ 3 - 2 + 1 then some (.r0InPrefPad b1 ⟨x.val, h⟩) else none
  | 8 => if h : x.val < K + 1 then some (.r0InWire b1 ⟨x.val, h⟩) else none | _ => none

private def dec3 {K G : ℕ} (b : ℕ) (b1 b2 : Bool) (x : Fin (G + K ^ 3 + K + 10)) (s : Fin 9) :
    Option (Lab K G) :=
  match b with
  | 0 => if h : x.val < K then some (.r0InWireIdx b1 ⟨x.val, h⟩ s) else none
  | 1 => if h : x.val < K then some (.r0InWireEnd b1 ⟨x.val, h⟩) else none
  | 2 => if h : x.val < G - (K ^ 3 + K) + 1 then some (.r0InEndPad b1 ⟨x.val, h⟩) else none
  | 3 => if h : s.val < 2 then some (.r0InIncJ ⟨s.val, h⟩) else none
  | 4 => if h : x.val < G + 1 then some (.r0Blank b1 b2 ⟨x.val, h⟩) else none
  | 5 => if h : s.val < 3 then some (.r0CheckEnd b1 ⟨s.val, h⟩) else none
  | 6 => some (.r0EndBranch b1)
  | 7 => if h : s.val < 2 then some (.r0IncI b1 ⟨s.val, h⟩) else none
  | 8 => if h : s.val < 2 then some (.r0ResetI ⟨s.val, h⟩) else none | _ => none

private def dec4 {K G : ℕ} (b : ℕ) (x : Fin (G + K ^ 3 + K + 10)) (s : Fin 9) :
    Option (Lab K G) :=
  match b with
  | 0 => if h : s.val < 2 then some (.r0IncT ⟨s.val, h⟩) else none
  | 1 => if h : s.val < 3 then some (.rpCheckZero ⟨s.val, h⟩) else none
  | 2 => some .rpZeroBranch
  | 3 => if h : s.val < 3 then some (.rpCheckMax ⟨s.val, h⟩) else none
  | 4 => some .rpMaxBranch
  | 5 => if h : x.val < G + 1 then some (.rpBlank ⟨x.val, h⟩) else none
  | 6 => if h : x.val < K ^ 3 + 1 then some (.rpTripStart ⟨x.val, h⟩) else none
  | 7 =>
      if h : x.val < K ^ 3 ∧ s.val < 2 then some (.rpTripDecT ⟨x.val, h.1⟩ ⟨s.val, h.2⟩) else none
  | 8 =>
      if h : x.val < K ^ 3 ∧ s.val < 2 then some (.rpTripDecI ⟨x.val, h.1⟩ ⟨s.val, h.2⟩) else none
  | _ => none

private def dec5 {K G : ℕ} (b : ℕ) (x : Fin (G + K ^ 3 + K + 10)) (s : Fin 9) :
    Option (Lab K G) :=
  match b with
  | 0 => if h : x.val < K ^ 3 then some (.rpTripEmitL ⟨x.val, h⟩ s) else none
  | 1 =>
      if h : x.val < K ^ 3 ∧ s.val < 2 then some (.rpTripIncI1 ⟨x.val, h.1⟩ ⟨s.val, h.2⟩) else none
  | 2 => if h : x.val < K ^ 3 then some (.rpTripEmitM ⟨x.val, h⟩ s) else none
  | 3 =>
      if h : x.val < K ^ 3 ∧ s.val < 2 then some (.rpTripIncI2 ⟨x.val, h.1⟩ ⟨s.val, h.2⟩) else none
  | 4 => if h : x.val < K ^ 3 then some (.rpTripEmitR ⟨x.val, h⟩ s) else none
  | 5 =>
      if h : x.val < K ^ 3 ∧ s.val < 2 then some (.rpTripDecI2 ⟨x.val, h.1⟩ ⟨s.val, h.2⟩) else none
  | 6 =>
      if h : x.val < K ^ 3 ∧ s.val < 2 then some (.rpTripIncT ⟨x.val, h.1⟩ ⟨s.val, h.2⟩) else none
  | 7 => if h : x.val < K ^ 3 then some (.rpTripEnd ⟨x.val, h⟩) else none
  | 8 => if h : x.val < K + 1 then some (.rpWireStart ⟨x.val, h⟩) else none | _ => none

private def dec6 {K G : ℕ} (b : ℕ) (x : Fin (G + K ^ 3 + K + 10)) (y : Fin (K ^ 3 + 10))
    (s : Fin 9) : Option (Lab K G) :=
  match b with
  | 0 =>
      if h : x.val < K ∧ y.val < K ^ 3 + 1 then some (.rpWireRef ⟨x.val, h.1⟩ ⟨y.val, h.2⟩)
      else none
  | 1 =>
      if h : x.val < K ∧ y.val < K ^ 3 then some (.rpWireEmit ⟨x.val, h.1⟩ ⟨y.val, h.2⟩ s)
      else none
  | 2 => if h : x.val < G - (K ^ 3 + K) + 1 then some (.rpEndPad ⟨x.val, h⟩) else none
  | 3 => if h : s.val < 3 then some (.rpCheckEndI ⟨s.val, h⟩) else none
  | 4 => some .rpEndIBranch
  | 5 => if h : s.val < 2 then some (.rpIncI ⟨s.val, h⟩) else none
  | 6 => if h : s.val < 2 then some (.rpResetI ⟨s.val, h⟩) else none
  | 7 => if h : s.val < 3 then some (.rpCheckEndT ⟨s.val, h⟩) else none
  | 8 => some .rpEndTBranch | _ => none

private def dec7 {K G : ℕ} (b : ℕ) (s : Fin 9) : Option (Lab K G) :=
  match b with
  | 0 => if h : s.val < 2 then some (.rpIncT ⟨s.val, h⟩) else none
  | 1 => some .finStart | 2 => some (.finEmit s)
  | 3 => if h : s.val < 3 then some (.finCheckI ⟨s.val, h⟩) else none
  | 4 => some .finEndBranch
  | 5 => if h : s.val < 2 then some (.finIncI ⟨s.val, h⟩) else none
  | 6 => some .finEnd | 7 => some .rewindIn | 8 => some .emitW | _ => none

private def decLab {K G : ℕ}
    (t : Fin 8 × Fin 9 × Bool × Bool × Fin (G + K ^ 3 + K + 10) × Fin (K ^ 3 + 10) × Fin 9) :
    Option (Lab K G) :=
  let (a, b, b1, b2, x, y, s) := t
  match a.val with
  | 0 => dec0 b.val s
  | 1 => dec1 b.val b1 s
  | 2 => dec2 b.val b1 b2 x s
  | 3 => dec3 b.val b1 b2 x s
  | 4 => dec4 b.val x s
  | 5 => dec5 b.val x s
  | 6 => dec6 b.val x y s
  | 7 => dec7 b.val s
  | _ => none

private theorem decLab_encLab {K G : ℕ} (z : Lab K G) : decLab (encLab z) = some z := by
  cases z with
  | scanIn | wDrain | wAddK0 | padMove => rfl
  | scanInc _ | emitNCopy _ | emitNEmit _ | wCopy _ | wInc _ =>
      simp only [encLab, decLab, dec0, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.eta]
      exact dite_eq_left (by omega)
  | padFill | padPush2 | padRestN | padRestW | initFill | initRestW | initExtra
  | r0HeadBranch _ => rfl
  | r0Head _ _ =>
      simp only [encLab, decLab, dec1, Fin.val_one, Fin.eta]
      exact dite_eq_left (by omega)
  | r0Branch _ _ | r0InG0End _ | r0InG1 _ _ | r0InG1End _ => rfl
  | r0Lt _ _ _ | r0InG0Copy _ _ | r0InG0Emit _ _ | r0InPrefPad _ _ | r0InWire _ _ =>
      simp only [encLab, decLab, dec2, Fin.val_zero, Fin.val_two, Fin.eta]
      exact dite_eq_left (by omega)
  | r0EndBranch _ => rfl
  | r0InWireIdx _ _ _ | r0InWireEnd _ _ | r0InEndPad _ _ | r0InIncJ _ | r0Blank _ _ _
  | r0CheckEnd _ _ | r0IncI _ _ | r0ResetI _ =>
      simp only [encLab, decLab, dec3, Fin.val_zero, Fin.val_one, Fin.val_two, Fin.eta]
      exact dite_eq_left (by omega)
  | rpZeroBranch | rpMaxBranch => rfl
  | r0IncT _ | rpCheckZero _ | rpCheckMax _ | rpBlank _ | rpTripStart _ =>
      simp only [encLab, decLab, dec4, Fin.val_zero, Fin.val_one, Fin.eta]
      exact dite_eq_left (by omega)
  | rpTripDecT _ _ | rpTripDecI _ _ =>
      simp only [encLab, decLab, dec4, Fin.eta]
      exact dite_eq_left ⟨by omega, by omega⟩
  | rpTripEmitL _ _ | rpTripEmitM _ _ | rpTripEmitR _ _ | rpTripEnd _ | rpWireStart _ =>
      simp only [encLab, decLab, dec5, Fin.val_zero, Fin.val_two, Fin.eta]
      exact dite_eq_left (by omega)
  | rpTripIncI1 _ _ | rpTripIncI2 _ _ | rpTripDecI2 _ _ | rpTripIncT _ _ =>
      simp only [encLab, decLab, dec5, Fin.val_one, Fin.eta]
      exact dite_eq_left ⟨by omega, by omega⟩
  | rpEndIBranch | rpEndTBranch => rfl
  | rpEndPad _ | rpCheckEndI _ | rpIncI _ | rpResetI _ | rpCheckEndT _ =>
      simp only [encLab, decLab, dec6, Fin.val_two, Fin.eta]
      exact dite_eq_left (by omega)
  | rpWireRef _ _ | rpWireEmit _ _ _ =>
      simp only [encLab, decLab, dec6, Fin.val_zero, Fin.val_one, Fin.eta]
      exact dite_eq_left ⟨by omega, by omega⟩
  | finStart | finEmit _ | finEndBranch | finEnd | rewindIn | emitW => rfl
  | rpIncT _ | finCheckI _ | finIncI _ =>
      simp only [encLab, decLab, dec7, Fin.val_zero, Fin.eta]
      exact dite_eq_left (by omega)

private instance instFiniteLab (K G : ℕ) : Finite (Lab K G) :=
  Finite.of_injective encLab fun x y h =>
    Option.some.inj (by rw [← decLab_encLab x, ← decLab_encLab y, h])

private abbrev ELab := Lab (numStates tm) (blockSize tm)

private def gateFalseBits : List Bool := emitGateBits (1, [0])
private def gateTrueBits : List Bool := emitGateBits (1, [1])

private noncomputable def blankGateBits (atHead : Bool) (o : ℕ) : List Bool :=
  if h : (numStates tm) ^ 3 ≤ o ∧ o < (numStates tm) ^ 3 + numStates tm then
    if (⟨o - (numStates tm) ^ 3, by omega⟩ : Fin (numStates tm)) = cBlankCell tm atHead then
      gateTrueBits
    else gateFalseBits
  else gateFalseBits

private noncomputable def prog : ELab tm → LSStmt 8 (ELab tm) St
  | .scanIn =>
      .readIn (fun _ o => (false, o.isSome)) <| .branch (fun v => v.2)
        (.moveIn .pos (.goto fun _ => .scanInc 0))
        (.goto fun _ => .emitNCopy 0)
  | .scanInc 0 => incPhase1Stmt sN true (.scanInc 0) (.scanInc 1)
  | .scanInc 1 => moveStmt sTmp sN (.scanInc 1) .scanIn
  | .emitNCopy 0 => moveStmt sN sTmp (.emitNCopy 0) (.emitNCopy 1)
  | .emitNCopy 1 => copyBackStmt sN sM (.emitNCopy 1) (.emitNEmit 0)
  | .emitNEmit s => emitCanonStmt false .emitNEmit (.wCopy 0) s
  | .wCopy 0 => moveStmt sN sTmp (.wCopy 0) (.wCopy 1)
  | .wCopy 1 => copyBackStmt sN sM (.wCopy 1) (.wInc 0)
  | .wInc 0 => incPhase1Stmt sM true (.wInc 0) (.wInc 1)
  | .wInc 1 => moveStmt sTmp sM (.wInc 1) .wDrain
  | .wDrain =>
      .peek sM (fun v o => (v.1, o.isSome)) <| .branch (fun v => v.2)
        (.pop sM (fun v _ => v) <| pushList sW (List.replicate d true) (.goto fun _ => .wDrain))
        (.goto fun _ => .wAddK0)
  | .wAddK0 => pushList sW (List.replicate k₀ true) (.goto fun _ => .padMove)
  | .padMove =>
      .peek sN (fun v o => (v.1, o.isSome)) <| .branch (fun v => v.2)
        (.pop sN (fun v o => (v.1, o.getD false)) <| .push sTmp (fun v => v.2) <|
          .pop sW (fun v o => (v.1, o.getD false)) <| .push sTmp2 (fun v => v.2) <|
          .goto fun _ => .padMove)
        (.goto fun _ => .padFill)
  | .padFill =>
      .peek sW (fun v o => (v.1, o.isSome)) <| .branch (fun v => v.2)
        (.pop sW (fun v o => (v.1, o.getD false)) <| .push sTmp2 (fun v => v.2) <|
          .push sTmp (fun _ => false) <| .goto fun _ => .padFill)
        (.goto fun _ => .padPush2)
  | .padPush2 =>
      .push sTmp (fun _ => false) <| .push sTmp (fun _ => false) <| .goto fun _ => .padRestN
  | .padRestN => moveStmt sTmp sN .padRestN .padRestW
  | .padRestW => moveStmt sTmp2 sW .padRestW .initFill
  | .initFill =>
      .peek sW (fun v o => (v.1, o.isSome)) <| .branch (fun v => v.2)
        (.pop sW (fun v o => (v.1, o.getD false)) <| .push sTmp (fun v => v.2) <|
          .push sT (fun _ => false) <| .push sI (fun _ => false) <|
          .push sJ (fun _ => false) <| .goto fun _ => .initFill)
        (.goto fun _ => .initRestW)
  | .initRestW => moveStmt sTmp sW .initRestW .initExtra
  | .initExtra =>
      .push sT (fun _ => false) <|
      .push sI (fun _ => false) <| .push sI (fun _ => false) <|
      .push sJ (fun _ => false) <| .push sJ (fun _ => false) <|
      .goto fun _ => .r0Head false 0
  -- Phase 2: row `t = 0`.
  | .r0Head inReg s => checkAtHeadStmt (.r0Head inReg) (.r0HeadBranch inReg) s
  | .r0HeadBranch inReg => .goto fun v => .r0Lt (inReg || v.1) v.1 0
  | .r0Lt inReg atHead s => checkLtJNStmt (.r0Lt inReg atHead) (.r0Branch inReg atHead) s
  | .r0Branch inReg atHead =>
      .branch (fun v => inReg && v.1)
        (emitList (emitRefBits 0) (.goto fun _ => .r0InG0Copy atHead 0))
        (.goto fun _ => .r0Blank inReg atHead 0)
  | .r0InG0Copy atHead 0 => moveStmt sJ sTmp (.r0InG0Copy atHead 0) (.r0InG0Copy atHead 1)
  | .r0InG0Copy atHead 1 => copyBackStmt sJ sM (.r0InG0Copy atHead 1) (.r0InG0Emit atHead 0)
  | .r0InG0Emit atHead s => emitCanonStmt true (.r0InG0Emit atHead) (.r0InG0End atHead) s
  | .r0InG0End atHead =>
      emitList ([true, false] ++ emitRefBits 2) (.goto fun _ => .r0InG1 atHead 0)
  | .r0InG1 atHead s => emitIdxStmt (cellBits tm) 0 (.r0InG1 atHead) (.r0InG1End atHead) s
  | .r0InG1End atHead => emitList [true, false] (.goto fun _ => .r0InPrefPad atHead 0)
  | .r0InPrefPad atHead r =>
      if h : r.val < (numStates tm) ^ 3 - 2 then
        emitList gateFalseBits (.goto fun _ => .r0InPrefPad atHead ⟨r.val + 1, by omega⟩)
      else .goto fun _ => .r0InWire atHead 0
  | .r0InWire atHead c =>
      if h : c.val < numStates tm then
        let cf : Fin (numStates tm) := ⟨c.val, h⟩
        if cf = cTrueCell tm ι atHead ∨ cf = cFalseCell tm ι atHead then
          emitList (emitRefBits 4) (.goto fun _ => .r0InWireIdx atHead cf 0)
        else
          emitList gateFalseBits (.goto fun _ => .r0InWire atHead ⟨c.val + 1, by omega⟩)
      else .goto fun _ => .r0InEndPad atHead 0
  | .r0InWireIdx atHead c s =>
      let target := if c = cTrueCell tm ι atHead then 0 else 1
      emitIdxStmt (cellBits tm) target (.r0InWireIdx atHead c) (.r0InWireEnd atHead c) s
  | .r0InWireEnd atHead c =>
      emitList [true, false] (.goto fun _ => .r0InWire atHead ⟨c.val + 1, by omega⟩)
  | .r0InEndPad atHead p =>
      if h : p.val < blockSize tm - ((numStates tm) ^ 3 + numStates tm) then
        emitList gateFalseBits (.goto fun _ => .r0InEndPad atHead ⟨p.val + 1, by omega⟩)
      else .goto fun _ => .r0InIncJ 0
  | .r0InIncJ 0 => incPhase1Stmt sJ false (.r0InIncJ 0) (.r0InIncJ 1)
  | .r0InIncJ 1 => moveStmt sTmp sJ (.r0InIncJ 1) (.r0CheckEnd true 0)
  | .r0Blank inReg atHead o =>
      if h : o.val < blockSize tm then
        emitList (blankGateBits tm atHead o.val)
          (.goto fun _ => .r0Blank inReg atHead ⟨o.val + 1, by omega⟩)
      else .goto fun _ => .r0CheckEnd inReg 0
  | .r0CheckEnd inReg s => checkAllStmt sI true (.r0CheckEnd inReg) (.r0EndBranch inReg) s
  | .r0EndBranch inReg =>
      .branch (fun v => v.1) (.goto fun _ => .r0ResetI 0) (.goto fun _ => .r0IncI inReg 0)
  | .r0IncI inReg 0 => incPhase1Stmt sI false (.r0IncI inReg 0) (.r0IncI inReg 1)
  | .r0IncI inReg 1 => moveStmt sTmp sI (.r0IncI inReg 1) (.r0Head inReg 0)
  | .r0ResetI 0 => incPhase1Stmt sI false (.r0ResetI 0) (.r0ResetI 1)
  | .r0ResetI 1 => moveStmt sTmp sI (.r0ResetI 1) (.r0IncT 0)
  | .r0IncT 0 => incPhase1Stmt sT false (.r0IncT 0) (.r0IncT 1)
  | .r0IncT 1 => moveStmt sTmp sT (.r0IncT 1) (.rpCheckZero 0)
  -- Phase 3: rows `t = 1, ..., 2 ^ W`.
  | .rpCheckZero s => checkAllStmt sI false .rpCheckZero .rpZeroBranch s
  | .rpZeroBranch =>
      .branch (fun v => v.1) (.goto fun _ => .rpBlank 0) (.goto fun _ => .rpCheckMax 0)
  | .rpCheckMax s => checkAllStmt sI true .rpCheckMax .rpMaxBranch s
  | .rpMaxBranch =>
      .branch (fun v => v.1) (.goto fun _ => .rpBlank 0) (.goto fun _ => .rpTripStart 0)
  | .rpBlank o =>
      if h : o.val < blockSize tm then
        emitList (blankGateBits tm false o.val) (.goto fun _ => .rpBlank ⟨o.val + 1, by omega⟩)
      else .goto fun _ => .rpCheckEndI 0
  | .rpTripStart idx =>
      if h : idx.val < (numStates tm) ^ 3 then
        emitList (emitRefBits 3) (.goto fun _ => .rpTripDecT ⟨idx.val, h⟩ 0)
      else .goto fun _ => .rpWireStart 0
  | .rpTripDecT idx 0 => decPhase1Stmt sT (.rpTripDecT idx 0) (.rpTripDecT idx 1)
  | .rpTripDecT idx 1 => moveStmt sTmp sT (.rpTripDecT idx 1) (.rpTripDecI idx 0)
  | .rpTripDecI idx 0 => decPhase1Stmt sI (.rpTripDecI idx 0) (.rpTripDecI idx 1)
  | .rpTripDecI idx 1 => moveStmt sTmp sI (.rpTripDecI idx 1) (.rpTripEmitL idx 0)
  | .rpTripEmitL idx s =>
      let p := (allTriples tm)[idx.val]'(by rw [length_allTriples]; exact idx.isLt)
      emitIdxStmt (cellBits tm) ((numStates tm) ^ 3 + p.1.val)
        (.rpTripEmitL idx) (.rpTripIncI1 idx 0) s
  | .rpTripIncI1 idx 0 => incPhase1Stmt sI false (.rpTripIncI1 idx 0) (.rpTripIncI1 idx 1)
  | .rpTripIncI1 idx 1 => moveStmt sTmp sI (.rpTripIncI1 idx 1) (.rpTripEmitM idx 0)
  | .rpTripEmitM idx s =>
      let p := (allTriples tm)[idx.val]'(by rw [length_allTriples]; exact idx.isLt)
      emitIdxStmt (cellBits tm) ((numStates tm) ^ 3 + p.2.1.val)
        (.rpTripEmitM idx) (.rpTripIncI2 idx 0) s
  | .rpTripIncI2 idx 0 => incPhase1Stmt sI false (.rpTripIncI2 idx 0) (.rpTripIncI2 idx 1)
  | .rpTripIncI2 idx 1 => moveStmt sTmp sI (.rpTripIncI2 idx 1) (.rpTripEmitR idx 0)
  | .rpTripEmitR idx s =>
      let p := (allTriples tm)[idx.val]'(by rw [length_allTriples]; exact idx.isLt)
      emitIdxStmt (cellBits tm) ((numStates tm) ^ 3 + p.2.2.val)
        (.rpTripEmitR idx) (.rpTripDecI2 idx 0) s
  | .rpTripDecI2 idx 0 => decPhase1Stmt sI (.rpTripDecI2 idx 0) (.rpTripDecI2 idx 1)
  | .rpTripDecI2 idx 1 => moveStmt sTmp sI (.rpTripDecI2 idx 1) (.rpTripIncT idx 0)
  | .rpTripIncT idx 0 => incPhase1Stmt sT false (.rpTripIncT idx 0) (.rpTripIncT idx 1)
  | .rpTripIncT idx 1 => moveStmt sTmp sT (.rpTripIncT idx 1) (.rpTripEnd idx)
  | .rpTripEnd idx =>
      emitList [true, false] (.goto fun _ => .rpTripStart ⟨idx.val + 1, by omega⟩)
  | .rpWireStart c =>
      if h : c.val < numStates tm then
        emitList (emitRefBits 4) (.goto fun _ => .rpWireRef ⟨c.val, h⟩ 0)
      else .goto fun _ => .rpEndPad 0
  | .rpWireRef c m =>
      if h : m.val < (matchingOffsets tm c).length then
        .goto fun _ => .rpWireEmit c ⟨m.val, by
          have : (matchingOffsets tm c).length ≤ (numStates tm) ^ 3 := by
            unfold matchingOffsets
            rw [List.length_map]
            exact (List.length_filter_le _ _).trans_eq (length_allTriples tm)
          omega⟩ 0
      else
        emitList [true, false] (.goto fun _ => .rpWireStart ⟨c.val + 1, by omega⟩)
  | .rpWireEmit c m s =>
      let oVal := (matchingOffsets tm c).getD m.val 0
      emitIdxStmt (cellBits tm) oVal (.rpWireEmit c m)
        (.rpWireRef c ⟨m.val + 1, by omega⟩) s
  | .rpEndPad p =>
      if h : p.val < blockSize tm - ((numStates tm) ^ 3 + numStates tm) then
        emitList gateFalseBits (.goto fun _ => .rpEndPad ⟨p.val + 1, by omega⟩)
      else .goto fun _ => .rpCheckEndI 0
  | .rpCheckEndI s => checkAllStmt sI true .rpCheckEndI .rpEndIBranch s
  | .rpEndIBranch => .branch (fun v => v.1) (.goto fun _ => .rpResetI 0) (.goto fun _ => .rpIncI 0)
  | .rpIncI 0 => incPhase1Stmt sI false (.rpIncI 0) (.rpIncI 1)
  | .rpIncI 1 => moveStmt sTmp sI (.rpIncI 1) (.rpCheckZero 0)
  | .rpResetI 0 => incPhase1Stmt sI false (.rpResetI 0) (.rpResetI 1)
  | .rpResetI 1 => moveStmt sTmp sI (.rpResetI 1) (.rpCheckEndT 0)
  | .rpCheckEndT s => checkMsbStmt sT .rpCheckEndT .rpEndTBranch s
  | .rpEndTBranch => .branch (fun v => v.1) (.goto fun _ => .finStart) (.goto fun _ => .rpIncT 0)
  | .rpIncT 0 => incPhase1Stmt sT false (.rpIncT 0) (.rpIncT 1)
  | .rpIncT 1 => moveStmt sTmp sT (.rpIncT 1) (.rpCheckZero 0)
  -- Phase 4: final gate, circuit terminator, rewind and emit `bitEncode w`.
  | .finStart => emitList (emitRefBits 4) (.goto fun _ => .finEmit 0)
  | .finEmit s =>
      emitIdxStmt (cellBits tm) ((numStates tm) ^ 3 + (cAcceptCell tm ι).val)
        .finEmit (.finCheckI 0) s
  | .finCheckI s => checkAllStmt sI true .finCheckI .finEndBranch s
  | .finEndBranch => .branch (fun v => v.1) (.goto fun _ => .finEnd) (.goto fun _ => .finIncI 0)
  | .finIncI 0 => incPhase1Stmt sI false (.finIncI 0) (.finIncI 1)
  | .finIncI 1 => moveStmt sTmp sI (.finIncI 1) (.finEmit 0)
  | .finEnd => emitList [true, false, false] (.goto fun _ => .rewindIn)
  | .rewindIn =>
      .moveIn .neg <| .readIn (fun _ o => (false, o.isSome)) <| .branch (fun v => v.2)
        (.goto fun _ => .rewindIn)
        (.moveIn .pos (.goto fun _ => .emitW))
  | .emitW =>
      .readIn (fun _ o => (o.isSome, o.getD false)) <| .branch (fun v => v.1)
        (.emit (fun _ => true) <| .emit (fun v => v.2) <| .emit (fun _ => false) <|
          .moveIn .pos (.goto fun _ => .emitW))
        .halt

-- Helper lemmas for stack states and emitted chunks

private def mkStk (nB wB tB iB jB : List Bool) : Fin 8 → List Bool
  | 0 => nB
  | 1 => wB
  | 2 => tB
  | 3 => iB
  | 4 => jB
  | _ => []

private theorem mkStk_bound {H : ℕ} {nB wB tB iB jB : List Bool}
    (hn : nB.length ≤ H) (hw : wB.length ≤ H) (ht : tB.length ≤ H)
    (hi : iB.length ≤ H) (hj : jB.length ≤ H) :
    ∀ k, (mkStk nB wB tB iB jB k).length ≤ H := by
  intro k; fin_cases k <;> simp [mkStk, hn, hw, ht, hi, hj]

-- Constant-loop runner: a loop over `Fin (N + 1)` that emits `chunk r` at step `r < N`.
private theorem constLoop_run {Λ : Type} {input : List Bool} {M : Λ → LSStmt 8 Λ St} {H N : ℕ}
    (lab : Fin (N + 1) → Λ) (next : Λ) (chunk : ℕ → List Bool)
    (hM : ∀ r : Fin (N + 1), M (lab r) =
      if h : r.val < N then emitList (chunk r.val) (.goto fun _ => lab ⟨r.val + 1, by omega⟩)
      else .goto fun _ => next)
    (v : St) (p : Fin (input.length + 2)) (S : Fin 8 → List Bool) (o : List Bool)
    (hH : ∀ k, (S k).length ≤ H) :
    LSReaches M H ⟨some (lab 0), v, p, S, o⟩
      ⟨some next, v, p, S, o ++ ((List.range N).map chunk).flatten⟩ := by
  have haux : ∀ (rem : ℕ) (r : Fin (N + 1)) (o' : List Bool), r.val + rem = N →
      LSReaches M H ⟨some (lab r), v, p, S, o'⟩
        ⟨some next, v, p, S, o' ++ (((List.range N).drop r.val).map chunk).flatten⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro r o' hr
      have hrN : r.val = N := by omega
      have hdrop : (List.range N).drop r.val = [] := by rw [hrN]; simp
      rw [hdrop]
      refine LSReaches.single ?_ hH hH
      simp [LSProgram.step, hM r, hrN, stepAux]
    | succ rem ih =>
      intro r o' hr
      have hlt : r.val < N := by omega
      have hstep : LSProgram.step M ⟨some (lab r), v, p, S, o'⟩ =
          ⟨some (lab ⟨r.val + 1, by omega⟩), v, p, S, o' ++ chunk r.val⟩ := by
        simp [LSProgram.step, hM r, hlt, stepAux_emitList, stepAux]
      have hrec := ih ⟨r.val + 1, by omega⟩ (o' ++ chunk r.val) (by simp; omega)
      have hdrop : (List.range N).drop r.val = r.val :: (List.range N).drop (r.val + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hlt])]
        simp
      refine (LSReaches.single hstep hH hH).trans ?_
      convert hrec using 2
      rw [hdrop, List.map_cons, List.flatten_cons, List.append_assoc]
  simpa using haux N 0 o (by simp)

private theorem blankGateBits_eq (atHead : Bool) :
    ((List.range (blockSize tm)).map (blankGateBits tm atHead)).flatten =
      ((List.replicate ((numStates tm) ^ 3) (1, [0]) ++
        (List.finRange (numStates tm)).map (fun c =>
          if c = cBlankCell tm atHead then (1, [1]) else (1, [0])) ++
        List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm)) (1, [0])).map
          emitGateBits).flatten := by
  have hlt := lt_blockSize tm
  let L := List.replicate ((numStates tm) ^ 3) (1, [0]) ++
    (List.finRange (numStates tm)).map (fun c =>
      if c = cBlankCell tm atHead then (1, [1]) else (1, [0])) ++
    List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm)) (1, [0])
  have hlen : L.length = blockSize tm := by
    simp only [L, List.length_append, List.length_replicate, List.length_map, List.length_finRange]
    omega
  congr 1
  refine List.ext_getElem (by simp; omega) fun o ho _ => ?_
  simp only [List.getElem_map, List.getElem_range]
  unfold blankGateBits
  by_cases h1 : o < (numStates tm) ^ 3
  · have hnot : ¬ ((numStates tm) ^ 3 ≤ o ∧ o < (numStates tm) ^ 3 + numStates tm) := by omega
    rw [dite_eq_right hnot]
    have hget : L[o]'(by rw [hlen]; exact by simpa using ho) = (1, [0]) := by
      simp only [L, List.append_assoc]
      rw [List.getElem_append_left (by simp [h1])]
      simp
    rw [hget]; rfl
  · by_cases h2 : o < (numStates tm) ^ 3 + numStates tm
    · have hmid : (numStates tm) ^ 3 ≤ o ∧ o < (numStates tm) ^ 3 + numStates tm := by omega
      rw [dite_eq_left hmid]
      have hget : L[o]'(by rw [hlen]; exact by simpa using ho) =
          if (⟨o - (numStates tm) ^ 3, by omega⟩ : Fin (numStates tm)) = cBlankCell tm atHead
          then (1, [1]) else (1, [0]) := by
        simp only [L, List.append_assoc]
        rw [List.getElem_append_right (by simp; omega)]
        simp only [List.length_replicate]
        rw [List.getElem_append_left (by simp; omega)]
        simp
      rw [hget]
      split_ifs <;> rfl
    · have hnot : ¬ ((numStates tm) ^ 3 ≤ o ∧ o < (numStates tm) ^ 3 + numStates tm) := by omega
      rw [dite_eq_right hnot]
      have hget : L[o]'(by rw [hlen]; exact by simpa using ho) = (1, [0]) := by
        simp only [L]
        rw [List.getElem_append_right (by simp; omega)]
        simp
      rw [hget]; rfl

-- Phase 1: measure `n`, emit `delimit (encodeNat n)`, build `sW`, pad `sN`, init counters

private theorem phase1a_run (hd : 1 ≤ d) (hk₀ : 2 ≤ k₀) (w : List Bool) :
    let W := widthOf d k₀ w.length
    let H := cellBits tm + (W + 2) + (W + 1) + d + k₀ + 2
    ∃ v : St, LSReaches (prog tm ι d k₀) H
      (initCfg .scanIn (false, false) w)
      ⟨some .padMove, v, ⟨w.length + 1, by omega⟩,
        mkStk (encodeNat w.length) (List.replicate W true) [] [] [],
        delimit (encodeNat w.length)⟩ := by
  intro W H
  have hWge : 2 ≤ W := by unfold W widthOf; omega
  have hlogW : Nat.log 2 (w.length + 1) + 1 ≤ W := by
    unfold W widthOf
    have : 1 * (Nat.log 2 (w.length + 1) + 1) ≤ d * (Nat.log 2 (w.length + 1) + 1) :=
      Nat.mul_le_mul_right _ hd
    omega
  have hnltW : w.length < 2 ^ W := by
    have h1 : w.length + 1 < 2 ^ (Nat.log 2 (w.length + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) (w.length + 1)
    have h2 : 2 ^ (Nat.log 2 (w.length + 1) + 1) ≤ 2 ^ W :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hlogW
    omega
  have hnltW2 : w.length < 2 ^ (W + 2) :=
    hnltW.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  have hlenN : (encodeNat w.length).length ≤ W := by
    rw [BinaryNatEncoding.length_encodeNat]; exact Nat.size_le.mpr hnltW
  have hlenN1 : (encodeNat (w.length + 1)).length = Nat.log 2 (w.length + 1) + 1 :=
    length_encodeNat_succ w.length
  have hsizeN : w.length.size ≤ W := by simpa using hlenN
  have hsizeN1 : (w.length + 1).size = Nat.log 2 (w.length + 1) + 1 := by simpa using hlenN1
  have hWleH : W + 2 ≤ H := by unfold H; omega
  let M := prog tm ι d k₀
  let pW : Fin (w.length + 2) := ⟨w.length + 1, by omega⟩
  -- Step 1a: scan input `w` to compute `sN = encodeNat w.length`.
  have hscan : ∀ (rem : ℕ) (k : ℕ) (hk : k + rem = w.length) (v : St),
      ∃ v' : St, LSReaches (input := w) M H
        ⟨some .scanIn, v, ⟨k + 1, by omega⟩, mkStk (encodeNat k) [] [] [] [], []⟩
        ⟨some (.emitNCopy 0), v', pW,
          mkStk (encodeNat w.length) [] [] [] [], []⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro k hk v
      have hkW : k = w.length := by omega
      subst hkW
      have hH0 : ∀ i, (mkStk (encodeNat w.length) [] [] [] [] i).length ≤ H :=
        mkStk_bound (by omega) (by simp) (by simp) (by simp) (by simp)
      refine ⟨(false, false), LSReaches.single ?_ hH0 hH0⟩
      simp [LSProgram.step, M, prog, stepAux, inSym, pW]
    | succ rem ih =>
      intro k hk v
      have hkle : k < w.length := by omega
      have hlenK : (encodeNat k).length ≤ W := by
        rw [BinaryNatEncoding.length_encodeNat]
        exact Nat.size_le.mpr (hkle.trans hnltW)
      have hH0 : ∀ i, (mkStk (encodeNat k) [] [] [] [] i).length ≤ H :=
        mkStk_bound (by omega) (by simp) (by simp) (by simp) (by simp)
      have hstep : LSProgram.step (input := w) M ⟨some .scanIn, v, ⟨k + 1, by omega⟩,
          mkStk (encodeNat k) [] [] [] [], []⟩ =
          ⟨some (.scanInc 0), (false, true), ⟨k + 2, by omega⟩,
            mkStk (encodeNat k) [] [] [] [], []⟩ := by
        simp only [LSProgram.step, M, prog, stepAux, inSym, Fin.mk_eq_zero,
          show ¬ (k + 1 = 0) by omega, ↓reduceDIte, show ¬ (k + 1 = w.length + 1) by omega,
          Option.isSome_some, ↓reduceIte,
          moveInputPos_pos_of_ne_right (n := w.length) ⟨k + 1, by omega⟩ (by simp; omega)]
      obtain ⟨b, hinc⟩ := inc_run (input := w) (M := M) (H := H) (stk := sN) (by decide) true
        (l1 := .scanInc 0) (l2 := .scanInc 1) (next := .scanIn) rfl rfl
        (false, true) ⟨k + 2, by omega⟩ (mkStk (encodeNat k) [] [] [] []) []
        rfl hH0 (by simp only [mkStk, sN, ↓reduceIte]; omega)
      have hupd : update (mkStk (encodeNat k) [] [] [] []) sN
          (incUnbBits (encodeNat k)) = mkStk (encodeNat (k + 1)) [] [] [] [] := by
        funext j; fin_cases j <;> simp [mkStk, sN, incUnbBits_encodeNat]
      rw [show (if true = true then incUnbBits (mkStk (encodeNat k) [] [] [] [] sN)
          else incFixBits _) = incUnbBits (encodeNat k) from rfl, hupd] at hinc
      obtain ⟨v', hrest⟩ := ih (k + 1) (by omega) (false, b)
      exact ⟨v', ((LSReaches.single hstep hH0 hH0).trans hinc).trans hrest⟩
  obtain ⟨v1, hr1⟩ := hscan w.length 0 (by omega) (false, false)
  have hinit : initCfg (Λ := ELab tm) .scanIn (false, false) w =
      ⟨some .scanIn, (false, false), ⟨0 + 1, by omega⟩, mkStk (encodeNat 0) [] [] [] [], []⟩ := by
    simp only [initCfg, zero_add]
    congr 1; funext j; fin_cases j <;> rfl
  rw [← hinit] at hr1
  -- Step 1b: copy `sN → sM` and emit `delimit (encodeNat w.length)`.
  let S1 := mkStk (encodeNat w.length) [] [] [] []
  have hH1 : ∀ i, (S1 i).length ≤ H :=
    mkStk_bound (by omega) (by simp) (by simp) (by simp) (by simp)
  obtain ⟨b2, hr2⟩ := copy_run (M := M) (H := H) (by decide : sN ≠ sM) (by decide) (by decide)
    (l1 := .emitNCopy 0) (l2 := .emitNCopy 1) (next := .emitNEmit 0) rfl rfl
    v1 pW S1 [] rfl hH1 (by simp [S1, mkStk, sN, sM]; omega)
  let S2 := update S1 sM (encodeNat w.length)
  have hH2 : ∀ i, (S2 i).length ≤ H := by
    intro i; fin_cases i <;> simp [S2, S1, mkStk, sM] <;> omega
  obtain ⟨b3, hr3⟩ := emitCanonM_run (M := M) (H := H) false .emitNEmit (.wCopy 0)
    (fun j => by fin_cases j <;> rfl) (v1.1, b2) pW S2 []
    (by simp [S2, S1, mkStk, sM, sTmp]) hH2
  have hS2back : update S2 sM [] = S1 := by
    funext j; fin_cases j <;> simp [S2, S1, mkStk, sM]
  have hOut1 : [] ++ (if false = true then emitRefBits (bitsVal (S2 sM))
      else delimit (encodeNat (bitsVal (S2 sM)))) = delimit (encodeNat w.length) := by
    simp [S2, S1, sM, bitsVal_encodeNat]
  rw [hS2back, hOut1] at hr3
  -- Step 1c: build `sW = List.replicate W true` from `encodeNat (w.length + 1)`.
  let o1 := delimit (encodeNat w.length)
  obtain ⟨b4, hr4⟩ := copy_run (M := M) (H := H) (by decide : sN ≠ sM) (by decide) (by decide)
    (l1 := .wCopy 0) (l2 := .wCopy 1) (next := .wInc 0) rfl rfl
    (v1.1, b3) pW S1 o1 rfl hH1 (by simp [S1, mkStk, sN, sM]; omega)
  obtain ⟨b5, hr5⟩ := inc_run (M := M) (H := H) (stk := sM) (by decide) true
    (l1 := .wInc 0) (l2 := .wInc 1) (next := .wDrain) rfl rfl
    (v1.1, b4) pW S2 o1 (by simp [S2, S1, mkStk, sM, sTmp]) hH2
    (by simp [S2, S1, sM]; omega)
  let S3 := update S1 sM (encodeNat (w.length + 1))
  have hS3eq :
      update S2 sM (if true = true then incUnbBits (S2 sM) else incFixBits (S2 sM)) = S3 := by
    funext j; fin_cases j <;> simp [S3, S2, S1, mkStk, sM, incUnbBits_encodeNat]
  rw [hS3eq] at hr5
  have hdlogW : d * (Nat.log 2 (w.length + 1) + 1) ≤ W := by unfold W widthOf; omega
  -- Drain `sM` pushing `d` copies of `true` onto `sW` per bit.
  have hdrain : ∀ (xs : List Bool) (m : ℕ) (v : St),
      xs.length + m = (encodeNat (w.length + 1)).length →
      ∃ v' : St, LSReaches (input := w) M H
        ⟨some .wDrain, v, pW,
          update (mkStk (encodeNat w.length) (List.replicate (d * m) true) [] [] []) sM xs, o1⟩
        ⟨some .wAddK0, v', pW,
          mkStk (encodeNat w.length) (List.replicate (d * (encodeNat (w.length + 1)).length) true)
            [] [] [], o1⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro m v hm
      have hmEq : m = (encodeNat (w.length + 1)).length := by simpa using hm
      subst hmEq
      have hHb : ∀ i, (mkStk (encodeNat w.length)
          (List.replicate (d * (encodeNat (w.length + 1)).length) true) [] [] [] i).length ≤ H :=
        mkStk_bound (by omega) (by rw [List.length_replicate, hlenN1]; omega)
          (by simp) (by simp) (by simp)
      have hU : update (mkStk (encodeNat w.length)
          (List.replicate (d * (encodeNat (w.length + 1)).length) true) [] [] []) sM [] =
          mkStk (encodeNat w.length)
            (List.replicate (d * (encodeNat (w.length + 1)).length) true) [] [] [] := by
        funext j; fin_cases j <;> simp [mkStk, sM]
      rw [hU]
      refine ⟨(v.1, false), LSReaches.single ?_ hHb hHb⟩
      simp [LSProgram.step, M, prog, stepAux, mkStk, sM]
    | cons x xs ih =>
      intro m v hm
      let Sa := update (mkStk (encodeNat w.length) (List.replicate (d * m) true) [] [] [])
        sM (x :: xs)
      let Sb := update (mkStk (encodeNat w.length) (List.replicate (d * (m + 1)) true) [] [] [])
        sM xs
      have hmLe : m + 1 ≤ Nat.log 2 (w.length + 1) + 1 := by
        rw [hlenN1] at hm; simp only [List.length_cons] at hm; omega
      have hdm : d * m ≤ d * (Nat.log 2 (w.length + 1) + 1) :=
        Nat.mul_le_mul_left d (by omega)
      have hdm1 : d * (m + 1) ≤ d * (Nat.log 2 (w.length + 1) + 1) :=
        Nat.mul_le_mul_left d hmLe
      have hxsLen : (x :: xs).length ≤ Nat.log 2 (w.length + 1) + 1 := by
        rw [hlenN1] at hm; omega
      have hHa : ∀ i, (Sa i).length ≤ H := by
        intro i; fin_cases i <;> simp [Sa, mkStk, sM] <;>
          simp only [List.length_cons] at hxsLen <;> omega
      have hHb : ∀ i, (Sb i).length ≤ H := by
        intro i; fin_cases i <;> simp [Sb, mkStk, sM] <;> simp only [List.length_cons] at hxsLen <;>
          omega
      have hstep : LSProgram.step M ⟨some .wDrain, v, pW, Sa, o1⟩ =
          ⟨some .wDrain, (v.1, true), pW, Sb, o1⟩ := by
        simp only [LSProgram.step, M, prog, stepAux, Sa, sM, update_self, List.head?_cons,
          Option.isSome_some, ↓reduceIte, List.tail_cons, stepAux_pushList, List.reverse_replicate]
        congr 1; funext j; fin_cases j <;> simp [Sb, mkStk, sM, sW]
        ring
      obtain ⟨v', hr⟩ := ih (m + 1) (v.1, true) (by simp at hm ⊢; omega)
      exact ⟨v', (LSReaches.single hstep hHa hHb).trans hr⟩
  obtain ⟨v6, hr6⟩ := hdrain (encodeNat (w.length + 1)) 0 (v1.1, b5) (by simp)
  -- Push `k₀` copies of `true` onto `sW` to reach `List.replicate W true`.
  let S4a := mkStk (encodeNat w.length)
    (List.replicate (d * (encodeNat (w.length + 1)).length) true) [] [] []
  let S4 := mkStk (encodeNat w.length) (List.replicate W true) [] [] []
  have hH4a : ∀ i, (S4a i).length ≤ H :=
    mkStk_bound (by omega) (by rw [List.length_replicate, hlenN1]; omega)
      (by simp) (by simp) (by simp)
  have hH4 : ∀ i, (S4 i).length ≤ H :=
    mkStk_bound (by omega) (by simp; omega) (by simp) (by simp) (by simp)
  have hWsum : k₀ + d * (w.length + 1).size = W := by rw [hsizeN1]; unfold W widthOf; ring
  have hstepK0 : LSProgram.step M ⟨some .wAddK0, v6, pW, S4a, o1⟩ =
      ⟨some .padMove, v6, pW, S4, o1⟩ := by
    simp only [LSProgram.step, M, prog, stepAux_pushList, stepAux, List.reverse_replicate]
    congr 1; funext j; fin_cases j <;> simp [S4a, S4, mkStk, sW, hWsum]
  have hr6' : LSReaches M H ⟨some .wDrain, (v1.1, b5), pW, S3, o1⟩
      ⟨some .wAddK0, v6, pW, S4a, o1⟩ := by
    convert hr6 using 2
    funext j; fin_cases j <;> simp [S3, S1, mkStk, sM]
  have hS2eq : update S1 sM (S1 sN ++ S1 sM) = S2 := by
    funext j; fin_cases j <;> simp [S2, S1, mkStk, sN, sM]
  rw [hS2eq] at hr2 hr4
  exact ⟨v6, hr1.trans (hr2.trans (hr3.trans (hr4.trans (hr5.trans (hr6'.trans
    (LSReaches.single hstepK0 hH4a hH4))))))⟩

private theorem phase1b_run (hd : 1 ≤ d) (hk₀ : 2 ≤ k₀) (w : List Bool) (v6 : St) :
    let W := widthOf d k₀ w.length
    let H := cellBits tm + (W + 2) + (W + 1) + d + k₀ + 2
    ∃ v : St, LSReaches (input := w) (prog tm ι d k₀) H
      ⟨some .padMove, v6, ⟨w.length + 1, by omega⟩,
        mkStk (encodeNat w.length) (List.replicate W true) [] [] [],
        delimit (encodeNat w.length)⟩
      ⟨some (.r0Head false 0), v, ⟨w.length + 1, by omega⟩,
        mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
          (fixedBits (W + 1) 0) (fixedBits (W + 2) 0) (fixedBits (W + 2) 0),
        delimit (encodeNat w.length)⟩ := by
  intro W H
  have hlogW : Nat.log 2 (w.length + 1) + 1 ≤ W := by
    unfold W widthOf
    have : 1 * (Nat.log 2 (w.length + 1) + 1) ≤ d * (Nat.log 2 (w.length + 1) + 1) :=
      Nat.mul_le_mul_right _ hd
    omega
  have hnltW : w.length < 2 ^ W := by
    have h1 : w.length + 1 < 2 ^ (Nat.log 2 (w.length + 1) + 1) :=
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) (w.length + 1)
    have h2 : 2 ^ (Nat.log 2 (w.length + 1) + 1) ≤ 2 ^ W :=
      Nat.pow_le_pow_right (by decide : 0 < 2) hlogW
    omega
  have hnltW2 : w.length < 2 ^ (W + 2) :=
    hnltW.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  have hlenN : (encodeNat w.length).length ≤ W := by
    rw [BinaryNatEncoding.length_encodeNat]; exact Nat.size_le.mpr hnltW
  have hsizeN : w.length.size ≤ W := by simpa using hlenN
  have hWleH : W + 2 ≤ H := by unfold H; omega
  let M := prog tm ι d k₀
  let pW : Fin (w.length + 2) := ⟨w.length + 1, by omega⟩
  let o1 := delimit (encodeNat w.length)
  let S4 := mkStk (encodeNat w.length) (List.replicate W true) [] [] []
  -- Step 1d: pad `sN` from `encodeNat w.length` to `fixedBits (W + 2) w.length`.
  have hpadMove : ∀ (xs acc : List Bool) (v : St),
      xs.length + acc.length = (encodeNat w.length).length →
      ∃ v' : St, LSReaches (input := w) M H
        ⟨some .padMove, v, pW,
          update (update (mkStk xs (List.replicate (W - acc.length) true) [] [] []) sTmp acc)
            sTmp2 (List.replicate acc.length true), o1⟩
        ⟨some .padFill, v', pW,
          update (update (mkStk [] (List.replicate (W - (encodeNat w.length).length) true) [] [] [])
            sTmp (xs.reverse ++ acc))
            sTmp2 (List.replicate (encodeNat w.length).length true), o1⟩ := by
    intro xs
    induction xs with
    | nil =>
      intro acc v hlen
      have ha : acc.length = (encodeNat w.length).length := by simpa using hlen
      have hHp : ∀ i, (update (update (mkStk [] (List.replicate (W - acc.length) true) [] [] [])
          sTmp acc) sTmp2 (List.replicate acc.length true) i).length ≤ H := by
        intro i; fin_cases i <;> simp [mkStk, sTmp, sTmp2] <;> omega
      refine ⟨(v.1, false), LSReaches.single ?_ hHp ?_⟩
      · simp only [LSProgram.step, M, prog, stepAux, mkStk, sN, sTmp, sTmp2, update_of_ne,
          ne_eq, Fin.reduceEq, not_false_eq_true, List.head?_nil, Option.isSome_none,
          Bool.false_eq_true, ↓reduceIte, List.reverse_nil, List.nil_append, ha]
      · intro i; fin_cases i <;> simp [mkStk, sTmp, sTmp2] <;> omega
    | cons x xs ih =>
      intro acc v hlen
      have hWrem : W - acc.length = (W - (acc.length + 1)) + 1 := by simp at hlen; omega
      let Sa := update (update (mkStk (x :: xs) (List.replicate (W - acc.length) true) [] [] [])
        sTmp acc) sTmp2 (List.replicate acc.length true)
      let Sb := update (update (mkStk xs (List.replicate (W - (acc.length + 1)) true) [] [] [])
        sTmp (x :: acc)) sTmp2 (List.replicate (acc.length + 1) true)
      have hHa : ∀ i, (Sa i).length ≤ H := by
        intro i; fin_cases i <;> simp [Sa, mkStk, sTmp, sTmp2] <;> simp at hlen <;> omega
      have hHb : ∀ i, (Sb i).length ≤ H := by
        intro i; fin_cases i <;> simp [Sb, mkStk, sTmp, sTmp2] <;> simp at hlen <;> omega
      have hstep : LSProgram.step M ⟨some .padMove, v, pW, Sa, o1⟩ =
          ⟨some .padMove, (v.1, true), pW, Sb, o1⟩ := by
        simp only [LSProgram.step, M, prog, stepAux, Sa, mkStk, sN, sW, sTmp, sTmp2,
          update_of_ne, update_self, ne_eq, Fin.reduceEq, not_false_eq_true, List.head?_cons,
          Option.isSome_some, ↓reduceIte, Option.getD_some, List.tail_cons, hWrem,
          List.replicate_succ]
        congr 1; funext j; fin_cases j <;> simp [Sb, mkStk, sTmp, sTmp2, List.replicate_succ]
      obtain ⟨v', hr⟩ := ih (x :: acc) (v.1, true) (by simp at hlen ⊢; omega)
      refine ⟨v', (LSReaches.single hstep hHa hHb).trans ?_⟩
      simpa [List.append_assoc] using hr
  obtain ⟨v7, hr7⟩ := hpadMove (encodeNat w.length) [] v6 (by simp)
  have hS4u : update (update (mkStk (encodeNat w.length)
      (List.replicate (W - ([] : List Bool).length) true) [] [] []) sTmp [])
      sTmp2 (List.replicate ([] : List Bool).length true) = S4 := by
    funext j; fin_cases j <;> simp [S4, mkStk, sTmp, sTmp2]
  rw [hS4u] at hr7
  -- `padFill`: move remaining `sW` bits to `sTmp2`, pushing `false` to `sTmp`.
  have hpadFill : ∀ (rem : ℕ) (k : ℕ) (acc : List Bool) (v : St),
      rem + k = W → acc.length = k →
      ∃ v' : St, LSReaches (input := w) M H
        ⟨some .padFill, v, pW,
          update (update (mkStk [] (List.replicate rem true) [] [] []) sTmp acc)
            sTmp2 (List.replicate k true), o1⟩
        ⟨some .padPush2, v', pW,
          update (update (mkStk [] [] [] [] []) sTmp (List.replicate rem false ++ acc))
            sTmp2 (List.replicate W true), o1⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro k acc v hW' hacc
      have hkW : k = W := by omega
      subst hkW
      have hHp : ∀ i, (update (update (mkStk [] [] [] [] []) sTmp acc)
          sTmp2 (List.replicate W true) i).length ≤ H := by
        intro i; fin_cases i <;> simp [mkStk, sTmp, sTmp2, hacc] <;> omega
      refine ⟨(v.1, false), LSReaches.single ?_ hHp hHp⟩
      simp [LSProgram.step, M, prog, stepAux, mkStk, sW, sTmp, sTmp2]
    | succ rem ih =>
      intro k acc v hW' hacc
      let Sa := update (update (mkStk [] (List.replicate (rem + 1) true) [] [] []) sTmp acc)
        sTmp2 (List.replicate k true)
      let Sb := update (update (mkStk [] (List.replicate rem true) [] [] []) sTmp (false :: acc))
        sTmp2 (List.replicate (k + 1) true)
      have hHa : ∀ i, (Sa i).length ≤ H := by
        intro i; fin_cases i <;> simp [Sa, mkStk, sTmp, sTmp2, hacc] <;> omega
      have hHb : ∀ i, (Sb i).length ≤ H := by
        intro i; fin_cases i <;> simp [Sb, mkStk, sTmp, sTmp2, hacc] <;> omega
      have hstep : LSProgram.step M ⟨some .padFill, v, pW, Sa, o1⟩ =
          ⟨some .padFill, (v.1, true), pW, Sb, o1⟩ := by
        simp only [LSProgram.step, M, prog, stepAux, Sa, mkStk, sW, sTmp, sTmp2, update_of_ne,
          update_self, ne_eq, Fin.reduceEq, not_false_eq_true, List.replicate_succ, List.head?_cons,
          Option.isSome_some, ↓reduceIte, Option.getD_some, List.tail_cons]
        congr 1; funext j; fin_cases j <;> simp [Sb, mkStk, sTmp, sTmp2, List.replicate_succ]
      obtain ⟨v', hr⟩ := ih (k + 1) (false :: acc) (v.1, true) (by omega) (by simp [hacc])
      refine ⟨v', (LSReaches.single hstep hHa hHb).trans ?_⟩
      convert hr using 2
      funext j; fin_cases j <;> simp [mkStk, sTmp, sTmp2, List.replicate_succ']
  obtain ⟨v8, hr8⟩ := hpadFill (W - (encodeNat w.length).length) (encodeNat w.length).length
    ((encodeNat w.length).reverse ++ []) v7 (by omega) (by simp)
  -- `padPush2`, `padRestN`, `padRestW`.
  let S5a := update (update (mkStk [] [] [] [] []) sTmp
    (List.replicate (W - (encodeNat w.length).length) false ++ (encodeNat w.length).reverse))
    sTmp2 (List.replicate W true)
  let S5b := update (update (mkStk [] [] [] [] []) sTmp
    (false :: false :: (List.replicate (W - (encodeNat w.length).length) false ++
      (encodeNat w.length).reverse)))
    sTmp2 (List.replicate W true)
  have hH5a : ∀ i, (S5a i).length ≤ H := by
    intro i; fin_cases i <;> simp [S5a, mkStk, sTmp, sTmp2] <;> omega
  have hH5b : ∀ i, (S5b i).length ≤ H := by
    intro i; fin_cases i <;> simp [S5b, mkStk, sTmp, sTmp2] <;> omega
  have hstepP2 : LSProgram.step M ⟨some .padPush2, v8, pW, S5a, o1⟩ =
      ⟨some .padRestN, v8, pW, S5b, o1⟩ := by
    simp only [LSProgram.step, M, prog, stepAux, S5a, sTmp, sTmp2, update_of_ne,
      update_self, ne_eq, Fin.reduceEq, not_false_eq_true]
    congr 1; funext j; fin_cases j <;> simp [S5b, mkStk, sTmp, sTmp2]
  obtain ⟨b9, hr9⟩ := move_run (M := M) (H := H) (by decide : sTmp ≠ sN)
    (self := .padRestN) (next := .padRestW) rfl v8 pW S5b o1 hH5b
    (by simp [S5b, mkStk, sN, sTmp, sTmp2]; omega)
  let S5c := update (mkStk (fixedBits (W + 2) w.length) [] [] [] []) sTmp2 (List.replicate W true)
  have hpadEq : encodeNat w.length ++
      (List.replicate (W - w.length.size) false ++ [false, false]) =
      fixedBits (W + 2) w.length := by
    have hrep : List.replicate (W - w.length.size) false ++ [false, false] =
        List.replicate (W + 2 - (encodeNat w.length).length) false := by
      rw [BinaryNatEncoding.length_encodeNat,
        show W + 2 - w.length.size = (W - w.length.size) + 2 by omega, List.replicate_add]
      rfl
    rw [hrep, encodeNat_append_replicate_false hnltW2]
  have hS5cEq : update (update S5b sTmp []) sN ((S5b sTmp).reverse ++ S5b sN) = S5c := by
    funext j; fin_cases j <;> simp [S5c, S5b, mkStk, sN, sTmp, sTmp2, hpadEq]
  rw [hS5cEq] at hr9
  have hH5c : ∀ i, (S5c i).length ≤ H := by
    intro i; fin_cases i <;> simp [S5c, mkStk, sTmp2, length_fixedBits] <;> omega
  obtain ⟨b10, hr10⟩ := move_run (M := M) (H := H) (by decide : sTmp2 ≠ sW)
    (self := .padRestW) (next := .initFill) rfl (v8.1, b9) pW S5c o1 hH5c
    (by simp [S5c, mkStk, sW, sTmp2]; omega)
  let S6 := mkStk (fixedBits (W + 2) w.length) (List.replicate W true) [] [] []
  have hS6eq : update (update S5c sTmp2 []) sW ((S5c sTmp2).reverse ++ S5c sW) = S6 := by
    funext j; fin_cases j <;> simp [S6, S5c, mkStk, sW, sTmp2]
  rw [hS6eq] at hr10
  -- Step 1e: `initFill`, `initRestW`, `initExtra` -> initialize `sT, sI, sJ`.
  have hinitFill : ∀ (rem k : ℕ) (v : St), rem + k = W →
      ∃ v' : St, LSReaches (input := w) M H
        ⟨some .initFill, v, pW,
          update (mkStk (fixedBits (W + 2) w.length) (List.replicate rem true)
            (List.replicate k false) (List.replicate k false) (List.replicate k false))
            sTmp (List.replicate k true), o1⟩
        ⟨some .initRestW, v', pW,
          update (mkStk (fixedBits (W + 2) w.length) []
            (List.replicate W false) (List.replicate W false) (List.replicate W false))
            sTmp (List.replicate W true), o1⟩ := by
    intro rem
    induction rem with
    | zero =>
      intro k v hk
      have hkW : k = W := by omega
      subst hkW
      have hHp : ∀ i, (update (mkStk (fixedBits (W + 2) w.length) []
          (List.replicate W false) (List.replicate W false) (List.replicate W false))
          sTmp (List.replicate W true) i).length ≤ H := by
        intro i; fin_cases i <;> simp [mkStk, sTmp, length_fixedBits] <;> omega
      refine ⟨(v.1, false), LSReaches.single ?_ hHp hHp⟩
      simp [LSProgram.step, M, prog, stepAux, mkStk, sW, sTmp]
    | succ rem ih =>
      intro k v hk
      let Sa := update (mkStk (fixedBits (W + 2) w.length) (List.replicate (rem + 1) true)
        (List.replicate k false) (List.replicate k false) (List.replicate k false))
        sTmp (List.replicate k true)
      let Sb := update (mkStk (fixedBits (W + 2) w.length) (List.replicate rem true)
        (List.replicate (k + 1) false) (List.replicate (k + 1) false)
        (List.replicate (k + 1) false))
        sTmp (List.replicate (k + 1) true)
      have hHa : ∀ i, (Sa i).length ≤ H := by
        intro i; fin_cases i <;> simp [Sa, mkStk, sTmp, length_fixedBits] <;> omega
      have hHb : ∀ i, (Sb i).length ≤ H := by
        intro i; fin_cases i <;> simp [Sb, mkStk, sTmp, length_fixedBits] <;> omega
      have hstep : LSProgram.step M ⟨some .initFill, v, pW, Sa, o1⟩ =
          ⟨some .initFill, (v.1, true), pW, Sb, o1⟩ := by
        simp only [LSProgram.step, M, prog, stepAux, Sa, mkStk, sW, sT, sI, sJ, sTmp,
          update_of_ne, update_self, ne_eq, Fin.reduceEq, not_false_eq_true, List.replicate_succ,
          List.head?_cons, Option.isSome_some, ↓reduceIte, Option.getD_some, List.tail_cons]
        congr 1; funext j; fin_cases j <;>
          simp [Sb, mkStk, sTmp, List.replicate_succ]
      obtain ⟨v', hr⟩ := ih (k + 1) (v.1, true) (by omega)
      exact ⟨v', (LSReaches.single hstep hHa hHb).trans hr⟩
  obtain ⟨v11, hr11⟩ := hinitFill W 0 (v8.1, b10) (by omega)
  have hS6u : update (mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
      (List.replicate 0 false) (List.replicate 0 false) (List.replicate 0 false))
      sTmp (List.replicate 0 true) = S6 := by
    funext j; fin_cases j <;> simp [S6, mkStk, sTmp]
  rw [hS6u] at hr11
  let S7 := update (mkStk (fixedBits (W + 2) w.length) []
    (List.replicate W false) (List.replicate W false) (List.replicate W false))
    sTmp (List.replicate W true)
  have hH7 : ∀ i, (S7 i).length ≤ H := by
    intro i; fin_cases i <;> simp [S7, mkStk, sTmp, length_fixedBits] <;> omega
  obtain ⟨b12, hr12⟩ := move_run (M := M) (H := H) (by decide : sTmp ≠ sW)
    (self := .initRestW) (next := .initExtra) rfl v11 pW S7 o1 hH7
    (by simp [S7, mkStk, sW, sTmp]; omega)
  let S8 := mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
    (List.replicate W false) (List.replicate W false) (List.replicate W false)
  have hS8eq : update (update S7 sTmp []) sW ((S7 sTmp).reverse ++ S7 sW) = S8 := by
    funext j; fin_cases j <;> simp [S8, S7, mkStk, sW, sTmp]
  rw [hS8eq] at hr12
  let S9 := mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
    (fixedBits (W + 1) 0) (fixedBits (W + 2) 0) (fixedBits (W + 2) 0)
  have hH8 : ∀ i, (S8 i).length ≤ H :=
    mkStk_bound (by simp [length_fixedBits]; omega) (by simp; omega)
      (by simp; omega) (by simp; omega) (by simp; omega)
  have hH9 : ∀ i, (S9 i).length ≤ H :=
    mkStk_bound (by simp [length_fixedBits]; omega) (by simp; omega)
      (by simp [length_fixedBits]; omega) (by simp [length_fixedBits]; omega)
      (by simp [length_fixedBits]; omega)
  have hstepEx : LSProgram.step M ⟨some .initExtra, (v11.1, b12), pW, S8, o1⟩ =
      ⟨some (.r0Head false 0), (v11.1, b12), pW, S9, o1⟩ := by
    simp only [LSProgram.step, M, prog, stepAux, S8, mkStk, sT, sI, sJ, update_of_ne, update_self,
      ne_eq, Fin.reduceEq, not_false_eq_true]
    congr 1; funext j; fin_cases j <;>
      simp [S9, mkStk, fixedBits_zero, List.replicate_succ]
  have hr8' : LSReaches M H ⟨some .padFill, v7, pW,
      update (update (mkStk [] (List.replicate (W - (encodeNat w.length).length) true) [] [] [])
        sTmp ((encodeNat w.length).reverse ++ []))
        sTmp2 (List.replicate (encodeNat w.length).length true), o1⟩
      ⟨some .padPush2, v8, pW, S5a, o1⟩ := by
    convert hr8 using 2
    funext j; fin_cases j <;> simp [S5a, mkStk, sTmp, sTmp2]
  exact ⟨(v11.1, b12),
    hr7.trans (hr8'.trans ((LSReaches.single hstepP2 hH5a hH5b).trans (hr9.trans (hr10.trans
      (hr11.trans (hr12.trans (LSReaches.single hstepEx hH8 hH9)))))))⟩

private theorem phase1_run (hd : 1 ≤ d) (hk₀ : 2 ≤ k₀) (w : List Bool) :
    let W := widthOf d k₀ w.length
    let H := cellBits tm + (W + 2) + (W + 1) + d + k₀ + 2
    ∃ v : St, LSReaches (prog tm ι d k₀) H
      (initCfg .scanIn (false, false) w)
      ⟨some (.r0Head false 0), v, ⟨w.length + 1, by omega⟩,
        mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
          (fixedBits (W + 1) 0) (fixedBits (W + 2) 0) (fixedBits (W + 2) 0),
        delimit (encodeNat w.length)⟩ := by
  obtain ⟨v6, h1⟩ := phase1a_run tm ι d k₀ hd hk₀ w
  obtain ⟨v, h2⟩ := phase1b_run tm ι d k₀ hd hk₀ w v6
  exact ⟨v, h1.trans h2⟩

-- Phase 2: row `t = 0`

private theorem phase2_cell_run (w : List Bool) {W H i : ℕ}
    (hW : 2 ≤ W) (hn : w.length < 2 ^ W) (hi : i < 2 ^ (W + 2))
    (hHbig : cellBits tm + (W + 2) + (W + 1) ≤ H) (v : St) (o : List Bool) :
    let inReg := decide (2 ^ W + 1 < i)
    let inReg' := decide (2 ^ W + 1 ≤ i)
    let j := min (i - (2 ^ W + 1)) w.length
    let j' := min ((i + 1) - (2 ^ W + 1)) w.length
    ∃ v' : St, LSReaches (input := w) (prog tm ι d k₀) H
      ⟨some (.r0Head inReg 0), v, ⟨w.length + 1, by omega⟩,
        mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
          (fixedBits (W + 1) 0) (fixedBits (W + 2) i) (fixedBits (W + 2) j), o⟩
      ⟨some (.r0CheckEnd inReg' 0), v', ⟨w.length + 1, by omega⟩,
        mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
          (fixedBits (W + 1) 0) (fixedBits (W + 2) i) (fixedBits (W + 2) j'),
        o ++ ((cellGates tm ι W w.length 0 i).map emitGateBits).flatten⟩ := by
  intro inReg inReg' j j'
  let M := prog tm ι d k₀
  let p : Fin (w.length + 2) := ⟨w.length + 1, by omega⟩
  let S := mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
    (fixedBits (W + 1) 0) (fixedBits (W + 2) i) (fixedBits (W + 2) j)
  have hH : ∀ k, (S k).length ≤ H :=
    mkStk_bound (by simp [length_fixedBits]; omega) (by simp; omega)
      (by simp [length_fixedBits]; omega) (by simp [length_fixedBits]; omega)
      (by simp [length_fixedBits]; omega)
  have h0le : 0 ≤ 2 ^ W := Nat.zero_le _
  have hjlt : j < 2 ^ (W + 2) := by
    have : j ≤ w.length := Nat.min_le_right _ _
    have : 2 ^ W < 2 ^ (W + 2) := Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega)
    omega
  have hnlt : w.length < 2 ^ (W + 2) :=
    hn.trans (Nat.pow_lt_pow_right (by decide : 1 < 2) (by omega))
  -- `r0Head` checks `i = 2 ^ W + 1`, then `r0HeadBranch` jumps to `r0Lt inReg' atHead 0`.
  obtain ⟨b1, hr1⟩ := checkAtHead_run (M := M) (H := H) hW hi (.r0Head inReg)
    (.r0HeadBranch inReg) (fun s => by fin_cases s <;> rfl) v p S o rfl rfl rfl rfl hH
  let atHead := decide (i = 2 ^ W + 1)
  have hinRegOr : (inReg || atHead) = inReg' := by
    rw [Bool.eq_iff_iff]; simp [inReg, atHead, inReg']; omega
  have hstepHB : LSProgram.step M ⟨some (.r0HeadBranch inReg), (atHead, b1), p, S, o⟩ =
      ⟨some (.r0Lt inReg' atHead 0), (atHead, b1), p, S, o⟩ := by
    simp [LSProgram.step, M, prog, stepAux, hinRegOr]
  -- `r0Lt` checks `j < w.length`.
  obtain ⟨b2, hr2⟩ := checkLtJN_run (M := M) (H := H) (.r0Lt inReg' atHead)
    (.r0Branch inReg' atHead) (fun s => by fin_cases s <;> rfl) (atHead, b1) p S o rfl rfl
    (by simp [S, mkStk, sJ, sN, length_fixedBits]) hH
  rw [show S sJ = fixedBits (W + 2) j from rfl, show S sN = fixedBits (W + 2) w.length from rfl,
    ltBitsLoop_fixedBits hjlt hnlt] at hr2
  -- Branch on `inReg' && decide (j < w.length)`.
  by_cases hIn : 2 ^ W + 1 ≤ i ∧ i < 2 ^ W + 1 + w.length
  · have hcond : (inReg' && decide (j < w.length)) = true := by
      simp only [inReg', j, Bool.and_eq_true, decide_eq_true_eq]; omega
    have hjEq : j = i - (2 ^ W + 1) := by unfold j; omega
    have hj'Eq : j' = j + 1 := by unfold j' j; omega
    have hjSuccLt : j + 1 < 2 ^ (W + 2) := by
      have : j + 1 ≤ w.length := by omega
      omega
    have hstepBr : LSProgram.step M
        ⟨some (.r0Branch inReg' atHead), (decide (j < w.length), b2), p, S, o⟩ =
        ⟨some (.r0InG0Copy atHead 0), (decide (j < w.length), b2), p, S, o ++ emitRefBits 0⟩ := by
      simp [LSProgram.step, M, prog, stepAux, hcond, stepAux_emitList]
    -- Gate 0: `(0, [j])`.
    obtain ⟨b3, hr3⟩ := copy_run (M := M) (H := H) (by decide : sJ ≠ sM) (by decide) (by decide)
      (l1 := .r0InG0Copy atHead 0) (l2 := .r0InG0Copy atHead 1) (next := .r0InG0Emit atHead 0)
      rfl rfl (decide (j < w.length), b2) p S (o ++ emitRefBits 0) rfl hH
      (by simp [S, mkStk, sJ, sM, length_fixedBits]; omega)
    let Sm := update S sM (fixedBits (W + 2) j)
    have hHm : ∀ k, (Sm k).length ≤ H := by
      intro k; fin_cases k <;> simp [Sm, S, mkStk, sM, length_fixedBits] <;> omega
    have hSmEq : update S sM (S sJ ++ S sM) = Sm := by
      funext k; fin_cases k <;> simp [Sm, S, mkStk, sJ, sM]
    rw [hSmEq] at hr3
    obtain ⟨b4, hr4⟩ := emitCanonM_run (M := M) (H := H) true (.r0InG0Emit atHead)
      (.r0InG0End atHead) (fun s => by fin_cases s <;> rfl) (decide (j < w.length), b3) p Sm
      (o ++ emitRefBits 0) (by simp [Sm, S, mkStk, sM, sTmp]) hHm
    have hSmBack : update Sm sM [] = S := by
      funext k; fin_cases k <;> simp [Sm, S, mkStk, sM]
    have hValJ : bitsVal (Sm sM) = j := by simp [Sm, sM, bitsVal_fixedBits hjlt]
    rw [hSmBack, hValJ] at hr4
    simp only [↓reduceIte] at hr4
    -- `r0InG0End`: emit `[true, false] ++ emitRefBits 2`.
    let oG0 := o ++ emitGateBits (0, [j])
    have hoG0 : o ++ emitRefBits 0 ++ emitRefBits j ++ ([true, false] ++ emitRefBits 2) =
        oG0 ++ emitRefBits 2 := by
      simp [oG0, emitGateBits_eq, List.append_assoc]
    have hstepG0E : LSProgram.step M ⟨some (.r0InG0End atHead), (decide (j < w.length), b4), p, S,
        o ++ emitRefBits 0 ++ emitRefBits j⟩ =
        ⟨some (.r0InG1 atHead 0), (decide (j < w.length), b4), p, S, oG0 ++ emitRefBits 2⟩ := by
      simp only [LSProgram.step, M, prog, stepAux_emitList, stepAux, hoG0]
    -- Gate 1: `(2, [gateIdx tm W 0 i 0])`.
    have h0ltG : 0 < blockSize tm := by have := lt_blockSize tm; omega
    obtain ⟨b5, hr5⟩ := emitIdx_run tm (M := M) (H := H) h0le hi h0ltG
      (.r0InG1 atHead) (.r0InG1End atHead) (fun s => by fin_cases s <;> rfl)
      (decide (j < w.length), b4) p S (oG0 ++ emitRefBits 2) rfl rfl rfl rfl hH hHbig
    let oG1 := oG0 ++ emitGateBits (2, [gateIdx tm W 0 i 0])
    have hoG1 : oG0 ++ emitRefBits 2 ++ emitRefBits (gateIdx tm W 0 i 0) ++ [true, false] =
        oG1 := by
      simp [oG1, emitGateBits_eq, List.append_assoc]
    have hstepG1E : LSProgram.step M ⟨some (.r0InG1End atHead), (decide (j < w.length), b5), p, S,
        oG0 ++ emitRefBits 2 ++ emitRefBits (gateIdx tm W 0 i 0)⟩ =
        ⟨some (.r0InPrefPad atHead 0), (decide (j < w.length), b5), p, S, oG1⟩ := by
      simp only [LSProgram.step, M, prog, stepAux_emitList, stepAux, hoG1]
    -- Prefix pad: `(numStates tm)^3 - 2` copies of `(1, [0])`.
    have hrPref := constLoop_run (M := M) (H := H) (N := (numStates tm) ^ 3 - 2)
      (.r0InPrefPad atHead) (.r0InWire atHead 0) (fun _ => gateFalseBits)
      (fun r => rfl) (decide (j < w.length), b5) p S oG1 hH
    -- Wire loop `c : Fin (numStates tm + 1)`.
    let wireGate (c : Fin (numStates tm)) : ℕ × List ℕ :=
      if c = cTrueCell tm ι atHead then (4, [gateIdx tm W 0 i 0])
      else if c = cFalseCell tm ι atHead then (4, [gateIdx tm W 0 i 1])
      else (1, [0])
    have hrWire : ∀ (rem : ℕ) (c : Fin (numStates tm + 1)) (vW : St) (oW : List Bool),
        c.val + rem = numStates tm →
        ∃ vW' : St, LSReaches M H ⟨some (.r0InWire atHead c), vW, p, S, oW⟩
          ⟨some (.r0InEndPad atHead 0), vW', p, S,
            oW ++ (((List.finRange (numStates tm)).drop c.val).map
              (fun x => emitGateBits (wireGate x))).flatten⟩ := by
      intro rem
      induction rem with
      | zero =>
        intro c vW oW hc
        have hcN : c.val = numStates tm := by omega
        have hdrop : (List.finRange (numStates tm)).drop c.val = [] := by rw [hcN]; simp
        rw [hdrop]
        refine ⟨vW, LSReaches.single ?_ hH hH⟩
        simp [LSProgram.step, M, prog, hcN, stepAux]
      | succ rem ih =>
        intro c vW oW hc
        have hlt : c.val < numStates tm := by omega
        let cf : Fin (numStates tm) := ⟨c.val, hlt⟩
        have hdrop : (List.finRange (numStates tm)).drop c.val =
            cf :: (List.finRange (numStates tm)).drop (c.val + 1) := by
          rw [List.drop_eq_getElem_cons (by simp [hlt])]; simp [cf]
        by_cases hTF : cf = cTrueCell tm ι atHead ∨ cf = cFalseCell tm ι atHead
        · have hstep0 : LSProgram.step M ⟨some (.r0InWire atHead c), vW, p, S, oW⟩ =
              ⟨some (.r0InWireIdx atHead cf 0), vW, p, S, oW ++ emitRefBits 4⟩ := by
            simp [LSProgram.step, M, prog, hlt, cf, hTF, stepAux_emitList, stepAux]
          let tgt := if cf = cTrueCell tm ι atHead then 0 else 1
          have htgtLt : tgt < blockSize tm := by
            have := lt_blockSize tm
            have := two_le_numStates tm
            have : 8 ≤ (numStates tm) ^ 3 := by
              have : 2 ^ 3 ≤ (numStates tm) ^ 3 := Nat.pow_le_pow_left this 3
              omega
            unfold tgt; split_ifs <;> omega
          obtain ⟨bw, hrIdx⟩ := emitIdx_run tm (M := M) (H := H) h0le hi htgtLt
            (.r0InWireIdx atHead cf) (.r0InWireEnd atHead cf) (fun s => by fin_cases s <;> rfl)
            vW p S (oW ++ emitRefBits 4) rfl rfl rfl rfl hH hHbig
          have hgateEq : oW ++ emitRefBits 4 ++ emitRefBits (gateIdx tm W 0 i tgt) ++
              [true, false] =
              oW ++ emitGateBits (wireGate cf) := by
            by_cases hT : cf = cTrueCell tm ι atHead
            · simp only [wireGate, tgt, ite_eq_left hT, emitGateBits_eq, List.map_cons,
                List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
                List.append_assoc]
            · have hF : cf = cFalseCell tm ι atHead := hTF.resolve_left hT
              simp only [wireGate, tgt, ite_eq_right hT, ite_eq_left hF, emitGateBits_eq,
                List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
                List.append_assoc]
          have hstepEnd : LSProgram.step M ⟨some (.r0InWireEnd atHead cf), (vW.1, bw), p, S,
              oW ++ emitRefBits 4 ++ emitRefBits (gateIdx tm W 0 i tgt)⟩ =
              ⟨some (.r0InWire atHead ⟨c.val + 1, by omega⟩), (vW.1, bw), p, S,
                oW ++ emitGateBits (wireGate cf)⟩ := by
            simp only [LSProgram.step, M, prog, stepAux_emitList, stepAux, cf, hgateEq]
          obtain ⟨vW', hrest⟩ := ih ⟨c.val + 1, by omega⟩ (vW.1, bw)
            (oW ++ emitGateBits (wireGate cf)) (by simp; omega)
          refine ⟨vW', ((LSReaches.single hstep0 hH hH).trans (hrIdx.trans
            (LSReaches.single hstepEnd hH hH))).trans ?_⟩
          convert hrest using 2
          rw [hdrop, List.map_cons, List.flatten_cons, List.append_assoc]
        · have hgateEq : wireGate cf = (1, [0]) := by
            have hT : cf ≠ cTrueCell tm ι atHead := fun h => hTF (Or.inl h)
            have hF : cf ≠ cFalseCell tm ι atHead := fun h => hTF (Or.inr h)
            simp [wireGate, hT, hF]
          have hstep0 : LSProgram.step M ⟨some (.r0InWire atHead c), vW, p, S, oW⟩ =
              ⟨some (.r0InWire atHead ⟨c.val + 1, by omega⟩), vW, p, S,
                oW ++ emitGateBits (wireGate cf)⟩ := by
            simp [LSProgram.step, M, prog, hlt, cf, hTF, stepAux_emitList, stepAux, hgateEq,
              gateFalseBits]
          obtain ⟨vW', hrest⟩ := ih ⟨c.val + 1, by omega⟩ vW (oW ++ emitGateBits (wireGate cf))
            (by simp; omega)
          refine ⟨vW', (LSReaches.single hstep0 hH hH).trans ?_⟩
          convert hrest using 2
          rw [hdrop, List.map_cons, List.flatten_cons, List.append_assoc]
    obtain ⟨vW', hrW⟩ := hrWire (numStates tm) 0 (decide (j < w.length), b5)
      (oG1 ++ ((List.range ((numStates tm) ^ 3 - 2)).map fun _ => gateFalseBits).flatten) (by simp)
    let oWEnd := oG1 ++
      ((List.range ((numStates tm) ^ 3 - 2)).map fun _ => gateFalseBits).flatten ++
      (((List.finRange (numStates tm)).drop (0 : Fin (numStates tm + 1)).val).map
        (fun x => emitGateBits (wireGate x))).flatten
    -- End pad: `blockSize tm - (K^3 + K)` copies of `(1, [0])`.
    have hrEnd := constLoop_run (M := M) (H := H)
      (N := blockSize tm - ((numStates tm) ^ 3 + numStates tm))
      (.r0InEndPad atHead) (.r0InIncJ 0) (fun _ => gateFalseBits)
      (fun r => rfl) vW' p S oWEnd hH
    let oEnd := oWEnd ++
      ((List.range (blockSize tm - ((numStates tm) ^ 3 + numStates tm))).map
        fun _ => gateFalseBits).flatten
    -- Increment `sJ`: `j → j + 1 = j'`.
    obtain ⟨bJ, hrIncJ⟩ := inc_run (M := M) (H := H) (stk := sJ) (by decide) false
      (l1 := .r0InIncJ 0) (l2 := .r0InIncJ 1) (next := .r0CheckEnd true 0) rfl rfl
      vW' p S oEnd rfl hH (by simp [S, mkStk, sJ, length_fixedBits]; omega)
    have hSJ' : update S sJ (if false = true then incUnbBits (S sJ) else incFixBits (S sJ)) =
        mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
          (fixedBits (W + 1) 0) (fixedBits (W + 2) i) (fixedBits (W + 2) j') := by
      simp only [Bool.false_eq_true, ↓reduceIte, S, mkStk, sJ, incFixBits_fixedBits hjSuccLt,
        ← hj'Eq]
      funext k; fin_cases k <;> rfl
    have hinRegT : inReg' = true := by simp [inReg', hIn.1]
    have hOutEq : oEnd =
        o ++ ((cellGates tm ι W w.length 0 i).map emitGateBits).flatten := by
      have hrepFlat : ∀ m : ℕ, ((List.range m).map fun _ => gateFalseBits).flatten =
          ((List.replicate m (1, [0])).map emitGateBits).flatten := by
        intro m; congr 1
        refine List.ext_getElem (by simp) fun r hr _ => by simp [gateFalseBits]
      simp only [oEnd, oWEnd]
      rw [hrepFlat, hrepFlat]
      simp only [oG1, oG0, Fin.val_zero, List.drop_zero, cellGates, ↓reduceIte, hIn, and_self,
        hjEq, List.map_append, List.flatten_append, List.map_cons, List.flatten_cons,
        List.append_assoc, wireGate, atHead]
      simp [List.map_map, Function.comp_def]
    refine ⟨(vW'.1, bJ),
      (hr1.trans ((LSReaches.single hstepHB hH hH).trans (hr2.trans
        ((LSReaches.single hstepBr hH hH).trans (hr3.trans (hr4.trans
          ((LSReaches.single hstepG0E hH hH).trans (hr5.trans
            ((LSReaches.single hstepG1E hH hH).trans (hrPref.trans (hrW.trans
              (hrEnd.trans ?_))))))))))))⟩
    convert hrIncJ using 2
    · rw [hinRegT]
    · exact hSJ'.symm
    · exact hOutEq.symm
  · -- Outside input region: blank cell!
    have hcond : (inReg' && decide (j < w.length)) = false := by
      rw [Bool.and_eq_false_iff]
      by_cases h1 : 2 ^ W + 1 ≤ i
      · have h2 : 2 ^ W + 1 + w.length ≤ i := by
          by_contra hlt; exact hIn ⟨h1, by omega⟩
        right; rw [decide_eq_false_iff_not]; unfold j
        rw [Nat.min_eq_right (by omega)]; exact Nat.lt_irrefl _
      · left; simp [inReg', h1]
    have hj'Eq : j' = j := by
      unfold j' j
      by_cases h1 : 2 ^ W + 1 ≤ i
      · have h2 : 2 ^ W + 1 + w.length ≤ i := by
          by_contra hlt; exact hIn ⟨h1, by omega⟩
        rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      · rw [show i + 1 - (2 ^ W + 1) = 0 by omega, show i - (2 ^ W + 1) = 0 by omega]
    have hstepBr : LSProgram.step M
        ⟨some (.r0Branch inReg' atHead), (decide (j < w.length), b2), p, S, o⟩ =
        ⟨some (.r0Blank inReg' atHead 0), (decide (j < w.length), b2), p, S, o⟩ := by
      simp [LSProgram.step, M, prog, stepAux, hcond]
    have hrB := constLoop_run (M := M) (H := H) (N := blockSize tm)
      (.r0Blank inReg' atHead) (.r0CheckEnd inReg' 0) (blankGateBits tm atHead)
      (fun r => rfl) (decide (j < w.length), b2) p S o hH
    have hOutEq : ((List.range (blockSize tm)).map (blankGateBits tm atHead)).flatten =
        ((cellGates tm ι W w.length 0 i).map emitGateBits).flatten := by
      rw [blankGateBits_eq tm atHead]
      unfold cellGates
      simp only [↓reduceIte, hIn, atHead]
    refine ⟨(decide (j < w.length), b2),
      hr1.trans ((LSReaches.single hstepHB hH hH).trans (hr2.trans
        ((LSReaches.single hstepBr hH hH).trans ?_)))⟩
    rw [hj'Eq, ← hOutEq]
    exact hrB

private theorem phase2_run (w : List Bool) {W H : ℕ}
    (hW : 2 ≤ W) (hn : w.length < 2 ^ W)
    (hHbig : cellBits tm + (W + 2) + (W + 1) ≤ H) (v : St) (o : List Bool) :
    ∃ v' : St, LSReaches (input := w) (prog tm ι d k₀) H
      ⟨some (.r0Head false 0), v, ⟨w.length + 1, by omega⟩,
        mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
          (fixedBits (W + 1) 0) (fixedBits (W + 2) 0) (fixedBits (W + 2) 0), o⟩
      ⟨some (.rpCheckZero 0), v', ⟨w.length + 1, by omega⟩,
        mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
          (fixedBits (W + 1) 1) (fixedBits (W + 2) 0) (fixedBits (W + 2) w.length),
        o ++ (((List.range (2 ^ (W + 2))).flatMap (cellGates tm ι W w.length 0)).map
          emitGateBits).flatten⟩ := by
  let M := prog tm ι d k₀
  let p : Fin (w.length + 2) := ⟨w.length + 1, by omega⟩
  have hSpos : 1 ≤ 2 ^ (W + 2) := Nat.one_le_two_pow
  have hrow : ∀ (rem i : ℕ) (v0 : St) (o0 : List Bool), i + rem = 2 ^ (W + 2) → 0 < rem →
      ∃ v' : St, LSReaches M H
        ⟨some (.r0Head (decide (2 ^ W + 1 < i)) 0), v0, p,
          mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
            (fixedBits (W + 1) 0) (fixedBits (W + 2) i)
            (fixedBits (W + 2) (min (i - (2 ^ W + 1)) w.length)), o0⟩
        ⟨some (.rpCheckZero 0), v', p,
          mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
            (fixedBits (W + 1) 1) (fixedBits (W + 2) 0) (fixedBits (W + 2) w.length),
          o0 ++ ((((List.range (2 ^ (W + 2))).drop i).flatMap (cellGates tm ι W w.length 0)).map
            emitGateBits).flatten⟩ := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ h; omega
    | succ rem ih =>
      intro i v0 o0 hsum _
      have hi : i < 2 ^ (W + 2) := by omega
      obtain ⟨v1, hrCell⟩ := phase2_cell_run tm ι d k₀ w hW hn hi hHbig v0 o0
      let inReg' := decide (2 ^ W + 1 ≤ i)
      let j' := min ((i + 1) - (2 ^ W + 1)) w.length
      let S1 := mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
        (fixedBits (W + 1) 0) (fixedBits (W + 2) i) (fixedBits (W + 2) j')
      have hH1 : ∀ k, (S1 k).length ≤ H :=
        mkStk_bound (by simp [length_fixedBits]; omega) (by simp; omega)
          (by simp [length_fixedBits]; omega) (by simp [length_fixedBits]; omega)
          (by simp [length_fixedBits]; omega)
      let o1 := o0 ++ ((cellGates tm ι W w.length 0 i).map emitGateBits).flatten
      obtain ⟨b2, hrEnd⟩ := checkAll_run (M := M) (H := H) (stk := sI) (by decide) true
        (.r0CheckEnd inReg') (.r0EndBranch inReg') (fun s => by fin_cases s <;> rfl)
        v1 p S1 o1 rfl hH1
      rw [show S1 sI = fixedBits (W + 2) i from rfl, all_true_fixedBits hi] at hrEnd
      have hdrop : (List.range (2 ^ (W + 2))).drop i =
          i :: (List.range (2 ^ (W + 2))).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hi])]; simp
      cases rem with
      | zero =>
        have hiMax : i = 2 ^ (W + 2) - 1 := by omega
        have hj'W : j' = w.length := by
          have : 2 ^ W + 1 + w.length < 2 ^ (W + 2) := by rw [pow_add]; omega
          unfold j'; omega
        have hstepB : LSProgram.step M ⟨some (.r0EndBranch inReg'),
            (decide (i = 2 ^ (W + 2) - 1), b2), p, S1, o1⟩ =
            ⟨some (.r0ResetI 0), (decide (i = 2 ^ (W + 2) - 1), b2), p, S1, o1⟩ := by
          simp [LSProgram.step, M, prog, stepAux, hiMax]
        obtain ⟨b3, hrR⟩ := inc_run (M := M) (H := H) (stk := sI) (by decide) false
          (l1 := .r0ResetI 0) (l2 := .r0ResetI 1) (next := .r0IncT 0) rfl rfl
          (decide (i = 2 ^ (W + 2) - 1), b2) p S1 o1 rfl hH1
          (by simp [S1, mkStk, sI, length_fixedBits]; omega)
        let S2 := mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
          (fixedBits (W + 1) 0) (fixedBits (W + 2) 0) (fixedBits (W + 2) w.length)
        have hS2eq : update S1 sI
            (if false = true then incUnbBits (S1 sI) else incFixBits (S1 sI)) =
            S2 := by
          funext k; fin_cases k <;>
            simp [S2, S1, mkStk, sI, hiMax, fixedBits_max, incFixBits_allTrue, fixedBits_zero, hj'W]
        rw [hS2eq] at hrR
        have hH2 : ∀ k, (S2 k).length ≤ H :=
          mkStk_bound (by simp [length_fixedBits]; omega) (by simp; omega)
            (by simp [length_fixedBits]; omega) (by simp [length_fixedBits]; omega)
            (by simp [length_fixedBits]; omega)
        obtain ⟨b4, hrT⟩ := inc_run (M := M) (H := H) (stk := sT) (by decide) false
          (l1 := .r0IncT 0) (l2 := .r0IncT 1) (next := .rpCheckZero 0) rfl rfl
          (decide (i = 2 ^ (W + 2) - 1), b3) p S2 o1 rfl hH2
          (by simp [S2, mkStk, sT, length_fixedBits]; omega)
        have h1lt : 0 + 1 < 2 ^ (W + 1) := by
          have : 1 ≤ 2 ^ W := Nat.one_le_two_pow; rw [pow_succ']; omega
        have hS3eq : update S2 sT
            (if false = true then incUnbBits (S2 sT) else incFixBits (S2 sT)) =
            mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
              (fixedBits (W + 1) 1) (fixedBits (W + 2) 0) (fixedBits (W + 2) w.length) := by
          funext k; fin_cases k <;> simp [S2, mkStk, sT, incFixBits_fixedBits h1lt]
        rw [hS3eq] at hrT
        have hdropEnd : (List.range (2 ^ (W + 2))).drop (i + 1) = [] := by
          rw [show i + 1 = 2 ^ (W + 2) by omega]; simp
        refine ⟨(decide (i = 2 ^ (W + 2) - 1), b4),
          hrCell.trans (hrEnd.trans ((LSReaches.single hstepB hH1 hH1).trans (hrR.trans ?_)))⟩
        rw [hdrop, hdropEnd]
        simpa [o1] using hrT
      | succ rem' =>
        have hiNotMax : i ≠ 2 ^ (W + 2) - 1 := by omega
        have hiSuccLt : i + 1 < 2 ^ (W + 2) := by omega
        have hstepB : LSProgram.step M ⟨some (.r0EndBranch inReg'),
            (decide (i = 2 ^ (W + 2) - 1), b2), p, S1, o1⟩ =
            ⟨some (.r0IncI inReg' 0), (decide (i = 2 ^ (W + 2) - 1), b2), p, S1, o1⟩ := by
          simp [LSProgram.step, M, prog, stepAux, hiNotMax]
        obtain ⟨b3, hrInc⟩ := inc_run (M := M) (H := H) (stk := sI) (by decide) false
          (l1 := .r0IncI inReg' 0) (l2 := .r0IncI inReg' 1) (next := .r0Head inReg' 0) rfl rfl
          (decide (i = 2 ^ (W + 2) - 1), b2) p S1 o1 rfl hH1
          (by simp [S1, mkStk, sI, length_fixedBits]; omega)
        have hSI' : update S1 sI (if false = true then incUnbBits (S1 sI) else incFixBits (S1 sI)) =
            mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
              (fixedBits (W + 1) 0) (fixedBits (W + 2) (i + 1)) (fixedBits (W + 2) j') := by
          funext k; fin_cases k <;> simp [S1, mkStk, sI, incFixBits_fixedBits hiSuccLt]
        rw [hSI'] at hrInc
        have hinRegNext : inReg' = decide (2 ^ W + 1 < i + 1) := by
          rw [Bool.eq_iff_iff]; simp [inReg']
        rw [hinRegNext] at hrInc
        obtain ⟨v', hrest⟩ := ih (i + 1) (decide (i = 2 ^ (W + 2) - 1), b3) o1 (by omega) (by omega)
        refine ⟨v', (hrCell.trans (hrEnd.trans
          ((LSReaches.single hstepB hH1 hH1).trans hrInc))).trans ?_⟩
        rw [hdrop, List.flatMap_cons, List.map_append, List.flatten_append, ← List.append_assoc]
        exact hrest
  have h0in : decide (2 ^ W + 1 < 0) = false := by simp
  have h0j : min (0 - (2 ^ W + 1)) w.length = 0 := by simp
  obtain ⟨v', hr⟩ := hrow (2 ^ (W + 2)) 0 v o (by omega) hSpos
  rw [h0in, h0j] at hr
  exact ⟨v', by simpa using hr⟩

-- Phase 3: rows `t = 1, ..., 2 ^ W`

private theorem phase3_cell_run (w : List Bool) {W H t i : ℕ}
    (ht1 : 1 ≤ t) (ht2 : t ≤ 2 ^ W) (hi : i < 2 ^ (W + 2))
    (hHbig : cellBits tm + (W + 2) + (W + 1) ≤ H) (v : St) (o : List Bool) :
    ∃ v' : St, LSReaches (input := w) (prog tm ι d k₀) H
      ⟨some (.rpCheckZero 0), v, ⟨w.length + 1, by omega⟩,
        mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
          (fixedBits (W + 1) t) (fixedBits (W + 2) i) (fixedBits (W + 2) w.length), o⟩
      ⟨some (.rpCheckEndI 0), v', ⟨w.length + 1, by omega⟩,
        mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
          (fixedBits (W + 1) t) (fixedBits (W + 2) i) (fixedBits (W + 2) w.length),
        o ++ ((cellGates tm ι W w.length t i).map emitGateBits).flatten⟩ := by
  let M := prog tm ι d k₀
  let p : Fin (w.length + 2) := ⟨w.length + 1, by omega⟩
  let S := mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
    (fixedBits (W + 1) t) (fixedBits (W + 2) i) (fixedBits (W + 2) w.length)
  have hH : ∀ k, (S k).length ≤ H :=
    mkStk_bound (by simp [length_fixedBits]; omega) (by simp; omega)
      (by simp [length_fixedBits]; omega) (by simp [length_fixedBits]; omega)
      (by simp [length_fixedBits]; omega)
  have htNe0 : ¬ (t = 0) := by omega
  obtain ⟨b0, hr0⟩ := checkAll_run (M := M) (H := H) (stk := sI) (by decide) false
    .rpCheckZero .rpZeroBranch (fun s => by fin_cases s <;> rfl) v p S o rfl hH
  rw [show S sI = fixedBits (W + 2) i from rfl, all_false_fixedBits hi] at hr0
  by_cases hi0 : i = 0
  · have hstep0 : LSProgram.step M ⟨some .rpZeroBranch, (decide (i = 0), b0), p, S, o⟩ =
        ⟨some (.rpBlank 0), (decide (i = 0), b0), p, S, o⟩ := by
      simp [LSProgram.step, M, prog, stepAux, hi0]
    have hrB := constLoop_run (M := M) (H := H) (N := blockSize tm)
      .rpBlank (.rpCheckEndI 0) (blankGateBits tm false) (fun r => rfl)
      (decide (i = 0), b0) p S o hH
    refine ⟨(decide (i = 0), b0), hr0.trans ((LSReaches.single hstep0 hH hH).trans ?_)⟩
    have hOutEq : ((List.range (blockSize tm)).map (blankGateBits tm false)).flatten =
        ((cellGates tm ι W w.length t i).map emitGateBits).flatten := by
      rw [blankGateBits_eq tm false]; simp [cellGates, htNe0, hi0]
    rw [← hOutEq]; exact hrB
  · have hstep0 : LSProgram.step M ⟨some .rpZeroBranch, (decide (i = 0), b0), p, S, o⟩ =
        ⟨some (.rpCheckMax 0), (decide (i = 0), b0), p, S, o⟩ := by
      simp [LSProgram.step, M, prog, stepAux, hi0]
    obtain ⟨b1, hr1⟩ := checkAll_run (M := M) (H := H) (stk := sI) (by decide) true
      .rpCheckMax .rpMaxBranch (fun s => by fin_cases s <;> rfl)
      (decide (i = 0), b0) p S o rfl hH
    rw [show S sI = fixedBits (W + 2) i from rfl, all_true_fixedBits hi] at hr1
    by_cases hiMax : i = 2 ^ (W + 2) - 1
    · have hstep1 : LSProgram.step M
          ⟨some .rpMaxBranch, (decide (i = 2 ^ (W + 2) - 1), b1), p, S, o⟩ =
          ⟨some (.rpBlank 0), (decide (i = 2 ^ (W + 2) - 1), b1), p, S, o⟩ := by
        simp [LSProgram.step, M, prog, stepAux, hiMax]
      have hrB := constLoop_run (M := M) (H := H) (N := blockSize tm)
        .rpBlank (.rpCheckEndI 0) (blankGateBits tm false) (fun r => rfl)
        (decide (i = 2 ^ (W + 2) - 1), b1) p S o hH
      refine ⟨(decide (i = 2 ^ (W + 2) - 1), b1),
        hr0.trans ((LSReaches.single hstep0 hH hH).trans (hr1.trans
          ((LSReaches.single hstep1 hH hH).trans ?_)))⟩
      have hOutEq : ((List.range (blockSize tm)).map (blankGateBits tm false)).flatten =
          ((cellGates tm ι W w.length t i).map emitGateBits).flatten := by
        rw [blankGateBits_eq tm false]; simp [cellGates, htNe0, hiMax]
      rw [← hOutEq]; exact hrB
    · -- Interior cell: `0 < i ∧ i < 2 ^ (W + 2) - 1`.
      have hiPos : 0 < i := by omega
      have hiLtMax : i + 1 < 2 ^ (W + 2) := by omega
      have htPred : t - 1 + 1 = t := by omega
      have htLtPow : t - 1 + 1 < 2 ^ (W + 1) := by
        have := Nat.one_le_two_pow (n := W); rw [pow_succ']; omega
      have hiPred : i - 1 + 1 = i := by omega
      have hstep1 : LSProgram.step M
          ⟨some .rpMaxBranch, (decide (i = 2 ^ (W + 2) - 1), b1), p, S, o⟩ =
          ⟨some (.rpTripStart 0), (decide (i = 2 ^ (W + 2) - 1), b1), p, S, o⟩ := by
        simp [LSProgram.step, M, prog, stepAux, hiMax]
      -- Triple loop `idx : Fin (K^3 + 1)`.
      let tripGate (q : Fin (numStates tm) × Fin (numStates tm) × Fin (numStates tm)) :
          ℕ × List ℕ :=
        (3, [gateIdx tm W (t - 1) (i - 1) ((numStates tm) ^ 3 + q.1.val),
             gateIdx tm W (t - 1) i ((numStates tm) ^ 3 + q.2.1.val),
             gateIdx tm W (t - 1) (i + 1) ((numStates tm) ^ 3 + q.2.2.val)])
      have htrip : ∀ (rem : ℕ) (idx : Fin ((numStates tm) ^ 3 + 1)) (vt : St) (ot : List Bool),
          idx.val + rem = (numStates tm) ^ 3 →
          ∃ vt' : St, LSReaches M H ⟨some (.rpTripStart idx), vt, p, S, ot⟩
            ⟨some (.rpWireStart 0), vt', p, S,
              ot ++ (((allTriples tm).drop idx.val).map
                (fun q => emitGateBits (tripGate q))).flatten⟩ := by
        intro rem
        induction rem with
        | zero =>
          intro idx vt ot hidx
          have hEq : idx.val = (numStates tm) ^ 3 := by omega
          have hdrop : (allTriples tm).drop idx.val = [] := by
            rw [List.drop_eq_nil_iff, length_allTriples]; omega
          rw [hdrop]
          refine ⟨vt, LSReaches.single ?_ hH hH⟩
          simp [LSProgram.step, M, prog, hEq, stepAux]
        | succ rem ih =>
          intro idx vt ot hidx
          have hlt : idx.val < (numStates tm) ^ 3 := by omega
          let idxF : Fin ((numStates tm) ^ 3) := ⟨idx.val, hlt⟩
          let q := (allTriples tm)[idx.val]'(by rw [length_allTriples]; exact hlt)
          have hdrop : (allTriples tm).drop idx.val = q :: (allTriples tm).drop (idx.val + 1) := by
            rw [List.drop_eq_getElem_cons (by rw [length_allTriples]; exact hlt)]
          have hstepS : LSProgram.step M ⟨some (.rpTripStart idx), vt, p, S, ot⟩ =
              ⟨some (.rpTripDecT idxF 0), vt, p, S, ot ++ emitRefBits 3⟩ := by
            simp [LSProgram.step, M, prog, hlt, idxF, stepAux_emitList, stepAux]
          -- `decFix sT` (`t → t - 1`)
          let S_tm1 := mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
            (fixedBits (W + 1) (t - 1)) (fixedBits (W + 2) i) (fixedBits (W + 2) w.length)
          have hH_tm1 : ∀ k, (S_tm1 k).length ≤ H :=
            mkStk_bound (by simp [length_fixedBits]; omega) (by simp; omega)
              (by simp [length_fixedBits]; omega) (by simp [length_fixedBits]; omega)
              (by simp [length_fixedBits]; omega)
          obtain ⟨bt1, hdt⟩ := decFix_run (M := M) (H := H) (stk := sT) (by decide)
            (l1 := .rpTripDecT idxF 0) (l2 := .rpTripDecT idxF 1) (next := .rpTripDecI idxF 0)
            rfl rfl vt p S (ot ++ emitRefBits 3) rfl hH
          have hdecT : decFixBits (fixedBits (W + 1) t) = fixedBits (W + 1) (t - 1) := by
            conv_lhs => rw [← htPred]
            exact decFixBits_fixedBits htLtPow
          have hS_tm1 : update S sT (decFixBits (S sT)) = S_tm1 := by
            funext k; fin_cases k <;> simp [S_tm1, S, mkStk, sT, hdecT]
          rw [hS_tm1] at hdt
          -- `decFix sI` (`i → i - 1`)
          let S_im1 := mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
            (fixedBits (W + 1) (t - 1)) (fixedBits (W + 2) (i - 1)) (fixedBits (W + 2) w.length)
          have hH_im1 : ∀ k, (S_im1 k).length ≤ H :=
            mkStk_bound (by simp [length_fixedBits]; omega) (by simp; omega)
              (by simp [length_fixedBits]; omega) (by simp [length_fixedBits]; omega)
              (by simp [length_fixedBits]; omega)
          obtain ⟨bt2, hdi⟩ := decFix_run (M := M) (H := H) (stk := sI) (by decide)
            (l1 := .rpTripDecI idxF 0) (l2 := .rpTripDecI idxF 1) (next := .rpTripEmitL idxF 0)
            rfl rfl (vt.1, bt1) p S_tm1 (ot ++ emitRefBits 3) rfl hH_tm1
          have hdecI : decFixBits (fixedBits (W + 2) i) = fixedBits (W + 2) (i - 1) := by
            conv_lhs => rw [← hiPred]
            exact decFixBits_fixedBits (by omega : i - 1 + 1 < 2 ^ (W + 2))
          have hS_im1 : update S_tm1 sI (decFixBits (S_tm1 sI)) = S_im1 := by
            funext k; fin_cases k <;> simp [S_im1, S_tm1, mkStk, sI, hdecI]
          rw [hS_im1] at hdi
          -- `emitIdx L`
          have hq1 : (numStates tm) ^ 3 + q.1.val < blockSize tm := by
            have := lt_blockSize tm; have := q.1.isLt; omega
          have hq2 : (numStates tm) ^ 3 + q.2.1.val < blockSize tm := by
            have := lt_blockSize tm; have := q.2.1.isLt; omega
          have hq3 : (numStates tm) ^ 3 + q.2.2.val < blockSize tm := by
            have := lt_blockSize tm; have := q.2.2.isLt; omega
          obtain ⟨bt3, heL⟩ := emitIdx_run tm (M := M) (H := H)
            (by omega : t - 1 ≤ 2 ^ W) (by omega : i - 1 < 2 ^ (W + 2)) hq1
            (.rpTripEmitL idxF) (.rpTripIncI1 idxF 0) (fun s => by fin_cases s <;> rfl)
            (vt.1, bt2) p S_im1 (ot ++ emitRefBits 3) rfl rfl rfl rfl hH_im1 hHbig
          -- `incFix sI` (`i - 1 → i`)
          obtain ⟨bt4, hi1⟩ := inc_run (M := M) (H := H) (stk := sI) (by decide) false
            (l1 := .rpTripIncI1 idxF 0) (l2 := .rpTripIncI1 idxF 1) (next := .rpTripEmitM idxF 0)
            rfl rfl (vt.1, bt3) p S_im1 _ rfl hH_im1
            (by simp [S_im1, mkStk, sI, length_fixedBits]; omega)
          have hS_i0 : update S_im1 sI
              (if false = true then incUnbBits (S_im1 sI) else incFixBits (S_im1 sI)) =
              S_tm1 := by
            funext k; fin_cases k <;>
              simp [S_tm1, S_im1, mkStk, sI,
                incFixBits_fixedBits (by omega : i - 1 + 1 < 2 ^ (W + 2)), hiPred]
          rw [hS_i0] at hi1
          -- `emitIdx M`
          obtain ⟨bt5, heM⟩ := emitIdx_run tm (M := M) (H := H)
            (by omega : t - 1 ≤ 2 ^ W) hi hq2
            (.rpTripEmitM idxF) (.rpTripIncI2 idxF 0) (fun s => by fin_cases s <;> rfl)
            (vt.1, bt4) p S_tm1 _ rfl rfl rfl rfl hH_tm1 hHbig
          -- `incFix sI` (`i → i + 1`)
          let S_ip1 := mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
            (fixedBits (W + 1) (t - 1)) (fixedBits (W + 2) (i + 1)) (fixedBits (W + 2) w.length)
          have hH_ip1 : ∀ k, (S_ip1 k).length ≤ H :=
            mkStk_bound (by simp [length_fixedBits]; omega) (by simp; omega)
              (by simp [length_fixedBits]; omega) (by simp [length_fixedBits]; omega)
              (by simp [length_fixedBits]; omega)
          obtain ⟨bt6, hi2⟩ := inc_run (M := M) (H := H) (stk := sI) (by decide) false
            (l1 := .rpTripIncI2 idxF 0) (l2 := .rpTripIncI2 idxF 1) (next := .rpTripEmitR idxF 0)
            rfl rfl (vt.1, bt5) p S_tm1 _ rfl hH_tm1
            (by simp [S_tm1, mkStk, sI, length_fixedBits]; omega)
          have hS_ip1 : update S_tm1 sI
              (if false = true then incUnbBits (S_tm1 sI) else incFixBits (S_tm1 sI)) =
              S_ip1 := by
            funext k; fin_cases k <;> simp [S_ip1, S_tm1, mkStk, sI, incFixBits_fixedBits hiLtMax]
          rw [hS_ip1] at hi2
          -- `emitIdx R`
          obtain ⟨bt7, heR⟩ := emitIdx_run tm (M := M) (H := H)
            (by omega : t - 1 ≤ 2 ^ W) hiLtMax hq3
            (.rpTripEmitR idxF) (.rpTripDecI2 idxF 0) (fun s => by fin_cases s <;> rfl)
            (vt.1, bt6) p S_ip1 _ rfl rfl rfl rfl hH_ip1 hHbig
          -- `decFix sI` (`i + 1 → i`)
          obtain ⟨bt8, hdi2⟩ := decFix_run (M := M) (H := H) (stk := sI) (by decide)
            (l1 := .rpTripDecI2 idxF 0) (l2 := .rpTripDecI2 idxF 1) (next := .rpTripIncT idxF 0)
            rfl rfl (vt.1, bt7) p S_ip1 _ rfl hH_ip1
          have hS_backI : update S_ip1 sI (decFixBits (S_ip1 sI)) = S_tm1 := by
            funext k; fin_cases k <;> simp [S_tm1, S_ip1, mkStk, sI, decFixBits_fixedBits hiLtMax]
          rw [hS_backI] at hdi2
          -- `incFix sT` (`t - 1 → t`)
          obtain ⟨bt9, hit⟩ := inc_run (M := M) (H := H) (stk := sT) (by decide) false
            (l1 := .rpTripIncT idxF 0) (l2 := .rpTripIncT idxF 1) (next := .rpTripEnd idxF)
            rfl rfl (vt.1, bt8) p S_tm1 _ rfl hH_tm1
            (by simp [S_tm1, mkStk, sT, length_fixedBits]; omega)
          have hS_backT : update S_tm1 sT
              (if false = true then incUnbBits (S_tm1 sT) else incFixBits (S_tm1 sT)) =
              S := by
            funext k; fin_cases k <;>
              simp [S, S_tm1, mkStk, sT, incFixBits_fixedBits htLtPow, htPred]
          rw [hS_backT] at hit
          -- `rpTripEnd`: emit `[true, false]`
          have hgateEq : ot ++ emitRefBits 3 ++
              emitRefBits (gateIdx tm W (t - 1) (i - 1) ((numStates tm) ^ 3 + q.1.val)) ++
              emitRefBits (gateIdx tm W (t - 1) i ((numStates tm) ^ 3 + q.2.1.val)) ++
              emitRefBits (gateIdx tm W (t - 1) (i + 1) ((numStates tm) ^ 3 + q.2.2.val)) ++
              [true, false] = ot ++ emitGateBits (tripGate q) := by
            simp [tripGate, emitGateBits_eq, List.append_assoc]
          have hstepE : LSProgram.step M ⟨some (.rpTripEnd idxF), (vt.1, bt9), p, S,
              ot ++ emitRefBits 3 ++
                emitRefBits (gateIdx tm W (t - 1) (i - 1) ((numStates tm) ^ 3 + q.1.val)) ++
                emitRefBits (gateIdx tm W (t - 1) i ((numStates tm) ^ 3 + q.2.1.val)) ++
                emitRefBits (gateIdx tm W (t - 1) (i + 1) ((numStates tm) ^ 3 + q.2.2.val))⟩ =
              ⟨some (.rpTripStart ⟨idx.val + 1, by omega⟩), (vt.1, bt9), p, S,
                ot ++ emitGateBits (tripGate q)⟩ := by
            simp only [LSProgram.step, M, prog, stepAux_emitList, stepAux, idxF, hgateEq]
          obtain ⟨vt', hrest⟩ := ih ⟨idx.val + 1, by omega⟩ (vt.1, bt9)
            (ot ++ emitGateBits (tripGate q)) (by simp; omega)
          refine ⟨vt', (((LSReaches.single hstepS hH hH).trans (hdt.trans (hdi.trans
            (heL.trans (hi1.trans (heM.trans (hi2.trans (heR.trans (hdi2.trans
              (hit.trans (LSReaches.single hstepE hH hH)))))))))))).trans ?_⟩
          convert hrest using 2
          rw [hdrop, List.map_cons, List.flatten_cons, List.append_assoc]
      obtain ⟨vt', hrTrip⟩ := htrip ((numStates tm) ^ 3) 0 (decide (i = 2 ^ (W + 2) - 1), b1) o
        (by simp)
      -- Wire loop `c : Fin (numStates tm + 1)`.
      let wireGate (c : Fin (numStates tm)) : ℕ × List ℕ :=
        (4, (matchingOffsets tm c).map (gateIdx tm W t i))
      have hwireRef : ∀ (c : Fin (numStates tm)) (rem : ℕ) (m : Fin ((numStates tm) ^ 3 + 1))
          (vw : St) (ow : List Bool),
          m.val + rem = (matchingOffsets tm c).length →
          ∃ vw' : St, LSReaches M H ⟨some (.rpWireRef c m), vw, p, S, ow⟩
            ⟨some (.rpWireStart ⟨c.val + 1, by omega⟩), vw', p, S,
              ow ++ ((((matchingOffsets tm c).drop m.val).map (fun r =>
                emitRefBits (gateIdx tm W t i r))).flatten) ++ [true, false]⟩ := by
        intro c rem
        induction rem with
        | zero =>
          intro m vw ow hm
          have hmEq : m.val = (matchingOffsets tm c).length := by omega
          have hdrop : (matchingOffsets tm c).drop m.val = [] := by
            rw [List.drop_eq_nil_iff]; omega
          rw [hdrop]
          refine ⟨vw, LSReaches.single ?_ hH hH⟩
          simp [LSProgram.step, M, prog, hmEq, stepAux_emitList, stepAux]
        | succ rem ih =>
          intro m vw ow hm
          have hlt : m.val < (matchingOffsets tm c).length := by omega
          have hmltK3 : m.val < (numStates tm) ^ 3 := by
            have : (matchingOffsets tm c).length ≤ (numStates tm) ^ 3 := by
              unfold matchingOffsets; rw [List.length_map]
              exact (List.length_filter_le _ _).trans_eq (length_allTriples tm)
            omega
          let mF : Fin ((numStates tm) ^ 3) := ⟨m.val, hmltK3⟩
          have hstepR : LSProgram.step M ⟨some (.rpWireRef c m), vw, p, S, ow⟩ =
              ⟨some (.rpWireEmit c mF 0), vw, p, S, ow⟩ := by
            simp [LSProgram.step, M, prog, hlt, stepAux, mF]
          let oVal := (matchingOffsets tm c).getD m.val 0
          have hoValEq : oVal = (matchingOffsets tm c)[m.val]'hlt := by
            simp [oVal, List.getD_eq_getElem?_getD, hlt]
          have hoValLt : oVal < blockSize tm := by
            rw [hoValEq]
            have hmem : (matchingOffsets tm c)[m.val]'hlt ∈ matchingOffsets tm c :=
              List.getElem_mem hlt
            unfold matchingOffsets at hmem
            obtain ⟨q, _, hq⟩ := List.mem_map.mp hmem
            change (List.map _ _)[m.val]'_ < blockSize tm
            rw [← hq]
            have h1 := tripleIdx_lt tm q.1 q.2.1 q.2.2
            have h2 := lt_blockSize tm
            omega
          obtain ⟨bw, hrEm⟩ := emitIdx_run tm (M := M) (H := H) ht2 hi hoValLt
            (.rpWireEmit c mF) (.rpWireRef c ⟨m.val + 1, by omega⟩)
            (fun s => by fin_cases s <;> rfl) vw p S ow rfl rfl rfl rfl hH hHbig
          obtain ⟨vw', hrest⟩ := ih ⟨m.val + 1, by omega⟩ (vw.1, bw)
            (ow ++ emitRefBits (gateIdx tm W t i oVal)) (by simp; omega)
          have hdrop : (matchingOffsets tm c).drop m.val =
              oVal :: (matchingOffsets tm c).drop (m.val + 1) := by
            rw [hoValEq, List.drop_eq_getElem_cons hlt]
          refine ⟨vw', ((LSReaches.single hstepR hH hH).trans hrEm).trans ?_⟩
          rw [hdrop, List.map_cons, List.flatten_cons, ← List.append_assoc]
          exact hrest
      have hwire : ∀ (rem : ℕ) (c : Fin (numStates tm + 1)) (vw : St) (ow : List Bool),
          c.val + rem = numStates tm →
          ∃ vw' : St, LSReaches M H ⟨some (.rpWireStart c), vw, p, S, ow⟩
            ⟨some (.rpEndPad 0), vw', p, S,
              ow ++ (((List.finRange (numStates tm)).drop c.val).map
                (fun x => emitGateBits (wireGate x))).flatten⟩ := by
        intro rem
        induction rem with
        | zero =>
          intro c vw ow hc
          have hcN : c.val = numStates tm := by omega
          have hdrop : (List.finRange (numStates tm)).drop c.val = [] := by rw [hcN]; simp
          rw [hdrop]
          refine ⟨vw, LSReaches.single ?_ hH hH⟩
          simp [LSProgram.step, M, prog, hcN, stepAux]
        | succ rem ih =>
          intro c vw ow hc
          have hlt : c.val < numStates tm := by omega
          let cf : Fin (numStates tm) := ⟨c.val, hlt⟩
          have hstep0 : LSProgram.step M ⟨some (.rpWireStart c), vw, p, S, ow⟩ =
              ⟨some (.rpWireRef cf 0), vw, p, S, ow ++ emitRefBits 4⟩ := by
            simp [LSProgram.step, M, prog, hlt, stepAux_emitList, stepAux, cf]
          obtain ⟨vw1, hrRef⟩ := hwireRef cf (matchingOffsets tm cf).length 0 vw
            (ow ++ emitRefBits 4) (by simp)
          have hgateEq : ow ++ emitRefBits 4 ++
              ((((matchingOffsets tm cf).drop (0 : Fin ((numStates tm) ^ 3 + 1)).val).map
                fun r => emitRefBits (gateIdx tm W t i r)).flatten) ++ [true, false] =
              ow ++ emitGateBits (wireGate cf) := by
            simp [wireGate, emitGateBits_eq, List.map_map, Function.comp_def, List.append_assoc]
          rw [hgateEq] at hrRef
          obtain ⟨vw', hrest⟩ := ih ⟨c.val + 1, by omega⟩ vw1 (ow ++ emitGateBits (wireGate cf))
            (by simp; omega)
          have hdrop : (List.finRange (numStates tm)).drop c.val =
              cf :: (List.finRange (numStates tm)).drop (c.val + 1) := by
            rw [List.drop_eq_getElem_cons (by simp [hlt])]; simp [cf]
          refine ⟨vw', ((LSReaches.single hstep0 hH hH).trans hrRef).trans ?_⟩
          convert hrest using 2
          rw [hdrop, List.map_cons, List.flatten_cons, List.append_assoc]
      let oTrip := o ++ (((allTriples tm).drop (0 : Fin ((numStates tm) ^ 3 + 1)).val).map
        (fun q => emitGateBits (tripGate q))).flatten
      obtain ⟨vw', hrWire⟩ := hwire (numStates tm) 0 vt' oTrip (by simp)
      let oWire := oTrip ++
        (((List.finRange (numStates tm)).drop (0 : Fin (numStates tm + 1)).val).map
        (fun x => emitGateBits (wireGate x))).flatten
      -- End pad.
      have hrPad := constLoop_run (M := M) (H := H)
        (N := blockSize tm - ((numStates tm) ^ 3 + numStates tm))
        .rpEndPad (.rpCheckEndI 0) (fun _ => gateFalseBits) (fun r => rfl) vw' p S oWire hH
      have hOutEq : oWire ++
          ((List.range (blockSize tm - ((numStates tm) ^ 3 + numStates tm))).map
            fun _ => gateFalseBits).flatten =
          o ++ ((cellGates tm ι W w.length t i).map emitGateBits).flatten := by
        have hrepFlat : ((List.range (blockSize tm - ((numStates tm) ^ 3 + numStates tm))).map
            fun _ => gateFalseBits).flatten =
            ((List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm)) (1, [0])).map
              emitGateBits).flatten := by
          congr 1; refine List.ext_getElem (by simp) fun r hr _ => by simp [gateFalseBits]
        rw [hrepFlat]
        simp only [oWire, oTrip, Fin.val_zero, List.drop_zero, cellGates, htNe0, ↓reduceIte, hiPos,
          show i < 2 ^ (W + 2) - 1 by omega, and_self, List.map_append, List.flatten_append,
          List.append_assoc, List.map_map, Function.comp_def, tripGate, wireGate, wireIdx]
      refine ⟨vw', hr0.trans ((LSReaches.single hstep0 hH hH).trans
        (hr1.trans ((LSReaches.single hstep1 hH hH).trans (hrTrip.trans (hrWire.trans ?_)))))⟩
      convert hrPad using 2
      exact hOutEq.symm

private theorem phase3_run (w : List Bool) {W H : ℕ}
    (hW : 2 ≤ W) (hHbig : cellBits tm + (W + 2) + (W + 1) ≤ H) (v : St) (o : List Bool) :
    ∃ v' : St, LSReaches (input := w) (prog tm ι d k₀) H
      ⟨some (.rpCheckZero 0), v, ⟨w.length + 1, by omega⟩,
        mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
          (fixedBits (W + 1) 1) (fixedBits (W + 2) 0) (fixedBits (W + 2) w.length), o⟩
      ⟨some .finStart, v', ⟨w.length + 1, by omega⟩,
        mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
          (fixedBits (W + 1) (2 ^ W)) (fixedBits (W + 2) 0) (fixedBits (W + 2) w.length),
        o ++ ((((List.range (2 ^ W + 1)).drop 1).flatMap fun t =>
          (List.range (2 ^ (W + 2))).flatMap (cellGates tm ι W w.length t)).map
            emitGateBits).flatten⟩ := by
  let M := prog tm ι d k₀
  let p : Fin (w.length + 2) := ⟨w.length + 1, by omega⟩
  have hSpos : 1 ≤ 2 ^ (W + 2) := Nat.one_le_two_pow
  -- Inner loop: complete row `t` from column `i` to `2 ^ (W + 2) - 1`, resetting `sI` to `0`.
  have hrow : ∀ (t : ℕ) (ht1 : 1 ≤ t) (ht2 : t ≤ 2 ^ W) (rem i : ℕ) (v0 : St) (o0 : List Bool),
      i + rem = 2 ^ (W + 2) → 0 < rem →
      ∃ v' : St, LSReaches M H
        ⟨some (.rpCheckZero 0), v0, p,
          mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
            (fixedBits (W + 1) t) (fixedBits (W + 2) i) (fixedBits (W + 2) w.length), o0⟩
        ⟨some (.rpCheckEndT 0), v', p,
          mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
            (fixedBits (W + 1) t) (fixedBits (W + 2) 0) (fixedBits (W + 2) w.length),
          o0 ++ ((((List.range (2 ^ (W + 2))).drop i).flatMap (cellGates tm ι W w.length t)).map
            emitGateBits).flatten⟩ := by
    intro t ht1 ht2 rem
    induction rem with
    | zero => intro _ _ _ _ h; omega
    | succ rem ih =>
      intro i v0 o0 hsum _
      have hi : i < 2 ^ (W + 2) := by omega
      obtain ⟨v1, hrCell⟩ := phase3_cell_run tm ι d k₀ w ht1 ht2 hi hHbig v0 o0
      let S1 := mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
        (fixedBits (W + 1) t) (fixedBits (W + 2) i) (fixedBits (W + 2) w.length)
      have hH1 : ∀ k, (S1 k).length ≤ H :=
        mkStk_bound (by simp [length_fixedBits]; omega) (by simp; omega)
          (by simp [length_fixedBits]; omega) (by simp [length_fixedBits]; omega)
          (by simp [length_fixedBits]; omega)
      let o1 := o0 ++ ((cellGates tm ι W w.length t i).map emitGateBits).flatten
      obtain ⟨b2, hrEnd⟩ := checkAll_run (M := M) (H := H) (stk := sI) (by decide) true
        .rpCheckEndI .rpEndIBranch (fun s => by fin_cases s <;> rfl) v1 p S1 o1 rfl hH1
      rw [show S1 sI = fixedBits (W + 2) i from rfl, all_true_fixedBits hi] at hrEnd
      have hdrop : (List.range (2 ^ (W + 2))).drop i =
          i :: (List.range (2 ^ (W + 2))).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hi])]; simp
      cases rem with
      | zero =>
        have hiMax : i = 2 ^ (W + 2) - 1 := by omega
        have hstepB : LSProgram.step M ⟨some .rpEndIBranch,
            (decide (i = 2 ^ (W + 2) - 1), b2), p, S1, o1⟩ =
            ⟨some (.rpResetI 0), (decide (i = 2 ^ (W + 2) - 1), b2), p, S1, o1⟩ := by
          simp [LSProgram.step, M, prog, stepAux, hiMax]
        obtain ⟨b3, hrR⟩ := inc_run (M := M) (H := H) (stk := sI) (by decide) false
          (l1 := .rpResetI 0) (l2 := .rpResetI 1) (next := .rpCheckEndT 0) rfl rfl
          (decide (i = 2 ^ (W + 2) - 1), b2) p S1 o1 rfl hH1
          (by simp [S1, mkStk, sI, length_fixedBits]; omega)
        have hS2 : update S1 sI (if false = true then incUnbBits (S1 sI) else incFixBits (S1 sI)) =
            mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
              (fixedBits (W + 1) t) (fixedBits (W + 2) 0) (fixedBits (W + 2) w.length) := by
          funext k; fin_cases k <;>
            simp [S1, mkStk, sI, hiMax, fixedBits_max, incFixBits_allTrue, fixedBits_zero]
        rw [hS2] at hrR
        have hdropEnd : (List.range (2 ^ (W + 2))).drop (i + 1) = [] := by
          rw [show i + 1 = 2 ^ (W + 2) by omega]; simp
        refine ⟨(decide (i = 2 ^ (W + 2) - 1), b3),
          hrCell.trans (hrEnd.trans ((LSReaches.single hstepB hH1 hH1).trans ?_))⟩
        rw [hdrop, hdropEnd]
        simpa [o1] using hrR
      | succ rem' =>
        have hiNotMax : i ≠ 2 ^ (W + 2) - 1 := by omega
        have hiSuccLt : i + 1 < 2 ^ (W + 2) := by omega
        have hstepB : LSProgram.step M ⟨some .rpEndIBranch,
            (decide (i = 2 ^ (W + 2) - 1), b2), p, S1, o1⟩ =
            ⟨some (.rpIncI 0), (decide (i = 2 ^ (W + 2) - 1), b2), p, S1, o1⟩ := by
          simp [LSProgram.step, M, prog, stepAux, hiNotMax]
        obtain ⟨b3, hrInc⟩ := inc_run (M := M) (H := H) (stk := sI) (by decide) false
          (l1 := .rpIncI 0) (l2 := .rpIncI 1) (next := .rpCheckZero 0) rfl rfl
          (decide (i = 2 ^ (W + 2) - 1), b2) p S1 o1 rfl hH1
          (by simp [S1, mkStk, sI, length_fixedBits]; omega)
        have hSI' : update S1 sI (if false = true then incUnbBits (S1 sI) else incFixBits (S1 sI)) =
            mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
              (fixedBits (W + 1) t) (fixedBits (W + 2) (i + 1)) (fixedBits (W + 2) w.length) := by
          funext k; fin_cases k <;> simp [S1, mkStk, sI, incFixBits_fixedBits hiSuccLt]
        rw [hSI'] at hrInc
        obtain ⟨v', hrest⟩ := ih (i + 1) (decide (i = 2 ^ (W + 2) - 1), b3) o1 (by omega) (by omega)
        refine ⟨v', (hrCell.trans (hrEnd.trans
          ((LSReaches.single hstepB hH1 hH1).trans hrInc))).trans ?_⟩
        rw [hdrop, List.flatMap_cons, List.map_append, List.flatten_append, ← List.append_assoc]
        exact hrest
  -- Outer loop over rows `t = 1, ..., 2 ^ W`.
  have hrows : ∀ (rem t : ℕ) (v0 : St) (o0 : List Bool),
      1 ≤ t → t + rem = 2 ^ W + 1 → 0 < rem →
      ∃ v' : St, LSReaches M H
        ⟨some (.rpCheckZero 0), v0, p,
          mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
            (fixedBits (W + 1) t) (fixedBits (W + 2) 0) (fixedBits (W + 2) w.length), o0⟩
        ⟨some .finStart, v', p,
          mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
            (fixedBits (W + 1) (2 ^ W)) (fixedBits (W + 2) 0) (fixedBits (W + 2) w.length),
          o0 ++ ((((List.range (2 ^ W + 1)).drop t).flatMap fun r =>
            (List.range (2 ^ (W + 2))).flatMap (cellGates tm ι W w.length r)).map
              emitGateBits).flatten⟩ := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ _ h; omega
    | succ rem ih =>
      intro t v0 o0 ht1 hsum _
      have ht2 : t ≤ 2 ^ W := by omega
      obtain ⟨v1, hrRow⟩ := hrow t ht1 ht2 (2 ^ (W + 2)) 0 v0 o0 (by omega) hSpos
      simp only [List.drop_zero] at hrRow
      let S1 := mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
        (fixedBits (W + 1) t) (fixedBits (W + 2) 0) (fixedBits (W + 2) w.length)
      have hH1 : ∀ k, (S1 k).length ≤ H :=
        mkStk_bound (by simp [length_fixedBits]; omega) (by simp; omega)
          (by simp [length_fixedBits]; omega) (by simp [length_fixedBits]; omega)
          (by simp [length_fixedBits]; omega)
      let o1 := o0 ++ (((List.range (2 ^ (W + 2))).flatMap (cellGates tm ι W w.length t)).map
        emitGateBits).flatten
      obtain ⟨b2, hrMsb⟩ := checkMsb_run (M := M) (H := H) (stk := sT) (by decide)
        .rpCheckEndT .rpEndTBranch (fun s => by fin_cases s <;> rfl) v1 p S1 o1 rfl hH1
      rw [show S1 sT = fixedBits (W + 1) t from rfl, msb_fixedBits_pow ht2] at hrMsb
      have hdrop : (List.range (2 ^ W + 1)).drop t =
          t :: (List.range (2 ^ W + 1)).drop (t + 1) := by
        rw [List.drop_eq_getElem_cons (by simp; omega)]; simp
      cases rem with
      | zero =>
        have htMax : t = 2 ^ W := by omega
        have hstepB : LSProgram.step M ⟨some .rpEndTBranch,
            (decide (t = 2 ^ W), b2), p, S1, o1⟩ =
            ⟨some .finStart, (decide (t = 2 ^ W), b2), p, S1, o1⟩ := by
          simp [LSProgram.step, M, prog, stepAux, htMax]
        have hdropEnd : (List.range (2 ^ W + 1)).drop (t + 1) = [] := by
          rw [show t + 1 = 2 ^ W + 1 by omega]; simp
        refine ⟨(decide (t = 2 ^ W), b2), hrRow.trans (hrMsb.trans ?_)⟩
        convert LSReaches.single hstepB hH1 hH1 using 2
        · simp [S1, htMax]
        · rw [hdrop, hdropEnd]; simp [o1]
      | succ rem' =>
        have htNotMax : t ≠ 2 ^ W := by omega
        have htSuccLt : t + 1 < 2 ^ (W + 1) := by rw [pow_succ']; omega
        have hstepB : LSProgram.step M ⟨some .rpEndTBranch,
            (decide (t = 2 ^ W), b2), p, S1, o1⟩ =
            ⟨some (.rpIncT 0), (decide (t = 2 ^ W), b2), p, S1, o1⟩ := by
          simp [LSProgram.step, M, prog, stepAux, htNotMax]
        obtain ⟨b3, hrIncT⟩ := inc_run (M := M) (H := H) (stk := sT) (by decide) false
          (l1 := .rpIncT 0) (l2 := .rpIncT 1) (next := .rpCheckZero 0) rfl rfl
          (decide (t = 2 ^ W), b2) p S1 o1 rfl hH1
          (by simp [S1, mkStk, sT, length_fixedBits]; omega)
        have hST' : update S1 sT (if false = true then incUnbBits (S1 sT) else incFixBits (S1 sT)) =
            mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
              (fixedBits (W + 1) (t + 1)) (fixedBits (W + 2) 0) (fixedBits (W + 2) w.length) := by
          funext k; fin_cases k <;> simp [S1, mkStk, sT, incFixBits_fixedBits htSuccLt]
        rw [hST'] at hrIncT
        obtain ⟨v', hrest⟩ :=
          ih (t + 1) (decide (t = 2 ^ W), b3) o1 (by omega) (by omega) (by omega)
        refine ⟨v', (hrRow.trans (hrMsb.trans
          ((LSReaches.single hstepB hH1 hH1).trans hrIncT))).trans ?_⟩
        convert hrest using 2
        rw [hdrop, List.flatMap_cons, List.map_append, List.flatten_append, List.append_assoc]
  have h2Wpos : 0 < 2 ^ W := Nat.two_pow_pos W
  exact hrows (2 ^ W) 1 v o (by omega) (by omega) h2Wpos

-- Phase 4: final gate, circuit terminator, rewind and emit `bitEncode w`

private theorem phase4_run (w : List Bool) {W H : ℕ}
    (hHbig : cellBits tm + (W + 2) + (W + 1) ≤ H) (v : St) (o : List Bool) :
    ∃ dCfg : LSCfg 8 (ELab tm) St w,
      LSReaches (prog tm ι d k₀) H
        ⟨some .finStart, v, ⟨w.length + 1, by omega⟩,
          mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
            (fixedBits (W + 1) (2 ^ W)) (fixedBits (W + 2) 0) (fixedBits (W + 2) w.length), o⟩
        dCfg ∧
      dCfg.l = none ∧
      dCfg.out = o ++ emitGateBits (finalGate tm ι W) ++ [false] ++
        w.flatMap (fun b => [true, b, false]) := by
  let M := prog tm ι d k₀
  let p : Fin (w.length + 2) := ⟨w.length + 1, by omega⟩
  let S0 := mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
    (fixedBits (W + 1) (2 ^ W)) (fixedBits (W + 2) 0) (fixedBits (W + 2) w.length)
  have hH0 : ∀ k, (S0 k).length ≤ H :=
    mkStk_bound (by simp [length_fixedBits]; omega) (by simp; omega)
      (by simp [length_fixedBits]; omega) (by simp [length_fixedBits]; omega)
      (by simp [length_fixedBits]; omega)
  have hstepStart : LSProgram.step M ⟨some .finStart, v, p, S0, o⟩ =
      ⟨some (.finEmit 0), v, p, S0, o ++ emitRefBits 4⟩ := by
    simp [LSProgram.step, M, prog, stepAux_emitList, stepAux]
  -- Loop `i = 0, ..., 2 ^ (W + 2) - 1` emitting each accepting wire index.
  have haccLt : (numStates tm) ^ 3 + (cAcceptCell tm ι).val < blockSize tm := by
    have := lt_blockSize tm; have := (cAcceptCell tm ι).isLt; omega
  have hfinLoop : ∀ (rem i : ℕ) (v0 : St) (o0 : List Bool), i + rem = 2 ^ (W + 2) → 0 < rem →
      ∃ v' : St, LSReaches M H
        ⟨some (.finEmit 0), v0, p,
          mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
            (fixedBits (W + 1) (2 ^ W)) (fixedBits (W + 2) i) (fixedBits (W + 2) w.length), o0⟩
        ⟨some .finEnd, v', p,
          mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
            (fixedBits (W + 1) (2 ^ W)) (fixedBits (W + 2) (2 ^ (W + 2) - 1))
            (fixedBits (W + 2) w.length),
          o0 ++ (((List.range (2 ^ (W + 2))).drop i).map fun col =>
            emitRefBits (gateIdx tm W (2 ^ W) col
              ((numStates tm) ^ 3 + (cAcceptCell tm ι).val))).flatten⟩ := by
    intro rem
    induction rem with
    | zero => intro _ _ _ _ h; omega
    | succ rem ih =>
      intro i v0 o0 hsum _
      have hi : i < 2 ^ (W + 2) := by omega
      let Si := mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
        (fixedBits (W + 1) (2 ^ W)) (fixedBits (W + 2) i) (fixedBits (W + 2) w.length)
      have hHi : ∀ k, (Si k).length ≤ H :=
        mkStk_bound (by simp [length_fixedBits]; omega) (by simp; omega)
          (by simp [length_fixedBits]; omega) (by simp [length_fixedBits]; omega)
          (by simp [length_fixedBits]; omega)
      obtain ⟨b1, hrEm⟩ := emitIdx_run tm (M := M) (H := H) (le_refl (2 ^ W)) hi haccLt
        .finEmit (.finCheckI 0) (fun s => by fin_cases s <;> rfl)
        v0 p Si o0 rfl rfl rfl rfl hHi hHbig
      let o1 := o0 ++
        emitRefBits (gateIdx tm W (2 ^ W) i ((numStates tm) ^ 3 + (cAcceptCell tm ι).val))
      obtain ⟨b2, hrCh⟩ := checkAll_run (M := M) (H := H) (stk := sI) (by decide) true
        .finCheckI .finEndBranch (fun s => by fin_cases s <;> rfl) (v0.1, b1) p Si o1 rfl hHi
      rw [show Si sI = fixedBits (W + 2) i from rfl, all_true_fixedBits hi] at hrCh
      have hdrop : (List.range (2 ^ (W + 2))).drop i =
          i :: (List.range (2 ^ (W + 2))).drop (i + 1) := by
        rw [List.drop_eq_getElem_cons (by simp [hi])]; simp
      cases rem with
      | zero =>
        have hiMax : i = 2 ^ (W + 2) - 1 := by omega
        have hdropEnd : (List.range (2 ^ (W + 2))).drop (i + 1) = [] := by
          rw [show i + 1 = 2 ^ (W + 2) by omega]; simp
        have hstepB : LSProgram.step M ⟨some .finEndBranch,
            (decide (i = 2 ^ (W + 2) - 1), b2), p, Si, o1⟩ =
            ⟨some .finEnd, (decide (i = 2 ^ (W + 2) - 1), b2), p, Si, o1⟩ := by
          simp [LSProgram.step, M, prog, stepAux, hiMax]
        refine ⟨(decide (i = 2 ^ (W + 2) - 1), b2), hrEm.trans (hrCh.trans ?_)⟩
        convert LSReaches.single hstepB hHi hHi using 2
        · simp [Si, hiMax]
        · rw [hdrop, hdropEnd]; simp [o1]
      | succ rem' =>
        have hiNotMax : i ≠ 2 ^ (W + 2) - 1 := by omega
        have hiSuccLt : i + 1 < 2 ^ (W + 2) := by omega
        have hstepB : LSProgram.step M ⟨some .finEndBranch,
            (decide (i = 2 ^ (W + 2) - 1), b2), p, Si, o1⟩ =
            ⟨some (.finIncI 0), (decide (i = 2 ^ (W + 2) - 1), b2), p, Si, o1⟩ := by
          simp [LSProgram.step, M, prog, stepAux, hiNotMax]
        obtain ⟨b3, hrInc⟩ := inc_run (M := M) (H := H) (stk := sI) (by decide) false
          (l1 := .finIncI 0) (l2 := .finIncI 1) (next := .finEmit 0) rfl rfl
          (decide (i = 2 ^ (W + 2) - 1), b2) p Si o1 rfl hHi
          (by simp [Si, mkStk, sI, length_fixedBits]; omega)
        have hSI' : update Si sI (if false = true then incUnbBits (Si sI) else incFixBits (Si sI)) =
            mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
              (fixedBits (W + 1) (2 ^ W)) (fixedBits (W + 2) (i + 1))
              (fixedBits (W + 2) w.length) := by
          funext k; fin_cases k <;> simp [Si, mkStk, sI, incFixBits_fixedBits hiSuccLt]
        rw [hSI'] at hrInc
        obtain ⟨v', hrest⟩ := ih (i + 1) (decide (i = 2 ^ (W + 2) - 1), b3) o1 (by omega) (by omega)
        refine ⟨v', (hrEm.trans (hrCh.trans
          ((LSReaches.single hstepB hHi hHi).trans hrInc))).trans ?_⟩
        convert hrest using 2
        rw [hdrop, List.map_cons, List.flatten_cons, List.append_assoc]
  obtain ⟨v1, hrFin⟩ :=
    hfinLoop (2 ^ (W + 2)) 0 v (o ++ emitRefBits 4) (by omega) Nat.one_le_two_pow
  let Sf := mkStk (fixedBits (W + 2) w.length) (List.replicate W true)
    (fixedBits (W + 1) (2 ^ W)) (fixedBits (W + 2) (2 ^ (W + 2) - 1)) (fixedBits (W + 2) w.length)
  have hHf : ∀ k, (Sf k).length ≤ H :=
    mkStk_bound (by simp [length_fixedBits]; omega) (by simp; omega)
      (by simp [length_fixedBits]; omega) (by simp [length_fixedBits]; omega)
      (by simp [length_fixedBits]; omega)
  let oFin := o ++ emitGateBits (finalGate tm ι W) ++ [false]
  have hoFin : o ++ emitRefBits 4 ++
      (((List.range (2 ^ (W + 2))).drop 0).map fun col =>
        emitRefBits (gateIdx tm W (2 ^ W) col
          ((numStates tm) ^ 3 + (cAcceptCell tm ι).val))).flatten ++
      [true, false, false] = oFin := by
    simp [oFin, finalGate, wireIdx, emitGateBits_eq, List.map_map, Function.comp_def,
      List.append_assoc]
  have hstepEnd : LSProgram.step M ⟨some .finEnd, v1, p, Sf,
      o ++ emitRefBits 4 ++ (((List.range (2 ^ (W + 2))).drop 0).map fun col =>
        emitRefBits (gateIdx tm W (2 ^ W) col
          ((numStates tm) ^ 3 + (cAcceptCell tm ι).val))).flatten⟩ =
      ⟨some .rewindIn, v1, p, Sf, oFin⟩ := by
    simp only [LSProgram.step, M, prog, stepAux_emitList, stepAux, hoFin]
  -- Rewind input head from `w.length + 1` to `1`.
  have hrew : ∀ (k : ℕ) (hk : k ≤ w.length) (vr : St),
      ∃ vr' : St, LSReaches (input := w) M H ⟨some .rewindIn, vr, ⟨k + 1, by omega⟩, Sf, oFin⟩
        ⟨some .emitW, vr', ⟨1, by omega⟩, Sf, oFin⟩ := by
    intro k
    induction k with
    | zero =>
      intro _ vr
      refine ⟨(false, false), LSReaches.single ?_ hHf hHf⟩
      simp [LSProgram.step, M, prog, stepAux, moveInputPos, inSym]
    | succ k ih =>
      intro hk vr
      have hstep : LSProgram.step (input := w) M ⟨some .rewindIn, vr, ⟨k + 2, by omega⟩, Sf, oFin⟩ =
          ⟨some .rewindIn, (false, true), ⟨k + 1, by omega⟩, Sf, oFin⟩ := by
        have hmv : moveInputPos (n := w.length) ⟨k + 2, by omega⟩ .neg = ⟨k + 1, by omega⟩ :=
          moveInputPos_neg_of_ne_left ⟨k + 2, by omega⟩ (by simp [Fin.ext_iff])
        simp only [LSProgram.step, M, prog, stepAux, hmv, inSym, Fin.mk_eq_zero,
          show ¬ (k + 1 = 0) by omega, ↓reduceDIte, show ¬ (k + 1 = w.length + 1) by omega,
          Option.isSome_some, ↓reduceIte]
      obtain ⟨vr', hr⟩ := ih (by omega) (false, true)
      exact ⟨vr', (LSReaches.single hstep hHf hHf).trans hr⟩
  obtain ⟨v2, hrRew⟩ := hrew w.length (le_refl _) v1
  -- Emit `w.flatMap (fun b => [true, b, false])` and halt.
  have hemitW : ∀ (rem k : ℕ) (hk : k + rem = w.length) (vw : St) (ow : List Bool),
      ∃ dCfg : LSCfg 8 (ELab tm) St w,
        LSReaches (input := w) M H ⟨some .emitW, vw, ⟨k + 1, by omega⟩, Sf, ow⟩ dCfg ∧
        dCfg.l = none ∧ dCfg.out = ow ++ (w.drop k).flatMap (fun b => [true, b, false]) := by
    intro rem
    induction rem with
    | zero =>
      intro k hk vw ow
      have hkW : k = w.length := by omega
      subst hkW
      refine ⟨⟨none, (false, false), ⟨w.length + 1, by omega⟩, Sf, ow⟩,
        LSReaches.single ?_ hHf hHf, rfl, by simp⟩
      simp [LSProgram.step, M, prog, stepAux, inSym]
    | succ rem ih =>
      intro k hk vw ow
      have hlt : k < w.length := by omega
      have hstep : LSProgram.step (input := w) M ⟨some .emitW, vw, ⟨k + 1, by omega⟩, Sf, ow⟩ =
          ⟨some .emitW, (true, w[k]'hlt), ⟨k + 2, by omega⟩, Sf,
            ow ++ [true, w[k]'hlt, false]⟩ := by
        simp only [LSProgram.step, M, prog, stepAux, inSym, Fin.mk_eq_zero,
          show ¬ (k + 1 = 0) by omega, ↓reduceDIte, show ¬ (k + 1 = w.length + 1) by omega,
          Nat.add_sub_cancel, Option.isSome_some, Option.getD_some, ↓reduceIte,
          moveInputPos_pos_of_ne_right (n := w.length) ⟨k + 1, by omega⟩ (by simp; omega),
          List.append_assoc, List.cons_append, List.nil_append]
      obtain ⟨dCfg, hr, hhalt, hout⟩ := ih (k + 1) (by omega) (true, w[k]'hlt)
        (ow ++ [true, w[k]'hlt, false])
      have hdrop : w.drop k = w[k]'hlt :: w.drop (k + 1) := List.drop_eq_getElem_cons hlt
      refine ⟨dCfg, (LSReaches.single hstep hHf hHf).trans hr, hhalt, ?_⟩
      rw [hout, hdrop, List.flatMap_cons, List.append_assoc]
  obtain ⟨dCfg, hrW, hhalt, hout⟩ := hemitW w.length 0 (by omega) v2 oFin
  refine ⟨dCfg, ((LSReaches.single hstepStart hH0 hH0).trans (hrFin.trans
    ((LSReaches.single hstepEnd hHf hHf).trans (hrRew.trans hrW)))), hhalt, ?_⟩
  simpa [oFin, List.append_assoc] using hout

-- Main log-space computability theorem

theorem logSpaceComputable_reduction (hd : 1 ≤ d) (hk₀ : 2 ≤ k₀) :
    LogSpaceComputable (reduction tm ι d k₀) := by
  let cH : ℕ := 3 * d + 3 * k₀ + cellBits tm + 6
  refine to_logSpaceComputable_reaches (prog tm ι d k₀) .scanIn (false, false)
    (reduction tm ι d k₀) cH fun w => ?_
  let W := widthOf d k₀ w.length
  let H := cellBits tm + (W + 2) + (W + 1) + d + k₀ + 2
  have hHle : H ≤ cH * Nat.log 2 (w.length + 1) + cH := by
    have hlog : 2 * d * Nat.log 2 (w.length + 1) ≤ cH * Nat.log 2 (w.length + 1) :=
      Nat.mul_le_mul_right _ (by unfold cH; omega)
    have h2W : 2 * W = 2 * d * Nat.log 2 (w.length + 1) + 2 * d + 2 * k₀ := by
      unfold W widthOf; ring
    unfold H cH at *
    omega
  have hW : 2 ≤ W := by unfold W widthOf; omega
  have hn : w.length < 2 ^ W := by
    have hlogW : Nat.log 2 (w.length + 1) + 1 ≤ W := by
      unfold W widthOf
      have : 1 * (Nat.log 2 (w.length + 1) + 1) ≤ d * (Nat.log 2 (w.length + 1) + 1) :=
        Nat.mul_le_mul_right _ hd
      omega
    exact (Nat.lt_succ_self w.length).trans
      ((Nat.lt_pow_succ_log_self (by decide : 1 < 2) (w.length + 1)).trans_le
        (Nat.pow_le_pow_right (by decide : 0 < 2) hlogW))
  have hHbig : cellBits tm + (W + 2) + (W + 1) ≤ H := by unfold H; omega
  obtain ⟨v1, hr1⟩ := phase1_run tm ι d k₀ hd hk₀ w
  obtain ⟨v2, hr2⟩ := phase2_run tm ι d k₀ w hW hn hHbig v1 (delimit (encodeNat w.length))
  obtain ⟨v3, hr3⟩ := phase3_run tm ι d k₀ w hW hHbig v2 _
  obtain ⟨dCfg, hr4, hhalt, hout⟩ := phase4_run tm ι d k₀ w hHbig v3 _
  refine ⟨dCfg, (hr1.trans (hr2.trans (hr3.trans hr4))).mono_H hHle, hhalt, ?_⟩
  rw [hout]
  unfold reduction
  rw [bitEncode_cvp_eq]
  have hrange : List.range (2 ^ W + 1) = 0 :: (List.range (2 ^ W + 1)).drop 1 := by
    rw [List.range_succ_eq_map]; simp
  have hcell : (((List.range (2 ^ (W + 2))).flatMap (cellGates tm ι W w.length 0)).map
        emitGateBits).flatten ++
      ((((List.range (2 ^ W + 1)).drop 1).flatMap fun t =>
        (List.range (2 ^ (W + 2))).flatMap (cellGates tm ι W w.length t)).map
          emitGateBits).flatten =
      ((allCellGates tm ι W w.length).map emitGateBits).flatten := by
    unfold allCellGates
    conv_rhs => rw [hrange]
    simp [List.flatMap_cons, List.map_append, List.flatten_append]
  have hcirc : ((allCellGates tm ι W w.length).map emitGateBits).flatten ++
      emitGateBits (finalGate tm ι W) =
      ((tmCircuit tm ι W w.length).map emitGateBits).flatten := by
    unfold tmCircuit
    simp [List.map_append, List.flatten_append]
  simp only [List.append_assoc] at *
  rw [← List.append_assoc (((List.range (2 ^ (W + 2))).flatMap _).map _).flatten, hcell,
    ← List.append_assoc ((allCellGates _ _ _ _).map _).flatten, hcirc]

end Machine

end MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal.Emitter
