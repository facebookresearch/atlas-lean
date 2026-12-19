/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Computability.Complexity.ACGateBridge
public import CSLibExt.Computability.Machines.Turing.SingleTape.PolyTime
public import CSLibExt.Computability.Machines.Turing.SingleTape.TapeView
import Mathlib.Data.Fintype.EquivFin
import MathlibExt.Data.List.ToChunksUniform

-- Tableau circuit construction for deterministic single-tape Turing machines.
--
-- Given a deterministic single-tape Turing machine `tm : SingleTapeTM Symbol`, an injective bit
-- embedding `ι : Bool → Symbol`, a width parameter `W ≥ 2` with `T = 2 ^ W` and `S = 2 ^ (W + 2)`,
-- and an input length `n < T`, `tmCircuit tm ι W n` is a well-formed flat Boolean circuit (as a
-- `List (ℕ × List ℕ)`) whose last gate evaluates on any bitstring `w` of length `n` to `true` iff
-- `tm` halts within `T` steps with `[ι true]` on its tape.
--
-- Every tableau cell `(t, i)` occupies a fixed power-of-two block of `G = 2 ^ g` gates, so the
-- index of offset `o < G` in cell `(t, i)` is `o + 2 ^ g * (i + 2 ^ (W + 2) * t)` (pure bit
-- concatenation in LSB-first binary), which enables direct log-space streaming emission.

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal.Tableau

open Cslib.Complexity.Classes Cslib.Turing _root_.Turing Relation

private theorem getElem_flatMap_const {α β : Type} (l : List α) (f : α → List β) (m : ℕ)
    (hlen : ∀ x ∈ l, (f x).length = m) (i j : ℕ) (hi : i < l.length) (hj : j < m) :
    (l.flatMap f)[i * m + j]'(by rw [List.length_flatMap_of_const_length f l hlen]; nlinarith) =
      (f l[i])[j]'(by rw [hlen _ (List.getElem_mem _)]; exact hj) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem_cons_zero]
      rw [List.getElem_append_left (by rw [hlen x List.mem_cons_self]; exact hj)]
    | succ i =>
      simp only [List.flatMap_cons, List.getElem_cons_succ]
      have hx : (f x).length = m := hlen x List.mem_cons_self
      rw [List.getElem_append_right (by rw [hx]; nlinarith)]
      have heq : (i + 1) * m + j - (f x).length = i * m + j := by rw [hx]; ring_nf; omega
      simp only [heq]
      exact ih (fun y hy => hlen y (List.mem_cons_of_mem x hy)) i (by simpa using hi)

section CircuitDef

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
variable (tm : SingleTapeTM Symbol) (ι : Bool → Symbol)

-- Local state of a single tape cell: tape symbol and optional (head present, machine state).
abbrev CellState := Option Symbol × Option (Option tm.State)

noncomputable def numStates : ℕ := Fintype.card (CellState tm)

noncomputable def eCell : CellState tm ≃ Fin (numStates tm) :=
  Fintype.equivFin (CellState tm)

theorem two_le_numStates : 2 ≤ numStates tm := by
  classical
  have h1 : 2 ≤ Fintype.card (Option Symbol) := by
    rw [Fintype.card_option]
    have : 0 < Fintype.card Symbol := Fintype.card_pos
    omega
  have h2 : 1 ≤ Fintype.card (Option (Option tm.State)) := Fintype.card_pos
  have hcard : numStates tm =
      Fintype.card (Option Symbol) * Fintype.card (Option (Option tm.State)) :=
    Fintype.card_prod _ _
  nlinarith

-- Number of bits needed per cell block: `G = 2 ^ cellBits > K ^ 3 + K`.
noncomputable def cellBits : ℕ := Nat.log 2 ((numStates tm) ^ 3 + numStates tm) + 1

noncomputable def blockSize : ℕ := 2 ^ (cellBits tm)

theorem lt_blockSize : (numStates tm) ^ 3 + numStates tm < blockSize tm :=
  Nat.lt_pow_succ_log_self (by decide : 1 < 2) _

-- Local 3-cell transition rule for one step of `tm` (fixing halted configurations).
def nextCell (cL cM cR : CellState tm) : CellState tm :=
  match cM.2 with
  | some (some q) =>
      let res := tm.tr q cM.1
      match res.1.movement with
      | none => (res.1.symbol, some res.2)
      | some _ => (res.1.symbol, none)
  | some none => (cM.1, some none)
  | none =>
      let arriveLeft : Option (Option tm.State) :=
        match cL.2 with
        | some (some qL) =>
            let res := tm.tr qL cL.1
            match res.1.movement with
            | some .right => some res.2
            | _ => none
        | _ => none
      let arriveRight : Option (Option tm.State) :=
        match cR.2 with
        | some (some qR) =>
            let res := tm.tr qR cR.1
            match res.1.movement with
            | some .left => some res.2
            | _ => none
        | _ => none
      (cM.1, arriveLeft.or arriveRight)

-- Flat gate index of offset `o` inside cell `(t, i)` for width parameter `W`.
noncomputable def gateIdx (W t i o : ℕ) : ℕ :=
  blockSize tm * (t * 2 ^ (W + 2) + i) + o

-- Flat gate index of the output wire for cell-state `c` at cell `(t, i)`.
noncomputable def wireIdx (W t i : ℕ) (c : Fin (numStates tm)) : ℕ :=
  gateIdx tm W t i ((numStates tm) ^ 3 + c.val)

noncomputable def tripleIdx (a b c : Fin (numStates tm)) : ℕ :=
  (a.val * numStates tm + b.val) * numStates tm + c.val

theorem tripleIdx_lt (a b c : Fin (numStates tm)) :
    tripleIdx tm a b c < (numStates tm) ^ 3 := by
  unfold tripleIdx
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  have h1 : a.val * numStates tm + b.val < numStates tm * numStates tm := by nlinarith
  have h2 : (a.val * numStates tm + b.val) * numStates tm + c.val <
      (numStates tm * numStates tm) * numStates tm := by nlinarith
  simpa [pow_succ, pow_zero, one_mul] using h2

-- All triples `(a, b, c)` in lexicographic order of `tripleIdx`.
noncomputable def allTriples :
    List (Fin (numStates tm) × Fin (numStates tm) × Fin (numStates tm)) :=
  (List.finRange (numStates tm)).flatMap fun a =>
    (List.finRange (numStates tm)).flatMap fun b =>
      (List.finRange (numStates tm)).map fun c => (a, b, c)

theorem length_allTriples : (allTriples tm).length = (numStates tm) ^ 3 := by
  unfold allTriples
  rw [List.length_flatMap_of_const_length (k := numStates tm * numStates tm) _ _ (fun _ _ => by
    rw [List.length_flatMap_of_const_length (k := numStates tm) _ _ (fun _ _ => by simp)]
    simp)]
  simp [pow_succ, pow_zero, mul_assoc]

theorem getElem_allTriples (a b c : Fin (numStates tm)) :
    (allTriples tm)[tripleIdx tm a b c]'(by rw [length_allTriples]; exact tripleIdx_lt tm a b c) =
      (a, b, c) := by
  have ha := a.isLt; have hb := b.isLt; have hc := c.isLt
  unfold allTriples tripleIdx
  have hidx : (a.val * numStates tm + b.val) * numStates tm + c.val =
      a.val * (numStates tm * numStates tm) + (b.val * numStates tm + c.val) := by ring
  simp only [hidx]
  rw [getElem_flatMap_const (List.finRange (numStates tm)) _ (numStates tm * numStates tm)
    (fun _ _ => by
      rw [List.length_flatMap_of_const_length (k := numStates tm) _ _ (fun _ _ => by simp)]
      simp)
    a.val (b.val * numStates tm + c.val) (by simp [ha]) (by nlinarith)]
  simp only [List.getElem_finRange]
  rw [getElem_flatMap_const (List.finRange (numStates tm)) _ (numStates tm)
    (fun _ _ => by simp) b.val c.val (by simp [hb]) hc]
  simp

-- Local offsets of triples `(a, b, c)` whose `nextCell` equals `d`.
noncomputable def matchingOffsets (d : Fin (numStates tm)) : List ℕ :=
  ((allTriples tm).filter fun p =>
    decide (eCell tm (nextCell tm ((eCell tm).symm p.1) ((eCell tm).symm p.2.1)
      ((eCell tm).symm p.2.2)) = d)).map fun p => tripleIdx tm p.1 p.2.1 p.2.2

noncomputable def cTrueCell (atHead : Bool) : Fin (numStates tm) :=
  eCell tm (some (ι true), if atHead then some (some tm.q₀) else none)

noncomputable def cFalseCell (atHead : Bool) : Fin (numStates tm) :=
  eCell tm (some (ι false), if atHead then some (some tm.q₀) else none)

noncomputable def cBlankCell (atHead : Bool) : Fin (numStates tm) :=
  eCell tm (none, if atHead then some (some tm.q₀) else none)

noncomputable def cAcceptCell : Fin (numStates tm) :=
  eCell tm (some (ι true), some none)

-- Gates for one cell `(t, i)` of exact length `blockSize tm`.
noncomputable def cellGates (W n t i : ℕ) : List (ℕ × List ℕ) :=
  let K := numStates tm
  let pad := List.replicate (blockSize tm - (K ^ 3 + K)) (1, [0])
  if t = 0 then
    if 2 ^ W + 1 ≤ i ∧ i < 2 ^ W + 1 + n then
      let j := i - (2 ^ W + 1)
      let atHead := decide (i = 2 ^ W + 1)
      let prefixGates :=
        [(0, [j]), (2, [gateIdx tm W 0 i 0])] ++ List.replicate (K ^ 3 - 2) (1, [0])
      let wireGates := (List.finRange K).map fun c =>
        if c = cTrueCell tm ι atHead then (4, [gateIdx tm W 0 i 0])
        else if c = cFalseCell tm ι atHead then (4, [gateIdx tm W 0 i 1])
        else (1, [0])
      prefixGates ++ wireGates ++ pad
    else
      let atHead := decide (i = 2 ^ W + 1)
      let prefixGates := List.replicate (K ^ 3) (1, [0])
      let wireGates := (List.finRange K).map fun c =>
        if c = cBlankCell tm atHead then (1, [1]) else (1, [0])
      prefixGates ++ wireGates ++ pad
  else
    if 0 < i ∧ i < 2 ^ (W + 2) - 1 then
      let prefixGates := (allTriples tm).map fun p =>
        (3, [wireIdx tm W (t - 1) (i - 1) p.1,
             wireIdx tm W (t - 1) i p.2.1,
             wireIdx tm W (t - 1) (i + 1) p.2.2])
      let wireGates := (List.finRange K).map fun d =>
        (4, (matchingOffsets tm d).map fun o => gateIdx tm W t i o)
      prefixGates ++ wireGates ++ pad
    else
      let prefixGates := List.replicate (K ^ 3) (1, [0])
      let wireGates := (List.finRange K).map fun c =>
        if c = cBlankCell tm false then (1, [1]) else (1, [0])
      prefixGates ++ wireGates ++ pad

theorem length_cellGates (W n t i : ℕ) :
    (cellGates tm ι W n t i).length = blockSize tm := by
  have hK : 2 ≤ numStates tm := two_le_numStates tm
  have hK3 : 2 ≤ (numStates tm) ^ 3 := by
    have : 2 ^ 3 ≤ (numStates tm) ^ 3 := Nat.pow_le_pow_left hK 3
    omega
  have hB : (numStates tm) ^ 3 + numStates tm < blockSize tm := lt_blockSize tm
  unfold cellGates
  dsimp only
  split_ifs <;> simp [length_allTriples] <;> omega

-- All tableau cell gates followed by the final accepting OR gate.
noncomputable def allCellGates (W n : ℕ) : List (ℕ × List ℕ) :=
  (List.range (2 ^ W + 1)).flatMap fun t =>
    (List.range (2 ^ (W + 2))).flatMap fun i =>
      cellGates tm ι W n t i

noncomputable def finalGate (W : ℕ) : ℕ × List ℕ :=
  (4, (List.range (2 ^ (W + 2))).map fun i => wireIdx tm W (2 ^ W) i (cAcceptCell tm ι))

noncomputable def tmCircuit (W n : ℕ) : List (ℕ × List ℕ) :=
  allCellGates tm ι W n ++ [finalGate tm ι W]

theorem length_allCellGates (W n : ℕ) :
    (allCellGates tm ι W n).length = (2 ^ W + 1) * 2 ^ (W + 2) * blockSize tm := by
  unfold allCellGates
  rw [List.length_flatMap_of_const_length (k := 2 ^ (W + 2) * blockSize tm) _ _ (fun t _ => by
    rw [List.length_flatMap_of_const_length (k := blockSize tm) _ _
      (fun i _ => length_cellGates tm ι W n t i)]
    simp [mul_comm])]
  simp [mul_comm, mul_assoc]

theorem length_tmCircuit (W n : ℕ) :
    (tmCircuit tm ι W n).length = (2 ^ W + 1) * 2 ^ (W + 2) * blockSize tm + 1 := by
  simp [tmCircuit, length_allCellGates]

theorem gateIdx_lt_allCellGates {W n t i o : ℕ} (ht : t < 2 ^ W + 1) (hi : i < 2 ^ (W + 2))
    (ho : o < blockSize tm) :
    gateIdx tm W t i o < (allCellGates tm ι W n).length := by
  rw [length_allCellGates, gateIdx]
  have h1 : t * 2 ^ (W + 2) + i < (2 ^ W + 1) * 2 ^ (W + 2) := by nlinarith
  nlinarith

theorem getElem_allCellGates {W n t i o : ℕ} (ht : t < 2 ^ W + 1) (hi : i < 2 ^ (W + 2))
    (ho : o < blockSize tm) :
    (allCellGates tm ι W n)[gateIdx tm W t i o]'(gateIdx_lt_allCellGates tm ι ht hi ho) =
      (cellGates tm ι W n t i)[o]'(by rw [length_cellGates]; exact ho) := by
  unfold allCellGates gateIdx
  have hidx : blockSize tm * (t * 2 ^ (W + 2) + i) + o =
      t * (2 ^ (W + 2) * blockSize tm) + (i * blockSize tm + o) := by ring
  simp only [hidx]
  rw [getElem_flatMap_const (List.range (2 ^ W + 1)) _ (2 ^ (W + 2) * blockSize tm)
    (fun t' _ => by
      rw [List.length_flatMap_of_const_length (k := blockSize tm) _ _
        (fun i' _ => length_cellGates tm ι W n t' i')]
      simp [mul_comm])
    t (i * blockSize tm + o) (by simpa using ht) (by nlinarith)]
  simp only [List.getElem_range]
  rw [getElem_flatMap_const (List.range (2 ^ (W + 2))) _ (blockSize tm)
    (fun i' _ => length_cellGates tm ι W n t i') i o (by simpa using hi) ho]
  simp

theorem getElem_tmCircuit_cell {W n t i o : ℕ} (ht : t < 2 ^ W + 1) (hi : i < 2 ^ (W + 2))
    (ho : o < blockSize tm) :
    (tmCircuit tm ι W n)[gateIdx tm W t i o]'(by
      rw [length_tmCircuit]
      have h := gateIdx_lt_allCellGates tm ι (n := n) ht hi ho
      rw [length_allCellGates] at h
      omega) =
      (cellGates tm ι W n t i)[o]'(by rw [length_cellGates]; exact ho) := by
  simp only [tmCircuit, List.getElem_append_left (gateIdx_lt_allCellGates tm ι ht hi ho)]
  exact getElem_allCellGates tm ι ht hi ho

private theorem cellGates_wellFormed {W n t i o : ℕ} (hi : i < 2 ^ (W + 2))
    (ho : o < blockSize tm) :
    ∀ a ∈ gateInputs (acGateOfPair (n := n)
      ((cellGates tm ι W n t i)[o]'(by rw [length_cellGates]; exact ho))),
      a < gateIdx tm W t i o := by
  have hK := two_le_numStates tm
  have hK3 : 2 ≤ (numStates tm) ^ 3 := by
    have : 2 ^ 3 ≤ (numStates tm) ^ 3 := Nat.pow_le_pow_left hK 3; omega
  have hltB := lt_blockSize tm
  intro a ha
  by_cases ht0 : t = 0
  · subst ht0
    by_cases hrange : 2 ^ W + 1 ≤ i ∧ i < 2 ^ W + 1 + n
    · have hcell : cellGates tm ι W n 0 i =
          ([(0, [i - (2 ^ W + 1)]), (2, [gateIdx tm W 0 i 0])] ++
            List.replicate ((numStates tm) ^ 3 - 2) (1, [0])) ++
          ((List.finRange (numStates tm)).map fun c =>
            if c = cTrueCell tm ι (decide (i = 2 ^ W + 1)) then (4, [gateIdx tm W 0 i 0])
            else if c = cFalseCell tm ι (decide (i = 2 ^ W + 1)) then (4, [gateIdx tm W 0 i 1])
            else (1, [0])) ++
          List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm)) (1, [0]) := by
        simp [cellGates, hrange]
      have hget : (cellGates tm ι W n 0 i)[o]'(by rw [length_cellGates]; exact ho) =
          (([(0, [i - (2 ^ W + 1)]), (2, [gateIdx tm W 0 i 0])] ++
            List.replicate ((numStates tm) ^ 3 - 2) (1, [0])) ++
          ((List.finRange (numStates tm)).map fun c =>
            if c = cTrueCell tm ι (decide (i = 2 ^ W + 1)) then (4, [gateIdx tm W 0 i 0])
            else if c = cFalseCell tm ι (decide (i = 2 ^ W + 1)) then (4, [gateIdx tm W 0 i 1])
            else (1, [0])) ++
          List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm)) (1, [0]))[o]'(by
            rw [← hcell, length_cellGates]; exact ho) := by
        simp only [hcell]
      rw [hget] at ha
      by_cases ho0 : o = 0
      · subst ho0
        simp only [List.append_assoc, List.cons_append, List.getElem_cons_zero] at ha
        change a ∈ gateInputs (if h : i - (2 ^ W + 1) < n then ACGate.var ⟨i - (2 ^ W + 1), h⟩
          else ACGate.const false) at ha
        split_ifs at ha <;> simp [gateInputs] at ha
      · by_cases ho1 : o = 1
        · subst ho1
          simp only [List.append_assoc, List.cons_append, List.getElem_cons_succ,
            List.getElem_cons_zero, acGateOfPair, gateInputs, List.mem_singleton] at ha
          rw [ha]; unfold gateIdx; omega
        · by_cases hoK3 : o < (numStates tm) ^ 3
          · have hpLen : ([(0, [i - (2 ^ W + 1)]), (2, [gateIdx tm W 0 i 0])] ++
                List.replicate ((numStates tm) ^ 3 - 2) (1, [0])).length = (numStates tm) ^ 3 := by
              simp; omega
            rw [List.getElem_append_left (by simp; omega),
              List.getElem_append_left (by omega),
              List.getElem_append_right (by simp; omega)] at ha
            simp [acGateOfPair, gateInputs] at ha
          · by_cases hoW : o < (numStates tm) ^ 3 + numStates tm
            · have hpLen : ([(0, [i - (2 ^ W + 1)]), (2, [gateIdx tm W 0 i 0])] ++
                  List.replicate ((numStates tm) ^ 3 - 2) (1, [0])).length =
                    (numStates tm) ^ 3 := by
                simp; omega
              rw [List.getElem_append_left (by simp; omega),
                List.getElem_append_right (by omega)] at ha
              simp only [hpLen, List.getElem_map, List.getElem_finRange] at ha
              split_ifs at ha <;>
                simp only [acGateOfPair, gateInputs, List.mem_singleton, List.not_mem_nil] at ha
              · rw [ha]; unfold gateIdx; omega
              · rw [ha]; unfold gateIdx; omega
            · have hpLen : (([(0, [i - (2 ^ W + 1)]), (2, [gateIdx tm W 0 i 0])] ++
                  List.replicate ((numStates tm) ^ 3 - 2) (1, [0])) ++
                ((List.finRange (numStates tm)).map fun c =>
                  if c = cTrueCell tm ι (decide (i = 2 ^ W + 1)) then (4, [gateIdx tm W 0 i 0])
                  else if c = cFalseCell tm ι (decide (i = 2 ^ W + 1)) then
                    (4, [gateIdx tm W 0 i 1])
                  else (1, [0]))).length = (numStates tm) ^ 3 + numStates tm := by
                simp; omega
              rw [List.getElem_append_right (by omega)] at ha
              simp [acGateOfPair, gateInputs] at ha
    · have hcell : cellGates tm ι W n 0 i =
          List.replicate ((numStates tm) ^ 3) (1, [0]) ++
          ((List.finRange (numStates tm)).map fun c =>
            if c = cBlankCell tm (decide (i = 2 ^ W + 1)) then (1, [1]) else (1, [0])) ++
          List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm)) (1, [0]) := by
        unfold cellGates
        dsimp only
        rw [ite_eq_left rfl, ite_eq_right hrange]
      have hget : (cellGates tm ι W n 0 i)[o]'(by rw [length_cellGates]; exact ho) =
          (List.replicate ((numStates tm) ^ 3) (1, [0]) ++
          ((List.finRange (numStates tm)).map fun c =>
            if c = cBlankCell tm (decide (i = 2 ^ W + 1)) then (1, [1]) else (1, [0])) ++
          List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm)) (1, [0]))[o]'(by
            rw [← hcell, length_cellGates]; exact ho) := by
        simp only [hcell]
      rw [hget] at ha
      by_cases hoK3 : o < (numStates tm) ^ 3
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega)] at ha
        simp [acGateOfPair, gateInputs] at ha
      · by_cases hoW : o < (numStates tm) ^ 3 + numStates tm
        · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)] at ha
          simp only [List.length_replicate, List.getElem_map, List.getElem_finRange] at ha
          split_ifs at ha <;> simp [acGateOfPair, gateInputs] at ha
        · rw [List.getElem_append_right (by simp; omega)] at ha
          simp [acGateOfPair, gateInputs] at ha
  · by_cases hin : 0 < i ∧ i < 2 ^ (W + 2) - 1
    · have hcell : cellGates tm ι W n t i =
          ((allTriples tm).map fun p =>
            (3, [wireIdx tm W (t - 1) (i - 1) p.1,
                 wireIdx tm W (t - 1) i p.2.1,
                 wireIdx tm W (t - 1) (i + 1) p.2.2])) ++
          ((List.finRange (numStates tm)).map fun d =>
            (4, (matchingOffsets tm d).map fun o' => gateIdx tm W t i o')) ++
          List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm)) (1, [0]) := by
        simp [cellGates, ht0, hin]
      have hget : (cellGates tm ι W n t i)[o]'(by rw [length_cellGates]; exact ho) =
          (((allTriples tm).map fun p =>
            (3, [wireIdx tm W (t - 1) (i - 1) p.1,
                 wireIdx tm W (t - 1) i p.2.1,
                 wireIdx tm W (t - 1) (i + 1) p.2.2])) ++
          ((List.finRange (numStates tm)).map fun d =>
            (4, (matchingOffsets tm d).map fun o' => gateIdx tm W t i o')) ++
          List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm)) (1, [0]))[o]'(by
            rw [← hcell, length_cellGates]; exact ho) := by
        simp only [hcell]
      rw [hget] at ha
      by_cases hoK3 : o < (numStates tm) ^ 3
      · rw [List.getElem_append_left (by simp [length_allTriples]; omega),
          List.getElem_append_left (by simp [length_allTriples]; omega)] at ha
        simp only [List.getElem_map, acGateOfPair, gateInputs, List.mem_cons, List.not_mem_nil,
          or_false] at ha
        have htpos : 1 ≤ t := by omega
        have hstep_lt : ∀ (i' : ℕ) (c' : Fin (numStates tm)), i' < 2 ^ (W + 2) →
            wireIdx tm W (t - 1) i' c' < gateIdx tm W t i o := by
          intro i' c' hi'
          unfold wireIdx gateIdx
          have hc' : (numStates tm) ^ 3 + c'.val < blockSize tm := by have := c'.isLt; omega
          have ht1 : (t - 1) * 2 ^ (W + 2) + i' < t * 2 ^ (W + 2) + i := by
            have : (t - 1) * 2 ^ (W + 2) + 2 ^ (W + 2) = t * 2 ^ (W + 2) := by
              rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel htpos]
            omega
          nlinarith
        rcases ha with rfl | rfl | rfl
        · exact hstep_lt _ _ (by omega)
        · exact hstep_lt _ _ hi
        · exact hstep_lt _ _ (by omega)
      · by_cases hoW : o < (numStates tm) ^ 3 + numStates tm
        · rw [List.getElem_append_left (by simp [length_allTriples]; omega),
            List.getElem_append_right (by simp [length_allTriples]; omega)] at ha
          simp only [List.length_map, length_allTriples, List.getElem_map, List.getElem_finRange,
            acGateOfPair, gateInputs, List.mem_map] at ha
          obtain ⟨o', ho', rfl⟩ := ha
          unfold matchingOffsets at ho'
          simp only [List.mem_map, List.mem_filter] at ho'
          obtain ⟨p, _, rfl⟩ := ho'
          have hlt := tripleIdx_lt tm p.1 p.2.1 p.2.2
          unfold gateIdx; omega
        · rw [List.getElem_append_right (by simp [length_allTriples]; omega)] at ha
          simp [acGateOfPair, gateInputs] at ha
    · have hcell : cellGates tm ι W n t i =
          List.replicate ((numStates tm) ^ 3) (1, [0]) ++
          ((List.finRange (numStates tm)).map fun c =>
            if c = cBlankCell tm false then (1, [1]) else (1, [0])) ++
          List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm)) (1, [0]) := by
        simp [cellGates, ht0, hin]
      have hget : (cellGates tm ι W n t i)[o]'(by rw [length_cellGates]; exact ho) =
          (List.replicate ((numStates tm) ^ 3) (1, [0]) ++
          ((List.finRange (numStates tm)).map fun c =>
            if c = cBlankCell tm false then (1, [1]) else (1, [0])) ++
          List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm)) (1, [0]))[o]'(by
            rw [← hcell, length_cellGates]; exact ho) := by
        simp only [hcell]
      rw [hget] at ha
      by_cases hoK3 : o < (numStates tm) ^ 3
      · rw [List.getElem_append_left (by simp; omega),
          List.getElem_append_left (by simp; omega)] at ha
        simp [acGateOfPair, gateInputs] at ha
      · by_cases hoW : o < (numStates tm) ^ 3 + numStates tm
        · rw [List.getElem_append_left (by simp; omega),
            List.getElem_append_right (by simp; omega)] at ha
          simp only [List.length_replicate, List.getElem_map, List.getElem_finRange] at ha
          split_ifs at ha <;> simp [acGateOfPair, gateInputs] at ha
        · rw [List.getElem_append_right (by simp; omega)] at ha
          simp [acGateOfPair, gateInputs] at ha

-- Well-formedness of `tmCircuit`.
theorem tmCircuit_wellFormed (W n : ℕ) :
    WellFormedCircuit ((tmCircuit tm ι W n).map (acGateOfPair (n := n))) := by
  intro idx hidx a ha
  rw [List.length_map] at hidx
  rw [List.getElem_map] at ha
  have hlenAll := length_allCellGates tm ι W n
  have hlenC := length_tmCircuit tm ι W n
  by_cases hlast : idx = (allCellGates tm ι W n).length
  · subst hlast
    have hget : (tmCircuit tm ι W n)[(allCellGates tm ι W n).length]'(by omega) =
        finalGate tm ι W := by
      simp only [tmCircuit, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
    rw [hget] at ha
    simp only [finalGate, acGateOfPair, gateInputs, List.mem_map, List.mem_range] at ha
    obtain ⟨i, hi, rfl⟩ := ha
    have hlt := lt_blockSize tm
    exact gateIdx_lt_allCellGates tm ι (Nat.lt_succ_self _) hi
      (by have := (cAcceptCell tm ι).isLt; omega)
  · have hltAll : idx < (allCellGates tm ι W n).length := by omega
    have hBpos : 0 < blockSize tm := by have := lt_blockSize tm; omega
    have hSpos : 0 < 2 ^ (W + 2) := Nat.two_pow_pos _
    let cell := idx / blockSize tm
    let o := idx % blockSize tm
    let t := cell / 2 ^ (W + 2)
    let i := cell % 2 ^ (W + 2)
    have ho : o < blockSize tm := Nat.mod_lt _ hBpos
    have hi : i < 2 ^ (W + 2) := Nat.mod_lt _ hSpos
    have hcell_lt : cell < (2 ^ W + 1) * 2 ^ (W + 2) := by
      rw [Nat.div_lt_iff_lt_mul hBpos]; rw [hlenAll] at hltAll; exact hltAll
    have ht : t < 2 ^ W + 1 := by
      rw [Nat.div_lt_iff_lt_mul hSpos]; exact hcell_lt
    have hidxEq : idx = gateIdx tm W t i o := by
      unfold gateIdx
      have h1 : blockSize tm * cell + o = idx := Nat.div_add_mod idx (blockSize tm)
      have h2 : 2 ^ (W + 2) * t + i = cell := Nat.div_add_mod cell (2 ^ (W + 2))
      rw [← h1, ← h2, Nat.mul_comm (2 ^ (W + 2)) t]
    have hget : (tmCircuit tm ι W n)[idx]'hidx =
        (cellGates tm ι W n t i)[o]'(by rw [length_cellGates]; exact ho) := by
      conv_lhs => simp only [hidxEq]
      exact getElem_tmCircuit_cell tm ι ht hi ho
    rw [hget] at ha
    rw [hidxEq]
    exact cellGates_wellFormed tm ι hi ho a ha

end CircuitDef

section Correctness

variable {Symbol : Type} [Inhabited Symbol] [Fintype Symbol]
variable (tm : SingleTapeTM Symbol) (ι : Bool → Symbol)

-- Well-formed circuit evaluation at any gate index equals `gateValue` on the full value list.
private theorem circuitEval_getD {n : ℕ} (C : List (ACGate n)) (hwf : WellFormedCircuit C)
    (assign : Fin n → Bool) (m : ℕ) (hm : m < C.length) :
    (circuitEval C assign).getD m false =
      gateValue (circuitEval C assign) assign (C[m]'hm) := by
  have htake : ∀ k ≤ C.length, circuitEval (C.take k) assign = (circuitEval C assign).take k := by
    intro k hk
    have hsplit : C = C.take k ++ C.drop k := (List.take_append_drop k C).symm
    have hfold : ∀ (l : List (ACGate n)) (acc : List Bool),
        ∃ s, l.foldl (fun vs g => vs ++ [gateValue vs assign g]) acc = acc ++ s := by
      intro l
      induction l with
      | nil => intro acc; exact ⟨[], by simp⟩
      | cons g rest ih =>
        intro acc
        obtain ⟨s, hs⟩ := ih (acc ++ [gateValue acc assign g])
        exact ⟨gateValue acc assign g :: s, by simpa [List.append_assoc] using hs⟩
    obtain ⟨s, hs⟩ := hfold (C.drop k) (circuitEval (C.take k) assign)
    have hC : circuitEval C assign = circuitEval (C.take k) assign ++ s := by
      conv_lhs => rw [hsplit]
      rw [circuitEval, List.foldl_append]
      exact hs
    have hlen : (circuitEval (C.take k) assign).length = k := by
      rw [length_circuitEval, List.length_take, Nat.min_eq_left hk]
    rw [hC, List.take_append_of_le_length hlen.ge]
    exact (List.take_of_length_le hlen.le).symm
  have hm' : m < (circuitEval C assign).length := by rw [length_circuitEval]; exact hm
  have hget : (circuitEval C assign).getD m false =
      gateValue (circuitEval (C.take m) assign) assign (C[m]'hm) := by
    have h1 := htake (m + 1) hm
    have hsplit : C.take (m + 1) = C.take m ++ [C[m]'hm] := List.take_succ_eq_append_getElem hm
    rw [hsplit, circuitEval_append_singleton] at h1
    have hlen : (circuitEval (C.take m) assign).length = m := by
      rw [length_circuitEval, List.length_take, Nat.min_eq_left (Nat.le_of_lt hm)]
    have hcongr := congrArg (fun l => l.getD m false) h1
    have hL : ((circuitEval C assign).take (m + 1)).getD m false =
        (circuitEval C assign).getD m false := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_take_of_lt (Nat.lt_succ_self m)]
    have hR : (circuitEval (C.take m) assign ++
        [gateValue (circuitEval (C.take m) assign) assign (C[m]'hm)]).getD m false =
        gateValue (circuitEval (C.take m) assign) assign (C[m]'hm) := by
      rw [List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by omega), hlen, Nat.sub_self]
      rfl
    rw [← hL, ← hcongr, hR]
  rw [hget]
  have hagree : ∀ a ∈ gateInputs (C[m]'hm),
      (circuitEval (C.take m) assign).getD a false = (circuitEval C assign).getD a false := by
    intro a ha
    have ham : a < m := hwf m hm a ha
    rw [htake m (Nat.le_of_lt hm)]
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_take_of_lt ham]
  cases hg : C[m]'hm with
  | var _ | const _ => rfl
  | notGate a =>
    simp only [gateValue]
    rw [hagree a (by simp [hg, gateInputs])]
  | andGate l =>
    simp only [gateValue]
    have hall : ∀ (l' : List ℕ), (∀ a ∈ l', (circuitEval (C.take m) assign).getD a false =
        (circuitEval C assign).getD a false) →
        l'.all (fun a => (circuitEval (C.take m) assign).getD a false) =
          l'.all (fun a => (circuitEval C assign).getD a false) := by
      intro l' hl'
      induction l' with
      | nil => rfl
      | cons x xs ih =>
        rw [List.all_cons, List.all_cons, hl' x List.mem_cons_self,
          ih (fun y hy => hl' y (List.mem_cons_of_mem x hy))]
    exact hall l fun a ha => hagree a (by simp [hg, gateInputs, ha])
  | orGate l =>
    simp only [gateValue]
    have hany : ∀ (l' : List ℕ), (∀ a ∈ l', (circuitEval (C.take m) assign).getD a false =
        (circuitEval C assign).getD a false) →
        l'.any (fun a => (circuitEval (C.take m) assign).getD a false) =
          l'.any (fun a => (circuitEval C assign).getD a false) := by
      intro l' hl'
      induction l' with
      | nil => rfl
      | cons x xs ih =>
        rw [List.any_cons, List.any_cons, hl' x List.mem_cons_self,
          ih (fun y hy => hl' y (List.mem_cons_of_mem x hy))]
    exact hany l fun a ha => hagree a (by simp [hg, gateInputs, ha])
  | modGate k l =>
    simp only [gateValue]
    split_ifs
    · rfl
    · have hfil : ∀ (l' : List ℕ), (∀ a ∈ l', (circuitEval (C.take m) assign).getD a false =
          (circuitEval C assign).getD a false) →
          l'.filter (fun a => (circuitEval (C.take m) assign).getD a false) =
            l'.filter (fun a => (circuitEval C assign).getD a false) := by
        intro l' hl'
        induction l' with
        | nil => rfl
        | cons x xs ih =>
          rw [List.filter_cons, List.filter_cons, hl' x List.mem_cons_self,
            ih (fun y hy => hl' y (List.mem_cons_of_mem x hy))]
      rw [hfil l fun a ha => hagree a (by simp [hg, gateInputs, ha])]

-- Tracked configuration `(z, c)` with absolute head position `z : ℤ`.
private def stepPosCfg (p : ℤ × tm.Cfg) : ℤ × tm.Cfg :=
  match p.2 with
  | ⟨none, t⟩ => (p.1, ⟨none, t⟩)
  | ⟨some q, t⟩ =>
      let res := tm.tr q t.head
      (p.1 + BiTape.optionMoveOffset res.1.movement,
        ⟨res.2, (t.write res.1.symbol).optionMove res.1.movement⟩)

private def cfgCell (p : ℤ × tm.Cfg) (x : ℤ) : CellState tm :=
  (p.2.BiTape.toTape.nth (x - p.1), if x = p.1 then some p.2.state else none)

private theorem stepPosCfg_abs_le (p : ℤ × tm.Cfg) :
    |(stepPosCfg tm p).1 - p.1| ≤ 1 := by
  rcases p with ⟨z, ⟨_ | q, t⟩⟩
  · simp [stepPosCfg]
  · simp only [stepPosCfg, add_sub_cancel_left]
    exact abs_le.mpr (BiTape.optionMoveOffset_bound (tm.tr q t.head).1.movement)

private theorem iterate_stepPosCfg_abs_le (c₀ : tm.Cfg) (t : ℕ) :
    |((stepPosCfg tm)^[t] (0, c₀)).1| ≤ (t : ℤ) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    have h1 := stepPosCfg_abs_le tm ((stepPosCfg tm)^[t] (0, c₀))
    set cur := ((stepPosCfg tm)^[t] (0, c₀)).1
    set nxt := (stepPosCfg tm ((stepPosCfg tm)^[t] (0, c₀))).1
    have htri : |nxt| ≤ |nxt - cur| + |cur| := by
      have := abs_add_le (nxt - cur) cur
      rwa [sub_add_cancel] at this
    omega

private theorem cfgCell_stepPosCfg (p : ℤ × tm.Cfg) (x : ℤ) :
    cfgCell tm (stepPosCfg tm p) x =
      nextCell tm (cfgCell tm p (x - 1)) (cfgCell tm p x) (cfgCell tm p (x + 1)) := by
  rcases p with ⟨z, ⟨_ | q, t⟩⟩
  · unfold stepPosCfg cfgCell nextCell
    dsimp only
    by_cases hxz : x = z
    · simp [hxz]
    · simp only [hxz, ↓reduceIte]
      split_ifs <;> rfl
  · cases htr : tm.tr q t.head with
    | mk stmt q' =>
      rcases stmt with ⟨wr, dir⟩
      have hstep : stepPosCfg tm (z, ⟨some q, t⟩) =
          (z + BiTape.optionMoveOffset dir, ⟨q', (t.write wr).optionMove dir⟩) := by
        simp [stepPosCfg, htr]
      rw [hstep]
      unfold cfgCell nextCell
      dsimp only
      have hsym : ((t.write wr).optionMove dir).toTape.nth
          (x - (z + BiTape.optionMoveOffset dir)) =
          if x = z then wr else t.toTape.nth (x - z) := by
        rw [BiTape.nth_toTape_write_optionMove]
        have heq : x - (z + BiTape.optionMoveOffset dir) + BiTape.optionMoveOffset dir = x - z := by
          omega
        simp only [heq, sub_eq_zero]
      rw [hsym]
      by_cases hxz : x = z
      · subst hxz
        simp only [sub_self, Tape.nth_zero, BiTape.head_toTape, ↓reduceIte, htr]
        cases dir with
        | none => simp [BiTape.optionMoveOffset]
        | some d => cases d <;> simp [BiTape.optionMoveOffset]
      · simp only [hxz, ↓reduceIte]
        by_cases hL : x - 1 = z
        · have hR : x + 1 ≠ z := by omega
          have hxz' : x = z + 1 := by omega
          simp only [hL, hR, ↓reduceIte, sub_self, Tape.nth_zero, BiTape.head_toTape, htr]
          cases dir with
          | none => simp [BiTape.optionMoveOffset, hxz']
          | some d => cases d <;> simp [BiTape.optionMoveOffset, hxz']
        · by_cases hR : x + 1 = z
          · have hxz' : x = z - 1 := by omega
            simp only [hL, hR, ↓reduceIte, sub_self, Tape.nth_zero, BiTape.head_toTape, htr]
            cases dir with
            | none => simp [BiTape.optionMoveOffset, hxz']
            | some d => cases d <;> simp [BiTape.optionMoveOffset, hxz'] <;> omega
          · simp only [hL, hR, ↓reduceIte]
            have hb := BiTape.optionMoveOffset_bound dir
            have hne : x ≠ z + BiTape.optionMoveOffset dir := by omega
            simp [hne]

private theorem stepPosCfg_of_relatesInSteps {c c' : tm.Cfg} {t : ℕ}
    (h : RelatesInSteps tm.TransitionRelation c c' t) (z : ℤ) :
    ((stepPosCfg tm)^[t] (z, c)).2 = c' := by
  induction h with
  | refl => rfl
  | tail mid last k _ hstep ih =>
    rw [Function.iterate_succ_apply']
    have hmid : ((stepPosCfg tm)^[k] (z, c)).2 = mid := ih
    generalize hp : (stepPosCfg tm)^[k] (z, c) = p at hmid ⊢
    rcases p with ⟨zp, cp⟩
    dsimp only at hmid
    rw [← hmid] at hstep
    rcases cp with ⟨_ | q, tape⟩
    · simp [SingleTapeTM.TransitionRelation, SingleTapeTM.step] at hstep
    · rw [SingleTapeTM.TransitionRelation, SingleTapeTM.step] at hstep
      cases htr : tm.tr q tape.head with
      | mk stmt q' =>
        rcases stmt with ⟨wr, dir⟩
        simp only [htr] at hstep
        simp only [stepPosCfg, htr]
        exact Option.some.inj hstep

private theorem stepPosCfg_halted_fixed {p : ℤ × tm.Cfg} (hh : p.2.state = none) (k : ℕ) :
    (stepPosCfg tm)^[k] p = p := by
  apply Function.iterate_fixed
  rcases p with ⟨z, ⟨_ | q, t⟩⟩
  · rfl
  · cases hh

private theorem stepPosCfg_of_outputsWithinTime {l l' : List Symbol} {T : ℕ}
    (h : tm.OutputsWithinTime l l' T) :
    ((stepPosCfg tm)^[T] (0, tm.initCfg l)).2 = tm.haltCfg l' := by
  obtain ⟨k, hk, hrel⟩ := h
  rw [← Nat.sub_add_cancel hk, Function.iterate_add_apply]
  have h1 := stepPosCfg_of_relatesInSteps tm hrel 0
  have hh : ((stepPosCfg tm)^[k] (0, tm.initCfg l)).2.state = none := by
    rw [h1]; rfl
  rw [stepPosCfg_halted_fixed tm hh, h1]

-- Main tableau invariant: at every `(t, i)` with `t ≤ 2^W`, `i < 2^(W+2)`, wire `c` evaluates to
-- `decide (c = eCell (cfgCell (stepPosCfg^[t] (0, initCfg (w.map ι))) (i - (2^W + 1))))`.
private theorem tmCircuit_eval_wire (hι : Function.Injective ι) {W : ℕ} (hW : 2 ≤ W)
    (w : List Bool) (hw : w.length < 2 ^ W) :
    let C := tmCircuit tm ι W w.length
    let vs := circuitEval (C.map (acGateOfPair (n := w.length))) (fun j => w.getD j.val false)
    ∀ t ≤ 2 ^ W, ∀ i < 2 ^ (W + 2), ∀ c : Fin (numStates tm),
      vs.getD (wireIdx tm W t i c) false =
        decide (c = eCell tm (cfgCell tm ((stepPosCfg tm)^[t] (0, tm.initCfg (w.map ι)))
          ((i : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1))) := by
  intro C vs
  have hwf : WellFormedCircuit (C.map (acGateOfPair (n := w.length))) :=
    tmCircuit_wellFormed tm ι W w.length
  have hlenC : (C.map (acGateOfPair (n := w.length))).length = C.length := List.length_map _
  have hK := two_le_numStates tm
  have hK3 : 2 ≤ (numStates tm) ^ 3 := by
    have : 2 ^ 3 ≤ (numStates tm) ^ 3 := Nat.pow_le_pow_left hK 3; omega
  have hB := lt_blockSize tm
  have hTW : 4 ≤ 2 ^ W := by
    have : 2 ^ 2 ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hW; omega
  have hS : 2 ^ (W + 2) = 4 * 2 ^ W := by rw [pow_add]; ring
  have hcellVal : ∀ (t i o : ℕ) (ht : t < 2 ^ W + 1) (hi : i < 2 ^ (W + 2))
      (ho : o < blockSize tm),
      vs.getD (gateIdx tm W t i o) false =
        gateValue vs (fun j : Fin w.length => w.getD j.val false)
          (acGateOfPair (n := w.length)
            ((cellGates tm ι W w.length t i)[o]'(by rw [length_cellGates]; exact ho))) := by
    intro t i o ht hi ho
    have hlt : gateIdx tm W t i o < (C.map (acGateOfPair (n := w.length))).length := by
      rw [hlenC, length_tmCircuit]
      have h := gateIdx_lt_allCellGates tm ι (n := w.length) ht hi ho
      rw [length_allCellGates] at h
      omega
    rw [circuitEval_getD _ hwf _ _ hlt, List.getElem_map, getElem_tmCircuit_cell tm ι ht hi ho]
  intro t
  induction t with
  | zero =>
    intro _ i hi c
    unfold wireIdx
    have ho : (numStates tm) ^ 3 + c.val < blockSize tm := by have := c.isLt; omega
    rw [hcellVal 0 i _ (Nat.zero_lt_succ _) hi ho]
    have hcfg0 : cfgCell tm (0, tm.initCfg (w.map ι)) ((i : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1) =
        (if 2 ^ W + 1 ≤ i ∧ i < 2 ^ W + 1 + w.length then
            some (ι (w.getD (i - (2 ^ W + 1)) false))
          else none,
         if i = 2 ^ W + 1 then some (some tm.q₀) else none) := by
      unfold cfgCell SingleTapeTM.initCfg
      simp only [sub_zero, BiTape.nth_toTape_mk₁]
      ext1
      · dsimp only
        by_cases hge : 2 ^ W + 1 ≤ i
        · have hnn : 0 ≤ (i : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1 := by omega
          have htoNat : ((i : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1).toNat = i - (2 ^ W + 1) := by omega
          rw [ite_eq_left hnn, htoNat, List.getElem?_map]
          by_cases hlt : i < 2 ^ W + 1 + w.length
          · have hlt' : i - (2 ^ W + 1) < w.length := by omega
            simp [hge, hlt, hlt', List.getD_eq_getElem?_getD]
          · have hge' : w.length ≤ i - (2 ^ W + 1) := by omega
            simp [hge, hlt, List.getElem?_eq_none hge']
        · have hneg : ¬ (0 ≤ (i : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1) := by omega
          rw [ite_eq_right hneg, ite_eq_right (by omega)]
      · dsimp only
        have heq : ((i : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1 = 0) ↔ i = 2 ^ W + 1 := by omega
        by_cases h : i = 2 ^ W + 1
        · rw [ite_eq_left (heq.mpr h), ite_eq_left h]
        · rw [ite_eq_right (mt heq.mp h), ite_eq_right h]
    simp only [Function.iterate_zero, id_eq, hcfg0]
    by_cases hrange : 2 ^ W + 1 ≤ i ∧ i < 2 ^ W + 1 + w.length
    · have hj : i - (2 ^ W + 1) < w.length := by omega
      have hcell : cellGates tm ι W w.length 0 i =
          ([(0, [i - (2 ^ W + 1)]), (2, [gateIdx tm W 0 i 0])] ++
            List.replicate ((numStates tm) ^ 3 - 2) (1, [0])) ++
          ((List.finRange (numStates tm)).map fun c' =>
            if c' = cTrueCell tm ι (decide (i = 2 ^ W + 1)) then (4, [gateIdx tm W 0 i 0])
            else if c' = cFalseCell tm ι (decide (i = 2 ^ W + 1)) then (4, [gateIdx tm W 0 i 1])
            else (1, [0])) ++
          List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm)) (1, [0]) := by
        unfold cellGates; dsimp only; rw [ite_eq_left rfl, ite_eq_left hrange]
      have h0 : vs.getD (gateIdx tm W 0 i 0) false = w.getD (i - (2 ^ W + 1)) false := by
        rw [hcellVal 0 i 0 (Nat.zero_lt_succ _) hi (by omega)]
        have hg0 : (cellGates tm ι W w.length 0 i)[0]'(by rw [length_cellGates]; omega) =
            (0, [i - (2 ^ W + 1)]) := by simp only [hcell]; rfl
        rw [hg0]; simp [acGateOfPair, hj, gateValue]
      have h1 : vs.getD (gateIdx tm W 0 i 1) false = !(w.getD (i - (2 ^ W + 1)) false) := by
        rw [hcellVal 0 i 1 (Nat.zero_lt_succ _) hi (by omega)]
        have hg1 : (cellGates tm ι W w.length 0 i)[1]'(by rw [length_cellGates]; omega) =
            (2, [gateIdx tm W 0 i 0]) := by simp only [hcell]; rfl
        rw [hg1]; simp only [acGateOfPair, gateValue]; rw [h0]
      have hprefLen : ([(0, [i - (2 ^ W + 1)]), (2, [gateIdx tm W 0 i 0])] ++
          List.replicate ((numStates tm) ^ 3 - 2) (1, [0])).length = (numStates tm) ^ 3 := by
        simp; omega
      have hget : (cellGates tm ι W w.length 0 i)[(numStates tm) ^ 3 + c.val]'(by
          rw [length_cellGates]; exact ho) =
          if c = cTrueCell tm ι (decide (i = 2 ^ W + 1)) then (4, [gateIdx tm W 0 i 0])
          else if c = cFalseCell tm ι (decide (i = 2 ^ W + 1)) then (4, [gateIdx tm W 0 i 1])
          else (1, [0]) := by
        have h' : (cellGates tm ι W w.length 0 i)[(numStates tm) ^ 3 + c.val]'(by
            rw [length_cellGates]; exact ho) =
            (([(0, [i - (2 ^ W + 1)]), (2, [gateIdx tm W 0 i 0])] ++
              List.replicate ((numStates tm) ^ 3 - 2) (1, [0])) ++
            ((List.finRange (numStates tm)).map fun c' =>
              if c' = cTrueCell tm ι (decide (i = 2 ^ W + 1)) then (4, [gateIdx tm W 0 i 0])
              else if c' = cFalseCell tm ι (decide (i = 2 ^ W + 1)) then (4, [gateIdx tm W 0 i 1])
              else (1, [0])) ++
            List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm))
              (1, [0]))[(numStates tm) ^ 3 + c.val]'(by
                rw [← hcell, length_cellGates]; exact ho) := by
          simp only [hcell]
        rw [h', List.getElem_append_left (by simp; have := c.isLt; omega),
          List.getElem_append_right (by omega)]
        simp only [hprefLen, Nat.add_sub_cancel_left, List.getElem_map, List.getElem_finRange,
          Fin.cast_mk, Fin.eta]
      rw [hget]
      have hne : cTrueCell tm ι (decide (i = 2 ^ W + 1)) ≠
          cFalseCell tm ι (decide (i = 2 ^ W + 1)) := by
        intro heq
        have := (eCell tm).injective heq
        have hsym := congrArg Prod.fst this
        have hιeq := Option.some.inj hsym
        exact Bool.noConfusion (hι hιeq)
      simp only [List.getD_eq_getElem?_getD] at h0 h1
      cases hbit : w.getD (i - (2 ^ W + 1)) false
      · have htarget : eCell tm (some (ι false),
            if i = 2 ^ W + 1 then some (some tm.q₀) else none) =
            cFalseCell tm ι (decide (i = 2 ^ W + 1)) := by
          unfold cFalseCell; by_cases h : i = 2 ^ W + 1 <;> simp [h]
        rw [ite_eq_left hrange, htarget]
        rw [List.getD_eq_getElem?_getD] at hbit
        rw [hbit] at h0 h1
        by_cases hcT : c = cTrueCell tm ι (decide (i = 2 ^ W + 1))
        · subst hcT; simp [acGateOfPair, gateValue, h0, hne]
        · by_cases hcF : c = cFalseCell tm ι (decide (i = 2 ^ W + 1))
          · subst hcF; simp [hcT, acGateOfPair, gateValue, h1]
          · simp [hcT, hcF, acGateOfPair, gateValue]
      · have htarget : eCell tm (some (ι true),
            if i = 2 ^ W + 1 then some (some tm.q₀) else none) =
            cTrueCell tm ι (decide (i = 2 ^ W + 1)) := by
          unfold cTrueCell; by_cases h : i = 2 ^ W + 1 <;> simp [h]
        rw [ite_eq_left hrange, htarget]
        rw [List.getD_eq_getElem?_getD] at hbit
        rw [hbit] at h0 h1
        by_cases hcT : c = cTrueCell tm ι (decide (i = 2 ^ W + 1))
        · subst hcT; simp [acGateOfPair, gateValue, h0]
        · by_cases hcF : c = cFalseCell tm ι (decide (i = 2 ^ W + 1))
          · subst hcF; simp [hcT, acGateOfPair, gateValue, h1]
          · simp [hcT, hcF, acGateOfPair, gateValue]
    · have hcell : cellGates tm ι W w.length 0 i =
          List.replicate ((numStates tm) ^ 3) (1, [0]) ++
          ((List.finRange (numStates tm)).map fun c' =>
            if c' = cBlankCell tm (decide (i = 2 ^ W + 1)) then (1, [1]) else (1, [0])) ++
          List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm)) (1, [0]) := by
        unfold cellGates; dsimp only; rw [ite_eq_left rfl, ite_eq_right hrange]
      have hget : (cellGates tm ι W w.length 0 i)[(numStates tm) ^ 3 + c.val]'(by
          rw [length_cellGates]; exact ho) =
          if c = cBlankCell tm (decide (i = 2 ^ W + 1)) then (1, [1]) else (1, [0]) := by
        have h' : (cellGates tm ι W w.length 0 i)[(numStates tm) ^ 3 + c.val]'(by
            rw [length_cellGates]; exact ho) =
            (List.replicate ((numStates tm) ^ 3) (1, [0]) ++
            ((List.finRange (numStates tm)).map fun c' =>
              if c' = cBlankCell tm (decide (i = 2 ^ W + 1)) then (1, [1]) else (1, [0])) ++
            List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm))
              (1, [0]))[(numStates tm) ^ 3 + c.val]'(by
                rw [← hcell, length_cellGates]; exact ho) := by
          simp only [hcell]
        rw [h', List.getElem_append_left (by simp),
          List.getElem_append_right (by simp)]
        simp
      rw [hget, ite_eq_right hrange]
      have htarget : eCell tm (none, if i = 2 ^ W + 1 then some (some tm.q₀) else none) =
          cBlankCell tm (decide (i = 2 ^ W + 1)) := by
        unfold cBlankCell; by_cases h : i = 2 ^ W + 1 <;> simp [h]
      rw [htarget]
      by_cases hcB : c = cBlankCell tm (decide (i = 2 ^ W + 1))
      · subst hcB; simp [acGateOfPair, gateValue]
      · simp [hcB, acGateOfPair, gateValue]
  | succ t ih =>
    intro ht1 i hi c
    have ht : t ≤ 2 ^ W := by omega
    have htlt : t + 1 < 2 ^ W + 1 := by omega
    unfold wireIdx
    have ho : (numStates tm) ^ 3 + c.val < blockSize tm := by have := c.isLt; omega
    rw [hcellVal (t + 1) i _ htlt hi ho]
    by_cases hin : 0 < i ∧ i < 2 ^ (W + 2) - 1
    · have hstep : (stepPosCfg tm)^[t + 1] (0, tm.initCfg (w.map ι)) =
          stepPosCfg tm ((stepPosCfg tm)^[t] (0, tm.initCfg (w.map ι))) :=
        Function.iterate_succ_apply' _ _ _
      rw [hstep, cfgCell_stepPosCfg]
      set p := (stepPosCfg tm)^[t] (0, tm.initCfg (w.map ι))
      set a₀ := eCell tm (cfgCell tm p (((i - 1 : ℕ) : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1))
      set b₀ := eCell tm (cfgCell tm p ((i : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1))
      set c₀ := eCell tm (cfgCell tm p (((i + 1 : ℕ) : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1))
      have hxm1 : (i : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1 - 1 =
          ((i - 1 : ℕ) : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1 := by omega
      have hxp1 : (i : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1 + 1 =
          ((i + 1 : ℕ) : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1 := by omega
      have hcell : cellGates tm ι W w.length (t + 1) i =
          ((allTriples tm).map fun q =>
            (3, [wireIdx tm W t (i - 1) q.1,
                 wireIdx tm W t i q.2.1,
                 wireIdx tm W t (i + 1) q.2.2])) ++
          ((List.finRange (numStates tm)).map fun d =>
            (4, (matchingOffsets tm d).map fun o => gateIdx tm W (t + 1) i o)) ++
          List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm)) (1, [0]) := by
        unfold cellGates; dsimp only
        rw [ite_eq_right (Nat.succ_ne_zero t), ite_eq_left hin]
        simp
      have hget : (cellGates tm ι W w.length (t + 1) i)[(numStates tm) ^ 3 + c.val]'(by
          rw [length_cellGates]; exact ho) =
          (4, (matchingOffsets tm c).map fun o => gateIdx tm W (t + 1) i o) := by
        have h' : (cellGates tm ι W w.length (t + 1) i)[(numStates tm) ^ 3 + c.val]'(by
            rw [length_cellGates]; exact ho) =
            (((allTriples tm).map fun q =>
              (3, [wireIdx tm W t (i - 1) q.1,
                   wireIdx tm W t i q.2.1,
                   wireIdx tm W t (i + 1) q.2.2])) ++
            ((List.finRange (numStates tm)).map fun d =>
              (4, (matchingOffsets tm d).map fun o => gateIdx tm W (t + 1) i o)) ++
            List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm))
              (1, [0]))[(numStates tm) ^ 3 + c.val]'(by
                rw [← hcell, length_cellGates]; exact ho) := by
          simp only [hcell]
        rw [h', List.getElem_append_left (by simp [length_allTriples]),
          List.getElem_append_right (by simp [length_allTriples])]
        simp [length_allTriples]
      rw [hget]
      simp only [acGateOfPair, gateValue, List.any_map]
      have htriple : ∀ a b d : Fin (numStates tm),
          vs.getD (gateIdx tm W (t + 1) i (tripleIdx tm a b d)) false =
            (decide (a = a₀) && decide (b = b₀) && decide (d = c₀)) := by
        intro a b d
        have htr_lt : tripleIdx tm a b d < blockSize tm :=
          (tripleIdx_lt tm a b d).trans (by omega)
        rw [hcellVal (t + 1) i (tripleIdx tm a b d) htlt hi htr_lt]
        have hgt : (cellGates tm ι W w.length (t + 1) i)[tripleIdx tm a b d]'(by
            rw [length_cellGates]; exact htr_lt) =
            (3, [wireIdx tm W t (i - 1) a, wireIdx tm W t i b, wireIdx tm W t (i + 1) d]) := by
          have h' : (cellGates tm ι W w.length (t + 1) i)[tripleIdx tm a b d]'(by
              rw [length_cellGates]; exact htr_lt) =
              (((allTriples tm).map fun q =>
                (3, [wireIdx tm W t (i - 1) q.1,
                     wireIdx tm W t i q.2.1,
                     wireIdx tm W t (i + 1) q.2.2])) ++
              ((List.finRange (numStates tm)).map fun d' =>
                (4, (matchingOffsets tm d').map fun o => gateIdx tm W (t + 1) i o)) ++
              List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm))
                (1, [0]))[tripleIdx tm a b d]'(by
                  rw [← hcell, length_cellGates]; exact htr_lt) := by
            simp only [hcell]
          rw [h', List.getElem_append_left
                (by simp only [List.length_append, List.length_map, List.length_finRange,
                      length_allTriples]
                    exact (tripleIdx_lt tm a b d).trans (by omega)),
            List.getElem_append_left
                (by simp only [List.length_map, length_allTriples]
                    exact tripleIdx_lt tm a b d),
            List.getElem_map, getElem_allTriples]
        rw [hgt]
        simp only [acGateOfPair, gateValue, List.all_cons, List.all_nil, Bool.and_true]
        rw [ih ht (i - 1) (by omega) a, ih ht i hi b, ih ht (i + 1) (by omega) d, Bool.and_assoc]
      rw [Bool.eq_iff_iff]
      simp only [List.any_eq_true, Function.comp_apply, matchingOffsets, List.mem_map,
        List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨⟨a, b, d⟩, ⟨_, hmatch⟩, rfl⟩, hval⟩
        rw [htriple] at hval
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hval
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hval
        rw [← hmatch, hxm1, hxp1]
        simp [a₀, b₀, c₀]
      · intro hc
        refine ⟨tripleIdx tm a₀ b₀ c₀, ⟨(a₀, b₀, c₀), ⟨?_, ?_⟩, rfl⟩, ?_⟩
        · unfold allTriples
          simp [List.mem_flatMap, List.mem_map, List.mem_finRange]
        · rw [hc, hxm1, hxp1]
          simp [a₀, b₀, c₀]
        · rw [htriple]; simp
    · have hcell : cellGates tm ι W w.length (t + 1) i =
          List.replicate ((numStates tm) ^ 3) (1, [0]) ++
          ((List.finRange (numStates tm)).map fun c' =>
            if c' = cBlankCell tm false then (1, [1]) else (1, [0])) ++
          List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm)) (1, [0]) := by
        unfold cellGates; dsimp only
        rw [ite_eq_right (Nat.succ_ne_zero t), ite_eq_right hin]
      have hget : (cellGates tm ι W w.length (t + 1) i)[(numStates tm) ^ 3 + c.val]'(by
          rw [length_cellGates]; exact ho) =
          if c = cBlankCell tm false then (1, [1]) else (1, [0]) := by
        have h' : (cellGates tm ι W w.length (t + 1) i)[(numStates tm) ^ 3 + c.val]'(by
            rw [length_cellGates]; exact ho) =
            (List.replicate ((numStates tm) ^ 3) (1, [0]) ++
            ((List.finRange (numStates tm)).map fun c' =>
              if c' = cBlankCell tm false then (1, [1]) else (1, [0])) ++
            List.replicate (blockSize tm - ((numStates tm) ^ 3 + numStates tm))
              (1, [0]))[(numStates tm) ^ 3 + c.val]'(by
                rw [← hcell, length_cellGates]; exact ho) := by
          simp only [hcell]
        rw [h', List.getElem_append_left (by simp),
          List.getElem_append_right (by simp)]
        simp
      rw [hget]
      have hbound : ∀ s ≤ 2 ^ W,
          cfgCell tm ((stepPosCfg tm)^[s] (0, tm.initCfg (w.map ι)))
            ((i : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1) = (none, none) := by
        intro s
        induction s with
        | zero =>
          intro _
          change cfgCell tm (0, tm.initCfg (w.map ι)) ((i : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1) =
            (none, none)
          unfold cfgCell SingleTapeTM.initCfg
          simp only [sub_zero, BiTape.nth_toTape_mk₁]
          rcases (show i = 0 ∨ i = 2 ^ (W + 2) - 1 by omega) with rfl | rfl
          · have h1 : ¬ (0 ≤ ((0 : ℕ) : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1) := by omega
            have h2 : ((0 : ℕ) : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1 ≠ 0 := by omega
            rw [ite_eq_right h1, ite_eq_right h2]
          · have h1 : 0 ≤ ((2 ^ (W + 2) - 1 : ℕ) : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1 := by omega
            have h2 : ((2 ^ (W + 2) - 1 : ℕ) : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1 ≠ 0 := by omega
            have hge : (w.map ι).length ≤
                (((2 ^ (W + 2) - 1 : ℕ) : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1).toNat := by
              rw [List.length_map]; omega
            rw [ite_eq_left h1, ite_eq_right h2, List.getElem?_eq_none hge]
        | succ s ihs =>
          intro hs1
          rw [Function.iterate_succ_apply']
          have hz := iterate_stepPosCfg_abs_le tm (tm.initCfg (w.map ι)) s
          have hPrev := ihs (by omega)
          set ps := (stepPosCfg tm)^[s] (0, tm.initCfg (w.map ι))
          have habs : -(s : ℤ) ≤ ps.1 ∧ ps.1 ≤ (s : ℤ) := abs_le.mp hz
          have hneL : ((i : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1 - 1) ≠ ps.1 := by
            rcases (show i = 0 ∨ i = 2 ^ (W + 2) - 1 by omega) with rfl | rfl <;> omega
          have hneM : ((i : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1) ≠ ps.1 := by
            rcases (show i = 0 ∨ i = 2 ^ (W + 2) - 1 by omega) with rfl | rfl <;> omega
          have hneR : ((i : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1 + 1) ≠ ps.1 := by
            rcases (show i = 0 ∨ i = 2 ^ (W + 2) - 1 by omega) with rfl | rfl <;> omega
          have hsymM : ps.2.BiTape.toTape.nth ((i : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1 - ps.1) = none := by
            have := congrArg Prod.fst hPrev
            simpa [cfgCell] using this
          rw [cfgCell_stepPosCfg]
          unfold cfgCell nextCell
          dsimp only
          rw [ite_eq_right hneM, ite_eq_right hneL, ite_eq_right hneR, hsymM]
          rfl
      rw [hbound (t + 1) ht1]
      change _ = decide (c = cBlankCell tm false)
      by_cases hc : c = cBlankCell tm false
      · subst hc; simp [acGateOfPair, gateValue]
      · simp [hc, acGateOfPair, gateValue]

-- End-to-end correctness of `tmCircuit`: the last gate evaluates to `b` when `tm` outputs `[ι b]`
-- within `2 ^ W` steps.
theorem tmCircuit_eval_last (hι : Function.Injective ι) {W : ℕ} (hW : 2 ≤ W)
    (w : List Bool) (hw : w.length < 2 ^ W) (b : Bool)
    (hout : tm.OutputsWithinTime (w.map ι) [ι b] (2 ^ W)) :
    (circuitEval ((tmCircuit tm ι W w.length).map (acGateOfPair (n := w.length)))
      (fun j => w.getD j.val false)).getLast? = some b := by
  let C := tmCircuit tm ι W w.length
  let vs := circuitEval (C.map (acGateOfPair (n := w.length))) (fun j => w.getD j.val false)
  have hwf : WellFormedCircuit (C.map (acGateOfPair (n := w.length))) :=
    tmCircuit_wellFormed tm ι W w.length
  have hlenC : (C.map (acGateOfPair (n := w.length))).length =
      (allCellGates tm ι W w.length).length + 1 := by
    simp [C, tmCircuit]
  have hlenVs : vs.length = (allCellGates tm ι W w.length).length + 1 := by
    rw [length_circuitEval, hlenC]
  have hlastIdx : (allCellGates tm ι W w.length).length <
      (C.map (acGateOfPair (n := w.length))).length := by omega
  have hlastIdxC : (allCellGates tm ι W w.length).length < C.length := by
    simpa [List.length_map] using hlastIdx
  have hlastEq : vs.getLast? = some (vs.getD (allCellGates tm ι W w.length).length false) := by
    rw [List.getLast?_eq_getElem?, List.getD_eq_getElem?_getD, hlenVs]
    simp only [Nat.add_sub_cancel]
    rw [List.getElem?_eq_getElem (by rw [hlenVs]; exact Nat.lt_succ_self _)]
    rfl
  rw [hlastEq]
  congr 1
  rw [circuitEval_getD _ hwf _ _ hlastIdx, List.getElem_map]
  have hget : C[(allCellGates tm ι W w.length).length]'hlastIdxC = finalGate tm ι W := by
    simp only [C, tmCircuit, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_cons_zero]
  rw [hget]
  simp only [finalGate, acGateOfPair, gateValue, List.any_map]
  have hwire := tmCircuit_eval_wire tm ι hι hW w hw (2 ^ W) le_rfl
  have hfinalCfg := stepPosCfg_of_outputsWithinTime tm hout
  have hzAbs := iterate_stepPosCfg_abs_le tm (tm.initCfg (w.map ι)) (2 ^ W)
  set zFinal := ((stepPosCfg tm)^[2 ^ W] (0, tm.initCfg (w.map ι))).1
  have hS : 2 ^ (W + 2) = 4 * 2 ^ W := by rw [pow_add]; ring
  have hTW : 4 ≤ 2 ^ W := by
    have : 2 ^ 2 ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hW; omega
  have hzRange : -((2 ^ W : ℕ) : ℤ) ≤ zFinal ∧ zFinal ≤ ((2 ^ W : ℕ) : ℤ) := abs_le.mp hzAbs
  let iStar : ℕ := (zFinal + ((2 ^ W : ℕ) : ℤ) + 1).toNat
  have hiStar_lt : iStar < 2 ^ (W + 2) := by
    dsimp only [iStar]; omega
  have hiStar_eq : (iStar : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1 = zFinal := by
    dsimp only [iStar]; omega
  rw [Bool.eq_iff_iff]
  simp only [List.any_eq_true, List.mem_range, Function.comp_apply]
  constructor
  · rintro ⟨i, hi, hval⟩
    rw [hwire i hi (cAcceptCell tm ι)] at hval
    have hcell := (eCell tm).injective (of_decide_eq_true hval)
    have hcell' : (some (ι true), some none) =
        cfgCell tm ((stepPosCfg tm)^[2 ^ W] (0, tm.initCfg (w.map ι)))
          ((i : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1) := hcell
    unfold cfgCell at hcell'
    have h2 := congrArg Prod.snd hcell'
    dsimp only at h2
    have hxz : (i : ℤ) - ((2 ^ W : ℕ) : ℤ) - 1 = zFinal := by
      by_contra hne
      rw [ite_eq_right hne] at h2
      cases h2
    have h1 := congrArg Prod.fst hcell'
    dsimp only at h1
    rw [hxz, sub_self, Tape.nth_zero, BiTape.head_toTape, hfinalCfg] at h1
    simp only [SingleTapeTM.haltCfg, BiTape.mk₁] at h1
    exact (hι (Option.some.inj h1)).symm
  · intro hb
    subst hb
    refine ⟨iStar, hiStar_lt, ?_⟩
    rw [hwire iStar hiStar_lt (cAcceptCell tm ι)]
    rw [decide_eq_true_iff]
    unfold cAcceptCell cfgCell
    apply congrArg (eCell tm)
    ext1
    · dsimp only
      rw [hiStar_eq, sub_self, Tape.nth_zero, BiTape.head_toTape, hfinalCfg]
      simp [SingleTapeTM.haltCfg, BiTape.mk₁]
    · dsimp only
      rw [ite_eq_left hiStar_eq, hfinalCfg]
      rfl

-- Polynomial-to-power-of-two width bound: for any polynomial `p`, there exist constants `d ≥ 1`
-- and `k₀ ≥ 2` such that for every `n`, setting `W = d * (Nat.log 2 (n + 1) + 1) + k₀` gives
-- `2 ≤ W`, `n < 2 ^ W`, and `p.eval n ≤ 2 ^ W`.
theorem exists_width_params (p : Polynomial ℕ) :
    ∃ d k₀ : ℕ, 1 ≤ d ∧ 2 ≤ k₀ ∧ ∀ n : ℕ,
      let W := d * (Nat.log 2 (n + 1) + 1) + k₀
      2 ≤ W ∧ n < 2 ^ W ∧ p.eval n ≤ 2 ^ W := by
  let deg := p.natDegree
  let C := (p.support.sum fun i => p.coeff i) + 1
  let d := max 1 deg
  let k₀ := max 2 (Nat.log 2 C + 1)
  refine ⟨d, k₀, le_max_left _ _, le_max_left _ _, fun n => ?_⟩
  set m := Nat.log 2 (n + 1) + 1
  set W := d * m + k₀
  have hm : n + 1 < 2 ^ m := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + 1)
  have hC : C < 2 ^ k₀ := by
    have := Nat.lt_pow_succ_log_self (by decide : 1 < 2) C
    exact this.trans_le (Nat.pow_le_pow_right (by decide) (le_max_right _ _))
  have h2W : 2 ≤ W := by have : 2 ≤ k₀ := le_max_left _ _; omega
  have hnW : n < 2 ^ W := by
    have hmW : m ≤ W := by
      have : 1 ≤ d := le_max_left _ _
      have : 1 * m ≤ d * m := Nat.mul_le_mul_right m this
      omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hmW
    omega
  have hp : p.eval n ≤ C * (n + 1) ^ d := by
    rw [Polynomial.eval_eq_sum]
    calc ∑ i ∈ p.support, p.coeff i * n ^ i
        ≤ ∑ i ∈ p.support, p.coeff i * (n + 1) ^ d := by
          refine Finset.sum_le_sum fun i hi => Nat.mul_le_mul_left _ ?_
          have hid : i ≤ d := (Polynomial.le_natDegree_of_mem_supp i hi).trans (le_max_right _ _)
          exact (Nat.pow_le_pow_left (Nat.le_succ n) i).trans
            (Nat.pow_le_pow_right (Nat.succ_pos n) hid)
      _ = (∑ i ∈ p.support, p.coeff i) * (n + 1) ^ d := (Finset.sum_mul ..).symm
      _ ≤ C * (n + 1) ^ d := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hpW : p.eval n ≤ 2 ^ W := by
    calc p.eval n
        ≤ C * (n + 1) ^ d := hp
      _ ≤ 2 ^ k₀ * (2 ^ m) ^ d :=
          Nat.mul_le_mul hC.le (Nat.pow_le_pow_left hm.le d)
      _ = 2 ^ k₀ * 2 ^ (m * d) := by rw [← pow_mul]
      _ = 2 ^ (d * m + k₀) := by rw [← pow_add, Nat.mul_comm, Nat.add_comm]
  exact ⟨h2W, hnW, hpW⟩

end Correctness

end MetaMathlibExt.Complexity.KeyTheorems.CircuitValuePComplete.Internal.Tableau
