/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.BPPSubsetBQP.MachineStep
public import CSLibExt.Complexity.KeyTheorems.BPPSubsetBQP.Preparation
public import CSLibExt.Computability.Complexity.CookLevin.Hardness

/-!
# Input and coin wires for a two-string verifier

The physical layout is the input, a zero separator wire and the coins, followed by their
complements. This realizes the initial machine tableau without guessing any work bits.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP

section

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates Simulation Nand
namespace Compiler

/-- Number of wires occupied by the input, separator, and random bits. -/
def raw (n m : ℕ) := n + 1 + m

/-- Repeated-operand NANDs store a complement of every initial wire. -/
def complements (d : ℕ) : List (ℕ × ℕ) := (List.range d).map fun i => (i, i)

/-- The first complement instructions are well-formed whenever their number does not exceed the
starting width. -/
theorem compPrefix (d j : ℕ) (h : j ≤ d) : Valid d (complements j) := by
  induction j with
  | zero => trivial
  | succ j ih =>
    rw [complements, List.range_succ, List.map_append, valid_append]
    refine ⟨ih (by omega), ?_⟩
    simp only [List.length_map, List.length_range, List.map_singleton, Valid]
    exact ⟨by omega, by omega, trivial⟩

/-- The complement instruction for wire `i` stores its negation at offset `d + i`. -/
theorem compSpec (d : ℕ) (v : ℕ → Bool) (j i : ℕ) (hj : j ≤ d) (hi : i < j) :
    evalTape d (complements j) v (d + i) = !v i := by
  induction j with
  | zero => omega
  | succ j ih =>
    simp only [complements, List.range_succ, List.map_append, eval_append, List.length_map,
      List.length_range, List.map_singleton, evalTape]
    by_cases e : i = j
    · subst j
      rw [Function.update_self, eval_keeps _ _ _ _ (Or.inl (by omega))]; simp
    · rw [Function.update_of_ne (by omega)]; exact ih (by omega) (by omega)

/-- The two physical locations of a bit are its original wire and its stored complement. -/
def loc (d i : ℕ) (neg : Bool) : ℕ := if neg then d + i else i

/-- Select the separator wire or its complement to read a constant. -/
def constantLoc (n m : ℕ) (b : Bool) : ℕ := loc (raw n m) n b

/-- Select a constant, bit or negated bit by the values of a unary truth table. -/
def unaryLoc (n m i : ℕ) (whenZero whenOne : Bool) : ℕ :=
  if whenZero = whenOne then constantLoc n m whenZero else loc (raw n m) i whenZero

/-- Both constant wires precede the first tableau wire. -/
theorem const_lt (n m : ℕ) (b : Bool) : constantLoc n m b < 2 * raw n m := by
  cases b <;> simp [constantLoc, loc, raw] <;> omega

/-- The wire realizing a unary Boolean function on a raw input lies in the input and complement
region. -/
theorem unary_lt (n m i : ℕ) (hi : i < raw n m) (a b : Bool) :
    unaryLoc n m i a b < 2 * raw n m := by
  by_cases he : a = b
  · simpa only [unaryLoc, ite_eq_left he] using const_lt n m a
  · have hraw : 0 < raw n m := Nat.zero_lt_of_lt hi
    cases a <;> simp only [unaryLoc, ite_eq_right he, loc, ite_false, ite_true,
      Bool.false_eq_true] <;> omega

/-- When the separator starts at zero the two constant wires hold false and true, respectively. -/
theorem const_val {n m : ℕ} (v : ℕ → Bool) (hn : v n = false) (b : Bool) :
    evalTape (raw n m) (complements (raw n m)) v (constantLoc n m b) = b := by
  have hi : n < raw n m := by unfold raw; omega
  cases b with
  | false => exact (eval_keeps _ _ _ _ (Or.inl hi)).trans hn
  | true => change evalTape _ _ _ (raw n m + n) = true; rw [compSpec _ _ _ _ le_rfl hi, hn]; rfl

/-- The chosen wire holds the result of the specified two-entry truth table on the input bit. -/
theorem unary_val {n m i : ℕ} (v : ℕ → Bool) (hn : v n = false) (hi : i < raw n m) (a b : Bool) :
    evalTape (raw n m) (complements (raw n m)) v (unaryLoc n m i a b) = if v i then b else a := by
  cases a <;> cases b <;> simp only [unaryLoc, ite_true, Bool.false_eq_true, Bool.true_eq_false,
    ite_false, loc, const_val v hn, Bool.ite_true_right, Bool.ite_false_right] <;>
    first
      | rw [compSpec _ _ _ _ le_rfl hi]; cases v i <;> rfl
      | rw [eval_keeps _ _ _ _ (Or.inl hi)]; cases v i <;> rfl
      | cases v i <;> rfl

/-- Reading bit `i` of the little-endian basis index returns input bit `i`, defaulting to false
past the input. -/
theorem input_bits (x : List Bool) (i : ℕ) : decide (qBit i (qNumOf x) = 1) = x.getD i false := by
  induction x generalizing i with
  | nil => simp [qNumOf, qBit]
  | cons b x ih =>
    cases i with
    | zero => cases b <;> simp [qNumOf, qBit]
    | succ j =>
      have h : qBit (j + 1) (qNumOf (b :: x)) = qBit j (qNumOf x) := by
        apply Fin.ext
        have hdiv : qNumOf (b :: x) / 2 = qNumOf x := by cases b <;> simp [qNumOf]; omega
        simp only [qBit, pow_succ', ← Nat.div_div_eq_div_mul, hdiv]
      rw [h, ih]; rfl

end Compiler

end

section

open Turing Cslib.Complexity.CookLevin.Situation Cslib.Complexity.DenseSAT
open Tableau Nand Simulation Cslib.Complexity.Classes
namespace Compiler
variable {R : List Bool × List Bool → Bool}
/-- A polynomial-time verifier on separated pairs of bit strings. -/
abbrev Ver (R : List Bool × List Bool → Bool) := TM2ComputableInPolyTime Verifier.pairEncode
    (fun b : Bool => [b]) R
variable (V : Ver R) (E : Enc V.tm)

/-- The verifier input word over its own input-stack alphabet. -/
def word (x r : List Bool) := (Verifier.pairEncode (x, r)).map V.inputAlphabet.invFun

/-- The separator encoding uses one symbol per input bit and coin bit, plus a single separator. -/
theorem word_len (x r : List Bool) : (word V x r).length = raw x.length r.length := by
  simp [word, Verifier.pairEncode, raw]; omega

/-- One-hot symbol number corresponding to a tagged input symbol. -/
def symbolCode (a : Verifier.G) := E.enc V.tm.k₀ (V.inputAlphabet.symm a)

/-- Source address for a bit of the initial row of the verifier tableau. -/
def initial (n m z : ℕ) : ℕ :=
  let c := roleS E z
  let k := roleK E z
  let j := roleJ E z
  let b := roleB E z
  if c < E.A0 then constantLoc n m (decide (c = E.lc (some V.tm.main, V.tm.initialState)))
  else if k ≠ E.kc V.tm.k₀ then constantLoc n m (decide (b = 0))
  else if j < n then unaryLoc n m j (decide (b = symbolCode V E (.inl false))) (decide (b =
      symbolCode V E (.inl true)))
  else if j = n then constantLoc n m (decide (b = symbolCode V E (.inr none)))
  else if j < raw n m then unaryLoc n m j (decide (b = symbolCode V E (.inr (some false))))
      (decide (b = symbolCode V E (.inr (some true))))
  else constantLoc n m (decide (b = 0))

/-- Every physical wire referenced by the initial row is in the input and complement region. -/
theorem initial_lt (n m z : ℕ) : initial V E n m z < 2 * raw n m := by
  unfold initial; dsimp only; split_ifs <;> first
    | apply const_lt
    | apply unary_lt; unfold raw at *; omega

/-- Every cell outside the input stack initially has the empty-cell code. -/
theorem init_other (s : List (V.tm.Γ V.tm.k₀)) (k j : ℕ) (hk : k < E.KK)
    (hne : k ≠ E.kc V.tm.k₀) : E.cell (initList V.tm s) k j = 0 := by
  have hd : E.kd k ≠ V.tm.k₀ := by intro e; exact hne ((E.kc_kd k hk).symm.trans (congrArg E.kc e))
  simp [Enc.cell, initList, hd]

/-- A cell of the initial input stack holds a left-tagged input bit, the separator, a right-tagged
coin bit or the empty code according to its position. -/
theorem word_get_symbol (x r : List Bool) (j : ℕ) :
    ((word V x r)[j]?).elim 0 (E.enc V.tm.k₀) =
      if j < x.length then symbolCode V E (.inl (x.getD j false))
      else if j = x.length then symbolCode V E (.inr none)
      else if j < raw x.length r.length then symbolCode V E (.inr (some (r.getD (j -
          (x.length + 1)) false))) else 0 := by
  unfold word Verifier.pairEncode
  rw [List.getElem?_map]
  by_cases h : j < x.length
  · rw [List.getElem?_append_left (by simpa using h)]
    simp [h, List.getD_eq_getElem?_getD, symbolCode]
  · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt h)]
    simp only [List.length_map]
    by_cases he : j = x.length
    · subst j; simp [symbolCode]
    · have hj : j - x.length = (j - (x.length + 1)) + 1 := by omega
      rw [hj, List.getElem?_cons_succ, List.getElem?_map]
      by_cases hr : j < raw x.length r.length
      · have hb : j - (x.length + 1) < r.length := by unfold raw at hr; omega
        simp [h, he, hr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hb, symbolCode]
      · have hb : r.length ≤ j - (x.length + 1) := by unfold raw at hr; omega
        simp [h, he, hr, List.getElem?_eq_none hb]

/-- The routed initial wire agrees with the corresponding field of the verifier's one-hot starting
configuration. -/
theorem initial_spec (x r : List Bool) (v : ℕ → Bool) (hn : v x.length = false)
    (hx : ∀ i < x.length, v i = x.getD i false)
    (hr : ∀ i < r.length, v (x.length + 1 + i) = r.getD i false) (z : ℕ) :
    let d := raw x.length r.length
    evalTape d (complements d) v (initial V E x.length r.length z) =
      flatten E (encodeRow E (initList V.tm (word V x r))) z := by
  dsimp only
  by_cases hS : roleS E z < E.A0
  · simp only [initial, flatten, hS, ite_true, const_val v hn]; rfl
  · have hK := roleK_lt E z (by omega)
    simp only [initial, flatten, hS, ite_false, encodeRow]
    by_cases hk : roleK E z = E.kc V.tm.k₀
    · simp only [hk, ne_self_iff_false, ite_false]
      rw [E.cell_kc]
      have hs : (initList V.tm (word V x r)).stk V.tm.k₀ = word V x r := by simp [initList]
      rw [hs, word_get_symbol]
      by_cases hj : roleJ E z < x.length
      · have hd : roleJ E z < raw x.length r.length := by unfold raw; omega
        rw [ite_eq_left hj, ite_eq_left hj, unary_val v hn hd, hx _ hj]
        cases x.getD (roleJ E z) false <;> rfl
      · simp only [ite_eq_right hj]
        by_cases he : roleJ E z = x.length
        · simp only [he, ite_true, const_val v hn]
        · simp only [ite_eq_right he]
          by_cases hlt : roleJ E z < raw x.length r.length
          · let off := roleJ E z - (x.length + 1)
            have ho : off < r.length := by unfold off; unfold raw at hlt; omega
            have hi : x.length + 1 + off = roleJ E z := by unfold off; omega
            have hbit := hr off ho
            rw [hi] at hbit
            rw [ite_eq_left hlt, ite_eq_left hlt, unary_val v hn hlt, hbit]
            change (if r.getD off false then _ else _) = decide (_ =
                symbolCode V E (.inr (some (r.getD off false))))
            cases r.getD off false <;> rfl
          · simp [hlt, const_val v hn]
    · simp [hk, init_other V E _ _ _ hK hk, const_val v hn]

end Compiler

end

section

open Simulation Nand Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates
namespace Compiler

/-- Basis index of one input and one assignment of the fresh coin qubits. -/
def seed {m : ℕ} (x : List Bool) (a : ℕ) (f : Fin m → Fin 2) :=
  assignCoins m (x.length + 1) f (bqpInitIndex x a)

/-- The randomized block of a seed basis index contains exactly the assigned coin digits. -/
theorem seed_coin {m : ℕ} (x : List Bool) (a : ℕ) (hw : raw x.length m ≤ x.length + a)
    (f : Fin m → Fin 2) (i : Fin m) :
    readBit (x.length + 1 + i.val) (seed x a f) = finTwoEquiv (f i) := by
  unfold readBit seed
  rw [assign_read _ _ hw]
  generalize f i = b
  fin_cases b <;> rfl

/-- Writing the seed leaves all original input bits unchanged. -/
theorem seed_input {m : ℕ} (x : List Bool) (a : ℕ) (f : Fin m → Fin 2) (i : ℕ) (hi : i < x.length) :
    readBit i (seed x a f) = x.getD i false := by
  unfold readBit seed; rw [assign_other _ _ _ _ _ (Or.inl (by omega))]; exact input_bits x i

/-- The separator bit immediately following the input is still zero after coin preparation. -/
theorem seed_gap {m : ℕ} (x : List Bool) (a : ℕ) (f : Fin m → Fin 2) :
    readBit x.length (seed x a f) = false := by
  unfold readBit seed; rw [assign_other _ _ _ _ _ (Or.inl (by omega)), init_high _ _ _ le_rfl]; rfl

/-- All wires above the input, separator and coin region are clean on each seed branch. -/
theorem seed_high {m : ℕ} (x : List Bool) (a : ℕ) (f : Fin m → Fin 2) (i : ℕ) (h :
    raw x.length m ≤ i) :
    readBit i (seed x a f) = false := by
  unfold raw at h
  unfold readBit seed; rw [assign_other _ _ _ _ _ (Or.inr h), init_high _ _ _ (by omega)]; rfl

/-- Reading the coin wires in order yields the verifier's random string in `List.ofFn` order. -/
theorem seed_list {m : ℕ} (x : List Bool) (a : ℕ) (hw : raw x.length m ≤ x.length + a) (f :
    Fin m → Fin 2) :
    ∀ i < (List.ofFn (fun j => finTwoEquiv (f j))).length,
      readBit (x.length + 1 + i) (seed x a f) =
        (List.ofFn (fun j => finTwoEquiv (f j))).getD i false := by
  intro i hi
  rw [List.getD_eq_getElem _ _ hi, List.getElem_ofFn]
  exact seed_coin x a hw f ⟨i, by simpa using hi⟩

end Compiler

end

end MetaMathlibExt.Complexity.KeyTheorems.BPPSubsetBQP
