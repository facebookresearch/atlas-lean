/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.UniformRefutersDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.NPComplete.CircuitSatDefs
import CSLibExt.Complexity.NPComplete.CircuitSatMemNP
import CSLibExt.Computability.Complexity.UniformCircuits
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLoops
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import CSLibExt.Complexity.KeyTheorems.PHCollapse

/-! Co-nondeterministic circuits for an NP problem with the input hard-wired. -/

set_option autoImplicit false

namespace Cslib.UniformRefutersWanted.Internal

open Cslib.Circuits MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.CircuitSat
open Cslib.Complexity.PolynomialEncoding

/-! ### From CIRCUIT SAT gate lists to De Morgan programs -/

-- The circuit inputs are `n` ordinary inputs followed by `W` witness inputs. Three gates come
-- first: `0` is the negation of input `0`, `1` is the constant false and `2` the constant true.
-- The CIRCUIT SAT gate at position `j` becomes the gate `3 + j`.

-- The wire read by the reference `r` of the gate at position `j`: witness input `r` if `r < W`,
-- the earlier gate `r - W` if it exists, and the constant false otherwise.
private def refWire (n W j r : ℕ) : Wire (n + W) (3 + j) :=
  if hr : r < W then .input ⟨n + r, by omega⟩
  else if hj : r - W < j then .gate ⟨3 + (r - W), by omega⟩
  else .gate ⟨1, by omega⟩

-- The wire carrying witness bit `a`, or the constant false when `a ≥ W`.
private def varWire (n W j a : ℕ) : Wire (n + W) (3 + j) :=
  if ha : a < W then .input ⟨n + a, by omega⟩ else .gate ⟨1, by omega⟩

-- The wire carrying the constant false.
private def falseWire (n W j : ℕ) : Wire (n + W) (3 + j) := .gate ⟨1, by omega⟩

-- The De Morgan line computing the CIRCUIT SAT gate `g` at position `j`.
private def lineOf (n W j : ℕ) (g : ℕ × ℕ × ℕ) : Line signature (n + W) (3 + j) :=
  match g.1 with
  | 0 => ⟨Gate.and, ![refWire n W j g.2.1, refWire n W j g.2.2]⟩
  | 1 => ⟨Gate.or, ![refWire n W j g.2.1, refWire n W j g.2.2]⟩
  | 2 => ⟨Gate.not, ![refWire n W j g.2.1]⟩
  | 3 => ⟨Gate.and, ![varWire n W j g.2.1, varWire n W j g.2.1]⟩
  | 4 => ⟨Gate.not, ![falseWire n W j]⟩
  | _ => ⟨Gate.and, ![falseWire n W j, falseWire n W j]⟩

-- The three constant-making gates.
private def prefixProg (n W : ℕ) (hn : 0 < n) : Program signature (n + W) 3 :=
  .gate (.gate (.gate .empty ⟨Gate.not, ![.input ⟨0, by omega⟩]⟩)
    ⟨Gate.and, ![.input ⟨0, by omega⟩, .gate 0]⟩) ⟨Gate.not, ![.gate 1]⟩

-- The program of the gates `rgs`, listed from the last to the first.
private def progRev (n W : ℕ) (hn : 0 < n) :
    (rgs : List (ℕ × ℕ × ℕ)) → Program signature (n + W) (3 + rgs.length)
  | [] => prefixProg n W hn
  | g :: rgs => .gate (progRev n W hn rgs) (lineOf n W rgs.length g)

-- The co-nondeterministic circuit of the gate list `gs` with `W` witness inputs; its output is
-- the last gate.
private def coCircuitOf (n W : ℕ) (hn : 0 < n) (gs : List (ℕ × ℕ × ℕ)) : CoCircuit n :=
  ⟨W, ⟨progRev n W hn gs.reverse, fun _ => .gate ⟨2 + gs.reverse.length, by omega⟩⟩⟩

/-! ### Evaluation -/

private theorem evalCircuit_append (z : List Bool) (gs : List (ℕ × ℕ × ℕ)) (g : ℕ × ℕ × ℕ) :
    EvalCircuit z (gs ++ [g]) = EvalCircuit z gs ++ [GateValue z (EvalCircuit z gs) g] := by
  simp [EvalCircuit, List.foldl_append]

-- The witness assignment read from the circuit inputs.
private def witnessOf (n W : ℕ) (inp : Fin (n + W) → Bool) : List Bool :=
  List.ofFn fun r : Fin W => inp ⟨n + r, by omega⟩

private theorem length_witnessOf (n W : ℕ) (inp : Fin (n + W) → Bool) :
    (witnessOf n W inp).length = W := by
  simp [witnessOf]

private theorem witnessOf_getD (n W : ℕ) (inp : Fin (n + W) → Bool) {r : ℕ} (hr : r < W) :
    (witnessOf n W inp).getD r false = inp ⟨n + r, by omega⟩ := by
  simp [witnessOf, List.getD_eq_getElem?_getD, hr]

section Lines

variable {n W j : ℕ} {inp : Fin (n + W) → Bool} {prior : Fin (3 + j) → Bool} {vals : List Bool}

private theorem elim_refWire (hprior₁ : prior ⟨1, by omega⟩ = false)
    (hprior : ∀ (i : ℕ) (hi : i < j), prior ⟨3 + i, by omega⟩ = vals.getD i false)
    (hvals : vals.length = j) (r : ℕ) :
    Wire.elim inp prior (refWire n W j r) = CircuitRef (witnessOf n W inp) vals r := by
  unfold refWire CircuitRef
  rw [length_witnessOf]
  split_ifs with h₁ h₂
  · rw [witnessOf_getD _ _ _ h₁]; rfl
  · simp [hprior _ h₂]
  · simp only [Wire.elim_gate, hprior₁]
    rw [List.getD_eq_default _ _ (by omega)]

private theorem elim_varWire (hprior₁ : prior ⟨1, by omega⟩ = false) (a : ℕ) :
    Wire.elim inp prior (varWire n W j a) = (witnessOf n W inp).getD a false := by
  unfold varWire
  split_ifs with h
  · rw [witnessOf_getD _ _ _ h]; rfl
  · simp only [Wire.elim_gate, hprior₁]
    rw [List.getD_eq_default _ _ (by rw [length_witnessOf]; omega)]

private theorem eval_lineOf (hprior₁ : prior ⟨1, by omega⟩ = false)
    (hprior : ∀ (i : ℕ) (hi : i < j), prior ⟨3 + i, by omega⟩ = vals.getD i false)
    (hvals : vals.length = j) (g : ℕ × ℕ × ℕ) :
    (lineOf n W j g).eval interpretation inp prior = GateValue (witnessOf n W inp) vals g := by
  obtain ⟨o, a, b⟩ := g
  have hr := elim_refWire (inp := inp) hprior₁ hprior hvals
  have hv := elim_varWire (inp := inp) (prior := prior) hprior₁
  have hf : Wire.elim inp prior (falseWire n W j) = false := hprior₁
  rcases o with _ | _ | _ | _ | _ | o
  · change (Wire.elim inp prior (refWire n W j a) && Wire.elim inp prior (refWire n W j b)) =
      (CircuitRef (witnessOf n W inp) vals a && CircuitRef (witnessOf n W inp) vals b)
    rw [hr, hr]
  · change (Wire.elim inp prior (refWire n W j a) || Wire.elim inp prior (refWire n W j b)) =
      (CircuitRef (witnessOf n W inp) vals a || CircuitRef (witnessOf n W inp) vals b)
    rw [hr, hr]
  · change (!Wire.elim inp prior (refWire n W j a)) = !CircuitRef (witnessOf n W inp) vals a
    rw [hr]
  · change (Wire.elim inp prior (varWire n W j a) && Wire.elim inp prior (varWire n W j a)) =
      (witnessOf n W inp).getD a false
    rw [hv, Bool.and_self]
  · change (!Wire.elim inp prior (falseWire n W j)) = true
    rw [hf]; rfl
  · change (Wire.elim inp prior (falseWire n W j) && Wire.elim inp prior (falseWire n W j)) =
      false
    rw [hf]; rfl

end Lines

private theorem eval_prefixProg (n W : ℕ) (hn : 0 < n) (inp : Fin (n + W) → Bool) :
    (prefixProg n W hn).eval interpretation inp ⟨1, by omega⟩ = false ∧
      (prefixProg n W hn).eval interpretation inp ⟨2, by omega⟩ = true := by
  let P₁ : Program signature (n + W) 1 := .gate .empty ⟨Gate.not, ![.input ⟨0, by omega⟩]⟩
  let P₂ : Program signature (n + W) 2 := .gate P₁ ⟨Gate.and, ![.input ⟨0, by omega⟩, .gate 0]⟩
  have e₁ : P₁.eval interpretation inp 0 = !inp ⟨0, by omega⟩ :=
    Program.eval_gate_last (gateCount := 0) .empty _ interpretation inp
  have e₂ : P₂.eval interpretation inp 1 = false := by
    refine (Program.eval_gate_last P₁ ⟨Gate.and, ![.input ⟨0, by omega⟩, .gate 0]⟩
      interpretation inp).trans ?_
    change (inp ⟨0, by omega⟩ && P₁.eval interpretation inp 0) = false
    rw [e₁, Bool.and_not_self]
  refine ⟨(Program.eval_gate_castSucc P₂ ⟨Gate.not, ![.gate 1]⟩ interpretation inp 1).trans e₂,
    (Program.eval_gate_last P₂ ⟨Gate.not, ![.gate 1]⟩ interpretation inp).trans ?_⟩
  change (!P₂.eval interpretation inp 1) = true
  rw [e₂]; rfl

-- The gates of the program take the CIRCUIT SAT values, after the three constant gates.
private theorem eval_progRev (n W : ℕ) (hn : 0 < n) (inp : Fin (n + W) → Bool) :
    ∀ rgs : List (ℕ × ℕ × ℕ),
      (progRev n W hn rgs).eval interpretation inp ⟨1, by omega⟩ = false ∧
      ∀ (i : ℕ) (hi : i < rgs.length), (progRev n W hn rgs).eval interpretation inp
        ⟨3 + i, by omega⟩ = (EvalCircuit (witnessOf n W inp) rgs.reverse).getD i false
  | [] => ⟨(eval_prefixProg n W hn inp).1, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | g :: rgs => by
    obtain ⟨h₁, h⟩ := eval_progRev n W hn inp rgs
    have hlen := length_evalCircuit (witnessOf n W inp) rgs.reverse
    rw [List.length_reverse] at hlen
    refine ⟨?_, fun i hi => ?_⟩
    · rw [progRev]
      have := Program.eval_gate_castSucc (progRev n W hn rgs) (lineOf n W rgs.length g)
        interpretation inp ⟨1, by omega⟩
      exact this.trans h₁
    · rw [List.reverse_cons, evalCircuit_append]
      rcases Nat.lt_or_ge i rgs.length with hi' | hi'
      · rw [progRev]
        have := Program.eval_gate_castSucc (progRev n W hn rgs) (lineOf n W rgs.length g)
          interpretation inp ⟨3 + i, by omega⟩
        refine this.trans ((h i hi').trans ?_)
        rw [List.getD_append _ _ _ _ (by omega)]
      · obtain rfl : i = rgs.length := by simp at hi; omega
        rw [progRev]
        have := Program.eval_gate_last (progRev n W hn rgs) (lineOf n W rgs.length g)
          interpretation inp
        refine this.trans ?_
        rw [List.getD_append_right _ _ _ _ (by omega), hlen, Nat.sub_self]
        simp only [List.getD_cons_zero]
        exact eval_lineOf h₁ (fun i hi => h i hi) hlen g

private theorem eval_coCircuitOf (n W : ℕ) (hn : 0 < n) (gs : List (ℕ × ℕ × ℕ)) (hgs : gs ≠ [])
    (w : List Bool) :
    (coCircuitOf n W hn gs).eval w = true ↔
      ∀ z : Fin W → Bool, (EvalCircuit (List.ofFn z) gs).getD (gs.length - 1) false = true := by
  classical
  unfold CoCircuit.eval
  rw [decide_eq_true_iff]
  refine forall_congr' fun z => ?_
  set inp : Fin (n + W) → Bool := fun i => if h : i.val < n then w.getD i.val false
    else z ⟨i.val - n, Nat.sub_lt_left_of_lt_add (Nat.le_of_not_lt h) i.isLt⟩ with hinp
  have hw : witnessOf n W inp = List.ofFn z := by
    simp only [witnessOf, hinp]
    congr 1
    funext r
    simp
    rfl
  have hlen : 0 < gs.length := List.length_pos_of_ne_nil hgs
  have h := (eval_progRev n W hn inp gs.reverse).2 (gs.length - 1)
    (by rw [List.length_reverse]; omega)
  rw [List.reverse_reverse, hw] at h
  have hidx : (⟨2 + gs.reverse.length, by omega⟩ : Fin (3 + gs.reverse.length)) =
      ⟨3 + (gs.length - 1), by rw [List.length_reverse]; omega⟩ := by
    ext; simp only [List.length_reverse]; omega
  change (Wire.elim inp ((progRev n W hn gs.reverse).eval interpretation inp)
    (.gate ⟨2 + gs.reverse.length, by omega⟩) = true) ↔ _
  rw [Wire.elim_gate, hidx, h]
  exact Iff.rfl

private theorem size_coCircuitOf (n W : ℕ) (hn : 0 < n) (gs : List (ℕ × ℕ × ℕ)) :
    (coCircuitOf n W hn gs).size = n + W + (3 + gs.length) := by
  simp [CoCircuit.size, coCircuitOf]

/-! ### Encoding -/

private theorem bits_eq_encodeNat (k : ℕ) : k.bits = Computability.encodeNat k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rfl
    · rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons hk.ne',
        ← ih (k / 2) (Nat.div_lt_self hk one_lt_two)]
      have hk' : k = Nat.bit (decide (k % 2 = 1)) (k / 2) := by
        rw [Nat.bit_val]
        rcases Nat.mod_two_eq_zero_or_one k with h | h <;> simp [h] <;> omega
      conv_lhs => rw [hk']
      refine Nat.bits_append_bit _ _ fun h => ?_
      have : k = 1 := by omega
      subst this; rfl

-- Bit-list forms of the wire and line encodings.
private def refBits (n W j r : ℕ) : List Bool :=
  if r < W then false :: delimit (n + r).bits
  else if r - W < j then true :: delimit (3 + (r - W)).bits
  else true :: delimit (1 : ℕ).bits

private def varBits (n W a : ℕ) : List Bool :=
  if a < W then false :: delimit (n + a).bits else true :: delimit (1 : ℕ).bits

private def falseBits : List Bool := true :: delimit (1 : ℕ).bits

private def lineBits (n W j : ℕ) (g : ℕ × ℕ × ℕ) : List Bool :=
  if g.1 = 0 then [false, true] ++ (refBits n W j g.2.1 ++ refBits n W j g.2.2)
  else if g.1 = 1 then [true, false] ++ (refBits n W j g.2.1 ++ refBits n W j g.2.2)
  else if g.1 = 2 then [false, false] ++ refBits n W j g.2.1
  else if g.1 = 3 then [false, true] ++ (varBits n W g.2.1 ++ varBits n W g.2.1)
  else if g.1 = 4 then [false, false] ++ falseBits
  else [false, true] ++ (falseBits ++ falseBits)

-- The encoding of the three constant gates.
private def prefixBits : List Bool :=
  [false, false, false, false, false, true, false, false, true, false, false, false, true, true,
    true, false]

private theorem encodeWire_refWire (n W j r : ℕ) :
    encodeWire (refWire n W j r) = refBits n W j r := by
  unfold refWire refBits
  split_ifs <;> rfl

private theorem encodeWire_varWire (n W j a : ℕ) :
    encodeWire (varWire n W j a) = varBits n W a := by
  unfold varWire varBits
  split_ifs <;> rfl

private theorem encodeLine_lineOf (n W j : ℕ) (g : ℕ × ℕ × ℕ) :
    encodeLine (lineOf n W j g) = lineBits n W j g := by
  obtain ⟨o, a, b⟩ := g
  rcases o with _ | _ | _ | _ | _ | o
  · change [false, true] ++ [encodeWire (refWire n W j a), encodeWire (refWire n W j b)].flatten = _
    simp [encodeWire_refWire, lineBits]
  · change [true, false] ++ [encodeWire (refWire n W j a), encodeWire (refWire n W j b)].flatten = _
    simp [encodeWire_refWire, lineBits]
  · change [false, false] ++ [encodeWire (refWire n W j a)].flatten = _
    simp [encodeWire_refWire, lineBits]
  · change [false, true] ++ [encodeWire (varWire n W j a), encodeWire (varWire n W j a)].flatten = _
    simp [encodeWire_varWire, lineBits]
  · change [false, false] ++ [encodeWire (falseWire n W j)].flatten = _
    simp [lineBits, falseBits, falseWire, encodeWire]
  · change [false, true] ++
      [encodeWire (falseWire n W j), encodeWire (falseWire n W j)].flatten = _
    simp [lineBits, falseBits, falseWire, encodeWire]

private theorem foldl_progRev (n W : ℕ) (hn : 0 < n) : ∀ rgs : List (ℕ × ℕ × ℕ),
    (progRev n W hn rgs).foldl (fun acc line => acc ++ encodeLine line) [] =
      prefixBits ++ (rgs.reverse.zipIdx.flatMap fun gj => lineBits n W gj.2 gj.1)
  | [] => by
    have e₀ : encodeLine (⟨Gate.not, ![.input ⟨0, by omega⟩]⟩ : Line signature (n + W) 0) =
        [false, false, false, false] := by
      change [false, false] ++ [encodeWire (.input ⟨0, by omega⟩ : Wire (n + W) 0)].flatten = _
      simp [encodeWire, Nat.zero_bits, delimit]
    have e₁ : encodeLine (⟨Gate.and, ![.input ⟨0, by omega⟩, .gate 0]⟩ :
        Line signature (n + W) 1) = [false, true, false, false, true, false] := by
      change [false, true] ++ [encodeWire (.input ⟨0, by omega⟩ : Wire (n + W) 1),
        encodeWire (.gate 0 : Wire (n + W) 1)].flatten = _
      simp [encodeWire, Nat.zero_bits, delimit]
    have e₂ : encodeLine (⟨Gate.not, ![.gate 1]⟩ : Line signature (n + W) 2) =
        [false, false, true, true, true, false] := by
      change [false, false] ++ [encodeWire (.gate 1 : Wire (n + W) 2)].flatten = _
      simp [encodeWire, Nat.one_bits, delimit]
    change (([] ++ encodeLine _) ++ encodeLine _) ++ encodeLine _ = prefixBits ++ []
    rw [e₀, e₁, e₂]
    rfl
  | g :: rgs => by
    rw [progRev, Program.foldl_gate, foldl_progRev n W hn rgs, encodeLine_lineOf,
      List.reverse_cons, List.zipIdx_append, List.flatMap_append, List.length_reverse]
    simp

private theorem encode_coCircuitOf (n W : ℕ) (hn : 0 < n) (gs : List (ℕ × ℕ × ℕ)) :
    (coCircuitOf n W hn gs).encode =
      List.replicate n true ++ [false] ++ delimit W.bits ++ delimit (3 + gs.length).bits ++
        (prefixBits ++ (gs.zipIdx.flatMap fun gj => lineBits n W gj.2 gj.1)) ++
          (true :: delimit (2 + gs.length).bits) := by
  simp only [CoCircuit.encode, coCircuitOf, foldl_progRev, List.reverse_reverse,
    List.length_reverse]
  rfl

/-! ### Polynomial time -/

section PolyTime

variable {α : Type} [BitstringEncoding α]

private theorem polyRaw_bits {f : α → ℕ} (hf : PolyRaw f) : PolyRaw (fun a => (f a).bits) := by
  have hb : PolyRaw (fun k : ℕ => bitEncode k) :=
    ⟨fun x => bitEncode x, MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyEncode,
      fun _ => rfl⟩
  exact hf.comp (hb.congr fun k => by rw [bits_eq_encodeNat]; rfl)

private theorem polyRaw_delimit {f : α → List Bool} (hf : PolyRaw f) :
    PolyRaw (fun a => delimit (f a)) :=
  hf.comp (PolyRaw.of_bits StreamScan.polyDelimit)

attribute [local fun_prop] polyRaw_bits polyRaw_delimit

private theorem polyRaw_lineBits :
    PolyRaw (fun c : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) => lineBits c.1.1 c.1.2.1 c.1.2.2 c.2) := by
  unfold lineBits refBits varBits falseBits
  fun_prop

end PolyTime

/-! ### The circuits of an NP problem -/

-- The verifier with witnesses of a fixed length: it accepts when some prefix of the witness is
-- accepted.
private def fixVer (V : List Bool × List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (List.range (q.2.length + 1)).any fun i => V (q.1, q.2.take i)

private theorem polyRaw_fixVer {V : List Bool × List Bool → Bool} (hV : IsPolyTime V) :
    PolyRaw (fixVer V) := by
  have hr : PolyRaw (fun q : List Bool × List Bool => List.range (q.2.length + 1)) :=
    PolyRaw.range ((PolyRaw.snd.comp PolyRaw.length).comp PolyRaw.succ) (Polynomial.X + 1)
      fun q => by
        simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        have h₁ : q.2.length ≤ (bitEncode q.2).length := by
          rw [FrameLoop.length_bitEncode_bits]; omega
        have h₂ := PolyRaw.length_encode_snd_le q
        omega
  have hVraw : PolyRaw V := PolyRaw.of_bitsPair hV
  have hp : PolyRaw (fun x : (List Bool × List Bool) × ℕ => V (x.1.1, x.1.2.take x.2)) :=
    (PolyRaw.pair (PolyRaw.fst.comp PolyRaw.fst)
      (PolyRaw.take_comp (PolyRaw.fst.comp PolyRaw.snd) PolyRaw.snd)).comp hVraw
  exact PolyRaw.any_comp (p := fun q i => V (q.1, q.2.take i)) hr hp

private theorem exists_fixVer_iff (V : List Bool × List Bool → Bool) (x : List Bool) (W : ℕ) :
    (∃ z : List Bool, z.length = W ∧ fixVer V (x, z) = true) ↔
      ∃ y : List Bool, y.length ≤ W ∧ V (x, y) = true := by
  constructor
  · rintro ⟨z, rfl, hz⟩
    obtain ⟨i, -, hi⟩ := List.any_eq_true.mp hz
    exact ⟨z.take i, List.length_take_le' _ _, hi⟩
  · rintro ⟨y, hy, hv⟩
    refine ⟨y ++ List.replicate (W - y.length) false,
      by simp only [List.length_append, List.length_replicate]; omega,
      List.any_eq_true.mpr ⟨y.length, List.mem_range.mpr
        (by simp only [List.length_append, List.length_replicate]; omega), ?_⟩⟩
    simpa using hv

-- For an NP problem there are a polynomial `W` and a polynomial-time map sending `x` to a
-- nonempty list of CIRCUIT SAT gates whose last gate is true on every witness assignment of
-- length `W (|x|)` exactly when `x` is a no-instance.
private theorem exists_gates {L' : DecisionProblem} (hL' : L' ∈ NP) :
    ∃ (W : Polynomial ℕ) (circ : List Bool → List (ℕ × ℕ × ℕ)), PolyRaw circ ∧
      ∀ x, circ x ≠ [] ∧ ((∀ z : Fin (W.eval x.length) → Bool,
        (EvalCircuit (List.ofFn z) (circ x)).getD ((circ x).length - 1) false = true) ↔
          L' x = false) := by
  obtain ⟨p, V, hV, hLV⟩ := hL'
  have hg : PolyRaw (fun q : List Bool × List Bool => [!fixVer V q]) :=
    PolyRaw.singleton (PolyRaw.not_comp (polyRaw_fixVer hV))
  have hpl : PolyRaw (fun x : List Bool => List.replicate (p.eval x.length) true) := by
    have hr : PolyRaw (fun x : List Bool => List.range (p.eval x.length)) :=
      PolyRaw.range (PolyRaw.length.comp (PolyRaw.polyEval p PolyRaw.id)) p fun x =>
        MetaMathlibExt.TM2Composition.eval_mono p
          (by rw [FrameLoop.length_bitEncode_bits]; omega)
    exact (PolyRaw.listMap (f := fun _ _ => true) hr (PolyRaw.const true)).congr fun x => by
      simp [List.map_const']
  obtain ⟨circ, hcirc, hc⟩ := Cslib.Complexity.UniformCircuits.exists_polyRaw_circuit hg hpl
    (PolyRaw.const [true])
  refine ⟨p, circ, hcirc, fun x => ?_⟩
  have hlast (z : List Bool) (hz : z.length = p.eval x.length) : circ x ≠ [] ∧
      (EvalCircuit z (circ x)).getD ((circ x).length - 1) false = !fixVer V (x, z) := by
    obtain ⟨t, ht⟩ := hc x z (by simp [hz]) rfl
    have hlen := length_evalCircuit z (circ x)
    rw [← ht, List.length_append, List.length_singleton] at hlen
    refine ⟨fun h => by rw [h] at hlen; simp at hlen, ?_⟩
    rw [← ht, List.getD_append_right _ _ _ _ (by omega), show (circ x).length - 1 - t.length = 0
      by omega]
    rfl
  refine ⟨(hlast (List.replicate (p.eval x.length) false) (List.length_replicate ..)).1,
    ⟨fun h => ?_, fun hx z => ?_⟩⟩
  · by_contra hx
    obtain ⟨y, hy, hv⟩ := (hLV x).mp (by simpa using hx)
    obtain ⟨z, hz, hzv⟩ := (exists_fixVer_iff V x _).mpr ⟨y, hy, hv⟩
    have hz' : List.ofFn (fun r : Fin (p.eval x.length) => z.getD r false) = z := by
      refine List.ext_getElem (by simp [hz]) fun i h₁ h₂ => ?_
      simp [List.getElem?_eq_getElem h₂]
    have h₁ := h fun r => z.getD r false
    rw [hz', (hlast z hz).2, hzv] at h₁
    exact absurd h₁ (by decide)
  · rw [(hlast _ (List.length_ofFn)).2]
    cases hf : fixVer V (x, List.ofFn z)
    · rfl
    · have := (hLV x).mpr ((exists_fixVer_iff V x _).mp ⟨List.ofFn z, List.length_ofFn, hf⟩)
      rw [hx] at this
      exact absurd this (by decide)

attribute [local fun_prop] polyRaw_bits polyRaw_delimit

-- An NP problem `L'` has a polynomial `P` such that, for every positive, polynomially bounded,
-- polynomial-time computable number `m (|x|)` of ordinary inputs, there are co-nondeterministic
-- circuits `D x` on `m (|x|)` ordinary inputs, with polynomial-time encodings, of size at most
-- `m (|x|) + P (|x|)`, that evaluate to `¬L' x` on every word.
public theorem exists_coCircuits {L' : DecisionProblem} (hL' : L' ∈ NP) :
    ∃ P : Polynomial ℕ, ∀ (m : ℕ → ℕ) (r : Polynomial ℕ), PolyRaw m → (∀ N, m N ≤ r.eval N) →
      (∀ N, 1 ≤ m N) →
        ∃ D : (x : List Bool) → CoCircuit (m x.length),
          IsPolyTime (fun x => (D x).encode) ∧
            ∀ x, (D x).size ≤ m x.length + P.eval x.length ∧ ∀ w, (D x).eval w = !L' x := by
  obtain ⟨W, circ, hcirc, hgates⟩ := exists_gates hL'
  obtain ⟨Q, hQ⟩ := PolyRaw.length_bound hcirc
  refine ⟨W + 3 + Q.comp (3 * Polynomial.X), fun m r hm hmr hm1 => ?_⟩
  refine ⟨fun x => coCircuitOf (m x.length) (W.eval x.length) (hm1 _) (circ x), ?_,
    fun x => ⟨?_, fun w => ?_⟩⟩
  · have hm' : PolyRaw (fun x : List Bool => m x.length) := PolyRaw.length.comp hm
    have hW : PolyRaw (fun x : List Bool => W.eval x.length) :=
      PolyRaw.length.comp (PolyRaw.polyEval W PolyRaw.id)
    have hrep : PolyRaw (fun x : List Bool => List.replicate (m x.length) true) := by
      have hr : PolyRaw (fun x : List Bool => List.range (m x.length)) :=
        PolyRaw.range hm' r fun x => (hmr _).trans
          (MetaMathlibExt.TM2Composition.eval_mono r
            (by rw [FrameLoop.length_bitEncode_bits]; omega))
      exact (PolyRaw.listMap (f := fun _ _ => true) hr (PolyRaw.const true)).congr fun x => by
        simp [List.map_const']
    have hline : PolyRaw (fun q : List Bool × ((ℕ × ℕ × ℕ) × ℕ) =>
        lineBits (m q.1.length) (W.eval q.1.length) q.2.2 q.2.1) :=
      (PolyRaw.pair (PolyRaw.pair (PolyRaw.fst.comp hm')
        (PolyRaw.pair (PolyRaw.fst.comp hW) (PolyRaw.snd.comp PolyRaw.snd)))
          (PolyRaw.snd.comp PolyRaw.fst)).comp polyRaw_lineBits
    have hflat := PolyRaw.listFlatMapIdx
      (f := fun x gj => lineBits (m x.length) (W.eval x.length) gj.2 gj.1) hcirc hline
    have hlen : PolyRaw (fun x : List Bool => (circ x).length) := hcirc.comp PolyRaw.length
    have hall : PolyRaw (fun x : List Bool =>
        List.replicate (m x.length) true ++ [false] ++ delimit (W.eval x.length).bits ++
          delimit (3 + (circ x).length).bits ++
            (prefixBits ++ ((circ x).zipIdx.flatMap fun gj =>
              lineBits (m x.length) (W.eval x.length) gj.2 gj.1)) ++
            (true :: delimit (2 + (circ x).length).bits)) := by
      fun_prop
    exact PolyRaw.isPolyTime (hall.congr fun x => (encode_coCircuitOf _ _ _ _).symm)
  · rw [size_coCircuitOf]
    have h₁ := hQ x
    have h₂ := PolyRaw.length_le_encode_list (circ x)
    rw [FrameLoop.length_bitEncode_bits] at h₁
    simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
      Polynomial.eval_X, Polynomial.eval_ofNat]
    omega
  · obtain ⟨hne, hiff⟩ := hgates x
    have h := eval_coCircuitOf (m x.length) (W.eval x.length) (hm1 x.length) (circ x) hne w
    cases hx : L' x
    · exact h.mpr (hiff.mpr hx)
    · rw [Bool.not_true, Bool.eq_false_iff]
      intro he
      have := hiff.mp (h.mp he)
      rw [hx] at this
      exact absurd this (by decide)

end Cslib.UniformRefutersWanted.Internal
