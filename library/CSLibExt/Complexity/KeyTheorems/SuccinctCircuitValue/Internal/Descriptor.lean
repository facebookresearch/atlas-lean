/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValueDefs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue.Internal.Bits
import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue.Internal.Evaluation
import CSLibExt.Computability.Complexity.ACGateBridge
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.UniformCircuits

/-!
# Succinct descriptions of circuits in polynomial time

If the kind and the predecessors of gate `i` of a circuit with `2 ^ n` gates are computed in
polynomial time from a word and `i`, where `n` is a polynomial in the length of the word, then a
well-formed succinct description of the circuit is computed in polynomial time from the word
(`exists_descriptor`).
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete.Internal

open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding Computability
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.CircuitSat

/-! ### Circuits with fan-in two as encoded circuits -/

/-- The encoded gate that computes the gate `g.1` of a circuit on `n` inputs, where `g.2` is the
position of this gate and the inputs are placed in front of the circuit. The kinds of `g.1` are `0`
for a conjunction, `1` for a disjunction, `2` for a negation, `3` for an input, `4` for true and all
others for false. A reference to a gate that is not earlier reads as false. -/
private def toGate (n : ℕ) (g : (ℕ × ℕ × ℕ) × ℕ) : SCVGate :=
  if g.1.1 = 0 then
    if g.1.2.1 < n + g.2 ∧ g.1.2.2 < n + g.2 then (3, [g.1.2.1, g.1.2.2]) else (1, [0])
  else if g.1.1 = 1 then
    (4, (if g.1.2.1 < n + g.2 then [g.1.2.1] else []) ++
      if g.1.2.2 < n + g.2 then [g.1.2.2] else [])
  else if g.1.1 = 2 then if g.1.2.1 < n + g.2 then (2, [g.1.2.1]) else (1, [1])
  else if g.1.1 = 3 then (0, [g.1.2.1])
  else (1, [if g.1.1 = 4 then 1 else 0])

/-- The circuit `D` on `n` inputs as an encoded circuit whose first `n` gates are the inputs. -/
private def translate (n : ℕ) (D : List (ℕ × ℕ × ℕ)) : List SCVGate :=
  ((List.range n).map fun i => (0, [i])) ++ D.zipIdx.map (toGate n)

private theorem circuitRef_eq (x vals : List Bool) (i : ℕ) :
    CircuitRef x vals i = (x ++ vals).getD i false := by
  by_cases h : i < x.length <;> simp [CircuitRef, h, List.getElem?_append]

private theorem value_toGate {n : ℕ} {x vals : List Bool} (hx : x.length = n) (g : ℕ × ℕ × ℕ) :
    gateValue (x ++ vals) (fun i : Fin n => x.getD i.val false)
      (acGateOfPair (toGate n (g, vals.length))) = GateValue x vals g := by
  have hout {a : ℕ} (ha : ¬ a < n + vals.length) : (x ++ vals).getD a false = false :=
    List.getD_eq_default _ _ (by simp; omega)
  obtain ⟨o, a, b⟩ := g
  match o with
  | 0 =>
    simp only [toGate, GateValue, circuitRef_eq, ↓reduceIte]
    split_ifs with h
    · simp [acGateOfPair, gateValue]
    · rcases not_and_or.mp h with h | h <;>
        simp [-List.getD_eq_getElem?_getD, acGateOfPair, gateValue, hout h]
  | 1 | 2 =>
    simp only [toGate, GateValue, circuitRef_eq, ↓reduceIte, one_ne_zero, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one]
    split_ifs <;> simp_all [-List.getD_eq_getElem?_getD, acGateOfPair, gateValue]
  | 3 =>
    by_cases h : a < n
    · simp [toGate, GateValue, acGateOfPair, gateValue, h]
    · have := List.getD_eq_default x false (by omega : x.length ≤ a)
      simp [-List.getD_eq_getElem?_getD, toGate, GateValue, acGateOfPair, gateValue, h, this]
  | 4 => simp [toGate, GateValue, acGateOfPair, gateValue]
  | o + 5 => simp [toGate, GateValue, acGateOfPair, gateValue]

private theorem length_scvCircuitEval (C : List SCVGate) (x : List Bool) (n : ℕ) :
    (scvCircuitEval C x n).length = C.length := by simp [scvCircuitEval]

private theorem length_translate (n : ℕ) (D : List (ℕ × ℕ × ℕ)) :
    (translate n D).length = n + D.length := by simp [translate]

private theorem scvCircuitEval_concat (C : List SCVGate) (g : SCVGate) (x : List Bool) (n : ℕ) :
    scvCircuitEval (C ++ [g]) x n = scvCircuitEval C x n ++ [gateValue (scvCircuitEval C x n)
      (fun i : Fin n => x.getD i.val false) (acGateOfPair g)] := by
  rw [scvCircuitEval, List.map_append, List.map_singleton, circuitEval_append_singleton]
  rfl

private theorem scvCircuitEval_translate {n : ℕ} {x : List Bool} (hx : x.length = n)
    (D : List (ℕ × ℕ × ℕ)) : scvCircuitEval (translate n D) x n = x ++ EvalCircuit x D := by
  induction D using List.reverseRecOn with
  | nil =>
    have h : ∀ m ≤ n, scvCircuitEval ((List.range m).map fun i => (0, [i])) x n = x.take m := by
      intro m
      induction m with
      | zero => exact fun _ => rfl
      | succ m ih =>
        intro hm
        rw [List.range_succ, List.map_append, List.map_singleton, scvCircuitEval_concat,
          ih (by omega), List.take_add_one, List.getElem?_eq_getElem (by omega)]
        simp [acGateOfPair, gateValue, show m < n by omega, show m < x.length by omega]
    have := h n le_rfl
    rw [List.take_of_length_le hx.le] at this
    simpa [translate, EvalCircuit] using this
  | append_singleton D g ih =>
    have h : translate n (D ++ [g]) = translate n D ++ [toGate n (g, D.length)] := by
      simp [translate, List.zipIdx_append]
    have hl : (EvalCircuit x D).length = D.length := by
      have := congrArg List.length ih
      rw [length_scvCircuitEval, length_translate, List.length_append] at this
      omega
    have hv := value_toGate (vals := EvalCircuit x D) hx g
    rw [hl] at hv
    rw [h, scvCircuitEval_concat, ih, hv, List.append_assoc]
    simp [EvalCircuit, List.foldl_append]

private theorem refs_toGate {n a : ℕ} {g : (ℕ × ℕ × ℕ) × ℕ} (h : a ∈ refs (toGate n g)) :
    a < n + g.2 := by
  unfold toGate at h
  split_ifs at h <;> simp_all [refs] <;> aesop

private theorem wellFormed_translate (n : ℕ) (D : List (ℕ × ℕ × ℕ)) :
    WellFormedCircuit ((translate n D).map (acGateOfPair (n := n))) := by
  refine wellFormedCircuit_iff.mpr fun j g hg a ha => ?_
  unfold translate at hg
  rcases lt_or_ge j n with hj | hj
  · rw [List.getElem?_append_left (by simpa using hj)] at hg
    simp only [List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.some.injEq] at hg
    simp [← hg, refs] at ha
  · rw [List.getElem?_append_right (by simpa using hj)] at hg
    simp only [List.length_map, List.length_range, List.getElem?_map, List.getElem?_zipIdx,
      Option.map_map, Option.map_eq_some_iff] at hg
    obtain ⟨d, -, rfl⟩ := hg
    have := refs_toGate ha
    simp at this
    omega

private theorem polyRaw_translate {α : Type} [BitstringEncoding α] {l : α → List Bool}
    {D : α → List (ℕ × ℕ × ℕ)} (hl : PolyRaw l) (hD : PolyRaw D) :
    PolyRaw fun a => translate (l a).length (D a) := by
  unfold translate toGate
  fun_prop

/-! ### Descriptions of gates -/

/-- The description of a gate of kind `t.1` with the predecessors `t.2`. -/
private def describe (t : ℕ × ℕ × ℕ) (n : ℕ) : List Bool :=
  scvBitsOf t.1 3 ++ (scvBitsOf t.2.1 n ++ scvBitsOf t.2.2 n)

private theorem length_describe (t : ℕ × ℕ × ℕ) (n : ℕ) : (describe t n).length = 2 * n + 3 := by
  simp [describe]
  ring

private theorem succGateInfo_eq {C : List SCVGate} {n i : ℕ} {t : ℕ × ℕ × ℕ} (h₁ : t.1 < 8)
    (h₂ : t.2.1 < 2 ^ n) (h₃ : t.2.2 < 2 ^ n)
    (h : describe t n <:+ scvCircuitEval C (scvBitsOf i n) n) : succGateInfo C n i = t := by
  obtain ⟨l, hl⟩ := h
  have hd : succDesc C n i = describe t n := by
    rw [succDesc, scvCircuitOutputs, ← hl, List.length_append, length_describe,
      Nat.add_sub_cancel]
    exact List.drop_left
  have e₁ : (describe t n).take 3 = scvBitsOf t.1 3 := List.take_left' (by simp)
  have e₂ : (describe t n).drop 3 = scvBitsOf t.2.1 n ++ scvBitsOf t.2.2 n :=
    List.drop_left' (by simp)
  have e₃ : (describe t n).drop (3 + n) = scvBitsOf t.2.2 n := by
    rw [← List.drop_drop, e₂]
    exact List.drop_left' (by simp)
  rw [succGateInfo, hd, e₁, e₂, e₃, List.take_left' (by simp), scvBitsToNum_scvBitsOf,
    scvBitsToNum_scvBitsOf, scvBitsToNum_scvBitsOf, Nat.mod_eq_of_lt (show t.1 < 2 ^ 3 from h₁),
    Nat.mod_eq_of_lt h₂, Nat.mod_eq_of_lt h₃]

/-- If `info w i` is computed in polynomial time from the word `w` and `i`, then a well-formed
succinct description of a circuit with `2 ^ n` gates, where `n = q (|w|)`, is computed in polynomial
time from `w`, such that gate `i < 2 ^ n` has the kind and the predecessors that `info w i` gives
whenever this kind is below `8` and these predecessors are below `2 ^ n`. -/
public theorem exists_descriptor {info : List Bool → ℕ → ℕ × ℕ × ℕ}
    (hinfo : PolyRaw fun p : List Bool × ℕ => info p.1 p.2) (q : Polynomial ℕ) :
    ∃ C : List Bool → List SCVGate, PolyRaw C ∧ ∀ w : List Bool,
      succDescWellFormed (C w) (q.eval w.length) ∧ ∀ i < 2 ^ q.eval w.length, (info w i).1 < 8 →
        (info w i).2.1 < 2 ^ q.eval w.length → (info w i).2.2 < 2 ^ q.eval w.length →
          succGateInfo (C w) (q.eval w.length) i = info w i := by
  have hg : PolyRaw fun p : List Bool × List Bool =>
      describe (info p.1 (scvBitsToNum p.2)) p.2.length := by
    have hi : PolyRaw fun p : List Bool × List Bool => info p.1 (scvBitsToNum p.2) :=
      .comp (.pair .fst (.comp .snd polyRaw_scvBitsToNum)) hinfo
    exact .append (polyRaw_scvBitsOf (l := fun _ => [false, false, false]) hi.fst_comp (.const _))
      (.append (polyRaw_scvBitsOf hi.snd_comp.fst_comp .snd)
        (polyRaw_scvBitsOf hi.snd_comp.snd_comp .snd))
  have hq (q : Polynomial ℕ) : PolyRaw fun w : List Bool => List.replicate (q.eval w.length) true :=
    .of_bits (polyReplicate q)
  obtain ⟨D, hD, h⟩ := Cslib.Complexity.UniformCircuits.exists_polyRaw_circuit hg (hq q)
    (hq (2 * q + 3))
  refine ⟨fun w => translate (q.eval w.length) (D w), ?_, fun w => ?_⟩
  · simpa using polyRaw_translate (hq q) hD
  · set n := q.eval w.length with hn
    have key (i : ℕ) (hi : i < 2 ^ n) : describe (info w i) n <:+
        scvCircuitEval (translate n (D w)) (scvBitsOf i n) n := by
      have := h w (scvBitsOf i n) (by simp [hn]) (by simp [length_describe, hn])
      rw [scvBitsToNum_scvBitsOf, length_scvBitsOf, Nat.mod_eq_of_lt hi] at this
      rw [scvCircuitEval_translate (length_scvBitsOf i n)]
      exact this.trans (List.suffix_append _ _)
    refine ⟨⟨?_, wellFormed_translate _ _⟩, fun i hi h₁ h₂ h₃ =>
      succGateInfo_eq h₁ h₂ h₃ (key i hi)⟩
    have := (key 0 (Nat.two_pow_pos n)).length_le
    rwa [length_describe, length_scvCircuitEval] at this

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete.Internal
