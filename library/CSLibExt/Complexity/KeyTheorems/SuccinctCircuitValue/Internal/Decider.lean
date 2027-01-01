/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValueDefs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue.Internal.Bits
import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue.Internal.Evaluation
import CSLibExt.Complexity.KeyTheorems.SuccinctCircuitValue.Internal.Padding
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Composition

/-!
# Succinct Circuit Value is in EXP

Succinct Circuit Value is decided in exponential time (`succinctCircuitValueDec_mem_EXP`).
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete.Internal

open Cslib.Complexity.Classes Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

section

variable {α : Type} [BitstringEncoding α]

/-- A list of bits is computed in polynomial time if each bit is computed in polynomial time from
the bits before it. -/
private theorem polyRaw_trace {δ : Type} [BitstringEncoding δ] {l : α → List δ}
    {v : α → List Bool → δ → Bool} (hl : PolyRaw l)
    (hv : PolyRaw fun q : (α × List Bool) × δ => v q.1.1 q.1.2 q.2) :
    PolyRaw fun a => (l a).foldl (fun vs d => vs ++ [v a vs d]) [] := by
  have hstep : PolyRaw fun q : (α × List Bool) × δ => (q.1.1, q.1.2 ++ [v q.1.1 q.1.2 q.2]) :=
    .pair (.comp .fst .fst) (.append (.comp .fst .snd) (.singleton hv))
  have hfold (a : α) (ds : List δ) : ∀ vs, ds.foldl (fun c d => (c.1, c.2 ++ [v c.1 c.2 d]))
      (a, vs) = (a, ds.foldl (fun vs d => vs ++ [v a vs d]) vs) ∧
        (ds.foldl (fun vs d => vs ++ [v a vs d]) vs).length = vs.length + ds.length := by
    induction ds with
    | nil => simp
    | cons d ds ih =>
      intro vs
      obtain ⟨h₁, h₂⟩ := ih (vs ++ [v a vs d])
      exact ⟨h₁, h₂.trans (by simp; omega)⟩
  have h := PolyRaw.foldl hstep (3 * Polynomial.X) fun c ds => by
    have := PolyRaw.length_le_encode_list ds
    obtain ⟨h₁, h₂⟩ := hfold c.1 ds c.2
    simp only [h₁, PolyRaw.encode_prod, List.length_append, length_delimit, h₂,
      length_bitEncode_bits, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X]
    omega
  exact (PolyRaw.comp (.pair (.pair .id .nil) hl) h).snd_comp.congr fun a => by
    simp only [(hfold a (l a) []).1]

private theorem gateValue_acGateOfPair (vs x : List Bool) (g : SCVGate) :
    gateValue vs (fun i : Fin x.length => x.getD i.val false) (acGateOfPair g) =
      if g.1 = 0 then decide (g.2.length = 1) && x.getD (g.2.headD 0) false
      else if g.1 = 1 then decide (g.2.length = 1) && decide (g.2.headD 0 = 1)
      else if g.1 = 2 then decide (g.2.length = 1) && !vs.getD (g.2.headD 0) false
      else if g.1 = 3 then g.2.all fun a => vs.getD a false
      else decide (g.1 = 4) && g.2.any fun a => vs.getD a false := by
  obtain ⟨k, l⟩ := g
  match k, l with
  | 0, [i] =>
    by_cases h : i < x.length <;> simp [acGateOfPair, gateValue, h]
  | 0, [] | 0, _ :: _ :: _ | 1, [] | 1, [_] | 1, _ :: _ :: _ | 2, [] | 2, [_]
  | 2, _ :: _ :: _ | 3, _ | 4, _ => simp [acGateOfPair, gateValue]
  | k + 5, _ => simp [acGateOfPair, gateValue]

private theorem polyRaw_scvCircuitEval {C : α → List SCVGate} {x : α → List Bool} (hC : PolyRaw C)
    (hx : PolyRaw x) : PolyRaw fun a => scvCircuitEval (C a) (x a) (x a).length := by
  have hv : PolyRaw fun q : (α × List Bool) × SCVGate => gateValue q.1.2
      (fun i : Fin (x q.1.1).length => (x q.1.1).getD i.val false) (acGateOfPair q.2) := by
    simp only [gateValue_acGateOfPair]
    fun_prop
  exact (polyRaw_trace hC (v := fun a vs g => gateValue vs
    (fun i : Fin (x a).length => (x a).getD i.val false) (acGateOfPair g)) hv).congr fun a => by
      rw [scvCircuitEval, circuitEval, List.foldl_map]

private theorem polyRaw_succGateInfo {C : α → List SCVGate} {y : α → List Bool} {i : α → ℕ}
    (hC : PolyRaw C) (hy : PolyRaw y) (hi : PolyRaw i) :
    PolyRaw fun a => succGateInfo (C a) (y a).length (i a) := by
  have hb := polyRaw_scvBitsOf hi hy
  have he : PolyRaw fun a => scvCircuitEval (C a) (scvBitsOf (i a) (y a).length) (y a).length := by
    simpa using polyRaw_scvCircuitEval hC hb
  have hd : PolyRaw fun a => succDesc (C a) (y a).length (i a) := by
    unfold succDesc scvCircuitOutputs
    fun_prop
  have hn {l : α → List Bool} (hl : PolyRaw l) : PolyRaw fun a => scvBitsToNum (l a) :=
    .comp hl polyRaw_scvBitsToNum
  unfold succGateInfo
  exact .pair (hn (by fun_prop)) (.pair (hn (by fun_prop)) (hn (by fun_prop)))

/-! ### The test of an instance -/

/-- Whether gate `i` of a circuit with `n` inputs is well-formed, where `t` is its description. -/
private def gateOk (n i : ℕ) (t : ℕ × ℕ × ℕ) : Bool :=
  if i < n then decide (t.1 = 0)
  else decide (t.1 = 4) || decide (t.1 = 5) || (decide (t.2.1 < i) && decide (t.2.2 < i))

private theorem succWellFormed_iff (C : List SCVGate) (n : ℕ) :
    succWellFormed C n ↔ ∀ i < 2 ^ n, gateOk n i (succGateInfo C n i) = true := by
  refine forall₂_congr fun i _ => ?_
  obtain ⟨t, p, q⟩ := succGateInfo C n i
  unfold gateOk
  split_ifs with h
  · simp
  · match t with
    | 0 | 1 | 2 | 3 | 4 | 5 => simp
    | t + 6 => simp

/-- The numbers below `2 ^ |y|`, if there are at most as many as the length of `pad`. -/
private def indices (y pad : List Bool) : List ℕ := (List.range pad.length).take (2 ^ y.length)

/-- The test of an instance `p.1`, when the length of `p.2` is at least the number of gates. -/
private def check (p : (ℕ × List SCVGate × List Bool) × List Bool) : Bool :=
  decide (p.1.2.2.length = p.1.1) && (decide (2 * p.1.2.2.length + 2 < p.1.2.1.length) &&
    ((p.1.2.1.zipIdx.all fun g => (refs g.1).all fun a => decide (a < g.2)) &&
      (((indices p.1.2.2 p.2).all fun i =>
        gateOk p.1.2.2.length i (succGateInfo p.1.2.1 p.1.2.2.length i)) &&
          ((indices p.1.2.2 p.2).foldl (fun vs i =>
            vs ++ [succGateVal p.1.2.1 p.1.2.2.length p.1.2.2 vs i]) []).getD
              (2 ^ p.1.2.2.length - 1) false)))

private theorem polyRaw_check : PolyRaw check := by
  have h₁ : PolyRaw fun p : (ℕ × List SCVGate × List Bool) × List Bool =>
    2 ^ p.1.2.2.length := polyRaw_two_pow (by fun_prop)
  have h₂ : PolyRaw fun p : (ℕ × List SCVGate × List Bool) × List Bool => indices p.1.2.2 p.2 :=
    .take_comp (by fun_prop) h₁
  have h₃ : PolyRaw fun p : ((ℕ × List SCVGate × List Bool) × List Bool) × ℕ =>
      succGateInfo p.1.1.2.1 p.1.1.2.2.length p.2 :=
    polyRaw_succGateInfo (by fun_prop) (by fun_prop) .snd
  refine .and_comp (by fun_prop) (.and_comp (by fun_prop) (.and_comp ?_ (.and_comp ?_ ?_)))
  · unfold refs
    fun_prop
  · refine .all_comp h₂ ?_
    have h : PolyRaw fun q : (ℕ × ℕ) × (ℕ × ℕ × ℕ) => gateOk q.1.1 q.1.2 q.2 := by
      unfold gateOk
      fun_prop
    exact .comp (.pair (.pair (by fun_prop) .snd) h₃) h
  · refine .getD_comp (polyRaw_trace h₂ ?_) (.natSub h₁ (.const 1)) false
    have h : PolyRaw fun q : (ℕ × List Bool × List Bool) × (ℕ × ℕ × ℕ) =>
        if q.1.1 < q.1.2.1.length then q.1.2.1.getD q.1.1 false
        else kindBit q.2.1 (q.1.2.2.getD q.2.2.1 false) (q.1.2.2.getD q.2.2.2 false) := by
      unfold kindBit
      fun_prop
    have h' : PolyRaw fun q : (((ℕ × List SCVGate × List Bool) × List Bool) × List Bool) × ℕ =>
        succGateInfo q.1.1.1.2.1 q.1.1.1.2.2.length q.2 :=
      polyRaw_succGateInfo (by fun_prop) (by fun_prop) .snd
    simp only [succGateVal_eq]
    exact .comp (.pair (.pair .snd (.pair (by fun_prop) (.comp .fst .snd))) h') h

end

private theorem check_eq_true {n : ℕ} {C : List SCVGate} {y pad : List Bool}
    (hpad : 2 ^ y.length ≤ pad.length) : check ((n, C, y), pad) = true ↔
      y.length = n ∧ succDescWellFormed C n ∧ succWellFormed C n ∧
        (succEval C n y).getLast? = some true := by
  have hI : indices y pad = List.range (2 ^ y.length) := by
    rw [indices, List.take_range, Nat.min_eq_left hpad]
  have hr : (C.zipIdx.all fun g => (refs g.1).all fun a => decide (a < g.2)) = true ↔
      ∀ j g, C[j]? = some g → ∀ a ∈ refs g, a < j := by
    simp only [List.all_eq_true, decide_eq_true_eq]
    exact ⟨fun h j g hg => h (g, j) (List.mem_zipIdx_iff_getElem?.mpr hg),
      fun h g hg => h g.2 g.1 (List.mem_zipIdx_iff_getElem?.mp hg)⟩
  have hv : ((List.range (2 ^ y.length)).foldl (fun vs i =>
      vs ++ [succGateVal C y.length y vs i]) []).getD (2 ^ y.length - 1) false =
        gateBit C y.length y (2 ^ y.length - 1) :=
    getD_firstValues C y.length y (Nat.sub_lt (Nat.two_pow_pos _) one_pos)
  simp only [check, Bool.and_eq_true, hI, decide_eq_true_eq, hr, hv]
  refine and_congr_right fun hn => ?_
  subst hn
  rw [succDescWellFormed, wellFormedCircuit_iff, succWellFormed_iff, getLast?_succEval,
    Option.some_inj, List.all_eq_true, and_assoc]
  simp only [List.mem_range]
  exact Iff.rfl

private theorem bitDecode_append {β γ : Type} [BitstringEncoding β] [BitstringEncoding γ]
    (x : List Bool) (c : γ) :
    bitDecode (α := β × γ) (delimit x ++ bitEncode c) = (bitDecode x).map fun b => (b, c) := by
  have hs := decode_pair_isSome (α := β) (β := γ) (delimit x ++ bitEncode c)
  cases h : bitDecode (α := β × γ) (delimit x ++ bitEncode c) with
  | none => cases hx : bitDecode (α := β) x <;> simp [h, hx] at hs ⊢
  | some p =>
    obtain ⟨h₁, h₂⟩ := decode_pair_fields (a := p.1) (b := p.2) h
    simp_all

/-- Succinct Circuit Value on padded words is decided in polynomial time. -/
private theorem exists_padded_decider : ∃ V : List Bool → Bool, IsPolyTime V ∧
    ∀ (x : List Bool) (m : ℕ), 2 ^ x.length ≤ m →
      V (delimit x ++ List.replicate m false) = succinctCircuitValueDec x := by
  let α := (ℕ × List SCVGate × List Bool) × List Bool
  have hc : PolyCanonical α := polyCanonical_prod (polyCanonical_prod polyCanonical_nat
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_list polyCanonical_nat))) (polyCanonical_list polyCanonical_bool)))
        (polyCanonical_list polyCanonical_bool)
  have hd : PolyDecodable α := polyDecodable_prod (polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_list polyDecodable_nat))) (polyDecodable_list polyDecodable_bool)))
        (polyDecodable_list polyDecodable_bool)
  refine ⟨_, (polyPack polyFirstFrame (polyAfterFrame.comp PHCollapse.polyEncode)).comp
    (polyRaw_check.decodeElim hc hd false), fun x m hm => ?_⟩
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit, α, bitDecode_append]
  rw [succinctCircuitValueDec]
  cases hx : bitDecode (α := ℕ × List SCVGate × List Bool) x with
  | none => rfl
  | some i =>
    obtain ⟨n, C, y⟩ := i
    obtain ⟨p, r, rfl, -, hr⟩ := decoded_pair_parts hx
    have hy := decoded_snd_list_length_le hr
    have hpad : 2 ^ y.length ≤ (List.replicate m false).length := by
      rw [List.length_replicate]
      exact (Nat.pow_le_pow_right two_pos (hy.trans (by simp))).trans hm
    classical
    exact Bool.eq_iff_iff.mpr ((check_eq_true hpad).trans decide_eq_true_iff.symm)

/-- Succinct Circuit Value is in `EXP`. -/
public theorem succinctCircuitValueDec_mem_EXP : succinctCircuitValueDec ∈ EXP := by
  obtain ⟨V, hV, h⟩ := exists_padded_decider
  exact mem_EXP_of_padded hV h

end MetaMathlibExt.Complexity.KeyTheorems.SuccinctCircuitValueEXPComplete.Internal
