/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.KFlowAndCompression.Digits
public import CSLibExt.Complexity.KFlowAndCompression.Checking
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.CookLevin.BinaryHardness
import CSLibExt.Computability.Complexity.Karp.ColorComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import Mathlib.Tactic

/-!
# A single subset-sum list for all inputs of a given length

The SAT reduction followed by the graph transducer gives an edge list with polynomially
bounded endpoints on every input. Extra vertices can stay isolated. Advice records the
order of the digit positions, so the target map only needs membership tests in the edge list.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.FlowDecomposition.Kernel

open Cslib.Complexity AndCompression PolynomialEncoding StreamScan FrameLoop Karp
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete GraphColoring
open GraphColoring.Hardness GraphColoring.Transducer
open MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph (length_encode_list_le)
open Computability (encodeNat decodeNat decode_encodeNat)

private abbrev Edges := List (ℕ × ℕ)

private theorem graph_bound (n : ℕ) (es : Edges) :
    (target n es).1 ≤ 4 * (encodeE n es).length := by
  have h : es.length ≤ (es.flatMap fun e => List.replicate e.1 true ++ false ::
      (List.replicate e.2 true ++ [false])).length := by
    induction es with
    | nil => simp
    | cons e es ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  simp only [target, encodeE, List.length_append, List.length_replicate, List.length_cons] at *
  omega

private theorem color_source (L : DecisionProblem) (hl : L ∈ NP) :
    ∃ (p : Polynomial ℕ) (F : Tape → Edges), PolyRaw F ∧ ∀ x,
      (∀ e ∈ F x, e.1 < p.eval x.length ∧ e.2 < p.eval x.length) ∧
      (L x ↔ ∃ c, ColProper c (F x)) := by
  obtain ⟨r, hr, he⟩ := Cslib.Complexity.CookLevin.Hardness.satDec_npHard L hl
  have hg := hr.comp isPolyTime_reduceCol
  obtain ⟨p, hp⟩ := IsPolyTime.length_bound hg
  let F := fun x => (decodeD (α := GraphColoringInstance) (convF (reduceCol (r x)))).2.1
  have hf : PolyRaw F := (((PolyRaw.of_bits (hg.comp isPolyTime_convF)).comp
    (raw_decodeD GraphColoringInstance)).comp PolyRaw.snd).comp PolyRaw.fst
  refine ⟨4 * p, F, hf, fun x => ?_⟩
  obtain ⟨n, es, hx, hb⟩ := reduceCol_range (r x)
  have hF : F x = (target n es).2.1 := by simp only [F, hx, convF_encodeE, decodeD_bitEncode]
  have hgood := wellFormed_target (fun e h => ⟨(hb e h).1, (hb e h).2.1⟩)
  have hb' (e) (h : e ∈ (target n es).2.1) := hgood.2 e h
  rw [hF]
  constructor
  · have hlen : (encodeE n es).length ≤ p.eval x.length := hx ▸ hp x
    have hB := (graph_bound n es).trans (Nat.mul_le_mul_left 4 hlen)
    rw [Polynomial.eval_mul, Polynomial.eval_ofNat]
    exact fun e h => ⟨(hb' e h).1.trans_le hB, (hb' e h).2.1.trans_le hB⟩
  · rw [he, satDec_eq_col3Dec_reduceCol, hx, ← graphColoringDec_target hb]
    simp only [graphColoringDec, bitDecode_bitEncode, decide_eq_true_eq]
    change WellFormed (target n es) ∧ (edgeGraph (target n es).1 (target n es).2.1).Colorable 3 ↔ _
    rw [and_iff_right hgood, colorable_iff_exists_colProper (fun e h =>
      ⟨(hb' e h).1, (hb' e h).2.1, (hb' e h).2.2.1⟩)]

private theorem color_pad {E : Edges} {B : ℕ} (h : ∀ e ∈ E, e.1 < B ∧ e.2 < B) :
    (∃ f : Fin B → Fin 3, ∀ i j, (i.val, j.val) ∈ E → f i ≠ f j) ↔ ∃ c, ColProper c E := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun i => if hi : i < B then f ⟨i,hi⟩ else 0, fun e he => ?_⟩
    simpa [(h e he).1, (h e he).2] using hf ⟨e.1, (h e he).1⟩ ⟨e.2, (h e he).2⟩ he
  · rintro ⟨c, hc⟩
    exact ⟨fun i => c i.val, fun i j he => hc _ he⟩

private abbrev Key := Bool × ℕ × ℕ

private def key {B : ℕ} : Coord B → Key
  | .inl _ => (true, 0, 0)
  | .inr ((u,v),_) => (false, u.val, v.val)

private def emit (E : Edges) (z : Key) : Tape :=
  if z.1 || decide (z.2 ∈ E) then [true,false,false] else [false,true,false]

private theorem raw_emit : PolyRaw (fun p : Edges × Key => emit p.1 p.2) := by
  have h : PolyRaw (fun p : Edges × Key => p.2.1 || decide (p.2.2 ∈ p.1)) :=
    PolyRaw.or_comp (PolyRaw.snd.comp PolyRaw.fst)
      (PolyRaw.decide_mem (PolyRaw.snd.comp PolyRaw.snd) PolyRaw.fst)
  exact h.ite (PolyRaw.const _) (PolyRaw.const _)

private theorem emit_correct {B : ℕ} (E : Edges) (l : List (Coord B)) :
    encodeNat (Nat.ofDigits 8 (l.map (demand E) ++ [1])) =
      (l.map key).flatMap (emit E) ++ [true] := by
  induction l with
  | nil => simpa [Nat.ofDigits_cons, TM2Recursive.encodeNat_zero] using Emit3.encodeNat_bit1 0
  | cons d l ih =>
    let a := Nat.ofDigits 8 (l.map (demand E) ++ [1])
    have ha : 0 < a := by
      unfold a
      rw [Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_nil]
      positivity
    have h1 : encodeNat (1 + 8 * a) = true :: false :: false :: encodeNat a := by
      rw [show 1 + 8 * a = 2 * (2 * (2 * a)) + 1 by ring, Emit3.encodeNat_bit1,
        Emit3.encodeNat_bit0 _ (by positivity), Emit3.encodeNat_bit0 _ ha]
    have h2 : encodeNat (2 + 8 * a) = false :: true :: false :: encodeNat a := by
      rw [show 2 + 8 * a = 2 * (2 * (2 * a) + 1) by ring, Emit3.encodeNat_bit0 _ (by positivity),
        Emit3.encodeNat_bit1, Emit3.encodeNat_bit0 _ ha]
    rw [List.map_cons, List.cons_append, Nat.ofDigits_cons, List.map_cons, List.flatMap_cons,
      List.append_assoc, ← ih]
    change encodeNat (demand E d + 8 * a) = emit E (key d) ++ encodeNat a
    rcases d with v | ⟨⟨i,j⟩,c⟩
    · exact h1
    · by_cases he : (i.val,j.val) ∈ E
      · simpa [demand, emit, key, he] using h1
      · simpa [demand, emit, key, he] using h2

private theorem raw_nat : PolyRaw decodeNat := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  refine ⟨fun x => FramedCNF.normalizeNat (unframeBits x),
    hu.comp FramedCNF.NormalizeMachine.isPolyTime_normalizeNat, fun x => ?_⟩
  change FramedCNF.normalizeNat (unframeBits (bitEncode x)) = encodeNat (decodeNat x)
  rw [unframeBits_encode, FramedCNF.normalizeNat_eq_encode_decode]

private def counts {R : Type} [Semiring R] (b : R) := b * 3 + b * b * 3 * 2 + 1
private def columns {R : Type} [Semiring R] (b : R) := b + b * b * 3

private def bound {R : Type} [Semiring R] (b : R) :=
  2 * (counts b * (2 * (3 * (columns b + 1)) + 1)) + 1 +
    (2 * (3 * (columns b + 1)) + 1 + 3 * (columns b * (2 * (3 * b + 4) + 1)))

private theorem key_le {B : ℕ} (d : Coord B) : (bitEncode (key d)).length ≤ 3 * B + 4 := by
  rcases d with u | ⟨⟨i,j⟩,c⟩
  · simp [key, PolyRaw.encode_pair, length_delimit, PolyRaw.encode_bool]
  · have hi : i.val.size ≤ i.val := Nat.size_le.mpr Nat.lt_two_pow_self
    have hj : j.val.size ≤ j.val := Nat.size_le.mpr Nat.lt_two_pow_self
    simp only [key, PolyRaw.encode_pair, List.length_append, length_delimit, PolyRaw.encode_bool,
      List.length_cons, List.length_nil, BinaryNatEncoding.length_bitEncode]
    omega

/-- For each language `L` in NP there exist a single polynomial `p` over the naturals and a
single raw polynomial-time target function `z` on pairs of tapes. For every input length `n`
there exist a nonempty list `W` of positive natural weights and an advice tape `a` such that
`(W, W.sum, a)` encodes in at most `p.eval n` bits and, for every `n`-bit input `x`, `L`
accepts `x` if and only if there exists a subset of indices of `W` with weight sum `z (a, x)`. -/
theorem common_weights (L : DecisionProblem) (hl : L ∈ NP) :
    ∃ (p : Polynomial ℕ) (z : Tape × Tape → ℕ), PolyRaw z ∧ ∀ n,
      ∃ (W : List ℕ) (a : Tape), W ≠ [] ∧ (∀ w ∈ W, 0 < w) ∧
        (bitEncode (W, W.sum, a)).length ≤ p.eval n ∧
        ∀ x : Tape, x.length = n → (Attained W (z (a,x)) ↔ L x) := by
  obtain ⟨p, F, hf, h⟩ := color_source L hl
  let z := fun s : Tape × Tape => decodeNat
    ((decodeD (α := List Key) s.1).flatMap (emit (F s.2)) ++ [true])
  have hz : PolyRaw z := by
    have hkeys : PolyRaw (fun s : Tape × Tape => decodeD (α := List Key) s.1) :=
      PolyRaw.fst.comp (raw_decodeD _)
    have he := PolyRaw.listFlatMap (f := fun s => emit (F s.2)) hkeys
      ((((PolyRaw.fst.comp PolyRaw.snd).comp hf).pair PolyRaw.snd).comp raw_emit)
    exact (he.append (PolyRaw.const [true])).comp raw_nat
  refine ⟨bound p, z, hz, fun n => ?_⟩
  let B := p.eval n
  obtain ⟨W, hn, hw, hwlen, hsum, hg⟩ := fixed_weights B
  let a := bitEncode ((order B).map key)
  refine ⟨W, a, hn, hw, ?_, fun x hx => ?_⟩
  · have hw' : (bitEncode W).length ≤ W.length * (2 * (3 * ((order B).length + 1)) + 1) := by
      apply length_encode_list_le
      intro w hw
      rw [BinaryNatEncoding.length_bitEncode] at hsum ⊢
      exact (Nat.size_le_size (List.le_sum_of_mem hw)).trans hsum
    have ha := length_encode_list_le ((order B).map key) (3 * B + 4)
      (by
        intro z hz
        obtain ⟨d, _, rfl⟩ := List.mem_map.mp hz
        exact key_le d)
    rw [List.length_map] at ha
    have he : (bound p).eval n = bound B := by
      simp [bound, B, counts, columns]
    rw [PolyRaw.encode_pair, List.length_append, length_delimit, PolyRaw.encode_pair,
      List.length_append, length_delimit, length_bitEncode_bits, he]
    rw [hwlen, order_length] at hw'
    rw [order_length] at hsum ha
    unfold a bound counts columns
    omega
  · have he : z (a,x) = goal B (F x) := by
      simp only [z, a, decodeD_bitEncode, ← emit_correct, goal, decode_encodeNat]
    rw [he, hg, (h x).2]
    exact color_pad (by simpa [hx, B] using (h x).1)

end Domains.Biology.ComputationalBiology.FlowDecomposition.Kernel
