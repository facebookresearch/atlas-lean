/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.KFlowAndCompression.Color
public import Domains.Biology.ComputationalBiology.KFlowAndCompression.Encoding
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import Cslib.Foundations.Data.Polynomial.Monotone
import Mathlib.Tactic

/-!
# Applying a kernel to a masked list of targets

The number of weights is independent of the list length. A disabled slot receives target
zero, attained by the empty subset. Equality of the padded answers implies equality of both
the kernel's word and its new parameter, hence equality of the decisions.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.FlowDecomposition.Kernel

open Cslib.Complexity AndCompression PolynomialEncoding FrameLoop
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open WantedExt.Biology.ComputationalBiology.KFlowDecompositionWanted

private abbrev Setup := List ℕ × ℕ × Tape
private abbrev Code := Setup × Tape × ℕ × List Tape
private abbrev Target := Tape × Tape → ℕ
private abbrev MapK := Tape × Tape → Tape × ℕ

private def query (z : Target) (p : Setup × List (Tape × Bool)) : Tape × Tape :=
  let T := p.2.map fun r => if r.2 then z (p.1.2.2, r.1) else 0
  (bitEncode (layers p.1.1 p.1.2.1 T), p.1.1.map fun _ => true)

private theorem raw_query {z : Target} (hz : PolyRaw z) : PolyRaw (query z) := by
  have hi : PolyRaw (fun p : Setup × List (Tape × Bool) => p.1) := PolyRaw.fst
  have hr : PolyRaw (fun p : Setup × List (Tape × Bool) => p.2) := PolyRaw.snd
  have ha := (hi.comp PolyRaw.snd).comp PolyRaw.snd
  have ht := PolyRaw.listMap (f := fun p r => if r.2 then z (p.1.2.2, r.1) else 0) hr
    ((PolyRaw.snd.comp PolyRaw.snd).ite (((PolyRaw.fst.comp ha).pair
      (PolyRaw.snd.comp PolyRaw.fst)).comp hz) (PolyRaw.const 0))
  have hw := hi.comp PolyRaw.fst
  have hs := (hi.comp PolyRaw.snd).comp PolyRaw.fst
  have hk := PolyRaw.listMap (f := fun _ _ => true) hw (PolyRaw.const true)
  exact (((hw.pair (hs.pair ht)).comp raw_layers).comp raw_encode).pair hk

private def evaluate (z : Target) (K : MapK) (p : Code × Tape × Bool × Tape) : Tape :=
  let i := p.1.2.2.1
  let xs := replaceAt (i, p.2.1, p.1.2.2.2)
  let r := replaceAt (i, p.2.2.1, p.2.2.2)
  padList (bitEncode (K (query z (p.1.1, xs.zip r))), p.1.2.1)

private theorem raw_evaluate {z : Target} (hz : PolyRaw z) {K : MapK} (hk : IsPolyTime K) :
    PolyRaw (evaluate z K) := by
  have hd : PolyRaw (fun p : Code × Tape × Bool × Tape => p.1) := PolyRaw.fst
  have ht : PolyRaw (fun p : Code × Tape × Bool × Tape => p.2) := PolyRaw.snd
  have hv := (hd.comp PolyRaw.snd).comp PolyRaw.snd
  have hi := hv.comp PolyRaw.fst
  have hx := (hi.pair ((ht.comp PolyRaw.fst).pair (hv.comp PolyRaw.snd))).comp raw_replaceAt
  have hr := (hi.pair (ht.comp PolyRaw.snd)).comp raw_replaceAt
  have hq := ((hd.comp PolyRaw.fst).pair ((hx.pair hr).comp PolyRaw.zip)).comp (raw_query hz)
  exact ((((hq.comp (PolyRaw.of_bitsPair hk)).comp raw_encode).pair
    ((hd.comp PolyRaw.snd).comp PolyRaw.fst))).comp raw_padList

variable {n m : ℕ}

private def inputs (xs : Fin (width m) → Word n) (r : Word (width m)) :=
  List.ofFn fun i => (List.ofFn (xs i), r i)

private def table (z : Target) (K : MapK) (a : Setup) : Table n m := fun xs r =>
  pad m (bitEncode (K (query z (a, inputs xs r))))

private def code (a : Setup) (s : Slot n m) : Code :=
  (a, List.replicate m false, s.2.val, List.ofFn fun i => List.ofFn (s.1 i))

private theorem evaluate_eq (z : Target) (K : MapK) (a : Setup) (s : Slot n m)
    (x : Word n) (b : Bool) (r : Word (width m)) :
    evaluate z K (code a s, List.ofFn x, b, List.ofFn r) =
      List.ofFn (probe (table z K a) s x b r) := by
  have hu : Function.update (fun i => List.ofFn (s.1 i)) s.2 (List.ofFn x) =
      fun i => List.ofFn (Function.update s.1 s.2 x i) := by
    funext i
    by_cases h : i = s.2
    · subst i; simp
    · simp [Function.update_of_ne h]
  simp only [evaluate, code, replaceAt_eq, hu, zip_words, padList_eq, probe, table, inputs]

private theorem query_eq (z : Target) (W : List ℕ) (a : Tape)
    (xs : Fin (width m) → Word n) (r : Word (width m)) :
    query z ((W, W.sum, a), inputs xs r) =
      (bitEncode (layers W W.sum (List.ofFn fun i => if r i then z (a,List.ofFn (xs i)) else 0)),
        List.replicate W.length true) := by
  simp only [query, inputs, List.map_ofFn, Function.comp_def, List.map_const']

private theorem separates {L : DecisionProblem} {z : Target} {K : MapK} (W : List ℕ) (a : Tape)
    (hn : W ≠ []) (hw : ∀ w ∈ W, 0 < w)
    (ha : ∀ x : Tape, x.length = n → (Attained W (z (a,x)) ↔ L x))
    (hk : ∀ x : Tape, let p := K (x, List.replicate W.length true);
      (bitEncode p).length < m ∧ kfdParam x W.length = kfdParam p.1 p.2) :
    Separates L (table (n := n) (m := m) z K (W, W.sum, a)) := by
  intro s hs x hx
  let xs := Function.update s.1 s.2 x
  let R := fun (b : Bool) (r : Word (width m)) => Function.update r s.2 b
  let F := fun b r => K (query z ((W, W.sum, a), inputs xs (R b r)))
  have hF (b r) : (bitEncode (F b r)).length < m ∧
      (kfdParam (F b r).1 (F b r).2 = true ↔ b = false) := by
    let T := List.ofFn fun i => if R b r i then z (a,List.ofFn (xs i)) else 0
    have hk' := hk (bitEncode (layers W W.sum T))
    dsimp only [F]
    rw [query_eq]
    refine ⟨hk'.1, ?_⟩
    rw [← hk'.2, layers_iff _ _ hn hw]
    rw [List.forall_mem_ofFn_iff]
    constructor
    · intro h
      cases hb : b with
      | false => rfl
      | true =>
        have hi := h s.2
        simp only [R, xs, Function.update_self, hb, ↓reduceIte] at hi
        exact False.elim (hx ((ha _ List.length_ofFn).mp hi))
    · rintro rfl i
      split
      · rename_i hi
        have hne : i ≠ s.2 := fun h => by subst i; simp [R] at hi
        rw [ha _ List.length_ofFn, show xs i = s.1 i by simp [xs, Function.update_of_ne hne]]
        exact hs i
      · exact ⟨∅, by simp⟩
  intro b b' r r' he
  have he' := pad_inj (hF b r).1 (hF b' r').1 he
  have eq : F b r = F b' r' := by
    have hh := congrArg (bitDecode (α := Tape × ℕ)) he'
    simpa only [bitDecode_bitEncode, Option.some.injEq] using hh
  have hb := (hF b r).2
  rw [eq, (hF b' r').2] at hb
  cases b <;> cases b' <;> simp at hb ⊢

private def size {R : Type} [Semiring R] (p m n : R) :=
  let t := 128 * (m + 1)
  m + (2 * p + 1 + (2 * (3 * m) + 1 + (2 * t + 1 + t * (2 * (3 * n) + 1))))

private theorem code_size {a : Setup} {p : ℕ} (ha : (bitEncode a).length ≤ p)
    (s : Slot n m) : (bitEncode (code a s)).length ≤ size p m n := by
  have hs : s.2.val.size ≤ width m := (Nat.size_le.mpr Nat.lt_two_pow_self).trans s.2.isLt.le
  have he := array_bound (n := 3 * n) (fun i => List.ofFn (s.1 i)) (by
    intro i
    rw [length_bitEncode_bits, List.length_ofFn])
  simp only [code, PolyRaw.encode_pair, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode, length_bitEncode_bits, List.length_replicate]
  change _ ≤ 128 * (m + 1) * (2 * (3 * n) + 1) at he
  change s.2.val.size ≤ 128 * (m + 1) at hs
  dsimp only [size]
  omega

/-- A polynomial kernel for the path-count parameter supplies short masked answers for
every NP language, using the simultaneous subset sum representation. -/
theorem compress (hk : HasPolyKernel kfdParam) (L : DecisionProblem) (hl : L ∈ NP) :
    Compressible L := by
  obtain ⟨p, z, hz, h⟩ := common_weights L hl
  obtain ⟨q, K, hK, hs⟩ := hk
  let M : Polynomial ℕ := 7 * q.comp p + 2
  let P := size p M Polynomial.X
  let run := fun s : Tape × Tape × Bool × Tape => evaluate z K (decodeD (α := Code) s.1, s.2)
  have hr : PolyRaw run := ((PolyRaw.fst.comp (raw_decodeD Code)).pair PolyRaw.snd).comp
    (raw_evaluate hz hK)
  refine ⟨P, run, hr, fun n => ?_⟩
  obtain ⟨W, a, hn, hw, ha, he⟩ := h n
  let m := M.eval n
  have hp : P.eval n = size (p.eval n) m n := by simp [P, m, size]
  have hlen : W.length ≤ p.eval n := by
    rw [PolyRaw.encode_pair, List.length_append, length_delimit] at ha
    exact (PolyRaw.length_le_encode_list W).trans (by omega)
  refine ⟨m, by rw [hp]; exact Nat.le_add_right _ _, table z K (W, W.sum, a),
    separates W a hn hw he ?_, fun s => ⟨bitEncode (code (W,W.sum,a) s), ?_, ?_⟩⟩
  · intro x
    let y := K (x, List.replicate W.length true)
    obtain ⟨h1,h2,h3⟩ := hs x W.length
    refine ⟨?_, h3⟩
    have hm : m = 7 * q.eval (p.eval n) + 2 := by simp [m, M, Polynomial.eval_comp]
    have hq := Polynomial.eval_mono q hlen
    have hk : y.2.size ≤ y.2 := Nat.size_le.mpr Nat.lt_two_pow_self
    change (bitEncode y).length < m
    rw [PolyRaw.encode_prod, List.length_append, length_delimit, length_bitEncode_bits,
      BinaryNatEncoding.length_bitEncode]
    change y.1.length ≤ _ at h1
    change y.2 ≤ _ at h2
    omega
  · rw [hp]; exact code_size ha s
  · intro x b r
    simp only [run, decodeD_bitEncode, evaluate_eq]

end Domains.Biology.ComputationalBiology.FlowDecomposition.Kernel
