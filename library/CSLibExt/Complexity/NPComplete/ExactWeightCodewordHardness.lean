/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExactWeightCodewordDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.ZMod.Basic
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# From 3-colorings to exact-weight codewords

Give each vertex and each edge a triple of bits, and add one spare triple so the requested
weight is positive even for the empty graph. Each triple has even parity. Asking for weight
twice the number of triples forces each to have weight two, so its unique zero identifies a
color. Each edge triple is the sum of its endpoints' triples: it can have weight two exactly
when the endpoints have different colors.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ExactWeightCodeword

open BitstringEncoding ComplexityTheory Computability Matrix
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polySize polyLengthLe polyEncode)
open CardinalitySubsetSum (polyFramedLength)

private abbrev Bits := List Bool

/-! ### Tabulating a polynomial-time bit-string map over unary indices

Work down from the length of the counter, prepending each result. To use length-bounded
iteration, reserve `L * p(L)` bits of padding where `L` is the length of the packed context and
counter and `p` bounds one result. Decrementing the counter pays for the next result.
-/

private def tab (n : ℕ) (f : ℕ → Bits) : Bits := (List.ofFn fun i : Fin n => f i.val).flatten

noncomputable section

private def state (p : Polynomial ℕ) (x i acc : Bits) : Bits :=
  let pad := List.replicate ((Polynomial.X * p).eval (delimit x ++ i).length) false
  delimit x ++ (delimit i ++ (delimit pad ++ acc))

private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))

private def advance (p : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let x := firstFrame s
  let i := firstFrame (afterFrame s)
  if i.isEmpty then s else state p x i.tail (f x i.tail.length ++ output s)

-- The guard also bounds the step on malformed states, which need not have any padding.
private def step (p : Polynomial ℕ) (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  if decide ((advance p f s).length ≤ s.length) then advance p f s else s

private theorem runTab (p : Polynomial ℕ) (f : Bits → ℕ → Bits)
    (hp : ∀ x i : Bits, (f x i.length).length ≤ p.eval (delimit x ++ i).length)
    (x i acc : Bits) (k : ℕ) (hk : i.length ≤ k) :
    output ((step p f)^[k] (state p x i acc)) = tab i.length (f x) ++ acc := by
  induction i generalizing k acc with
  | nil =>
    have he : step p f (state p x [] acc) = state p x [] acc := by
      simp [step, advance, state]
    rw [Function.iterate_fixed he]
    simp [output, state, tab]
  | cons b i ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      have hlen : (state p x i (f x i.length ++ acc)).length ≤
          (state p x (b :: i) acc).length := by
        let l := (delimit x ++ i).length
        have h := hp x i
        change _ ≤ p.eval l at h
        have hm := Nat.mul_le_mul_left (l + 1) (TM2Composition.eval_mono p (Nat.le_succ l))
        rw [Nat.succ_mul] at hm
        have hl : (delimit x ++ b :: i).length = l + 1 := by simp [l, Nat.add_assoc]
        simp only [state, Polynomial.eval_mul, Polynomial.eval_X, hl, List.length_append,
          length_delimit, List.length_replicate, List.length_cons]
        simp [l] at h hm ⊢
        omega
      have he : advance p f (state p x (b :: i) acc) =
          state p x i (f x i.length ++ acc) := by simp [advance, state, output]
      rw [Function.iterate_succ_apply, step, he, ite_eq_left (decide_eq_true hlen),
        ih _ _ (by simpa using hk)]
      simp only [tab, List.length_cons, List.ofFn_succ', List.concat_eq_append]
      simp

private theorem polyTab {n : Bits → Bits} {f : Bits → ℕ → Bits} (hn : IsPolyTime n)
    (hf : ∀ {x i : Bits → Bits}, IsPolyTime x → IsPolyTime i →
      IsPolyTime fun s => f (x s) (i s).length) :
    IsPolyTime fun s => tab (n s).length (f s) := by
  have hid : IsPolyTime (fun x : Bits => x) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  obtain ⟨p, hp⟩ := (hf polyFirstFrame polyAfterFrame).length_bound
  have hb (x i : Bits) : (f x i.length).length ≤ p.eval (delimit x ++ i).length := by
    simpa using hp (delimit x ++ i)
  have hs {x i a : Bits → Bits} (hx : IsPolyTime x) (hi : IsPolyTime i) (ha : IsPolyTime a) :
      IsPolyTime fun t => state p (x t) (i t) (a t) :=
    polyPack hx (polyPack hi (polyPack ((polyPack hx hi).comp (polySize (Polynomial.X * p))) ha))
  have ho : IsPolyTime output := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  have hi := polyAfterFrame.comp polyFirstFrame
  have ha : IsPolyTime (advance p f) := polyIte (hi.comp polyIsEmpty) hid
    (hs polyFirstFrame (hi.comp polyTail) (polyAppend (hf polyFirstFrame (hi.comp polyTail)) ho))
  have ht : IsPolyTime (step p f) := polyIte ((polyPair hid ha).comp polyLengthLe) ha hid
  have hit := ht.iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split <;> simp_all only [decide_eq_true_eq] <;> omega)
  have h := ((hs hid hn (polyConst [])).comp hit).comp ho
  convert h using 1
  funext s
  simp only [Function.comp_apply, length_bitEncode_bits]
  rw [runTab p f hb, List.append_nil]
  simp [state]
  omega

end

/-! ### The matrix, with one four-column block per triple -/

private abbrev Edge := ℕ × ℕ
private abbrev Groups := List (Option Edge)
private abbrev Triple := Fin 3 → ZMod 2

private def groups (n : ℕ) (es : List Edge) : Groups :=
  List.replicate (n + 1) none ++ es.map some

private def incident (i j : ℕ) : Option Edge → Bool
  | none => false
  | some (u, v) => (decide (i = j) ^^ decide (i = u)) ^^ decide (i = v)

private def cell (i : ℕ) (k : Fin 3) (j : ℕ) (e : Option Edge) : Fin 4 → Bool :=
  Fin.cases (decide (i = j)) fun t => decide (k = t) && incident i j e

private def blockList {α : Type} (m d : ℕ) (f : ℕ → Fin d → α) : List α :=
  List.ofFn fun r : Fin (m * d) =>
    let (i, k) := finProdFinEquiv.symm r
    f i k

private def table (m : ℕ) (g : ℕ → Option Edge) :
    DecodingOfLinearCodes.DecodingOfLinearCodesInstance :=
  (blockList m 3 fun i k => blockList m 4 fun j => cell i k j (g j),
    List.replicate (m * 4) false, m * 2)

private def bit (b : Bool) : ZMod 2 := if b then 1 else 0

private theorem table_iff (m : ℕ) (g : ℕ → Option Edge) :
    ExactWeightCodewordFeasible (table m g) ↔
      ∃ x : Fin m → Triple, (∑ i, hammingNorm (x i)) = m * 2 ∧
        ∀ (j : Fin m) (t : Fin 4), (∑ i : Fin m, ∑ k : Fin 3,
          x i k * bit (cell i k j (g j) t)) = 0 := by
  let a := table m g
  have hr : m * 3 = a.1.length := by simp [a, table, blockList]
  have hc : m * 4 = a.2.1.length := by simp [a, table]
  let R : Fin m × Fin 3 ≃ Fin a.1.length := finProdFinEquiv.trans (finCongr hr)
  let C : Fin m × Fin 4 ≃ Fin a.2.1.length := finProdFinEquiv.trans (finCongr hc)
  have coeff (i : Fin m) (k : Fin 3) (j : Fin m) (t : Fin 4) :
      DecodingOfLinearCodes.coeffMatrix a (R (i, k)) (C (j, t)) =
        bit (cell i k j (g j) t) := by
    have hR : (R (i, k)).val = (finProdFinEquiv (i, k)).val := rfl
    have hC : (C (j, t)).val = (finProdFinEquiv (j, t)).val := rfl
    simp only [DecodingOfLinearCodes.coeffMatrix, hR, hC]
    simp only [a, table, blockList, List.getD_eq_getElem?_getD, List.getElem?_ofFn, Fin.isLt,
      ↓reduceDIte, Option.getD_some, Fin.eta, Equiv.symm_apply_apply, bit]
  have weight (v : Fin a.1.length → ZMod 2) :
      hammingNorm v = ∑ i : Fin m, hammingNorm (fun k : Fin 3 => v (R (i, k))) := by
    simp only [hammingNorm, Finset.card_filter]
    rw [← R.sum_comp, Fintype.sum_prod_type]
  have check (v : Fin a.1.length → ZMod 2) :
      v ᵥ* DecodingOfLinearCodes.coeffMatrix a = DecodingOfLinearCodes.target a ↔
        ∀ (j : Fin m) (t : Fin 4), (∑ i : Fin m, ∑ k : Fin 3,
          v (R (i, k)) * bit (cell i k j (g j) t)) = 0 := by
    rw [funext_iff, ← C.forall_congr_right, Prod.forall]
    apply forall_congr' fun j => forall_congr' fun t => ?_
    have hz : DecodingOfLinearCodes.target a (C (j, t)) = 0 := by
      simp [DecodingOfLinearCodes.target, a, table, List.getD_eq_getElem?_getD,
        List.getElem?_replicate]
      split <;> rfl
    rw [hz, Matrix.vecMul_apply, dotProduct, ← R.sum_comp, Fintype.sum_prod_type]
    simp only [Matrix.col_apply, coeff]
  change (∃ v : Fin a.1.length → ZMod 2, hammingNorm v = m * 2 ∧
    v ᵥ* DecodingOfLinearCodes.coeffMatrix a = DecodingOfLinearCodes.target a) ↔ _
  simp_rw [weight, check]
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨fun i k => v (R (i, k)), hv⟩
  · rintro ⟨x, hx⟩
    exact ⟨fun r => x (R.symm r).1 (R.symm r).2, by simpa using hx⟩

private def lookup {m : ℕ} (x : Fin m → Triple) (j : ℕ) : Triple :=
  fun k => ∑ i : Fin m, if i.val = j then x i k else 0

private theorem lookup_fin {m : ℕ} (x : Fin m → Triple) (j : Fin m) : lookup x j = x j := by
  funext k
  simp [lookup, ← Fin.ext_iff]

private theorem bit_xor (a b : Bool) : bit (a ^^ b) = bit a + bit b := by
  cases a <;> cases b <;> decide

private theorem checks_iff {m : ℕ} (x : Fin m → Triple) (j : Fin m) (e : Option Edge) :
    (∀ t : Fin 4, (∑ i : Fin m, ∑ k : Fin 3, x i k * bit (cell i k j e t)) = 0) ↔
    (∑ k, x j k) = 0 ∧ ∀ u v, e = some (u, v) → ∀ k,
      x j k + lookup x u k + lookup x v k = 0 := by
  rw [Fin.forall_fin_succ]
  apply and_congr
  · rw [Finset.sum_comm]
    simp [cell, bit, ← Fin.ext_iff, mul_ite]
  · have h (i : Fin m) (t : Fin 3) :
        (∑ k : Fin 3, x i k * bit (cell i k j e t.succ)) = x i t * bit (incident i j e) := by
      simp [cell, bit, ite_and, mul_ite]
    simp_rw [h]
    rcases e with _ | ⟨u, v⟩
    · simp [incident, bit]
    · simp only [incident, bit_xor, mul_add, Finset.sum_add_distrib]
      simp [bit, mul_ite, lookup, ← Fin.ext_iff]

/-! ### Even triples of maximum weight are colors -/

private def word (c : Fin 3) : Triple := fun k => if c = k then 0 else 1

private theorem classify : ∀ x : Triple, (∑ k, x k) = 0 → hammingNorm x ≤ 2 ∧
    (hammingNorm x = 2 → ∃ c, ∀ k, x k = word c k) := by
  decide

private theorem word_ok : ∀ c, hammingNorm (word c) = 2 ∧ (∑ k, word c k) = 0 := by decide

private theorem different : ∀ a b c : Fin 3,
    (∀ k, word c k + word a k + word b k = 0) → a ≠ b := by decide

private theorem third : ∀ a b : Fin 3, a ≠ b →
    ∀ k, word (-(a + b)) k + word a k + word b k = 0 := by decide

private def graphTable (gs : Groups) := table gs.length (fun j => gs.getD j none)

private theorem graph_wellFormed (n : ℕ) (es : List Edge) :
    WellFormed (graphTable (groups n es)) := by
  simp [WellFormed, DecodingOfLinearCodes.WellFormed, graphTable, table, blockList, groups,
    List.mem_ofFn]

private theorem graph_feasible {n : ℕ} {es : List Edge}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    ExactWeightCodewordFeasible (graphTable (groups n es)) ↔ ∃ c, ColProper c es := by
  let gs := groups n es
  have hn : n ≤ gs.length := by simp [gs, groups]; omega
  have hv (i : ℕ) (hi : i < n) : gs.getD i none = none := by
    rw [List.getD_eq_getElem _ _ (hi.trans_le hn)]
    simp [gs, groups, List.getElem_append_left (show i < (List.replicate (n + 1)
      (none : Option Edge)).length by simp; omega)]
  have edges (u v : ℕ) : some (u, v) ∈ gs ↔ (u, v) ∈ es := by
    simp [gs, groups, List.mem_replicate]
  change ExactWeightCodewordFeasible (table gs.length (fun j => gs.getD j none)) ↔ _
  rw [table_iff]
  simp_rw [checks_iff]
  constructor
  · rintro ⟨x, hw, hc⟩
    have he : ∀ i : Fin gs.length, hammingNorm (x i) = 2 := by
      have hle : ∀ i ∈ Finset.univ, hammingNorm (x i) ≤ 2 :=
        fun i _ => (classify (x i) (hc i).1).1
      exact fun i => (Finset.sum_eq_sum_iff_of_le hle).mp (by simpa using hw) i
        (Finset.mem_univ i)
    choose color hcolor using fun i => (classify (x i) (hc i).1).2 (he i)
    let c : ℕ → Fin 3 := fun i => if h : i < gs.length then color ⟨i, h⟩ else 0
    have hlookup (i : ℕ) (hi : i < n) (k : Fin 3) : lookup x i k = word (c i) k := by
      have h := hi.trans_le hn
      rw [show lookup x i = x ⟨i, h⟩ from lookup_fin x ⟨i, h⟩, hcolor]
      simp [c, h]
    refine ⟨c, ?_⟩
    rintro ⟨u, v⟩ huv
    obtain ⟨hu, hv, -⟩ := hb _ huv
    obtain ⟨j, hj, he⟩ := List.mem_iff_getElem.mp ((edges u v).mpr huv)
    apply different _ _ (color ⟨j, hj⟩)
    intro k
    rw [← hcolor, ← hlookup _ hu, ← hlookup _ hv]
    exact (hc ⟨j, hj⟩).2 u v (by simpa only [List.getD_eq_getElem _ _ hj] using he) k
  · rintro ⟨c, hc⟩
    let color (j : Fin gs.length) : Fin 3 := match gs.getD j none with
      | none => c j
      | some (u, v) => -(c u + c v)
    let x (j : Fin gs.length) := word (color j)
    have hlookup (i : ℕ) (hi : i < n) : lookup x i = word (c i) := by
      rw [show lookup x i = x ⟨i, hi.trans_le hn⟩ from lookup_fin x ⟨i, hi.trans_le hn⟩]
      simp only [x, color, hv i hi]
    refine ⟨x, by simp [x, fun a => (word_ok a).1], fun j => ⟨(word_ok _).2, ?_⟩⟩
    intro u v hj k
    have he := (edges u v).mp (by
      rw [← hj, List.getD_eq_getElem _ _ j.isLt]
      exact List.getElem_mem _)
    obtain ⟨hu, hv, -⟩ := hb _ he
    rw [hlookup _ hu, hlookup _ hv]
    simpa only [x, color, hj] using third (c u) (c v) (hc _ he) k

/-! ### Writing the matrix on the canonical encoding -/

private theorem encode_blocks {α : Type} [BitstringEncoding α] (m d : ℕ) (f : ℕ → Fin d → α) :
    bitEncode (blockList m d f) = tab m (fun i => bitEncode (List.ofFn (f i))) := by
  have hb : blockList m d f = (List.ofFn fun i : Fin m => List.ofFn (f i)).flatten := by
    unfold blockList
    rw [List.ofFn_mul]
    congr 1
    apply List.ofFn_inj.mpr
    funext i
    apply List.ofFn_inj.mpr
    funext k
    have he : ∀ h, (⟨i.val * d + k.val, h⟩ : Fin (m * d)) = finProdFinEquiv (i, k) := by
      intro h
      apply Fin.ext
      change _ = k.val + d * i.val
      simp [Nat.add_comm, Nat.mul_comm]
    simp only [he, Equiv.symm_apply_apply]
  have hflat (xs : List (List α)) : bitEncode xs.flatten = (xs.map bitEncode).flatten := by
    change ((xs.flatten.map bitEncode).map delimit).flatten = _
    simp only [List.map_flatten, List.flatten_flatten]
    simp only [List.map_map, Function.comp_def]
    congr 2
    funext l
    rw [Cslib.Complexity.DenseSAT.Converter.bitEncode_eq_flatMap l, List.flatMap_def]
  rw [hb, hflat, List.map_ofFn]
  rfl

private theorem polyFixed {α : Type} [BitstringEncoding α] {d : ℕ} {f : Bits → Fin d → α}
    (hf : ∀ k, IsPolyTime fun s => bitEncode (f s k)) :
    IsPolyTime fun s => bitEncode (List.ofFn (f s)) := by
  induction d with
  | zero => simpa using polyConst (bitEncode ([] : List α))
  | succ d ih =>
    simp only [List.ofFn_succ, Cslib.Complexity.DenseSAT.Converter.bitEncode_cons]
    exact polyPack (hf 0) (ih (f := fun s i => f s i.succ) fun i => hf i.succ)

private theorem polyBlocksOf {α : Type} [BitstringEncoding α] {d : ℕ} {m : Bits → Bits}
    {f : Bits → ℕ → Fin d → α} (hm : IsPolyTime m)
    (hf : ∀ {x i : Bits → Bits}, IsPolyTime x → IsPolyTime i → ∀ k,
      IsPolyTime fun s => bitEncode (f (x s) (i s).length k)) :
    IsPolyTime fun s => bitEncode (blockList (m s).length d (f s)) := by
  simp only [encode_blocks]
  apply polyTab hm
  intro x i hx hi
  exact polyFixed (f := fun s => f (x s) (i s).length) (hf hx hi)

private theorem polyIndex : IsPolyTime (fun s : Bits => encodeNat s.length) := by
  have h := polyFramedLength.comp polyFirstFrame
  convert h using 1
  funext s
  simpa [Function.comp_def] using (firstFrame_delimit (encodeNat s.length) []).symm

private def readEdge (s : Bits) : Option Edge :=
  if s.isEmpty then none else some ((firstFrame s).length, (afterFrame s).length)

private def edgeAt (s : Bits) (j : ℕ) := readEdge (frameAt (encodeNat j) s)

private theorem polyCell {x i j : Bits → Bits} (hx : IsPolyTime x) (hi : IsPolyTime i)
    (hj : IsPolyTime j) (k : Fin 3) (t : Fin 4) :
    IsPolyTime fun s => cell (i s).length k (j s).length (edgeAt (x s) (j s).length) t := by
  have eqLen {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
      IsPolyTime fun s => decide ((a s).length = (b s).length) := by
    have h := ((polyPair hb ha).comp polyLengthLe).combine Bool.and
      ((polyPair ha hb).comp polyLengthLe)
    simpa [Function.comp_def, le_antisymm_iff] using h
  have hc (b : Bool) : IsPolyTime fun _ : Bits => b := polyHead (polyConst [b])
  have hij := eqLen hi hj
  cases t using Fin.cases with
  | zero => exact hij
  | succ t =>
    have hr := polyFrameAt (hj.comp polyIndex) hx
    have h := polyIteB (hr.comp polyIsEmpty) (hc false)
      ((hij.combine Bool.xor (eqLen hi (hr.comp polyFirstFrame))).combine Bool.xor
        (eqLen hi (hr.comp polyAfterFrame)))
    apply (hc (decide (k = t))).combine Bool.and _
    convert h using 1
    funext s
    simp only [Function.comp_apply, edgeAt, readEdge]
    split <;> rfl

private def countGroups := marks [false]

private def emitTable (s : Bits) := bitEncode (table (countGroups s).length (edgeAt s))

private theorem polyEmitTable : IsPolyTime emitTable := by
  have hm : IsPolyTime countGroups := polyBlocks [] (fun _ => []) (fun _ => [false])
  have hr : IsPolyTime fun s => bitEncode (table (countGroups s).length (edgeAt s)).1 := by
    refine polyBlocksOf (d := 3) (f := fun s i k => blockList (countGroups s).length 4
      (fun j => cell i k j (edgeAt s j))) hm ?_
    intro x i hx hi k
    refine polyBlocksOf (d := 4) (f := fun s j => cell (i s).length k j (edgeAt (x s) j))
      (hx.comp hm) ?_
    intro y j hy hj t
    exact (polyCell (hy.comp hx) (hy.comp hi) hj k t).comp polyEncode
  have hz : IsPolyTime fun s => List.replicate ((countGroups s).length * 4) false := by
    convert hm.comp (polySize (Polynomial.X * Polynomial.C 4)) using 1
    funext s
    simp only [Function.comp_apply]
    rw [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_C]
  have hk : IsPolyTime fun s => encodeNat ((countGroups s).length * 2) := by
    simpa [Function.comp_def, Nat.mul_two] using (polyAppend hm hm).comp polyIndex
  exact polyPack hr (polyPack (hz.comp polyEncode) hk)

/-! ### Reframing the graph and composing the reductions -/

-- An empty frame stands for a vertex or the spare triple. An edge carries two unary lengths.
private def payload : Option Edge → Bits
  | none => []
  | some (u, v) => delimit (List.replicate u true) ++ List.replicate v true

private def frames (gs : Groups) := ((gs.map payload).map delimit).flatten

private theorem emit_frames (gs : Groups) : emitTable (frames gs) = bitEncode (graphTable gs) := by
  have hread (e : Option Edge) : readEdge (payload e) = e := by
    rcases e with _ | ⟨u, v⟩
    · rfl
    · have hne : delimit (List.replicate u true) ≠ [] := by
        intro h
        have := congrArg List.length h
        simp at this
      simp [payload, readEdge, hne]
  have he : edgeAt (frames gs) = fun j => gs.getD j none := by
    funext j
    simp only [edgeAt, frames, frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat,
      List.getD_eq_getElem?_getD, List.getElem?_map]
    cases gs[j]? with
    | none => rfl
    | some e => exact hread e
  have hm : (countGroups (frames gs)).length = gs.length := by
    rw [countGroups, frames, marks_frames, List.flatten_replicate_singleton,
      List.length_replicate, List.length_map]
  rw [emitTable, he, hm, graphTable]

private def reframe : Option Bool → Bool → Option Bool × Bits
  | none, true => (none, [false])
  | none, false => (some false, [false])
  | some false, true => (some false, [true, true, true, true])
  | some false, false => (some true, [true, false])
  | some true, true => (some true, [true, true])
  | some true, false => (some false, [false])

private def prepare := scan reframe (fun _ => [])

private theorem prepare_edge (u v : ℕ) (r : Bits) :
    prepare (some false) (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
      delimit (payload (some (u, v))) ++ prepare (some false) r := by
  have hv : prepare (some true) (List.replicate v true ++ false :: r) =
      delimit (List.replicate v true) ++ prepare (some false) r := by
    induction v with
    | zero => rfl
    | succ v ih =>
      unfold prepare at *
      simp [List.replicate_succ, scan, reframe, delimit, ih]
  induction u with
  | zero => exact congrArg (fun s => true :: false :: s) hv
  | succ u ih =>
    unfold prepare payload at *
    simp [List.replicate_succ, scan, reframe, delimit, ih]

private theorem prepare_graph (n : ℕ) (es : List Edge) :
    prepare none (encodeE n es) = frames (groups n es) := by
  have he : prepare (some false) (es.flatMap fun e =>
      List.replicate e.1 true ++ false :: (List.replicate e.2 true ++ [false])) =
      frames (es.map some) := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      rcases e with ⟨u, v⟩
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append]
      rw [prepare_edge, ih]
      rfl
  induction n with
  | zero => exact congrArg (false :: ·) he
  | succ n ih =>
    unfold encodeE prepare groups frames at *
    simp only [List.replicate_succ, List.cons_append, List.map_cons, List.flatten_cons,
      scan, reframe, payload, delimit, List.nil_append] at ih ⊢
    rw [ih]

/-- **SAT reduces to EXACT-WEIGHT CODEWORD.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MS7]; Berlekamp, McEliece, and
van Tilborg (1978). -/
public theorem satDec_polyManyOneRed_exactWeightCodeword :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec exactWeightCodewordDec := by
  refine ⟨emitTable ∘ prepare none ∘ reduceCol,
    (isPolyTime_reduceCol.comp (polyScan reframe (fun _ => []) none)).comp polyEmitTable, ?_⟩
  intro x
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  have hr : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, Function.comp_apply, he,
    prepare_graph, emit_frames, Bool.eq_iff_iff, col3Dec_encodeE_eq_true]
  simp only [and_iff_right hr, true_and, colorable_iff_exists_colProper hb, exactWeightCodewordDec,
    bitDecode_bitEncode, decide_eq_true_eq, graph_wellFormed, graph_feasible hb]

end MetaMathlibExt.Complexity.NPComplete.ExactWeightCodeword
