/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.DecodingOfLinearCodesDefs
import CSLibExt.Coding.RegularSyndromeDecoding
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.GraphColoring.Hardness
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import Mathlib.Data.List.FinRange
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Nodup
import MathlibExt.Computability.TuringMachine.Composition
import MathlibExt.Computability.TuringMachine.Iteration

/-!
# SAT reduces to decoding linear codes

We use `reduceCol` to get a loop-free graph even on malformed inputs. The following
construction is derived here. Give each vertex and each edge a block of three rows, one
per color. The target is all ones. A column for each block forces an odd number of
selections in that block; the weight budget forces exactly one. For each edge, three
more columns require each color to occur an odd number of times among its two endpoints
and the edge itself. This is possible exactly when the endpoints have different colors:
give the edge the missing color.

We pad to one block per input bit of the graph, treating spare blocks like isolated vertices.
This makes both dimensions easy to generate. To justify writing the actual matrix in
polynomial time, we first prove a tabulation rule for concatenating variable-length words.
-/

namespace MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap length_bitEncode_list)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse
  (Bits polyConst polyDecode polyEncode polyLengthLe polySize)

/-! ### Tabulating a polynomial-time family of words -/

-- Consume a unary counter and the same number of bits from the following word.
private def trim (s : Bits) : Bits :=
  if (firstFrame s).isEmpty then s
  else delimit (firstFrame s).tail ++ (afterFrame s).tail

private theorem trim_run (w : Bits) (k : ℕ) (hk : w.length ≤ k) (y : Bits) :
    trim^[k] (delimit w ++ y) = delimit [] ++ y.drop w.length := by
  induction w generalizing k y with
  | nil => exact Function.iterate_fixed (by simp [trim]) k
  | cons b w ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [Function.iterate_succ_apply]
      have ht : trim (delimit (b :: w) ++ y) = delimit w ++ y.tail := by simp [trim]
      rw [ht, ih k (by simpa using hk), List.drop_tail, List.length_cons]

private theorem polyTrimmed {w y : Bits → Bits} (hw : IsPolyTime w) (hy : IsPolyTime y) :
    IsPolyTime (fun s => (y s).drop (w s).length) := by
  have ht : IsPolyTime trim :=
    polyIte (polyFirstFrame.comp polyIsEmpty) (polyDecode (f := id) polyEncode)
      (polyPack (polyFirstFrame.comp polyTail) (polyAfterFrame.comp polyTail))
  have hi := ht.iterate 3 (fun s => by
    rw [length_bitEncode_list, length_bitEncode_list]
    unfold trim
    split
    · omega
    · have := length_frames s
      simp only [List.length_append, length_delimit, List.length_tail]
      omega)
  convert ((polyPack hw hy).comp hi).comp polyAfterFrame using 1
  funext s
  simp only [Function.comp_apply, length_bitEncode_list]
  rw [trim_run _ _ (by simp only [List.length_append, length_delimit]; omega), afterFrame_delimit]

-- A state has a counter, a fixed context, spare space, and an output suffix.
private def tape (w x space acc : Bits) : Bits :=
  delimit w ++ (delimit x ++ (delimit space ++ acc))

private def tabStep (f : Bits → ℕ → Bits) (s : Bits) : Bits :=
  let w := firstFrame s
  let x := firstFrame (afterFrame s)
  let r := afterFrame (afterFrame s)
  let out := f x w.tail.length
  if w.isEmpty then s
  else if decide (out.length ≤ (firstFrame r).length) then
    tape w.tail x ((firstFrame r).drop out.length) (out ++ afterFrame r)
  else s

private theorem tabStep_length (f : Bits → ℕ → Bits) (s : Bits) :
    (tabStep f s).length ≤ s.length + 3 := by
  have := length_frames s
  have := length_frames (afterFrame s)
  have := length_frames (afterFrame (afterFrame s))
  simp only [tabStep, decide_eq_true_eq, tape, List.length_tail]
  split
  · omega
  split
  · simp only [List.length_append, length_delimit, List.length_tail, List.length_drop]
    omega
  · omega

private theorem polyTabStep {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length) :
    IsPolyTime (tabStep f) := by
  have hid := polyDecode (f := id) polyEncode
  have hw := polyFirstFrame.comp polyTail
  have hx := polyAfterFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyAfterFrame
  have hsp := hr.comp polyFirstFrame
  have ho : IsPolyTime (fun s => f (firstFrame (afterFrame s)) (firstFrame s).tail.length) := by
    simpa only [Function.comp_def, firstFrame_delimit, afterFrame_delimit] using
      (polyPack hx hw).comp hf
  exact polyIte (polyFirstFrame.comp polyIsEmpty) hid
    (polyIte ((polyPair hsp ho).comp polyLengthLe)
      (polyPack hw (polyPack hx (polyPack (polyTrimmed ho hsp)
        (polyAppend ho (hr.comp polyAfterFrame))))) hid)

private def output (s : Bits) := afterFrame (afterFrame (afterFrame s))

private theorem tab_run (f : Bits → ℕ → Bits) (x : Bits) (b : ℕ) (w : Bits)
    (hb : ∀ i < w.length, (f x i).length ≤ b) (k : ℕ) (hk : w.length ≤ k)
    (space acc : Bits) (hs : w.length * b ≤ space.length) :
    output ((tabStep f)^[k] (tape w x space acc)) =
      (List.finRange w.length).flatMap (fun i => f x i.val) ++ acc := by
  induction w generalizing space acc k with
  | nil =>
    have he : tabStep f (tape [] x space acc) = tape [] x space acc := by simp [tabStep, tape]
    rw [Function.iterate_fixed he]
    simp [output, tape]
  | cons a w ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      rw [List.length_cons, Nat.succ_mul] at hs
      have h := hb w.length (by simp)
      have he : tabStep f (tape (a :: w) x space acc) =
          tape w x (space.drop (f x w.length).length) (f x w.length ++ acc) := by
        simp [tabStep, tape, show (f x w.length).length ≤ space.length by omega]
      rw [Function.iterate_succ_apply, he,
        ih (fun i hi => hb i (by simp; omega)) k (by simpa using hk) _ _
          (by rw [List.length_drop]; omega)]
      simp only [List.length_cons, List.finRange_succ_last, List.flatMap_append,
        List.flatMap_map, Fin.val_castSucc, List.flatMap_singleton, Fin.val_last,
        List.append_assoc]

-- Each step prepends the chunk for the last remaining index and consumes that much
-- space. The guard bounds growth by three bits even if a state is missing delimiters.
-- `IsPolyTime.length_bound` supplies the polynomial budget per chunk at initialization.
private theorem polyTab {f : Bits → ℕ → Bits}
    (hf : IsPolyTime fun s => f (firstFrame s) (afterFrame s).length)
    {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => (List.finRange (w s).length).flatMap (fun i => f (x s) i.val) := by
  obtain ⟨p, hp⟩ := hf.length_bound
  let room (s : Bits) :=
    List.replicate ((Polynomial.X * p).eval (delimit (x s) ++ w s).length) false
  have hr : IsPolyTime room := (polyPack hx hw).comp (polySize _)
  have ht : IsPolyTime (fun s => tape (w s) (x s) (room s) []) :=
    polyPack hw (polyPack hx (polyPack hr (polyConst [])))
  have hi := (polyTabStep hf).iterate 9 (fun s => by
    rw [length_bitEncode_list, length_bitEncode_list]
    have := tabStep_length f s
    omega)
  have hout : IsPolyTime output := (polyAfterFrame.comp polyAfterFrame).comp polyAfterFrame
  convert (ht.comp hi).comp hout using 1
  funext s
  let n := (delimit (x s) ++ w s).length
  have hb : ∀ i < (w s).length, (f (x s) i).length ≤ p.eval n := by
    intro i hi'
    have h := hp (delimit (x s) ++ List.replicate i false)
    simp only [firstFrame_delimit, afterFrame_delimit, List.length_append,
      List.length_replicate] at h
    exact h.trans (TM2Composition.eval_mono p (by unfold n; rw [List.length_append]; omega))
  simp only [Function.comp_apply]
  rw [tab_run f _ _ _ hb _ _ _ _ _, List.append_nil]
  · simp only [length_bitEncode_list, tape, List.length_append, length_delimit]; omega
  · simp only [room, List.length_replicate, Polynomial.eval_mul, Polynomial.eval_X]
    exact Nat.mul_le_mul_right _ (by rw [List.length_append]; omega)

/-! ### Reading the edge attached to a block -/

-- The first n + 1 blocks have empty payloads. Subsequent blocks hold one edge each,
-- with the first unary endpoint framed inside the payload and the second unframed.
private def edgeData (e : ℕ × ℕ) : Bits :=
  delimit (List.replicate e.1 true) ++ List.replicate e.2 true

private def reframe : Option Bool → Bool → Option Bool × Bits
  | none, b => (if b then none else some true, [false])
  | some true, true => (some true, [true, true, true, true])
  | some true, false => (some false, [true, false])
  | some false, true => (some false, [true, true])
  | some false, false => (some true, [false])

private def payload (x : Bits) (j : ℕ) : Bits :=
  frameAt (encodeNat j) (scan reframe (fun _ => []) none x)

private theorem reframe_edge (u v : ℕ) (r : Bits) :
    scan reframe (fun _ => []) (some true)
        (List.replicate u true ++ false :: (List.replicate v true ++ false :: r)) =
      delimit (edgeData (u, v)) ++ scan reframe (fun _ => []) (some true) r := by
  have hv : scan reframe (fun _ => []) (some false) (List.replicate v true ++ false :: r) =
      delimit (List.replicate v true) ++ scan reframe (fun _ => []) (some true) r := by
    induction v with
    | zero => rfl
    | succ v ih => simp [List.replicate_succ, scan, reframe, delimit, ih]
  induction u with
  | zero => simp [scan, reframe, edgeData, delimit, hv]
  | succ u ih =>
    simp only [List.replicate_succ, List.cons_append, scan, reframe, ih]
    rfl

private theorem payload_encodeE (n : ℕ) (es : List (ℕ × ℕ)) (j : ℕ) :
    payload (encodeE n es) j =
      (List.replicate (n + 1) [] ++ es.map edgeData).getD j [] := by
  have hes : scan reframe (fun _ => []) (some true)
      (es.flatMap fun e => List.replicate e.1 true ++ false :: (List.replicate e.2 true ++
        [false])) = ((es.map edgeData).map delimit).flatten := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      simp only [List.flatMap_cons, List.append_assoc, List.cons_append, List.nil_append,
        reframe_edge, ih, List.map_cons, List.flatten_cons]
  have he : scan reframe (fun _ => []) none (encodeE n es) =
      ((List.replicate (n + 1) [] ++ es.map edgeData).map delimit).flatten := by
    induction n with
    | zero => simp [encodeE, scan, reframe, hes, delimit]
    | succ n ih =>
      change scan reframe _ none (true :: encodeE n es) = _
      rw [scan, reframe, List.replicate_succ]
      simpa [delimit] using ih
  simp only [payload, he, frameAt, undelimitBlocks_flatten_delimit, decode_encodeNat]

private structure Represents (x : Bits) (n : ℕ) (es : List (ℕ × ℕ)) : Prop where
  fits : n < x.length
  valid : ∀ j : Fin x.length, payload x j = [] ∨
    n ≤ j.val ∧ ∃ e ∈ es, payload x j = edgeData e
  covers : ∀ e ∈ es, ∃ j : Fin x.length, n ≤ j.val ∧ payload x j = edgeData e

private theorem represents_encodeE (n : ℕ) (es : List (ℕ × ℕ)) :
    Represents (encodeE n es) n es := by
  have hlen : n + 1 + es.length ≤ (encodeE n es).length := by
    induction es with
    | nil => simp [encodeE]
    | cons e es ih =>
      simp only [encodeE, List.length_append, List.length_cons, List.length_replicate,
        List.flatMap_cons, List.length_nil] at ih ⊢
      omega
  refine ⟨by omega, fun j => ?_, fun e he => ?_⟩
  · rw [payload_encodeE]
    by_cases hj : j.val < n + 1
    · left
      rw [List.getD_append _ _ _ _ (by simpa using hj), List.getD_replicate _ hj]
    rw [List.getD_append_right _ _ _ _ (by simp; omega), List.length_replicate]
    by_cases h : j.val - (n + 1) < es.length
    · right
      refine ⟨by omega, es[j.val - (n + 1)], List.getElem_mem h, ?_⟩
      rw [List.getD_eq_getElem _ _ (by simpa using h), List.getElem_map]
    exact Or.inl (List.getD_eq_default _ _ (by simp; omega))
  · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp he
    refine ⟨⟨n + 1 + k, by omega⟩, Nat.le_trans (Nat.le_succ n) (Nat.le_add_right _ _), ?_⟩
    rw [payload_encodeE, List.getD_append_right _ _ _ _ (by simp)]
    simp only [List.length_replicate, Nat.add_sub_cancel_left]
    rw [List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map]

/-! ### The matrix, indexed by blocks -/

private def grid {R C : Type} (rs : List R) (cs : List C) (a : R → C → Bool) (b : ℕ) :
    DecodingOfLinearCodesInstance :=
  (rs.map fun r => cs.map (a r), cs.map fun _ => true, b)

-- Reindex the list-based decoding problem without requiring the row values to be distinct.
private theorem grid_feasible {R C : Type} [Fintype R] (rs : List R) (cs : List C)
    (a : R → C → Bool) (b : ℕ) (hd : rs.Nodup) (hr : ∀ r, r ∈ rs) (hc : ∀ c, c ∈ cs) :
    DecodingOfLinearCodesFeasible (grid rs cs a b) ↔
      ∃ z : R → ZMod 2, hammingNorm z ≤ b ∧ ∀ c, (∑ r, if a r c then z r else 0) = 1 := by
  let t := grid rs cs a b
  have lr : t.1.length = rs.length := by simp [t, grid]
  have lc : t.2.1.length = cs.length := by simp [t, grid]
  let e : Fin t.1.length ≃ R := (finCongr lr).trans (Equiv.ofBijective rs.get
    ⟨List.nodup_iff_injective_get.mp hd, fun r => List.mem_iff_get.mp (hr r)⟩)
  let g : Fin t.2.1.length → C := cs.get ∘ finCongr lc
  have hg : Function.Surjective g :=
    Function.Surjective.comp (fun c => List.mem_iff_get.mp (hc c)) (finCongr lc).surjective
  have ha (i : Fin t.1.length) (j : Fin t.2.1.length) :
      coeffMatrix t i j = if a (e i) (g j) then 1 else 0 := by
    have hi : i.val < rs.length := lr ▸ i.isLt
    have hj : j.val < cs.length := lc ▸ j.isLt
    simp only [coeffMatrix, t, grid]
    rw [List.getD_eq_getElem (n := i.val) _ [] (by simpa using hi), List.getElem_map,
      List.getD_eq_getElem _ false (by simpa using hj), List.getElem_map]
    rfl
  have hy (j : Fin t.2.1.length) : target t j = 1 := by
    have hj := j.isLt
    unfold target
    rw [List.getD_eq_getElem _ _ hj]
    simp [t, grid]
  change DecodingOfLinearCodesFeasible t ↔ _
  rw [DecodingOfLinearCodesFeasible, (e.arrowCongr (Equiv.refl (ZMod 2))).exists_congr_left]
  refine exists_congr fun z => ?_
  change hammingNorm (fun i => z (e i)) ≤ b ∧
    Matrix.vecMul (fun i => z (e i)) (coeffMatrix t) = target t ↔ _
  have hw : hammingNorm (fun i => z (e i)) = hammingNorm z := by
    simp only [hammingNorm, Finset.card_filter]
    exact e.sum_comp (fun r => if z r ≠ 0 then 1 else 0)
  rw [hw, funext_iff, hg.forall (p := fun c => (∑ r, if a r c then z r else 0) = 1)]
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  rw [hy, Matrix.vecMul, dotProduct, ← e.sum_comp (fun r => if a r (g j) then z r else 0)]
  simp [ha, mul_ite]

private def checks : List (Option (Fin 3)) := none :: (List.finRange 3).map some

-- For an empty payload all four columns repeat the block parity check.
private def cell (i : ℕ) (k : Fin 3) (j : ℕ) (p : Bits) : Option (Fin 3) → Bool
  | none => decide (i = j)
  | some c => if p.isEmpty then decide (i = j) else
      (decide (i = j) || decide (i = (firstFrame p).length) ||
        decide (i = (afterFrame p).length)) && decide (k = c)

private def instanceOf (x : Bits) : DecodingOfLinearCodesInstance :=
  grid (List.finRange x.length ×ˢ List.finRange 3)
    (List.finRange x.length ×ˢ checks)
    (fun r c => cell r.1 r.2 c.1 (payload x c.1) c.2) x.length

private theorem wellFormed_instanceOf {x : Bits} (h : 0 < x.length) :
    WellFormed (instanceOf x) := by
  refine ⟨fun row hr => ?_, h⟩
  obtain ⟨r, _, rfl⟩ := List.mem_map.mp hr
  simp [instanceOf, grid]

open Cslib.CodingTheory

-- A weight budget of one per block leaves no slack if every block has odd parity.
private theorem regular_of_parity {N : ℕ} {z : Fin N × Fin 3 → ZMod 2}
    (hw : hammingNorm z ≤ N) (hp : ∀ j, ∑ k, z (j, k) = 1) : IsRegularWord z := by
  let wt (j : Fin N) := hammingNorm (fun k => z (j, k))
  have hpos : ∀ j ∈ Finset.univ, 1 ≤ wt j := by
    intro j _
    apply hammingNorm_pos_iff.mpr
    intro hz
    have he := hp j
    change (∑ k, (fun k => z (j, k)) k) = 1 at he
    rw [hz] at he
    simp at he
  have he : ∑ j, wt j = hammingNorm z := by
    simp only [wt, hammingNorm, Finset.card_filter, Fintype.sum_prod_type]
  have hsum : (∑ _ : Fin N, 1) = ∑ j, wt j := by
    apply le_antisymm (Finset.sum_le_sum hpos)
    simpa only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
      mul_one] using hw
  exact isRegularWord_iff_hammingNorm_chunks.mpr fun j =>
    ((Finset.sum_eq_sum_iff_of_le hpos).mp hsum j (Finset.mem_univ j)).symm

private def Passes (x : Bits) (f : Fin x.length → Fin 3) (j : Fin x.length)
    (c : Option (Fin 3)) : Prop :=
  (∑ i : Fin x.length, if cell i (f i) j (payload x j) c then (1 : ZMod 2) else 0) = 1

private theorem passes_block {x : Bits} (f : Fin x.length → Fin 3) (j : Fin x.length) :
    Passes x f j none := by
  simp [Passes, cell, Fin.val_inj]

private theorem feasible_iff_passes (x : Bits) :
    DecodingOfLinearCodesFeasible (instanceOf x) ↔ ∃ f, ∀ j c, Passes x f j c := by
  let a := fun (r : Fin x.length × Fin 3) (c : Fin x.length × Option (Fin 3)) =>
    cell r.1 r.2 c.1 (payload x c.1) c.2
  let ok (z : Fin x.length × Fin 3 → ZMod 2) :=
    ∀ c, (∑ r, if a r c then z r else 0) = 1
  have he (f : Fin x.length → Fin 3) : ok (regularWordOfPositions f) ↔ ∀ j c, Passes x f j c := by
    unfold ok
    rw [Prod.forall]
    refine forall_congr' fun j => forall_congr' fun c => ?_
    rw [Fintype.sum_prod_type]
    unfold Passes
    apply iff_of_eq
    apply congrArg (fun u : ZMod 2 => u = 1)
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single_of_mem (f i) (Finset.mem_univ _) (by
      intro k _ hk
      simp [hk])]
    simp [a]
  unfold instanceOf
  rw [grid_feasible _ _ _ _ ((List.nodup_finRange _).product (List.nodup_finRange _))
    (by rintro ⟨i, k⟩; simp) (by rintro ⟨j, _ | c⟩ <;> simp [checks])]
  change (∃ z, hammingNorm z ≤ x.length ∧ ok z) ↔ _
  constructor
  · rintro ⟨z, hw, hz⟩
    have hp : ∀ j, ∑ k, z (j, k) = 1 := by
      intro j
      have h := hz (j, none)
      rw [Fintype.sum_prod_type, Finset.sum_eq_single_of_mem j (Finset.mem_univ _) (by
        intro i _ hij
        simp [a, cell, Fin.val_inj, hij])] at h
      simpa [a, cell] using h
    obtain ⟨f, _, rfl⟩ := bijOn_regularWord_of_positions.surjOn
      (show z ∈ {z | IsRegularWord z} from regular_of_parity hw hp)
    exact ⟨f, (he f).mp hz⟩
  · rintro ⟨f, hf⟩
    have hr : IsRegularWord (regularWordOfPositions f) :=
      bijOn_regularWord_of_positions.mapsTo (Set.mem_univ f)
    exact ⟨_, hr.hammingNorm_eq.le, (he f).mpr hf⟩

/-! ### The edge constraints -/

private theorem three_colors : ∀ d a b : Fin 3,
    (∀ c : Fin 3, (if d = c then (1 : ZMod 2) else 0) +
      ((if a = c then 1 else 0) + (if b = c then 1 else 0)) = 1) ↔
      a ≠ b ∧ d = -a - b := by decide

private theorem passes_edge {x : Bits} (f : Fin x.length → Fin 3) (j u v : Fin x.length)
    (hju : j ≠ u) (hjv : j ≠ v) (huv : u ≠ v)
    (hp : payload x j = edgeData (u.val, v.val)) :
    (∀ c, Passes x f j (some c)) ↔ f u ≠ f v ∧ f j = -f u - f v := by
  rw [← three_colors]
  refine forall_congr' fun c => ?_
  have hn : (edgeData (u.val, v.val)).isEmpty = false := by
    simp [edgeData, ← List.length_pos_iff, length_delimit]
  unfold Passes
  rw [hp, ← Finset.sum_subset (Finset.subset_univ ({j, u, v} : Finset (Fin x.length))) (by
    intro i _ hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp only [cell, hn, Bool.false_eq_true, ↓reduceIte]
    simp [edgeData, Fin.val_inj, hi.1, hi.2.1, hi.2.2])]
  rw [Finset.sum_insert (by simp [hju, hjv]), Finset.sum_insert (by simp [huv]),
    Finset.sum_singleton]
  simp only [cell, hn, Bool.false_eq_true, ↓reduceIte]
  simp [edgeData]

private theorem passes_iff_proper {x : Bits} {n : ℕ} {es : List (ℕ × ℕ)}
    (hx : Represents x n es) (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    (∃ f, ∀ j c, Passes x f j c) ↔ ∃ g, ColProper g es := by
  have edge (f : Fin x.length → Fin 3) (j : Fin x.length) (hj : n ≤ j.val)
      (e : ℕ × ℕ) (he : e ∈ es) (hp : payload x j = edgeData e) :=
    passes_edge f j ⟨e.1, (hb e he).1.trans hx.fits⟩ ⟨e.2, (hb e he).2.1.trans hx.fits⟩
      (fun h => (hb e he).1.not_ge (hj.trans (congrArg Fin.val h).le))
      (fun h => (hb e he).2.1.not_ge (hj.trans (congrArg Fin.val h).le))
      (fun h => (hb e he).2.2 (congrArg Fin.val h)) hp
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun i => if h : i < x.length then f ⟨i, h⟩ else 0, fun e he => ?_⟩
    obtain ⟨j, hj, hp⟩ := hx.covers e he
    simp only [(hb e he).1.trans hx.fits, (hb e he).2.1.trans hx.fits, dite_true]
    exact ((edge f j hj e he hp).mp (fun c => hf j (some c))).1
  · rintro ⟨g, hg⟩
    let f (i : Fin x.length) := if i.val < n then g i.val else
      -g (firstFrame (payload x i)).length - g (afterFrame (payload x i)).length
    refine ⟨f, fun j => ?_⟩
    rintro (_ | c)
    · exact passes_block f j
    rcases hx.valid j with hp | ⟨hj, e, he, hp⟩
    · simp [Passes, cell, hp, Fin.val_inj]
    apply (edge f j hj e he hp).mpr _ c
    simpa [f, (hb e he).1, (hb e he).2.1, Nat.not_lt.mpr hj, hp, edgeData] using hg e he

private theorem decision_instanceOf {n : ℕ} {es : List (ℕ × ℕ)}
    (hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) :
    col3Dec (encodeE n es) = decodingOfLinearCodesDec (bitEncode (instanceOf (encodeE n es))) := by
  have hx := represents_encodeE n es
  have hw := wellFormed_instanceOf (Nat.zero_lt_of_lt hx.fits)
  have he : ∀ e ∈ es, e.1 < n ∧ e.2 < n := fun e h => ⟨(hb e h).1, (hb e h).2.1⟩
  apply Bool.eq_iff_iff.mpr
  simp only [col3Dec_encodeE_eq_true, true_and, colorable_iff_exists_colProper hb,
    decodingOfLinearCodesDec, bitDecode_bitEncode, decide_eq_true_eq, hw,
    feasible_iff_passes, passes_iff_proper hx hb]
  exact and_iff_right he

/-! ### Writing the matrix in polynomial time -/

private theorem polyLengthCode {w : Bits → Bits} (hw : IsPolyTime w) :
    IsPolyTime (fun s => encodeNat (w s).length) := by
  have h (l : Bits) : firstFrame (delimit l) = l := by
    simpa using firstFrame_delimit l []
  simpa only [Function.comp_def, h] using
    (hw.comp CardinalitySubsetSum.polyFramedLength).comp polyFirstFrame

-- Both indices are presented in unary (by the lengths of i and j). The color and
-- check within a block are fixed, so the only unbounded comparisons are of lengths.
private theorem polyCell {x i j : Bits → Bits} (hx : IsPolyTime x)
    (hi : IsPolyTime i) (hj : IsPolyTime j) (k : Fin 3) (c : Option (Fin 3)) :
    IsPolyTime fun s => cell (i s).length k (j s).length (payload (x s) (j s).length) c := by
  have he {w : Bits → Bits} (hw : IsPolyTime w) :
      IsPolyTime fun s => decide ((i s).length = (w s).length) := by
    simpa only [decode_encodeNat] using polyNatEq (polyLengthCode hi) (polyLengthCode hw)
  have hp : IsPolyTime (fun s => payload (x s) (j s).length) :=
    polyFrameAt (polyLengthCode hj) (hx.comp (polyScan reframe (fun _ => []) none))
  cases c with
  | none => exact he hj
  | some c =>
    have hc : IsPolyTime (fun _ : Bits => decide (k = c)) := polyHead (polyConst [decide (k = c)])
    exact polyIteB (hp.comp polyIsEmpty) (he hj)
      ((((he hj).combine Bool.or (he (hp.comp polyFirstFrame))).combine Bool.or
        (he (hp.comp polyAfterFrame))).combine Bool.and hc)

-- Tabulate a fixed list of entries per index, in the order of the list product.
private theorem polyBlocksOf {A B : Type} [BitstringEncoding B] (as : List A)
    (f : Bits → ℕ → A → B)
    (hf : ∀ a, IsPolyTime fun s => bitEncode (f (firstFrame s) (afterFrame s).length a))
    {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => bitEncode (((List.finRange (w s).length).product as).map
      fun p => f (x s) p.1 p.2) := by
  simp only [bitEncode_eq_flatMap, List.product, List.flatMap_map, List.flatMap_assoc]
  refine polyTab (f := fun y i => as.flatMap fun a => delimit (bitEncode (f y i a))) ?_ hx hw
  induction as with
  | nil => exact polyConst []
  | cons a as ih => exact polyAppend ((hf a).comp polyDelimit) ih

private def row (x : Bits) (i : ℕ) (k : Fin 3) : Bits :=
  ((List.finRange x.length).product checks).map fun c => cell i k c.1 (payload x c.1) c.2

private theorem polyRow (k : Fin 3) :
    IsPolyTime fun s => bitEncode (row (firstFrame s) (afterFrame s).length k) := by
  have hid := polyDecode (f := id) polyEncode
  exact polyBlocksOf checks (fun t j c =>
      cell (afterFrame t).length k j (payload (firstFrame t) j) c)
    (fun c => (polyCell (polyFirstFrame.comp polyFirstFrame) (polyFirstFrame.comp polyAfterFrame)
      polyAfterFrame k c).comp isPolyTime_singleton) hid polyFirstFrame

private theorem polyInstanceOf : IsPolyTime fun x => bitEncode (instanceOf x) := by
  have hid := polyDecode (f := id) polyEncode
  have hm := polyBlocksOf (List.finRange 3) row polyRow hid hid
  have hy := polyBlocksOf checks (fun _ _ _ => true)
    (fun _ => polyConst (bitEncode true)) hid hid
  exact polyPack hm (polyPack hy (polyLengthCode hid))

/-- **SAT reduces to DECODING OF LINEAR CODES.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MS7]; Berlekamp, McEliece, and
van Tilborg (1978). -/
public theorem satDec_polyManyOneRed_decodingOfLinearCodes :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec decodingOfLinearCodesDec := by
  refine ⟨_, isPolyTime_reduceCol.comp polyInstanceOf, fun x => ?_⟩
  obtain ⟨n, es, he, hb⟩ := GraphColoring.Hardness.reduceCol_range x
  rw [satDec_eq_col3Dec_reduceCol, Function.comp_apply, he]
  exact decision_instanceOf hb

end MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes
