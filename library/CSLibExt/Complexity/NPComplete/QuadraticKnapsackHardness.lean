/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.QuadraticKnapsackDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.CookLevin.InitFamily
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.Karp.ThreeSatEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.Copy
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import Mathlib.Tactic.FinCases
import MathlibExt.Data.List.SublistSum

/-!
# SAT reduces to QUADRATIC KNAPSACK

Use the SAT to VERTEX COVER to SUBSET SUM reductions. For numbers `as` and target `t`,
add a switch of weight one at index zero. Only its row of the profit matrix can be nonzero:
selecting the switch earns the sum of the selected numbers. Positive numbers weigh twice
as much as their value; zeroes weigh one and can be omitted. Thus capacity `2*t + 1` and
profit threshold `t` enforce equality, even for `t = 0`.

The switch row reuses the input frames. A separate machine writes the remaining zero rows
in quadratic time in the number of frames, without counting up to any binary input value.
-/

namespace MetaMathlibExt.Complexity.NPComplete.QuadraticKnapsack

open BitstringEncoding Computability Cslib.Complexity Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding StreamScan FrameMap
open Cslib.Complexity.DenseSAT.Converter (bitEncode_cons bitEncode_eq_flatMap)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

private def weight (a : ℕ) := if a = 0 then 1 else 2 * a

private def zeroRows (n : ℕ) := List.replicate n (List.replicate (n + 1) (0 : ℕ))

private def fromSum (as : List ℕ) (t : ℕ) : QuadraticKnapsackInstance :=
  ((0 :: as).map weight, 2 * t + 1, (0 :: as) :: zeroRows as.length, t)

private theorem wellFormed_fromSum (as : List ℕ) (t : ℕ) : WellFormed (fromSum as t) := by
  refine ⟨?_, by simp [fromSum], by simp [fromSum, zeroRows], ?_⟩
  · intro w hw
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hw
    unfold weight
    split <;> omega
  · simp [fromSum, zeroRows, List.mem_replicate]

-- Keep occurrences distinct, including when two entries have the same value.
private theorem sum_iff (xs : List ℕ) (t : ℕ) :
    (∃ l : List ℕ, l.Sublist xs ∧ l.sum = t) ↔
      ∃ S : Finset ℕ, (∀ i ∈ S, i < xs.length) ∧ ∑ i ∈ S, xs.getD i 0 = t := by
  let f := fun i => xs.getD i 0
  have hr : (List.range xs.length).map f = xs := by
    simpa [f] using Cslib.Complexity.CookLevin.InitFamily.map_range_getD xs id
  simpa only [hr, List.mem_range] using
    List.exists_sublist_map_sum_eq_iff (List.range xs.length) List.nodup_range f t

private theorem profit (as : List ℕ) (S : Finset ℕ) :
    (∑ i ∈ S, ∑ j ∈ S, (((0 :: as) :: zeroRows as.length).getD i []).getD j 0) =
      if 0 ∈ S then ∑ j ∈ S, (0 :: as).getD j 0 else 0 := by
  rw [← Finset.sum_ite_eq' S 0 (fun _ => ∑ j ∈ S, (0 :: as).getD j 0)]
  apply Finset.sum_congr rfl
  intro i _
  cases i with
  | zero => simp
  | succ i =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    apply Finset.sum_eq_zero
    intro j _
    rw [List.getD_cons_succ]
    simp [zeroRows, List.getD, List.getElem?_replicate]
    split <;> simp [List.getElem?_replicate]
    split <;> rfl

private theorem feasible_iff (as : List ℕ) (t : ℕ) :
    QuadraticKnapsackFeasible (fromSum as t) ↔ ∃ l : List ℕ, l.Sublist as ∧ l.sum = t := by
  let xs := 0 :: as
  let f := fun i => xs.getD i 0
  have hw (i : ℕ) (hi : i < xs.length) : (xs.map weight).getD i 0 = weight (f i) := by
    simp [f, hi]
  simp only [QuadraticKnapsackFeasible, fromSum, List.length_map, profit]
  constructor
  · rintro ⟨S, hS, hc, hp⟩
    have hu : 2 * (∑ i ∈ S, f i) ≤ 2 * t + 1 := by
      rw [Finset.mul_sum]
      refine le_trans (Finset.sum_le_sum fun i hi => ?_) hc
      rw [hw i (hS i hi)]
      unfold weight
      split <;> omega
    have hl : t ≤ ∑ i ∈ S, f i := by
      split at hp
      · exact hp
      · exact hp.trans (Nat.zero_le _)
    obtain ⟨l, hl, hsum⟩ := (sum_iff xs t).mpr ⟨S, hS, show ∑ i ∈ S, f i = t by omega⟩
    rcases List.sublist_cons_iff.mp hl with h | ⟨r, rfl, h⟩
    · exact ⟨l, h, hsum⟩
    · exact ⟨r, h, by simpa using hsum⟩
  · rintro ⟨l, hl, rfl⟩
    obtain ⟨S, hS, hs⟩ := (sum_iff xs l.sum).mp ⟨l, hl.cons 0, rfl⟩
    let T := S.filter (fun i => f i ≠ 0)
    have hT : ∑ i ∈ T, f i = l.sum := by
      refine (Finset.sum_subset (Finset.filter_subset _ S) ?_).trans hs
      intro i hi hn
      exact of_not_not fun h => hn (Finset.mem_filter.mpr ⟨hi, h⟩)
    have h0 : 0 ∉ T := by simp [T, f, xs]
    refine ⟨insert 0 T, ?_, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | h
      · simp
      · exact hS i (Finset.mem_filter.mp h).1
    · rw [Finset.sum_insert h0, ← hT, Finset.mul_sum, Nat.add_comm]
      refine Nat.add_le_add_right (Finset.sum_le_sum ?_) 1
      intro i hi
      obtain ⟨h, hn⟩ := Finset.mem_filter.mp hi
      rw [hw i (hS i h)]
      simp only [weight, hn, ↓reduceIte, le_refl]
    · simp only [Finset.mem_insert_self, ↓reduceIte, Finset.sum_insert h0]
      simpa [f, xs] using hT.ge

/-! ### Emitting the rectangular block of zeroes -/

namespace ZeroBlock

open Turing Function TM2Program

-- One `true, false` for each zero in a framed row, before the extra switch column
-- and the row terminator. The order of the columns does not matter here.
private def cols (n : ℕ) : List Bool := (List.replicate n [true, false]).flatten

private theorem frame_row (n : ℕ) :
    delimit (bitEncode (List.replicate (n + 1) (0 : ℕ))) = cols n ++ [true, false, false] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, bitEncode_cons]
    change true :: false :: delimit (bitEncode (List.replicate (n + 1) (0 : ℕ))) = _
    rw [ih]
    rfl

-- Stacks: input (then scratch), row counter, column template, output.
-- Labels: prepare, start row, reverse template, restore and copy, halt.
private def prog : Fin 5 → TM2.Stmt (fun _ : Fin 4 => Bool) (Fin 5) Bool
  | 0 => .pop 0 (fun _ b => b.isSome) <| .branch id
      (.push 1 id <| .push 2 (fun _ => false) <| .push 2 id <| .goto fun _ => 0)
      (.goto fun _ => 1)
  | 1 => .pop 1 (fun _ b => b.isSome) <| .branch id
      (.push 3 (fun _ => false) <| .push 3 (fun _ => false) <| .push 3 id <| .goto fun _ => 2)
      (.goto fun _ => 4)
  | 2 => moveB 2 0 some id 2 3
  | 3 => splitB 0 2 3 some id id 3 1
  | _ => .halt

private def ready (x : List Bool) (i : ℕ) : Fin 4 → List Bool
  | 0 => x
  | 1 => List.replicate i true
  | 2 => cols i
  | _ => []

private theorem prepare (x : List Bool) (i : ℕ) (v : Bool) :
    Run prog (x.length + 1) ⟨some 0, v, ready x i⟩ ⟨some 1, false, ready [] (i + x.length)⟩ := by
  induction x generalizing i v with
  | nil =>
    apply Run.single
    simp [prog, TM2.stepAux, ready]
  | cons b x ih =>
    rw [List.length_cons, show i + (x.length + 1) = i + 1 + x.length by omega]
    refine Run.head ?_ (ih (i + 1) true)
    suffices update (update (update (ready (b :: x) i) 0 x) 1 (true :: List.replicate i true))
        2 (true :: false :: cols i) = ready x (i + 1) by
      simpa [TM2.step, prog, TM2.stepAux, ready] using this
    funext k
    fin_cases k <;> rfl

private theorem rows (n k m : ℕ) (S : Fin 4 → List Bool)
    (h₀ : S 0 = []) (h₁ : S 1 = List.replicate k true) (h₂ : S 2 = cols n)
    (h₃ : S 3 = bitEncode (List.replicate m (List.replicate (n + 1) (0 : ℕ)))) :
    ∃ U, Run prog (k * (2 * (cols n).length + 3) + 1) ⟨some 1, false, S⟩ ⟨some 4, false, U⟩ ∧
      U 3 = bitEncode (List.replicate (m + k) (List.replicate (n + 1) (0 : ℕ))) := by
  induction k generalizing m S with
  | zero =>
    rw [Nat.zero_mul]
    refine ⟨S, Run.single ?_, h₃⟩
    simp [prog, TM2.stepAux, h₁]
  | succ k ih =>
    let T := update (update S 1 (List.replicate k true)) 3 (true :: false :: false :: S 3)
    have h : Run prog 1 ⟨some 1, false, S⟩ ⟨some 2, true, T⟩ := by
      apply Run.single
      simp [prog, TM2.stepAux, h₁, List.replicate_succ, T]
    obtain ⟨V, hc, hv₂, hv₀, hv₃, hv⟩ := copyB_run (M := prog) (a := 2) (b := 3) (t := 0)
      (first := 2) (second := 3) (next := 1) (da := some) (dt := some)
      (ga := id) (gb := id) (gt := id) rfl rfl (by decide) (by decide) (by decide)
      (fun _ => rfl) (fun _ => rfl) (cols n) [] true T (by simp [T, h₂]) rfl
      (by simp [EndsBitBlock, T, h₀])
    have hv₁ := hv 1 (by decide) (by decide) (by decide)
    obtain ⟨U, hu, ho⟩ := ih (m + 1) V (by simpa [T, h₀] using hv₀)
      (by simpa [T] using hv₁) (by simpa [T, h₂] using hv₂)
      (by rw [List.replicate_succ, bitEncode_cons, frame_row, hv₃]; simp [T, h₃])
    refine ⟨U, ((h.trans hc).trans hu).of_eq ?_, ?_⟩
    · rw [Nat.succ_mul k]; omega
    · rwa [show m + (k + 1) = m + 1 + k by omega]

private theorem polyZeroRows : IsPolyTime (fun x : List Bool => bitEncode (zeroRows x.length)) := by
  let c : Host.Comp := {
    K := Fin 4, Γ := fun _ => Bool, L := Fin 5, prog := prog,
    ks := [0, 1, 2, 3], ks_nodup := by decide, mem_ks := by decide }
  apply Host.isPolyTime_reduction (c := c) (cX := 0) (cO := 3) (gX := id)
    (start := 0) (done := 4) (Equiv.refl Bool) _
    (Polynomial.X + 1 + (Polynomial.X * (Polynomial.C 4 * Polynomial.X + Polynomial.C 3) + 1)) rfl
  intro x
  have h := prepare x 0 false
  rw [Nat.zero_add] at h
  obtain ⟨U, hr, ho⟩ := rows x.length x.length 0 (ready [] x.length) rfl rfl rfl rfl
  have hi : update (fun _ : Fin 4 => ([] : List Bool)) 0 (x.map id) = ready x 0 := by
    rw [List.map_id]
    funext k
    fin_cases k <;> rfl
  have hl : (cols x.length).length = 2 * x.length := by
    simp [cols, Nat.mul_comm]
  refine ⟨false, U, ?_, ?_⟩
  · change RunLe prog _ ⟨_, _, update _ 0 (x.map id)⟩ _
    rw [hi]
    apply (h.trans hr).le
    simp [hl, ← Nat.mul_assoc]
  · change U 3 = List.map id _
    simpa [zeroRows] using ho

end ZeroBlock

/-! ### Transforming SUBSET SUM frames -/

-- On an empty payload write one. Otherwise prepend a low zero bit, doubling the value.
private def weightStep (started b : Bool) : Bool × List Bool :=
  (true, if started then [b] else [false, b])

private def weightEnd (started : Bool) : List Bool := if started then [] else [true]

private theorem scan_weight (a : ℕ) :
    scan weightStep weightEnd false (encodeNat a) = encodeNat (weight a) := by
  have copy (p : List Bool) : scan weightStep weightEnd true p = p := by
    induction p with
    | nil => rfl
    | cons b p ih => simp [scan, weightStep, ih]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · rfl
  simp only [weight, ha.ne', ↓reduceIte, Emit3.encodeNat_bit0 a ha]
  cases h : encodeNat a with
  | nil => exact (ha.ne' (Emit3.encodeNat_eq_nil.mp h)).elim
  | cons b p => simp [scan, weightStep, copy]

private def transform (x : List Bool) : List Bool :=
  let items := field false true x
  let target := field true false x
  let weights := delimit (encodeNat 1) ++ frameMap weightStep weightEnd false items
  let matrix := delimit (false :: items) ++ bitEncode (zeroRows (frameMarks items).length)
  delimit weights ++ (delimit (true :: target) ++ (delimit matrix ++ target))

private theorem polyTransform : IsPolyTime transform := by
  have hi := polyField false true
  have ht := polyField true false
  have hw := polyAppend (polyConst (delimit (encodeNat 1)))
    (hi.comp (polyFrameMap weightStep weightEnd false))
  have hz := (hi.comp (show IsPolyTime frameMarks from polyScan _ _ _)).comp ZeroBlock.polyZeroRows
  have hm := polyAppend ((polyAppend (polyConst [false]) hi).comp polyDelimit) hz
  exact polyAppend (hw.comp polyDelimit)
    (polyAppend ((polyAppend (polyConst [true]) ht).comp polyDelimit)
      (polyAppend (hm.comp polyDelimit) ht))

private theorem transform_encode (as : List ℕ) (t : ℕ) :
    transform (encodeSS as t) = bitEncode (fromSum as t) := by
  have he : encodeSS as t = delimit (encodeNat t) ++ bitEncode as := by
    simp [encodeSS, bitEncode_eq_flatMap, BinaryNatEncoding.bitEncode_nat]
  have hw : frameMap weightStep weightEnd false (bitEncode as) = bitEncode (as.map weight) := by
    change frameMap _ _ _ ((as.map encodeNat).map delimit).flatten =
      (((as.map weight).map encodeNat).map delimit).flatten
    rw [frameMap_frames]
    simp [Function.comp_def, scan_weight]
  have hn : (frameMarks (bitEncode as)).length = as.length := by
    change (frameMarks ((as.map encodeNat).map delimit).flatten).length = _
    rw [frameMarks_frames, List.length_replicate, List.length_map]
  change transform (encodeSS as t) = delimit (bitEncode ((0 :: as).map weight)) ++
    (delimit (encodeNat (2 * t + 1)) ++
      (delimit (bitEncode ((0 :: as) :: zeroRows as.length)) ++ encodeNat t))
  simp only [transform, he, field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append,
    List.append_nil, hw, hn, List.map_cons, bitEncode_cons, Emit3.encodeNat_bit1]
  rfl

private theorem transform_correct (as : List ℕ) (t : ℕ) :
    subsetSumDec (encodeSS as t) = quadraticKnapsackDec (transform (encodeSS as t)) := by
  rw [Bool.eq_iff_iff, subsetSumDec_encodeSS_eq_true, transform_encode]
  simp [quadraticKnapsackDec, wellFormed_fromSum, feasible_iff]

/-- **SAT reduces to QUADRATIC KNAPSACK.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Gallo, Hammer and Simeone (1980); Galli, Martello and Toth
(2025). -/
public theorem satDec_polyManyOneRed_quadraticKnapsack :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec quadraticKnapsackDec := by
  apply (satDec_polyManyOneRed_cliqueDec.trans
    (cliqueDec_polyManyOneRed_indSetDec.trans indSetDec_polyManyOneRed_vertexCoverDec)).trans
  refine ⟨transform ∘ reduceSS, isPolyTime_reduceSS.comp polyTransform, fun x => ?_⟩
  rw [vertexCoverDec_eq_subsetSumDec_reduceSS, Function.comp_apply]
  -- Even a malformed input to the vertex-cover reduction gives a canonical SUBSET SUM code.
  unfold reduceSS
  split
  · split
    · exact transform_correct _ _
    · exact transform_correct [] 1
  · exact transform_correct [] 1

end MetaMathlibExt.Complexity.NPComplete.QuadraticKnapsack
