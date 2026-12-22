/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquationsDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Computability.Complexity.Karp.CardinalitySubsetSum
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PairEncodingConverter
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith

/-!
# SAT reduces to MINIMUM WEIGHT SOLUTION TO LINEAR EQUATIONS

Start with the SUBSET SUM instance emitted by the VERTEX COVER reduction and prepend a zero
so that the weight bound is positive. For each of the resulting `n` items impose `xᵢ + zᵢ = 1`.
At most `n` nonzero coordinates force exactly one per pair, so the `xᵢ` are selection bits.
One more equation checks their weighted sum against the target.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations

open ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.Karp
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polySize polyLengthLe)
open CardinalitySubsetSum (polyFramedLength)

private abbrev Equation := List (ℕ × ℕ) × (ℕ × ℕ)

private def unitRow (p q : ℕ) := List.replicate p (0, 0) ++ (1, 0) :: List.replicate q (0, 0)

private def pairRow (p q : ℕ) : Equation := (unitRow p q ++ unitRow p q, (1, 0))

private def pairRows (p : ℕ) : ℕ → List Equation
  | 0 => []
  | q + 1 => pairRow p q :: pairRows (p + 1) q

private def targetRow (as : List ℕ) (t : ℕ) : Equation :=
  (as.map (fun a => (a, 0)) ++ List.replicate as.length (0, 0), (t, 0))

private def system (as : List ℕ) (t : ℕ) : MinimumWeightSolutionToLinearEquationsInstance :=
  (as.length + as.length, targetRow as t :: pairRows 0 as.length, as.length)

private theorem mem_pairRows (e : Equation) (p r : ℕ) :
    e ∈ pairRows p r ↔ ∃ i j, p ≤ i ∧ i + j + 1 = p + r ∧ e = pairRow i j := by
  induction r generalizing p with
  | zero => simp only [pairRows, List.not_mem_nil, false_iff]; rintro ⟨i, j, h, h', _⟩; omega
  | succ r ih =>
    rw [pairRows, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨i, j, hi, hj, h⟩)
      · exact ⟨p, r, le_rfl, by omega, h⟩
      · exact ⟨i, j, by omega, by omega, h⟩
    · rintro ⟨i, j, hi, hj, rfl⟩
      by_cases h : p = i
      · subst i; left; rw [show j = r by omega]
      · exact Or.inr ⟨i, j, by omega, by omega, rfl⟩

private theorem wellFormed_system (as : List ℕ) (t : ℕ) (h : 0 < as.length) :
    WellFormed (system as t) := by
  refine ⟨?_, h, Nat.le_add_right _ _⟩
  intro e he
  rcases List.mem_cons.mp he with rfl | hr
  · simp [system, targetRow]
  · obtain ⟨i, j, _, hij, rfl⟩ := (mem_pairRows _ _ _).mp hr
    simp [system, pairRow, unitRow]
    omega

private def dot {n : ℕ} (xs : List (ℕ × ℕ)) (y : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, (intOf (xs.getD i (0, 0)) : ℚ) * y i

private theorem dot_split {n : ℕ} {xs : List (ℕ × ℕ)} (hx : xs.length = n)
    (zs : List (ℕ × ℕ)) (y : Fin (n + n) → ℚ) :
    dot (xs ++ zs) y = dot xs (fun i => y (Fin.castAdd n i)) +
      dot zs (fun i => y (Fin.natAdd n i)) := by
  unfold dot
  rw [Fin.sum_univ_add]
  congr 1
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [List.getD_append _ _ _ _ (by simp [hx])]
    rfl
  · refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Fin.val_natAdd, List.getD_eq_getElem?_getD, List.getElem?_append_right
      (show xs.length ≤ n + i.val by omega), hx, Nat.add_sub_cancel_left]

private theorem dot_unit {n : ℕ} (p q : ℕ) (h : p + q + 1 = n) (y : Fin n → ℚ) :
    dot (unitRow p q) y = y ⟨p, by omega⟩ := by
  let j : Fin n := ⟨p, by omega⟩
  have coeff (i : Fin n) : (unitRow p q).getD i (0, 0) = if i = j then (1, 0) else (0, 0) := by
    by_cases hi : i.val < p
    · have hne : i ≠ j := by simp [Fin.ext_iff, j, hi.ne]
      rw [unitRow, List.getD_append _ _ _ _ (by simpa using hi), List.getD_replicate _ hi,
        ite_eq_right hne]
    · rw [unitRow, List.getD_eq_getElem?_getD,
        List.getElem?_append_right (by simpa using (Nat.le_of_not_lt hi)), List.length_replicate]
      by_cases he : i = j
      · subst i; simp [j]
      · have hne : i.val ≠ p := fun h => he (Fin.ext h)
        rw [ite_eq_right he, show i.val - p = (i.val - p - 1) + 1 by omega]
        simp [show i.val - p - 1 < q by omega]
  unfold dot
  rw [Finset.sum_eq_single j]
  · rw [coeff, ite_eq_left rfl]
    simp [intOf, j]
  · intro i _ hi
    rw [coeff, ite_eq_right hi]
    simp [intOf]
  · simp

private theorem dot_pair {n : ℕ} (p q : ℕ) (h : p + q + 1 = n) (y : Fin (n + n) → ℚ) :
    dot (pairRow p q).1 y = y (Fin.castAdd n ⟨p, by omega⟩) + y (Fin.natAdd n ⟨p, by omega⟩) := by
  have hl : (unitRow p q).length = n := by simp [unitRow]; omega
  rw [pairRow, dot_split hl, dot_unit p q h, dot_unit p q h]

private theorem dot_target (as : List ℕ) (t : ℕ) (y : Fin (as.length + as.length) → ℚ) :
    dot (targetRow as t).1 y =
      ∑ i : Fin as.length, (as.getD i 0 : ℚ) * y (Fin.castAdd as.length i) := by
  rw [targetRow, dot_split (List.length_map (f := fun a : ℕ => (a, (0 : ℕ))) (as := as))]
  simp [dot, intOf]

private def cost (a : ℚ) : ℕ := if a ≠ 0 then 1 else 0

private theorem weight {n : ℕ} (y : Fin (n + n) → ℚ) :
    (Finset.univ.filter fun j => y j ≠ 0).card =
      ∑ i : Fin n, (cost (y (Fin.castAdd n i)) + cost (y (Fin.natAdd n i))) := by
  rw [Finset.card_filter, Fin.sum_univ_add, Finset.sum_add_distrib]
  rfl

private theorem binary_of_sparse {n : ℕ} (y : Fin (n + n) → ℚ)
    (hs : (Finset.univ.filter fun j => y j ≠ 0).card ≤ n)
    (hp : ∀ i : Fin n, y (Fin.castAdd n i) + y (Fin.natAdd n i) = 1) (i : Fin n) :
    y (Fin.castAdd n i) = 0 ∨ y (Fin.castAdd n i) = 1 := by
  let f (j : Fin n) := cost (y (Fin.castAdd n j)) + cost (y (Fin.natAdd n j))
  have hmin : ∀ j ∈ Finset.univ, 1 ≤ f j := by
    intro j _
    by_cases h : y (Fin.castAdd n j) = 0
    · have hz : y (Fin.natAdd n j) = 1 := by simpa [h] using hp j
      unfold f
      rw [h, hz]
      decide
    · simp [f, cost, h]
  rw [weight] at hs
  have heq : ∑ _ : Fin n, 1 = ∑ j, f j :=
    le_antisymm (Finset.sum_le_sum hmin) (by simpa [f] using hs)
  have hi := (Finset.sum_eq_sum_iff_of_le hmin).mp heq i (Finset.mem_univ _)
  by_cases hx : y (Fin.castAdd n i) = 0
  · exact Or.inl hx
  by_cases hz : y (Fin.natAdd n i) = 0
  · exact Or.inr (by simpa only [hz, add_zero] using hp i)
  simp only [f, cost, ite_eq_left hx, ite_eq_left hz] at hi
  omega

private theorem pick_sum (as : List ℕ) (w : Bits) :
    ((SSVerify.pick as w).sum : ℚ) =
      ∑ i : Fin as.length, (as.getD i 0 : ℚ) * (if w.getD i false then 1 else 0) := by
  induction as generalizing w with
  | nil => simp [SSVerify.pick]
  | cons a as ih =>
    simp only [List.length_cons, Fin.sum_univ_succ]
    cases w with
    | nil => simp [SSVerify.pick, ih]
    | cons b w => cases b <;> simp [SSVerify.pick, ih]

private theorem feasible_system (as : List ℕ) (t : ℕ) :
    MinimumWeightSolutionToLinearEquationsFeasible (system as t) ↔
      ∃ s : List ℕ, s.Sublist as ∧ s.sum = t := by
  change (∃ y : Fin (as.length + as.length) → ℚ,
    (Finset.univ.filter fun j => y j ≠ 0).card ≤ as.length ∧
      ∀ e ∈ targetRow as t :: pairRows 0 as.length, dot e.1 y = intOf e.2) ↔ _
  constructor
  · rintro ⟨y, hs, he⟩
    have hp (i : Fin as.length) : y (Fin.castAdd as.length i) + y (Fin.natAdd as.length i) = 1 := by
      let q := as.length - i.val - 1
      have hq : i.val + q + 1 = as.length := by unfold q; omega
      have hr := he (pairRow i q) (List.mem_cons_of_mem _ ((mem_pairRows _ _ _).mpr
        ⟨i, q, Nat.zero_le _, by omega, rfl⟩))
      rw [dot_pair _ _ hq] at hr
      simpa [pairRow, intOf] using hr
    let w := List.ofFn fun i : Fin as.length => decide (y (Fin.castAdd as.length i) ≠ 0)
    have hw (i : Fin as.length) : (if w.getD i false then (1 : ℚ) else 0) =
        y (Fin.castAdd as.length i) := by
      rw [List.getD_eq_getElem _ _ (by simp [w])]
      rcases binary_of_sparse y hs hp i with h | h <;> simp [w, h]
    refine ⟨_, SSVerify.pick_sublist as w, Nat.cast_inj (R := ℚ) |>.mp ?_⟩
    rw [pick_sum]
    simp only [hw]
    have ht := he _ List.mem_cons_self
    rw [dot_target] at ht
    simpa [targetRow, intOf] using ht
  · rintro ⟨s, hs, ht⟩
    obtain ⟨w, _, hw⟩ := SSVerify.exists_pick hs
    let x (i : Fin as.length) : ℚ := if w.getD i false then 1 else 0
    let y := Fin.append x (fun i => 1 - x i)
    refine ⟨y, ?_, ?_⟩
    · rw [weight]
      have h (i : Fin as.length) : cost (x i) + cost (1 - x i) = 1 := by
        unfold x
        cases w.getD i false <;> simp [cost]
      simp only [y, Fin.append_left, Fin.append_right, h]
      simp
    · intro e he
      rcases List.mem_cons.mp he with rfl | hr
      · rw [dot_target]
        simpa [y, x, targetRow, intOf, hw, ht] using (pick_sum as w).symm
      · obtain ⟨i, j, _, hij, rfl⟩ := (mem_pairRows _ _ _).mp hr
        rw [dot_pair i j (by omega)]
        simp only [y, Fin.append_left, Fin.append_right]
        simp [pairRow, intOf]

/-! ### Writing the pair equations

The code of `false` is the code of `(0, 0)`. Thus the unary counters on either side of the
current position, encoded as lists of bits, give the two runs of zero coefficients directly.
-/

open Cslib.Complexity.DenseSAT.Converter (bitEncode_eq_flatMap bitEncode_cons)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode)

private def unary (n : ℕ) : Bits := List.replicate n false

private def unitCode (l r : Bits) : Bits :=
  bitEncode l ++ (delimit (bitEncode ((1, 0) : ℕ × ℕ)) ++ bitEncode r)

private def rowCode (l r : Bits) : Bits :=
  delimit (delimit (unitCode l r ++ unitCode l r) ++ bitEncode ((1, 0) : ℕ × ℕ))

private theorem rowCode_eq (p q : ℕ) :
    rowCode (unary p) (unary q) = delimit (bitEncode (pairRow p q)) := by
  change _ = delimit (delimit (bitEncode (unitRow p q ++ unitRow p q)) ++
    bitEncode ((1, 0) : ℕ × ℕ))
  simp only [rowCode, unitCode, unary, unitRow, bitEncode_eq_flatMap, List.flatMap_append,
    List.flatMap_cons, List.flatMap_replicate]
  rfl

/-- Reserve space for the output. At each step the left counter grows by one and the right
counter shrinks by one, so the argument of the square drops by one. The released space covers
one entire row, including its framing. -/
private def state (l r acc : Bits) : Bits :=
  delimit l ++ (delimit r ++ (delimit (unary (32 * (l ++ r ++ r).length ^ 2)) ++ acc))

private def left (s : Bits) := field true false s
private def right (s : Bits) := field true false (field false true s)
private def output (s : Bits) := field false true (field false true (field false true s))

private def advance (s : Bits) : Bits :=
  state (false :: left s) (right s).tail (output s ++ rowCode (left s) (right s).tail)

/-- On arbitrary strings the length guard makes the step nonexpanding. -/
private def step (s : Bits) : Bits :=
  if (right s).isEmpty then s else if (advance s).length ≤ s.length then advance s else s

private theorem polyState {l r a : Bits → Bits} (hl : IsPolyTime l) (hr : IsPolyTime r)
    (ha : IsPolyTime a) : IsPolyTime (fun x => state (l x) (r x) (a x)) := by
  have pad : IsPolyTime (fun x : Bits => unary (32 * x.length ^ 2)) := by
    convert polySize (Polynomial.C 32 * Polynomial.X ^ 2) using 2 with x
    rw [Polynomial.eval_mul_X_pow, Polynomial.eval_C]
    rfl
  exact polyPack hl (polyPack hr (polyPack ((polyAppend (polyAppend hl hr) hr).comp pad) ha))

private theorem polyStep : IsPolyTime step := by
  have hid : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hl : IsPolyTime left := polyField true false
  have hs := polyField false true
  have hr : IsPolyTime right := hs.comp (polyField true false)
  have ho : IsPolyTime output := (hs.comp hs).comp hs
  have ht := hr.comp polyTail
  have hu : IsPolyTime (fun s => unitCode (left s) (right s).tail) :=
    polyAppend (hl.comp polyEncode) (polyAppend (polyConst _) (ht.comp polyEncode))
  have hrow : IsPolyTime (fun s => rowCode (left s) (right s).tail) :=
    (polyPack (polyAppend hu hu) (polyConst _)).comp polyDelimit
  have ha : IsPolyTime advance :=
    polyState (polyAppend (polyConst [false]) hl) ht (polyAppend ho hrow)
  have hc := (polyPair hid ha).comp polyLengthLe
  unfold step
  simpa only [Function.comp_def, decide_eq_true_eq] using
    polyIte (hr.comp polyIsEmpty) hid (polyIte hc ha hid)

private theorem step_state (p q : ℕ) (a : Bits) :
    step (state (unary p) (unary (q + 1)) a) =
      state (unary (p + 1)) (unary q) (a ++ delimit (bitEncode (pairRow p q))) := by
  have hraw : advance (state (unary p) (unary (q + 1)) a) =
      state (unary (p + 1)) (unary q) (a ++ rowCode (unary p) (unary q)) := by
    simp only [advance, left, right, output, state, field_delimit, Bool.false_eq_true,
      ↓reduceIte, List.nil_append, List.append_nil, unary, List.replicate_succ, List.tail_cons]
  have hlen : (advance (state (unary p) (unary (q + 1)) a)).length ≤
      (state (unary p) (unary (q + 1)) a).length := by
    rw [hraw]
    have h1 : (bitEncode ((1, 0) : ℕ × ℕ)).length = 3 := by rfl
    simp only [state, rowCode, unitCode, List.length_append, length_delimit,
      length_bitEncode_bits, h1, unary, List.length_replicate]
    nlinarith
  have hright : right (state (unary p) (unary (q + 1)) a) = unary (q + 1) := by
    simp [right, state, field_delimit]
  rw [step, hright, ite_eq_right (by simp [unary, List.replicate_succ]), ite_eq_left hlen,
    hraw, rowCode_eq]

private theorem output_iterate (p q k : ℕ) (a : Bits) (hk : q ≤ k) :
    output (step^[k] (state (unary p) (unary q) a)) = a ++ bitEncode (pairRows p q) := by
  induction q generalizing p k a with
  | zero =>
    have he : step (state (unary p) (unary 0) a) = state (unary p) (unary 0) a := by
      simp [step, right, state, field_delimit, unary]
    rw [Function.iterate_fixed he]
    simp [output, state, field_delimit, pairRows, bitEncode_eq_flatMap]
  | succ q ih =>
    cases k with
    | zero => omega
    | succ k =>
      rw [Function.iterate_succ_apply, step_state, ih _ _ _ (by omega), pairRows,
        bitEncode_cons, List.append_assoc]

private def rowsCode (r : Bits) : Bits :=
  let s := state [] r []
  output (step^[(bitEncode s).length + 1] s)

private theorem polyRowsCode : IsPolyTime rowsCode := by
  have hi : IsPolyTime (fun s : Bits => s) := ⟨Turing.idComputableInPolyTime bitEncode⟩
  have hiter := polyStep.iterate 0 (fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    unfold step
    split_ifs <;> omega)
  have hs := polyField false true
  exact ((polyState (polyConst []) hi (polyConst [])).comp hiter).comp ((hs.comp hs).comp hs)

private theorem rowsCode_eq (n : ℕ) : rowsCode (unary n) = bitEncode (pairRows 0 n) := by
  apply output_iterate 0 n _ []
  simp only [state, length_bitEncode_bits, length_delimit, List.length_append, unary,
    List.length_replicate]
  omega

/-! ### Writing the weighted equation and composing the reduction -/

/-- Turn each framed natural into a framed pair with negative part zero. The second component
has empty code, so this adds just one more layer of framing to each number. -/
private def coefficients :=
  blocks [] (fun b => [true, true, true, b]) (fun _ => [true, false, false])

private theorem coefficients_eq (as : List ℕ) :
    coefficients (as.flatMap fun a => delimit (encodeNat a)) =
      bitEncode (as.map fun a => (a, 0)) := by
  have hd (s : Bits) : delimit (delimit s) =
      s.flatMap (fun b => [true, true, true, b]) ++ [true, false, false] := by
    induction s with
    | nil => rfl
    | cons b s ih => simp [delimit, ih]
  induction as with
  | nil => simp [coefficients, bitEncode_eq_flatMap]
  | cons a as ih =>
    rw [List.flatMap_cons, List.map_cons, bitEncode_cons]
    change _ = delimit (delimit (encodeNat a) ++ []) ++ _
    unfold coefficients at ih ⊢
    rw [blocks_frame, ih, List.append_nil, hd, List.nil_append]

private def items (x : Bits) := false :: field false true x
private def countItems (x : Bits) := marks [false] (items x)

private def transform (x : Bits) : Bits :=
  let u := countItems x
  let row := delimit (coefficients (items x) ++ bitEncode u) ++ delimit (field true false x)
  delimit (encodeNat (u ++ u).length) ++
    (delimit (delimit row ++ rowsCode u) ++ field true false (delimit (encodeNat u.length)))

private theorem polyTransform : IsPolyTime transform := by
  have hi : IsPolyTime items := polyAppend (polyConst [false]) (polyField false true)
  have hu : IsPolyTime countItems := hi.comp (polyBlocks _ _ _)
  have hr := polyPack (polyAppend (hi.comp (show IsPolyTime coefficients from polyBlocks _ _ _))
    (hu.comp polyEncode)) ((polyField true false).comp polyDelimit)
  exact polyAppend ((polyAppend hu hu).comp polyFramedLength)
    (polyPack (polyPack hr (hu.comp polyRowsCode))
      ((hu.comp polyFramedLength).comp (polyField true false)))

private theorem transform_eq (as : List ℕ) (t : ℕ) :
    transform (encodeSS as t) = bitEncode (system (0 :: as) t) := by
  let bs := 0 :: as
  have hi : items (encodeSS as t) = bs.flatMap (fun a => delimit (encodeNat a)) := by
    simp only [items, encodeSS, field_delimit, Bool.false_eq_true, ↓reduceIte, List.nil_append]
    rfl
  have hu : countItems (encodeSS as t) = unary bs.length := by
    rw [countItems, hi, show bs.flatMap (fun a => delimit (encodeNat a)) =
      ((bs.map encodeNat).map delimit).flatten by simp [List.flatMap_def, Function.comp_def],
      marks_frames, List.flatten_replicate_singleton, List.length_map]
    rfl
  have hr : delimit (coefficients (items (encodeSS as t)) ++ bitEncode (unary bs.length)) ++
      delimit (field true false (encodeSS as t)) = bitEncode (targetRow bs t) := by
    rw [hi, coefficients_eq]
    change _ = delimit (bitEncode ((bs.map fun a => (a, 0)) ++
      List.replicate bs.length (0, 0))) ++ (delimit (encodeNat t) ++ [])
    simp only [encodeSS, field_delimit, Bool.false_eq_true, ↓reduceIte, List.append_nil,
      bitEncode_eq_flatMap, List.flatMap_append, unary, List.flatMap_replicate]
    rfl
  have hf (s : Bits) : field true false (delimit s) = s := by
    simpa using field_delimit true false s []
  change _ = delimit (encodeNat (bs.length + bs.length)) ++
    (delimit (bitEncode (targetRow bs t :: pairRows 0 bs.length)) ++ encodeNat bs.length)
  simp only [transform, hu, hr, rowsCode_eq, List.length_append, hf, bitEncode_cons]
  simp [unary]

private theorem correct (as : List ℕ) (t : ℕ) :
    subsetSumDec (encodeSS as t) = minimumWeightSolutionToLinearEquationsDec
      (transform (encodeSS as t)) := by
  apply Bool.eq_iff_iff.mpr
  rw [subsetSumDec_encodeSS_eq_true, transform_eq]
  simp only [minimumWeightSolutionToLinearEquationsDec, bitDecode_bitEncode, decide_eq_true_eq,
    wellFormed_system (0 :: as) t (by simp), true_and, feasible_system]
  constructor
  · rintro ⟨s, hs, ht⟩
    exact ⟨s, hs.cons 0, ht⟩
  · rintro ⟨s, hs, ht⟩
    rcases List.sublist_cons_iff.mp hs with h | ⟨s', rfl, h⟩
    · exact ⟨s, h, ht⟩
    · exact ⟨s', h, by simpa using ht⟩

/-- **SAT reduces to MINIMUM WEIGHT SOLUTION TO LINEAR EQUATIONS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [MP5]; Amaldi and Kann (1998). -/
public theorem satDec_polyManyOneRed_minimumWeightSolutionToLinearEquations :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec minimumWeightSolutionToLinearEquationsDec := by
  apply satDec_polyManyOneRed_cliqueDec.trans
  apply cliqueDec_polyManyOneRed_indSetDec.trans
  apply indSetDec_polyManyOneRed_vertexCoverDec.trans
  refine ⟨transform ∘ reduceSS, isPolyTime_reduceSS.comp polyTransform, fun x => ?_⟩
  -- Even on malformed inputs `reduceSS` emits a canonical instance (the fallback is `noSS`).
  rw [vertexCoverDec_eq_subsetSumDec_reduceSS, Function.comp_apply]
  unfold reduceSS
  split
  · split
    · exact correct _ _
    · exact correct [] 1
  · exact correct [] 1

end MetaMathlibExt.Complexity.NPComplete.MinimumWeightSolutionToLinearEquations
