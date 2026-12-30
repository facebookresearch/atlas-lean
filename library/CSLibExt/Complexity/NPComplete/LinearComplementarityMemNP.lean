/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.LinearComplementarityDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import MathlibExt.Analysis.Convex.RationalLinearFeasibilityBound
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linear complementarity belongs to NP

Fixing one zero in each complementary pair leaves one variable per column: either the
slack or the original variable. Apply the short rational witness theorem to this system,
then clear denominators. The certificate gives a positive denominator `d` and nonnegative
numerators `a` for `z`. The verifier checks `M a + d q ≥ 0` and `aⱼ = 0` or
`(M a + d q)ⱼ = 0` in every row by accumulating the two parts of the signed sums separately.
-/

namespace MetaMathlibExt.Complexity.NPComplete.LinearComplementarity

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open scoped Matrix

private abbrev Pair := ℕ × ℕ
private abbrev Inst := LinearComplementarityInstance

private def diff (p : Pair) : ℤ := (p.1 : ℤ) - p.2

private def coeff (i : Inst) (z : Fin i.1 → ℚ) : Matrix (Fin i.1) (Fin i.1) ℤ :=
  Matrix.of fun r j => if z j = 0 then (if j = r then 1 else 0)
    else -diff ((i.2.1.getD r []).getD j (0, 0))

private def rhs (i : Inst) (r : Fin i.1) := diff (i.2.2.getD r (0, 0))

private theorem system_iff (i : Inst) (z y : Fin i.1 → ℚ) :
    (coeff i z).map (Int.cast : ℤ → ℚ) *ᵥ y = (fun r => (rhs i r : ℚ)) ↔
      ∀ r, slack i (fun j => if z j = 0 then 0 else y j) r = if z r = 0 then y r else 0 := by
  rw [funext_iff]
  apply forall_congr'
  intro r
  have term (j : Fin i.1) : ((coeff i z r j : ℤ) : ℚ) * y j =
      (if j = r then (if z j = 0 then y j else 0) else 0) -
        entry i r j * (if z j = 0 then 0 else y j) := by
    by_cases h : z j = 0 <;> simp [coeff, h, entry, diff]
    ring
  simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, term, Finset.sum_sub_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, rhs, diff, Int.cast_sub, Int.cast_natCast,
    slack, qEntry]
  rw [sub_eq_iff_eq_add', eq_comm]

private theorem shortSolution {i : Inst} {B : ℕ}
    (hm : ∀ r j : Fin i.1, |diff ((i.2.1.getD r []).getD j (0, 0))| ≤ 2 ^ B)
    (hq : ∀ r, |rhs i r| ≤ 2 ^ B) (hf : LinearComplementarityFeasible i) :
    ∃ z : Fin i.1 → ℚ, (∀ j, 0 ≤ z j) ∧
      (∀ j, 0 ≤ slack i z j ∧ (z j = 0 ∨ slack i z j = 0)) ∧
      ∀ j, (z j).num.natAbs.size ≤ (i.1 + i.1 + B + 2) ^ 2 ∧
        (z j).den.size ≤ (i.1 + i.1 + B + 2) ^ 2 := by
  obtain ⟨z, hz, hw, he⟩ := hf
  have hc := (Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hz j) (hw j))).mp he
  let x := fun j => if z j = 0 then slack i z j else z j
  have hx : 0 ≤ x := fun j => by dsimp [x]; split <;> first | exact hw j | exact hz j
  have hAx : (coeff i z).map (Int.cast : ℤ → ℚ) *ᵥ x = fun r => (rhs i r : ℚ) := by
    rw [system_iff, show (fun j => if z j = 0 then 0 else x j) = z by
      funext j; by_cases h : z j = 0 <;> simp [x, h]]
    intro r
    by_cases h : z r = 0
    · simp [x, h]
    · simpa [h] using (mul_eq_zero.mp (hc r (Finset.mem_univ _))).resolve_left h
  have hA (r j : Fin i.1) : |coeff i z r j| ≤ 2 ^ B := by
    simp only [coeff, Matrix.of_apply]
    split_ifs
    · simpa using (one_le_pow₀ (by decide : (1 : ℤ) ≤ 2) (n := B))
    · simp
    · rw [abs_neg]; exact hm r j
  have hReal : (coeff i z).map (Int.cast : ℤ → ℝ) *ᵥ (fun j => (x j : ℝ)) =
      fun r => (rhs i r : ℝ) := by
    funext r
    simpa [Matrix.mulVec, dotProduct] using congrArg (Rat.cast : ℚ → ℝ) (congrFun hAx r)
  obtain ⟨y, hy, hAy, hs⟩ :=
    MathlibExt.Analysis.Convex.LPBasic.exists_rat_nonneg_mulVec_eq_size_le
      (coeff i z) (rhs i) B hA hq (fun j => Rat.cast_nonneg.mpr (hx j)) hReal
  rw [system_iff] at hAy
  refine ⟨fun j => if z j = 0 then 0 else y j, ?_, ?_, ?_⟩
  · intro j; dsimp only; split <;> first | exact le_rfl | exact hy j
  · intro j
    rw [hAy]
    have h : 0 ≤ y j := hy j
    by_cases he : z j = 0 <;> simp [he, h]
  · intro j
    dsimp only
    split
    · have h : 1 ≤ (i.1 + i.1 + B + 2) ^ 2 := one_le_pow₀ (by omega)
      simpa using h
    · simpa using hs j

private theorem commonScale {n K : ℕ} (z : Fin n → ℚ) (hz : ∀ j, 0 ≤ z j)
    (hs : ∀ j, (z j).num.natAbs.size ≤ K ∧ (z j).den.size ≤ K) :
    ∃ (d : ℕ) (a : Fin n → ℕ), 0 < d ∧ (∀ j, (a j : ℚ) = z j * d) ∧
      d.size ≤ K * (n + 1) + 1 ∧ ∀ j, (a j).size ≤ K * (n + 1) + 1 := by
  let den := fun j => (z j).den
  have bound (s : Finset (Fin n)) : ∏ j ∈ s, den j ≤ 2 ^ (K * n) := by
    rw [pow_mul]
    exact (Finset.prod_le_pow_card s den (2 ^ K) (fun j _ =>
      (Nat.size_le.mp (hs j).2).le)).trans (Nat.pow_le_pow_right (by positivity)
        (by simpa using s.card_le_univ))
  refine ⟨∏ j, den j, fun j => (z j).num.natAbs * ∏ k ∈ Finset.univ.erase j, den k,
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr (fun j _ => (z j).den_ne_zero)), ?_, ?_, ?_⟩
  · intro j
    rw [← Finset.mul_prod_erase _ den (Finset.mem_univ j), Nat.cast_mul, Nat.cast_mul,
      ← mul_assoc, show z j * (den j : ℚ) = (z j).num from Rat.mul_den_eq_num _]
    congr 1
    rw [← Int.cast_natCast, Int.natAbs_of_nonneg (Rat.num_nonneg.mpr (hz j))]
  · rw [Nat.size_le]
    exact (bound _).trans_lt (pow_lt_pow_right₀ (by decide) (by rw [mul_add, mul_one]; omega))
  · intro j
    rw [Nat.size_le, mul_add, mul_one, pow_succ, pow_add, mul_comm (2 ^ (K * n))]
    have h := Nat.mul_le_mul (Nat.size_le.mp (hs j).1).le (bound (Finset.univ.erase j))
    exact h.trans_lt (by
      have : 0 < 2 ^ K * 2 ^ (K * n) := by positivity
      omega)

/-! ### Scaled certificates -/

-- Attach the right-hand side to the numerator at the same index so a single
-- simultaneous scan of rows and certificate entries can check the equations.
private abbrev Record := ℕ × Pair
private abbrev Cert := ℕ × List Record

private def total (f : Pair → ℕ) (es : List Record) (row : List Pair) : ℕ :=
  (es.zipWith (fun e u => e.1 * f u) row).sum

private def rowOK (c : Cert) (e : Record) (row : List Pair) : Prop :=
  let p := total Prod.fst c.2 row + c.1 * e.2.1
  let m := total Prod.snd c.2 row + c.1 * e.2.2
  m ≤ p ∧ (e.1 = 0 ∨ p = m)

private def valid (i : Inst) (c : Cert) : Prop :=
  WellFormed i ∧ 0 < c.1 ∧ c.2.length = i.1 ∧
    List.Forall₂ (fun e q => e.2 = q) c.2 i.2.2 ∧ List.Forall₂ (rowOK c) c.2 i.2.1

private theorem atIndex {α β : Type} {n : ℕ} {xs : List α} {ys : List β}
    (a : α) (b : β) (hx : xs.length = n) (hy : ys.length = n) (R : α → β → Prop) :
    List.Forall₂ R xs ys ↔ ∀ j : Fin n, R (xs.getD j a) (ys.getD j b) := by
  rw [List.forall₂_iff_get, and_iff_right (hx.trans hy.symm)]
  constructor
  · intro h j
    have hi : j.val < xs.length := by rw [hx]; exact j.isLt
    have hj : j.val < ys.length := by rw [hy]; exact j.isLt
    simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using h j hi hj
  · intro h j hx' hy'
    simpa [List.getElem?_eq_getElem hx', List.getElem?_eq_getElem hy'] using
      h ⟨j, hx ▸ hx'⟩

private theorem total_eq {n : ℕ} {es : List Record} {row : List Pair} (he : es.length = n)
    (hr : row.length = n) (f : Pair → ℕ) :
    total f es row = ∑ j : Fin n, (es.getD j (0, 0, 0)).1 * f (row.getD j (0, 0)) := by
  unfold total
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp [he, hr]
  · intro j hj hj'
    have hjn : j < n := by simpa using hj'
    have h₁ : j < es.length := by omega
    have h₂ : j < row.length := by omega
    simp [List.getElem?_eq_getElem h₁, List.getElem?_eq_getElem h₂]

private theorem rows_iff {i : Inst} {c : Cert} {z : Fin i.1 → ℚ}
    (hw : WellFormed i) (hd : 0 < c.1) (he : c.2.length = i.1)
    (hq : List.Forall₂ (fun e q => e.2 = q) c.2 i.2.2)
    (ha : ∀ j : Fin i.1, ((c.2.getD j (0, 0, 0)).1 : ℚ) = z j * c.1) :
    List.Forall₂ (rowOK c) c.2 i.2.1 ↔
      ∀ j, 0 ≤ slack i z j ∧ (z j = 0 ∨ slack i z j = 0) := by
  rw [atIndex (0, 0, 0) [] he hw.1]
  rw [atIndex (0, 0, 0) (0, 0) he hw.2.2] at hq
  apply forall_congr'
  intro r
  let row := i.2.1.getD r []
  have hr : row.length = i.1 := by
    apply hw.2.1
    have h : r.val < i.2.1.length := by rw [hw.1]; exact r.isLt
    simp [row, List.getElem?_eq_getElem h]
  let q := i.2.2.getD r (0, 0)
  let p := total Prod.fst c.2 row + c.1 * q.1
  let m := total Prod.snd c.2 row + c.1 * q.2
  have hdiff : (p : ℚ) - m = slack i z r * c.1 := by
    simp only [p, m, total_eq he hr, Nat.cast_add, Nat.cast_mul, Nat.cast_sum, ha,
      slack, qEntry, entry, add_mul, Finset.sum_mul, row, q]
    rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
    congr 1
    · apply Finset.sum_congr rfl
      intro j _
      ring
    · ring
  have hd' : (0 : ℚ) < c.1 := by exact_mod_cast hd
  have h₁ : m ≤ p ↔ 0 ≤ slack i z r := by
    rw [← mul_nonneg_iff_of_pos_right hd', ← hdiff, sub_nonneg, Nat.cast_le]
  have h₂ : p = m ↔ slack i z r = 0 := by
    rw [← mul_eq_zero_iff_right hd'.ne', ← hdiff, sub_eq_zero, Nat.cast_inj]
  have h₃ : (c.2.getD r (0, 0, 0)).1 = 0 ↔ z r = 0 := by
    rw [← mul_eq_zero_iff_right hd'.ne', ← ha, Nat.cast_eq_zero]
  unfold rowOK
  rw [hq r]
  exact and_congr h₁ (or_congr h₃ h₂)

private theorem sound {i : Inst} {c : Cert} (h : valid i c) :
    WellFormed i ∧ LinearComplementarityFeasible i := by
  obtain ⟨hw, hd, he, hq, hr⟩ := h
  let z := fun j : Fin i.1 => ((c.2.getD j (0, 0, 0)).1 : ℚ) / c.1
  have hd' : (0 : ℚ) < c.1 := by exact_mod_cast hd
  have hz := (rows_iff (z := z) hw hd he hq
    (fun j => (div_mul_cancel₀ _ hd'.ne').symm)).mp hr
  refine ⟨hw, z, fun j => by unfold z; positivity, fun j => (hz j).1, ?_⟩
  exact Finset.sum_eq_zero fun j _ => mul_eq_zero.mpr (hz j).2

/-! ### Bounds in terms of the raw input, including noncanonical payloads -/

open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan
open Cslib.Complexity.FramedCNF (length_normalizeNat_le normalizeNat_eq_encode_decode)

private abbrev Bits := List Bool

private theorem decodeSize (b : Bits) : (decodeNat b).size ≤ b.length + 1 := by
  simpa only [normalizeNat_eq_encode_decode, BinaryNatEncoding.length_encodeNat]
    using length_normalizeNat_le b

private def width (u : Pair) := max u.1.size u.2.size - 1

private theorem width_bound (b : Bits) (u : Pair) (h : bitDecode b = some u) :
    width u ≤ b.length := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  have hp := decodeSize (firstFrame b)
  have hm := decodeSize (afterFrame b)
  rw [Option.some.inj h₁] at hp
  rw [Option.some.inj h₂] at hm
  have := length_frames b
  unfold width
  omega

private theorem getBound {α : Type} (f : α → ℕ) (a : α) (ha : f a = 0) (l : List α) (j : ℕ) :
    f (l.getD j a) ≤ (l.map f).sum := by
  by_cases h : j < l.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
    exact List.le_sum_of_mem (List.mem_map_of_mem (List.getElem_mem h))
  · simp [List.getElem?_eq_none (not_lt.mp h), ha]

private theorem diff_bound {u : Pair} {N : ℕ} (h : width u ≤ N) : |diff u| ≤ 2 ^ (N + 1) := by
  unfold width at h
  have hp : (u.1 : ℤ) < 2 ^ (N + 1) := by
    exact_mod_cast Nat.size_le.mp (show u.1.size ≤ N + 1 by omega)
  have hm : (u.2 : ℤ) < 2 ^ (N + 1) := by
    exact_mod_cast Nat.size_le.mp (show u.2.size ≤ N + 1 by omega)
  rw [diff, abs_sub_le_iff]
  omega

private theorem certSize {d N K : ℕ} {es : List Record} (hd : d.size ≤ K) (hl : es.length ≤ N)
    (hs : ∀ e ∈ es, e.1.size ≤ K ∧ width e.2 ≤ N) :
    (bitEncode (d, es)).length ≤ 2 * K + 1 + N * (4 * K + 6 * N + 11) := by
  have bound : (bitEncode es).length ≤ es.length * (4 * K + 6 * N + 11) := by
    clear hl
    induction es with
    | nil => rw [List.length_nil, Nat.zero_mul]; exact Nat.le_refl 0
    | cons e es ih =>
      obtain ⟨ha, hq⟩ := hs e List.mem_cons_self
      have ht := ih (fun u hu => hs _ (List.mem_cons_of_mem e hu))
      unfold width at hq
      change (delimit (delimit (bitEncode e.1) ++ bitEncode e.2) ++ bitEncode es).length ≤ _
      simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
        BinaryNatEncoding.bitEncode_pair_nat_length, List.length_cons, Nat.succ_mul es.length]
      omega
  have := bound.trans (Nat.mul_le_mul_right _ hl)
  change (delimit (bitEncode d) ++ bitEncode es).length ≤ _
  rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  omega

private theorem complete {x : Bits} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : LinearComplementarityFeasible i) :
    ∃ c : Cert, valid i c ∧ (bitEncode c).length ≤ 100 * (x.length + 1) ^ 4 := by
  obtain ⟨hm, hq⟩ := decode_pair_fields (decode_pair_fields hx).2
  have hlen : i.1 ≤ x.length := hw.1.ge.trans (decoded_middle_list_length_le hx)
  have hq' (r : Fin i.1) : width (i.2.2.getD r (0, 0)) ≤ x.length :=
    (getBound width _ rfl _ _).trans ((sum_le_of_decode width width_bound hq).trans
      ((length_afterFrame_le _).trans (length_afterFrame_le _)))
  have hm' (r j : Fin i.1) : width ((i.2.1.getD r []).getD j (0, 0)) ≤ x.length := by
    have h := sum_le_of_decode (fun row : List Pair => (row.map width).sum)
      (fun _ _ h => sum_le_of_decode width width_bound h) hm
    refine (getBound width _ rfl _ _).trans ((getBound
      (fun row : List Pair => (row.map width).sum) [] rfl _ _).trans (h.trans ?_))
    have := length_frames (afterFrame x)
    have := length_afterFrame_le x
    omega
  obtain ⟨z, hz, hr, hs⟩ := shortSolution (fun r j => diff_bound (hm' r j))
    (fun r => diff_bound (hq' r)) hf
  obtain ⟨d, a, hd, ha, hd', ha'⟩ := commonScale z hz hs
  let es := List.ofFn fun j : Fin i.1 => (a j, i.2.2.getD j (0, 0))
  have he : es.length = i.1 := List.length_ofFn
  have eh (j : Fin i.1) : es.getD j (0, 0, 0) = (a j, i.2.2.getD j (0, 0)) := by
    simp [es]
  have eq : List.Forall₂ (fun e q => e.2 = q) es i.2.2 := by
    rw [atIndex (0, 0, 0) (0, 0) he hw.2.2]
    intro j; rw [eh]
  refine ⟨(d, es), ⟨hw, hd, he, eq, (rows_iff (c := (d, es)) (z := z) hw hd he eq ?_).mpr hr⟩,
    (certSize hd' (he.le.trans hlen) ?_).trans ?_⟩
  · intro j
    simpa only [eh] using ha j
  · intro e hu
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hu
    exact ⟨ha' j, hq' j⟩
  · generalize x.length = N at *
    calc _ ≤ 2 * ((N + N + (N + 1) + 2) ^ 2 * (N + 1) + 1) + 1 +
          N * (4 * ((N + N + (N + 1) + 2) ^ 2 * (N + 1) + 1) + 6 * N + 11) := by gcongr
      _ ≤ 100 * (N + 1) ^ 4 := by nlinarith [Nat.zero_le (N ^ 3), Nat.zero_le (N ^ 4)]

/-! ### Computing a row total on raw bit strings -/

open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

private def fieldOf (pos : Bool) : Bits → Bits := if pos then firstFrame else afterFrame
private def part (pos : Bool) : Pair → ℕ := if pos then Prod.fst else Prod.snd

private theorem polyFieldOf (pos : Bool) : IsPolyTime (fieldOf pos) := by
  cases pos
  · exact polyAfterFrame
  · exact polyFirstFrame

private theorem fieldOf_decode (pos : Bool) {s : Bits} {p : Pair} (h : bitDecode s = some p) :
    decodeNat (fieldOf pos s) = part pos p := by
  cases pos
  · exact Option.some.inj (decode_pair_fields h).2
  · exact Option.some.inj (decode_pair_fields h).1

private def state (xs ys : Bits) (t : ℕ) := delimit xs ++ (delimit ys ++ encodeNat t)

private def step (pos : Bool) (s : Bits) : Bits :=
  let xs := firstFrame s
  let ys := firstFrame (afterFrame s)
  let t := decodeNat (afterFrame (afterFrame s))
  if xs.isEmpty || ys.isEmpty then s else
    state (afterFrame xs) (afterFrame ys)
      (t + decodeNat (firstFrame (firstFrame xs)) * decodeNat (fieldOf pos (firstFrame ys)))

private theorem polyStep (pos : Bool) : IsPolyTime (step pos) := by
  have hId : IsPolyTime (id : Bits → Bits) :=
    polyFromRaw (f := unframeBits) (polyBlocks [] (fun b => [b]) (fun _ => [])) unframeBits_encode
  have hx := polyFirstFrame
  have hy := polyAfterFrame.comp polyFirstFrame
  have hf := polyFieldOf pos
  have hmul := polyEncodeMul ((hx.comp polyFirstFrame).comp polyFirstFrame)
    ((hy.comp polyFirstFrame).comp hf)
  have ht := polyEncodeAdd (polyAfterFrame.comp polyAfterFrame) hmul
  have h := polyIte (combine Bool.or (hx.comp polyIsEmpty) (hy.comp polyIsEmpty)) hId
    (polyPack (hx.comp polyAfterFrame) (polyPack (hy.comp polyAfterFrame) ht))
  convert h using 2 with s
  simp only [step, state, Function.comp_apply, decode_encodeNat, id_eq]

-- Both factors are consumed in the step, paying for the growth of the accumulator
-- even on a malformed state, as required by `IsPolyTime.iterate`.
private theorem step_length (pos : Bool) (s : Bits) : (step pos s).length ≤ s.length + 5 := by
  let x := firstFrame s
  let y := firstFrame (afterFrame s)
  let t := afterFrame (afterFrame s)
  let a := firstFrame (firstFrame x)
  let b := fieldOf pos (firstFrame y)
  have hb : b.length ≤ (firstFrame y).length := by
    have := length_frames (firstFrame y)
    unfold b fieldOf
    split <;> omega
  have ha : a.length ≤ (firstFrame x).length := by
    have := length_frames (firstFrame x)
    unfold a
    omega
  have h : (decodeNat t + decodeNat a * decodeNat b).size ≤
      t.length + (a.length + b.length) + 3 := by
    have ht := Nat.size_le.mp (decodeSize t)
    have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.size_le.mp (decodeSize a))
      (Nat.size_le.mp (decodeSize b))
    rw [← pow_add] at hm
    rw [Nat.size_le, Nat.add_succ, pow_succ]
    have h₁ := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show t.length + 1 ≤ t.length + (a.length + b.length) + 2 by omega)
    have h₂ := Nat.pow_le_pow_right (by decide : 0 < 2)
      (show a.length + 1 + (b.length + 1) ≤ t.length + (a.length + b.length) + 2 by omega)
    omega
  have hs : 2 * x.length + (afterFrame s).length ≤ s.length := length_frames s
  have ht : 2 * y.length + t.length ≤ (afterFrame s).length := length_frames _
  have hx := length_frames x
  have hy := length_frames y
  change (if x.isEmpty || y.isEmpty then s else
    state (afterFrame x) (afterFrame y) (decodeNat t + decodeNat a * decodeNat b)).length ≤ _
  split
  · omega
  · simp only [state, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
    omega

private def run (pos : Bool) (s : Bits) :=
  afterFrame (afterFrame ((step pos)^[(bitEncode s).length + 1] s))

private theorem polyRun (pos : Bool) : IsPolyTime (run pos) := by
  have h := (polyStep pos).iterate 15 fun s => by
    rw [length_bitEncode_bits, length_bitEncode_bits]
    have := step_length pos s
    omega
  exact (h.comp polyAfterFrame).comp polyAfterFrame

private theorem step_run (pos : Bool) {xs ys : List Bits} {es : List Record} {row : List Pair}
    (hx : List.Forall₂ (fun b e => bitDecode b = some e) xs es)
    (hy : List.Forall₂ (fun b u => bitDecode b = some u) ys row) (t k : ℕ) (hk : es.length ≤ k) :
    afterFrame (afterFrame ((step pos)^[k] (state (xs.map delimit).flatten
      (ys.map delimit).flatten t))) = encodeNat (t + total (part pos) es row) := by
  induction hx generalizing ys row t k with
  | nil =>
    rw [Function.iterate_fixed (f := step pos) (by simp [step, state])]
    simp [state, total]
  | @cons x e xs es hx _ ih =>
    cases hy with
    | nil =>
      rw [Function.iterate_fixed (f := step pos) (by simp [step, state])]
      simp [state, total]
    | @cons y u ys row hy ht =>
      cases k with
      | zero => simp at hk
      | succ k =>
        have nonempty (b r : Bits) : (delimit b ++ r).isEmpty = false := by
          cases b <;> simp [delimit]
        have hstep (l r : Bits) : step pos (state (delimit x ++ l) (delimit y ++ r) t) =
            state l r (t + e.1 * part pos u) := by
          simp only [step, state, firstFrame_delimit, afterFrame_delimit, nonempty,
            Bool.or_false, Bool.false_eq_true, ↓reduceIte, decode_encodeNat,
            Option.some.inj (decode_pair_fields hx).1, fieldOf_decode pos hy]
        rw [Function.iterate_succ_apply, List.map_cons, List.flatten_cons, List.map_cons,
          List.flatten_cons, hstep, ih ht _ k (by simpa using hk)]
        simp [total, add_assoc]

private def rawTotal (pos : Bool) (xs ys : Bits) := run pos (state xs ys 0)

private theorem rawTotal_decode (pos : Bool) {xs ys : Bits} {es : List Record} {row : List Pair}
    (hx : bitDecode xs = some es) (hy : bitDecode ys = some row) :
    decodeNat (rawTotal pos xs ys) = total (part pos) es row := by
  have hl : es.length ≤ (bitEncode (state xs ys 0)).length + 1 := by
    have := decoded_list_length_le hx
    simp only [length_bitEncode_bits, state, List.length_append, length_delimit]
    omega
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some es at hx
  change (undelimitBlocks ys).bind (List.mapM bitDecode) = some row at hy
  obtain ⟨bs, hb, he⟩ := Option.bind_eq_some_iff.mp hx
  obtain ⟨cs, hc, hr⟩ := Option.bind_eq_some_iff.mp hy
  unfold rawTotal run
  generalize hk : (bitEncode (state xs ys 0)).length + 1 = k at *
  rw [blocks_decode_sound hb, blocks_decode_sound hc,
    step_run pos (List.mapM_eq_some_iff_forall₂.mp he) (List.mapM_eq_some_iff_forall₂.mp hr)
      0 k hl, decode_encodeNat, zero_add]

/-! ### The polynomial-time verifier -/

private def side (pos : Bool) (c e row : Bits) :=
  encodeNat (decodeNat (rawTotal pos (afterFrame c) row) +
    decodeNat (firstFrame c) * decodeNat (fieldOf pos (afterFrame e)))

private def checkRow (c e row : Bits) :=
  let p := decodeNat (side true c e row)
  let m := decodeNat (side false c e row)
  !(decide (p < m)) && (decide (decodeNat (firstFrame e) = 0) || decide (p = m))

private def checkCopy (_ e q : Bits) :=
  decide (decodeNat (firstFrame (afterFrame e)) = decodeNat (firstFrame q)) &&
    decide (decodeNat (afterFrame (afterFrame e)) = decodeNat (afterFrame q))

private def verify (p : Bits × Bits) : Bool :=
  let n := firstFrame p.1
  let rows := firstFrame (afterFrame p.1)
  let q := afterFrame (afterFrame p.1)
  let es := afterFrame p.2
  (bitDecode (α := Inst) p.1).isSome && (bitDecode (α := Cert) p.2).isSome &&
    frameCountEq n rows && allF frameCountEq n rows && frameCountEq n q &&
    decide (0 < decodeNat (firstFrame p.2)) && frameCountEq n es &&
    all2 checkCopy [] es q && all2 checkRow p.2 es rows

private theorem polySide (pos : Bool) {c e row : Bits → Bits}
    (hc : IsPolyTime c) (he : IsPolyTime e) (hr : IsPolyTime row) :
    IsPolyTime fun s => side pos (c s) (e s) (row s) := by
  have hf := polyFieldOf pos
  have ht := (polyPack (hc.comp polyAfterFrame) (polyPack hr (polyConst (encodeNat 0)))).comp
    (polyRun pos)
  have h := polyEncodeAdd ht
    (polyEncodeMul (hc.comp polyFirstFrame) ((he.comp polyAfterFrame).comp hf))
  convert h using 2 with s
  simp only [side, rawTotal, state, Function.comp_apply, decode_encodeNat]

private theorem polyRow : IsPolyTime fun s =>
    checkRow (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have he := polyAfterFrame.comp polyFirstFrame
  have hr := polyAfterFrame.comp polyAfterFrame
  have hp := polySide true polyFirstFrame he hr
  have hm := polySide false polyFirstFrame he hr
  exact combine Bool.and (polyNotB (polyNatLt hp hm)) (combine Bool.or
    (polyNatEq (he.comp polyFirstFrame) (polyConst [])) (polyNatEq hp hm))

private theorem polyCopy : IsPolyTime fun s =>
    checkCopy (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) := by
  have he := (polyAfterFrame.comp polyFirstFrame).comp polyAfterFrame
  have hq := polyAfterFrame.comp polyAfterFrame
  exact combine Bool.and (polyNatEq (he.comp polyFirstFrame) (hq.comp polyFirstFrame))
    (polyNatEq (he.comp polyAfterFrame) (hq.comp polyAfterFrame))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hpair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
  have hi := polyDecodable_prod polyDecodable_nat (polyDecodable_prod
    (polyDecodable_list (polyDecodable_list hpair)) (polyDecodable_list hpair))
  have hc := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_prod polyDecodable_nat hpair))
  have hn := hx.comp polyFirstFrame
  have hr := (hx.comp polyAfterFrame).comp polyFirstFrame
  have hq := (hx.comp polyAfterFrame).comp polyAfterFrame
  have he := hw.comp polyAfterFrame
  have h₀ := combine Bool.and (hi _ hx) (hc _ hw)
  have h₁ := combine Bool.and (combine Bool.and h₀ (polyFrameCountEq hn hr))
    (polyAllF (P := frameCountEq) (polyFrameCountEq polyFirstFrame polyAfterFrame) hn hr)
  have h₂ := combine Bool.and (combine Bool.and h₁ (polyFrameCountEq hn hq))
    (polyNatLt (polyConst []) (hw.comp polyFirstFrame))
  have h₃ := combine Bool.and (combine Bool.and h₂ (polyFrameCountEq hn he))
    (polyAll2 polyCopy (polyConst []) he hq)
  have h := combine Bool.and h₃ (polyAll2 polyRow hw he hr)
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have hp : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [hp, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]
  rfl

private theorem all2_iff {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    {P : Bits → Bits → Bits → Bool} {R : α → β → Prop} {c xs ys : Bits}
    {as : List α} {bs : List β} (hx : bitDecode xs = some as) (hy : bitDecode ys = some bs)
    (h : ∀ x y a b, bitDecode x = some a → bitDecode y = some b →
      (P c x y = true ↔ R a b)) : all2 P c xs ys = true ↔ List.Forall₂ R as bs := by
  classical
  rw [all2_decode (Q := fun a b => decide (R a b)) hx hy, List.forall₂_iff_zip,
    Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  · simp only [decide_eq_true_eq, Prod.forall]
  · intro x y a b ha hb
    rw [Bool.eq_iff_iff, decide_eq_true_eq, h x y a b ha hb]

private theorem verify_iff {x w : Bits} {i : Inst} {c : Cert}
    (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = true ↔ valid i c := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨hm, hq⟩ := decode_pair_fields ht
  obtain ⟨hd, he⟩ := decode_pair_fields hw
  have hrows : allF frameCountEq (firstFrame x) (firstFrame (afterFrame x)) =
      i.2.1.all (fun row => decide (row.length = i.1)) := by
    refine allF_decode hm fun b row hb => ?_
    rw [frameCountEq_decode hb, Option.some.inj hn]
  have hcopy : all2 checkCopy [] (afterFrame w) (afterFrame (afterFrame x)) = true ↔
      List.Forall₂ (fun e q => e.2 = q) c.2 i.2.2 := by
    refine all2_iff he hq fun b u e q hb hu => ?_
    obtain ⟨hp, hm⟩ := decode_pair_fields (decode_pair_fields hb).2
    obtain ⟨hp', hm'⟩ := decode_pair_fields hu
    simp only [checkCopy, Option.some.inj hp, Option.some.inj hm, Option.some.inj hp',
      Option.some.inj hm', Bool.and_eq_true, decide_eq_true_eq, Prod.ext_iff]
  have hcheck : all2 checkRow w (afterFrame w) (firstFrame (afterFrame x)) = true ↔
      List.Forall₂ (rowOK c) c.2 i.2.1 := by
    refine all2_iff he hm fun b u e row hb hu => ?_
    obtain ⟨ha, hb'⟩ := decode_pair_fields hb
    simp only [checkRow, side, decode_encodeNat, rawTotal_decode _ he hu,
      fieldOf_decode _ hb', Option.some.inj hd, Option.some.inj ha, part, rowOK,
      Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
      decide_eq_true_eq, not_lt, Bool.false_eq_true, ↓reduceIte]
  simp only [verify, hx, hw, Option.isSome_some, Bool.and_eq_true, true_and,
    frameCountEq_decode hm, frameCountEq_decode hq, frameCountEq_decode he,
    Option.some.inj hn, Option.some.inj hd, hrows, List.all_eq_true, decide_eq_true_eq,
    hcopy, hcheck, valid, WellFormed, and_assoc]

/-- **LINEAR COMPLEMENTARITY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem linearComplementarity_mem_NP :
    linearComplementarityDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 100 * (Polynomial.X + 1) ^ 4, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [linearComplementarityDec, hx, verify]
  | some i =>
    simp only [linearComplementarityDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, hl⟩ := complete hx hw hf
      exact ⟨bitEncode c, by simpa using hl, (verify_iff hx (bitDecode_bitEncode c)).mpr hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some c => exact sound ((verify_iff hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.LinearComplementarity
