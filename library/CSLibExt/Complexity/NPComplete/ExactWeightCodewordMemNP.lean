/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ExactWeightCodewordDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameMap
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# EXACT-WEIGHT CODEWORD belongs to NP

A certificate is a pair `(R, B)`: the list `R` of the rows `r` with `x_r = 1`, and for each column
`c` of the matrix `A` an entry `(c, b)` that lists the entries `b_k = A_{R_k, c}` of the column at
the rows of `R`. The check `check i c` asks that the instance `(A, y, K)` is well formed (every row
of `A` as long as `y`, `K ≠ 0` and `y` all zero), that the rows of `R` are distinct, below the
number `n` of rows and `K` in number, that the entries of `B` have distinct columns below the
length `m` of `y` and that there are `m` of them, and that for each entry `(c, b)` the list `b` is
the column `c` at the rows of `R` and has an even number of ones.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance and the
  vector `x` with `x_r = 1` exactly for the rows `r` of `R`, which has `K` ones and
  `x A ≡ 0 (mod 2)` (`sum_mul_boole`); conversely, a well-formed instance with such an `x` passes
  the rows where `x` is one and the columns at those rows.
* The certificate is short: it has at most `20 (|x| + 1)²` bits on an encoding `x` of the
  instance (`length_certificate_le`).
* `verify`: the check on bit strings, read on the raw input with the polynomial-time loops over
  frames of `Cslib.Complexity.PolynomialEncoding.FrameLoop`, comparing numbers by the values of
  their binary payloads; rows and columns are distinct when no canonical code occurs twice
  (`Cslib.Complexity.PolynomialEncoding.FrameCount.countCheck`), and the parity of a column is a
  finite-state pass over its bits (`parityRaw`). `checkRaw_eq` relates it to `check`, and
  `polyVerify` makes it polynomial-time.
* `exactWeightCodeword_mem_NP`: EXACT-WEIGHT CODEWORD belongs to NP.

Adapted code: `decodeNat_eq_of_decode` and the verifier scaffolding (`verify`, `verify_of_decode`,
`verify_of_decode_none_left`, `verify_of_decode_none_right`, `polyVerify` and the final proof)
follow `CSLibExt.Complexity.NPComplete.ConjunctiveBooleanQueryMemNP`; `natStep`, `natFinish` and
`scan_natStep` are adapted from the private `natStep`, `natFinish` and `scan_nat_aux` of
`CSLibExt.Complexity.NPComplete.KAnonymityMemNP`, and the counting argument of `countCheck_codes`
follows the end of that module's private `canon_iff`; `vertStep`, `vertFinish`, `colCodes`,
`scan_vertStep_done`, `scan_vertStep_frame`, `scan_vertStep_entry` and `colCodes_eq` follow the
private `idxStep`, `idxFinish`, `idxCodes`, `scan_idxStep_done`, `scan_idxStep_frame`,
`scan_idxStep_entry` and `idxCodes_eq` of `CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzle`; and
`list_parts` is a copy of that module's private `list_parts`, which adapts the private
`blocks_of_decode` of `CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ExactWeightCodeword

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory Matrix
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open DecodingOfLinearCodes (DecodingOfLinearCodesInstance coeffMatrix target)

/-! ### The check on decoded instances -/

/-- The certificate: the rows where `x` is one, and for each column its entries at those rows. -/
private abbrev Certificate := List ℕ × List (ℕ × List Bool)

/-- The value of the binary payload `(b)` of a Boolean `b`. -/
private def boolCode (b : Bool) : ℕ := if b then 1 else 2

/-- The value `boolCode` of the entry of `A` in row `r` and column `c`, and `0` when there is no
such entry. -/
private def cellCode (rows : List (List Bool)) (r c : ℕ) : ℕ :=
  (((rows.getD r [])[c]?).map boolCode).getD 0

/-- An entry `(c, b)`: `c < m`, the list `b` is the column `c` at the rows of `R`, and it has an
even number of ones. -/
private def entryOk (rows : List (List Bool)) (R : List ℕ) (m : ℕ) (e : ℕ × List Bool) : Bool :=
  decide (e.1 < m) &&
    (decide (R.length = e.2.length) &&
      (R.zip e.2).all fun p => decide (cellCode rows p.1 e.1 = boolCode p.2)) &&
    decide (e.2.countP id % 2 = 0)

/-- The check of a certificate against a decoded instance. -/
private def check (i : DecodingOfLinearCodesInstance) (c : Certificate) : Bool :=
  i.1.all (fun row => decide (row.length = i.2.1.length)) && !decide (i.2.2 = 0) &&
    i.2.1.all (fun b => !b) && c.1.all (fun r => decide (r < i.1.length)) &&
    decide c.1.Nodup && decide (c.1.length = i.2.2) && decide (i.2.1.length = c.2.length) &&
    decide (c.2.map Prod.fst).Nodup && c.2.all (entryOk i.1 c.1 i.2.1.length)

/-! ### Counting over the rows -/

-- The rows of `Fin n` in a list `R` of distinct numbers below `n` that satisfy `p` are as many as
-- the entries of `R` that satisfy `p`.
private theorem card_filter_mem {n : ℕ} {R : List ℕ} (hnd : R.Nodup) (hlt : ∀ r ∈ R, r < n)
    (p : ℕ → Bool) :
    (Finset.univ.filter fun r : Fin n => (r : ℕ) ∈ R ∧ p r = true).card = R.countP p := by
  classical
  have hmap : (Finset.univ.filter fun r : Fin n => (r : ℕ) ∈ R ∧ p r = true).map
      Fin.valEmbedding = (R.filter p).toFinset := by
    ext z
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, List.mem_toFinset, List.mem_filter]
    constructor
    · rintro ⟨r, hr, rfl⟩
      exact hr
    · rintro ⟨hz, hp⟩
      exact ⟨⟨z, hlt z hz⟩, ⟨hz, hp⟩, rfl⟩
  rw [← Finset.card_map, hmap, List.toFinset_card_of_nodup (hnd.filter p),
    List.countP_eq_length_filter]

/-- Over `ZMod 2`, the sum of `x_r` over the rows `r` where `g` holds is the number of rows where
`x` is nonzero and `g` holds. -/
private theorem sum_mul_boole {n : ℕ} (x : Fin n → ZMod 2) (g : Fin n → Bool) :
    (∑ r, x r * (if g r then 1 else 0)) =
      ((Finset.univ.filter fun r => x r ≠ 0 ∧ g r = true).card : ZMod 2) := by
  classical
  rw [← Finset.sum_boole]
  refine Finset.sum_congr rfl fun r _ => ?_
  generalize x r = a
  generalize g r = b
  fin_cases a <;> cases b <;> decide

/-! ### Soundness and completeness -/

private theorem boolCode_inj {a b : Bool} (h : boolCode a = boolCode b) : a = b := by
  cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

-- On a well-formed instance, the entry of a row below `n` in a column below `m`.
private theorem cellCode_eq {rows : List (List Bool)} {m r c : ℕ}
    (hrow : ∀ row ∈ rows, row.length = m) (hr : r < rows.length) (hc : c < m) :
    cellCode rows r c = boolCode ((rows.getD r []).getD c false) := by
  have hlen : (rows.getD r []).length = m := by
    rw [List.getD_eq_getElem _ _ hr]
    exact hrow _ (List.getElem_mem hr)
  have hc' : c < (rows.getD r []).length := hlen ▸ hc
  unfold cellCode
  generalize rows.getD r [] = L at hc' ⊢
  rw [List.getElem?_eq_getElem hc', List.getD_eq_getElem _ _ hc']
  rfl

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : DecodingOfLinearCodesInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ ExactWeightCodewordFeasible i := by
  classical
  obtain ⟨rows, y, K⟩ := i
  obtain ⟨R, B⟩ := c
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
    decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hrow, hK⟩, hy⟩, hRlt⟩, hRnd⟩, hRlen⟩, hBlen⟩, hBnd⟩, hent⟩ := h
  refine ⟨⟨⟨hrow, Nat.pos_of_ne_zero hK⟩, hy⟩, fun r => if (r : ℕ) ∈ R then 1 else 0, ?_, ?_⟩
  · have hf : (Finset.univ.filter fun r : Fin rows.length =>
        (if (r : ℕ) ∈ R then (1 : ZMod 2) else 0) ≠ 0) =
        Finset.univ.filter fun r : Fin rows.length =>
          (r : ℕ) ∈ R ∧ (fun _ => true) (r : ℕ) = true :=
      Finset.filter_congr fun r _ => by by_cases hr : (r : ℕ) ∈ R <;> simp [hr]
    change (Finset.univ.filter fun r : Fin rows.length =>
      (if (r : ℕ) ∈ R then (1 : ZMod 2) else 0) ≠ 0).card = K
    rw [hf, card_filter_mem hRnd hRlt (fun _ => true), List.countP_true]
    exact hRlen
  · funext c
    have hyc : y.getD c false = false := by
      by_cases hc : (c : ℕ) < y.length
      · rw [List.getD_eq_getElem _ _ hc]
        exact hy _ (List.getElem_mem hc)
      · rw [List.getD_eq_default _ _ (not_lt.mp hc)]
    -- Every column below `m` has an entry.
    have hsub : (B.map Prod.fst).toFinset ⊆ Finset.range y.length := by
      intro z hz
      simp only [List.mem_toFinset, List.mem_map] at hz
      obtain ⟨e, he, rfl⟩ := hz
      have := hent e he
      simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq] at this
      exact Finset.mem_range.mpr this.1.1
    have hcard : (Finset.range y.length).card ≤ (B.map Prod.fst).toFinset.card := by
      rw [List.toFinset_card_of_nodup hBnd, List.length_map, Finset.card_range, hBlen]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    have hcmem : (c : ℕ) ∈ (B.map Prod.fst).toFinset := by
      rw [heq]
      exact Finset.mem_range.mpr c.isLt
    obtain ⟨e, he, hec⟩ := List.mem_map.mp (List.mem_toFinset.mp hcmem)
    have hE := hent e he
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hE
    obtain ⟨⟨hc', hlen, hzip⟩, hpar⟩ := hE
    let g : ℕ → Bool := fun r => (rows.getD r []).getD c false
    have hbits : e.2 = R.map g := by
      refine List.ext_getElem (by simp [hlen]) fun k hk₁ hk₂ => ?_
      have hkR : k < R.length := hlen ▸ hk₁
      have hmem : (R[k], e.2[k]) ∈ R.zip e.2 := by
        rw [List.mem_iff_getElem]
        exact ⟨k, by simp [hkR, hk₁], by simp⟩
      have hcell := hzip _ hmem
      rw [cellCode_eq hrow (hRlt _ (List.getElem_mem hkR)) hc', hec] at hcell
      simp only [List.getElem_map, g]
      exact (boolCode_inj hcell).symm
    rw [hbits, List.countP_map] at hpar
    simp only [Matrix.vecMul, dotProduct, coeffMatrix, target, hyc]
    rw [sum_mul_boole (fun r => if (r : ℕ) ∈ R then (1 : ZMod 2) else 0) fun r => g r]
    have hf : (Finset.univ.filter fun r : Fin rows.length =>
        (if (r : ℕ) ∈ R then (1 : ZMod 2) else 0) ≠ 0 ∧ g r = true) =
        Finset.univ.filter fun r : Fin rows.length => (r : ℕ) ∈ R ∧ g r = true :=
      Finset.filter_congr fun r _ => by by_cases hr : (r : ℕ) ∈ R <;> simp [hr]
    rw [hf, card_filter_mem hRnd hRlt g]
    simpa using (ZMod.natCast_eq_zero_iff _ 2).mpr (Nat.dvd_of_mod_eq_zero hpar)

/-- **Completeness.** A well-formed feasible instance passes a certificate with at most `n` rows
below `n` and `m` entries, each with a column below `m` and at most `n` bits. -/
private theorem check_complete {i : DecodingOfLinearCodesInstance} (hw : WellFormed i)
    (hf : ExactWeightCodewordFeasible i) :
    ∃ c : Certificate, check i c = true ∧ c.1.length ≤ i.1.length ∧
      (∀ r ∈ c.1, r < i.1.length) ∧ c.2.length = i.2.1.length ∧
      ∀ e ∈ c.2, e.1 < i.2.1.length ∧ e.2.length ≤ i.1.length := by
  classical
  obtain ⟨rows, y, K⟩ := i
  obtain ⟨⟨hrow, hK⟩, hy⟩ := hw
  obtain ⟨x, hxK, hxA⟩ := hf
  dsimp only at hrow hK hy x hxK hxA ⊢
  let R : List ℕ := ((List.finRange rows.length).filter fun r => decide (x r ≠ 0)).map Fin.val
  have hRnd : R.Nodup := ((List.nodup_finRange _).filter _).map Fin.val_injective
  have hRlt : ∀ r ∈ R, r < rows.length := by
    intro r hr
    obtain ⟨s, -, rfl⟩ := List.mem_map.mp hr
    exact s.isLt
  have hmemR : ∀ s : Fin rows.length, (s : ℕ) ∈ R ↔ x s ≠ 0 := by
    intro s
    simp only [R, List.mem_map, List.mem_filter, List.mem_finRange, true_and, decide_eq_true_eq]
    exact ⟨fun ⟨t, ht, hts⟩ => Fin.val_injective hts ▸ ht, fun hs => ⟨s, hs, rfl⟩⟩
  have hfilter : ∀ p : ℕ → Bool, (Finset.univ.filter fun s : Fin rows.length =>
      x s ≠ 0 ∧ p s = true) =
        Finset.univ.filter fun s : Fin rows.length => (s : ℕ) ∈ R ∧ p s = true :=
    fun p => Finset.filter_congr fun s _ => by rw [hmemR]
  have hRlen : R.length = K := by
    have h1 := card_filter_mem hRnd hRlt (fun _ => true)
    rw [List.countP_true] at h1
    rw [← hxK, ← h1, ← hfilter (fun _ => true)]
    change _ = (Finset.univ.filter fun s => x s ≠ 0).card
    congr 1
    exact Finset.filter_congr fun s _ => by simp
  have hRle : R.length ≤ rows.length := by
    have := (List.length_filter_le (fun r => decide (x r ≠ 0)) (List.finRange rows.length))
    simpa [R] using this
  let col : ℕ → List Bool := fun c => R.map fun r => (rows.getD r []).getD c false
  let B : List (ℕ × List Bool) := (List.range y.length).map fun c => (c, col c)
  refine ⟨(R, B), ?_, hRle, hRlt, by simp [B], fun e he => ?_⟩
  · simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq,
      decide_eq_false_iff_not, Bool.not_eq_eq_eq_not, Bool.not_true]
    refine ⟨⟨⟨⟨⟨⟨⟨⟨hrow, Nat.pos_iff_ne_zero.mp hK⟩, hy⟩, hRlt⟩, hRnd⟩, hRlen⟩, by simp [B]⟩,
      by simp [B, Function.comp_def, List.nodup_range]⟩, fun e he => ?_⟩
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    rw [List.mem_range] at hc
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨hc, by simp [col], fun p hp => ?_⟩, ?_⟩
    · obtain ⟨k, hk, hpk⟩ := List.mem_iff_getElem.mp hp
      have hk' : k < R.length := by
        rw [List.length_zip] at hk
        exact lt_of_lt_of_le hk (min_le_left _ _)
      rw [← hpk]
      simp only [List.getElem_zip, List.getElem_map, col]
      exact cellCode_eq hrow (hRlt _ (List.getElem_mem hk')) hc
    · have hcol := congrFun hxA ⟨c, hc⟩
      have hyc : y.getD c false = false := by
        rw [List.getD_eq_getElem _ _ hc]
        exact hy _ (List.getElem_mem hc)
      simp only [Matrix.vecMul, dotProduct, coeffMatrix, target, hyc] at hcol
      have hf2 := hfilter fun r => (rows.getD r []).getD c false
      have hc2 := card_filter_mem hRnd hRlt fun r => (rows.getD r []).getD c false
      beta_reduce at hf2 hc2
      rw [sum_mul_boole x fun r => (rows.getD r []).getD c false] at hcol
      rw [hf2, hc2] at hcol
      have h2 : 2 ∣ R.countP fun r => (rows.getD r []).getD c false :=
        (ZMod.natCast_eq_zero_iff _ 2).mp (by simpa using hcol)
      simp only [col, List.countP_map, Function.comp_def, id]
      exact Nat.mod_eq_zero_of_dvd h2
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    exact ⟨List.mem_range.mp hc, by simp [col, hRle]⟩

/-! ### The certificate is short -/

-- Entries with a column below `m` and at most `n` bits have at most `4 m + 6 n + 3` bits each.
private theorem length_encode_entries_le (B : List (ℕ × List Bool)) (m n : ℕ)
    (h : ∀ e ∈ B, e.1 < m ∧ e.2.length ≤ n) :
    (bitEncode B).length ≤ B.length * (4 * m + 6 * n + 3) := by
  have hpow : m < 2 ^ m := Nat.lt_two_pow_self
  induction B with
  | nil => change (0 : ℕ) ≤ _; exact Nat.zero_le _
  | cons e B ih =>
    obtain ⟨h₁, h₂⟩ := h e (by simp)
    have hc := ih fun e' he' => h e' (by simp [he'])
    have s₁ : (bitEncode e.1).length ≤ m := by
      have q : (bitEncode e.1).length = (e.1).size := BinaryNatEncoding.length_encodeNat e.1
      rw [q]
      exact Nat.size_le.mpr (h₁.trans hpow)
    have s₂ : (bitEncode e.2).length = 3 * e.2.length := length_bitEncode_bits e.2
    change (delimit (delimit (bitEncode e.1) ++ bitEncode e.2) ++ bitEncode B).length ≤ _
    simp only [List.length_append, length_delimit, List.length_cons]
    nlinarith

/-- **The certificate is short.** On an encoding `x` of an instance with `n` rows and `|y| = m`, a
certificate with at most `n` rows below `n` and `m` entries, each with a column below `m` and at
most `n` bits, has at most `20 (|x| + 1)²` bits. -/
private theorem length_certificate_le {x : List Bool} {i : DecodingOfLinearCodesInstance}
    (hx : bitDecode x = some i) {c : Certificate} (h₁ : c.1.length ≤ i.1.length)
    (h₂ : ∀ r ∈ c.1, r < i.1.length) (h₃ : c.2.length = i.2.1.length)
    (h₄ : ∀ e ∈ c.2, e.1 < i.2.1.length ∧ e.2.length ≤ i.1.length) :
    (bitEncode c).length ≤ 20 * (x.length + 1) ^ 2 := by
  obtain ⟨rows, y, K⟩ := i
  obtain ⟨R, B⟩ := c
  dsimp only at h₁ h₂ h₃ h₄
  have hn : rows.length ≤ x.length := decoded_fst_list_length_le hx
  have hm : y.length ≤ x.length := decoded_middle_list_length_le hx
  have eR := bounded_nat_list_encode_length_le R _ h₁ h₂
  have eB := length_encode_entries_le B _ _ h₄
  change (delimit (bitEncode R) ++ bitEncode B).length ≤ _
  simp only [List.length_append, length_delimit]
  set X := x.length + 1
  have e₁ : rows.length * (2 * rows.length + 1) ≤ X * (2 * X + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e₂ : B.length * (4 * y.length + 6 * rows.length + 3) ≤ X * (10 * X + 3) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hX : 1 ≤ X := by omega
  have key : 2 * (X * (2 * X + 1)) + 1 + X * (10 * X + 3) ≤ 20 * X ^ 2 := by nlinarith
  linarith

/-! ### The check on raw bit strings -/

/-- A row `r` with as many entries as `y`, read on `y` and `r`. -/
private def rowRaw (y r : List Bool) : Bool := all2 (fun _ _ _ => true) [] r y

/-- A Boolean payload `p` of value `2`, that is, `false`. -/
private def falseRaw (_ p : List Bool) : Bool := decide (decodeNat p = decodeNat [false, true])

/-- A row `r` below the number of rows, read on the rows and `r`. -/
private def ltRaw (rows r : List Bool) : Bool := frameLt r rows

/-- The entry of the rows at the row `r` and the column `c` has the value of `b`, read on
`delimit rows ++ c`, `r` and `b`. -/
private def cellRaw (ctx r b : List Bool) : Bool :=
  decide (decodeNat (frameAt (afterFrame ctx) (frameAt r (firstFrame ctx))) = decodeNat b)

-- The parity of the ones of a raw list of Booleans, each in a frame `(true, b, false)`: the
-- state is the parity so far and the position in the frame.
private def pStep : Bool × Fin 3 → Bool → (Bool × Fin 3) × List Bool
  | (p, 0), _ => ((p, 1), [])
  | (p, 1), b => ((xor p b, 2), [])
  | (p, 2), _ => ((p, 0), [])

private def pFinish : Bool × Fin 3 → List Bool
  | (p, _) => if p then [true] else []

/-- The parity pass: `[true]` after an odd number of ones, and empty after an even number. -/
private def parityRaw (bs : List Bool) : List Bool := scan pStep pFinish (false, 0) bs

/-- An entry `e = (c, b)`, read on `delimit rows ++ delimit y ++ R` and `e`. -/
private def entryRaw (ctx e : List Bool) : Bool :=
  frameLt (firstFrame e) (firstFrame (afterFrame ctx)) &&
    all2 cellRaw (delimit (firstFrame ctx) ++ firstFrame e) (afterFrame (afterFrame ctx))
      (afterFrame e) &&
    (parityRaw (afterFrame e)).isEmpty

-- The scan that sends a binary payload to the canonical code of its value: it copies the payload
-- and appends `true` when the payload ends with `false`. The state is the last bit read.
private def natStep : Option Bool → Bool → Option Bool × List Bool
  | _, b => (some b, [b])

private def natFinish (l : Option Bool) : List Bool :=
  if l = some false then [true] else []

-- The canonical codes of the entries of a raw list of binary naturals, one frame each.
private def natCodes (xs : List Bool) : List Bool :=
  FrameMap.frameMap natStep natFinish none xs

-- The scan of a raw pair `δ(p) ++ r`: it copies the payload `p` of the first frame, ignores what
-- follows, and appends `true` when `p` ends with `false`. The state records whether the frame is
-- over, whether a payload bit is due, and the last payload bit read.
private def vertStep : Bool × Bool × Option Bool → Bool → (Bool × Bool × Option Bool) × List Bool
  | (true, s), _ => ((true, s), [])
  | (false, true, _), e => ((false, false, some e), [e])
  | (false, false, l), true => ((false, true, l), [])
  | (false, false, l), false => ((true, false, l), [])

private def vertFinish : Bool × Bool × Option Bool → List Bool
  | (_, _, l) => if l = some false then [true] else []

-- The canonical codes of the columns of the entries of a raw certificate, one frame each.
private def colCodes (w : List Bool) : List Bool :=
  FrameMap.frameMap vertStep vertFinish (false, false, none) w

/-- The check on a raw instance `x = delimit rows ++ delimit y ++ K` and a raw certificate
`w = delimit R ++ B`. -/
private def checkRaw (x w : List Bool) : Bool :=
  allF rowRaw (firstFrame (afterFrame x)) (firstFrame x) &&
    !(afterFrame (afterFrame x)).isEmpty &&
    allF falseRaw [] (firstFrame (afterFrame x)) &&
    allF ltRaw (firstFrame x) (firstFrame w) &&
    FrameCount.countCheck false (natCodes (firstFrame w)) [true, true] &&
    frameCountEq (afterFrame (afterFrame x)) (firstFrame w) &&
    all2 (fun _ _ _ => true) [] (firstFrame (afterFrame x)) (afterFrame w) &&
    FrameCount.countCheck false (colCodes (afterFrame w)) [true, true] &&
    allF entryRaw (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++
      firstFrame w)) (afterFrame w)

/-- **The verifier.** The instance and the certificate decode, and the check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := DecodingOfLinearCodesInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

/-! ### The raw check reads the decoded instance -/

private theorem decodeNat_eq_of_decode {p : List Bool} {n : ℕ}
    (h : bitDecode (α := ℕ) p = some n) : decodeNat p = n :=
  Option.some.inj h

-- A decoded list is the concatenation of the frames of raw payloads, one per element.
private theorem list_parts {α : Type} [BitstringEncoding α] {r : List Bool} {as : List α}
    (h : bitDecode r = some as) :
    ∃ ps : List (List Bool), r = (ps.map delimit).flatten ∧
      List.Forall₂ (fun p a => bitDecode p = some a) ps as := by
  change (undelimitBlocks r).bind (List.mapM bitDecode) = some as at h
  obtain ⟨ps, hps, hm⟩ := Option.bind_eq_some_iff.mp h
  exact ⟨ps, blocks_decode_sound hps, List.mapM_eq_some_iff_forall₂.mp hm⟩

private theorem decodeNat_bool (b : Bool) : decodeNat [b] = boolCode b := by
  cases b <;> rfl

private theorem isEmpty_eq_decide (p : List Bool) : p.isEmpty = decide (decodeNat p = 0) := by
  rw [Bool.eq_iff_iff, decide_eq_true_iff, decodeNat_eq_zero_iff, List.isEmpty_iff]

private theorem frameAt_nil (c : List Bool) : frameAt c [] = [] := by
  have h := undelimitBlocks_flatten_delimit ([] : List (List Bool))
  simp only [List.map_nil, List.flatten_nil] at h
  simp [frameAt, h]

-- The value of the entry at a binary position of a raw list of Booleans.
private theorem decodeNat_frameAt_bool {q : List Bool} {row : List Bool}
    (h : bitDecode q = some row) (c : List Bool) :
    decodeNat (frameAt c q) = ((row[decodeNat c]?).map boolCode).getD 0 := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  simp only [frameAt, undelimitBlocks_flatten_delimit]
  generalize decodeNat c = k
  clear h
  induction hf generalizing k with
  | nil => simpa using (decodeNat_eq_zero_iff []).mpr rfl
  | cons hp _ ih =>
    cases k with
    | zero => simp [bool_eq_of_decode hp, decodeNat_bool]
    | succ k => simpa using ih k

-- The value of the entry at a row and a column of the raw rows.
private theorem decodeNat_cell {Rp : List Bool} {rows : List (List Bool)}
    (h : bitDecode Rp = some rows) (r c : List Bool) :
    decodeNat (frameAt c (frameAt r Rp)) = cellCode rows (decodeNat r) (decodeNat c) := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  have hr : frameAt r (ps.map delimit).flatten = ps.getD (decodeNat r) [] := by
    simp [frameAt, undelimitBlocks_flatten_delimit]
  rw [hr]
  generalize decodeNat r = k
  clear h hr
  induction hf generalizing k with
  | nil =>
    simp only [List.getD_nil, frameAt_nil, cellCode]
    simpa using (decodeNat_eq_zero_iff []).mpr rfl
  | cons hp _ ih =>
    cases k with
    | zero => simpa [cellCode] using decodeNat_frameAt_bool hp c
    | succ k => simpa [cellCode] using ih k

private theorem bits_raw_eq {Bp : List Bool} {bits : List Bool} (h : bitDecode Bp = some bits) :
    Bp = (bits.map fun b => delimit [b]).flatten := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  clear h
  induction hf with
  | nil => rfl
  | cons hp _ ih => simp [bool_eq_of_decode hp, ih]

private theorem scan_pStep (p : Bool) (bs : List Bool) :
    scan pStep pFinish (p, 0) (bs.map fun b => delimit [b]).flatten =
      if xor p (decide (bs.countP id % 2 = 1)) then [true] else [] := by
  induction bs generalizing p with
  | nil => cases p <;> rfl
  | cons b bs ih =>
    have hd : delimit [b] = [true, b, false] := rfl
    rw [List.map_cons, List.flatten_cons, hd]
    simp only [List.cons_append, List.nil_append, scan, pStep]
    rw [ih]
    rcases Nat.mod_two_eq_zero_or_one (bs.countP id) with h | h <;> cases b <;> cases p <;>
      simp [h, Nat.add_mod]

private theorem parityRaw_eq {Bp : List Bool} {bits : List Bool} (h : bitDecode Bp = some bits) :
    (parityRaw Bp).isEmpty = decide (bits.countP id % 2 = 0) := by
  rw [parityRaw, bits_raw_eq h, scan_pStep]
  rcases Nat.mod_two_eq_zero_or_one (bits.countP id) with h | h <;> simp [h]

private theorem entryRaw_eq {Rp yp Qp e : List Bool} {rows : List (List Bool)} {y : List Bool}
    {R : List ℕ} {d : ℕ × List Bool} (hrows : bitDecode Rp = some rows)
    (hy : bitDecode yp = some y) (hR : bitDecode Qp = some R) (he : bitDecode e = some d) :
    entryRaw (delimit Rp ++ (delimit yp ++ Qp)) e = entryOk rows R y.length d := by
  obtain ⟨c, bits⟩ := d
  obtain ⟨hc, hb⟩ := decode_pair_fields he
  have ec := decodeNat_eq_of_decode hc
  simp only [entryRaw, entryOk, firstFrame_delimit, afterFrame_delimit, frameLt_decode hy, ec]
  rw [all2_decode (Q := fun r b => decide (cellCode rows r c = boolCode b)) hR hb ?_,
    parityRaw_eq hb]
  intro rp bp rv bv hr hbv
  rw [cellRaw, firstFrame_delimit, afterFrame_delimit, decodeNat_cell hrows,
    decodeNat_eq_of_decode hr, ec, bool_eq_of_decode hbv, decodeNat_bool]

private theorem scan_natStep (l : Option Bool) (p : List Bool) :
    scan natStep natFinish l p = p ++ natFinish (p.getLast?.or l) := by
  induction p generalizing l with
  | nil => simp [scan]
  | cons b p ih =>
    simp only [scan, natStep, ih, List.cons_append, List.getLast?_cons]
    cases p.getLast? <;> rfl

private theorem natCodes_eq {Ip : List Bool} {I : List ℕ} (h : bitDecode Ip = some I) :
    natCodes Ip = (I.map fun j => delimit (encodeNat j)).flatten := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  rw [natCodes, FrameMap.frameMap_frames]
  congr 1
  clear h
  induction hf with
  | nil => rfl
  | cons hp _ ih =>
    simp only [List.map_cons, ih, List.cons.injEq, and_true]
    rw [scan_natStep, ← decodeNat_eq_of_decode hp,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    cases hl : List.getLast? _ with
    | none => simp [natFinish, Cslib.Complexity.FramedCNF.normalizeNat, hl]
    | some b => cases b <;> simp [natFinish, Cslib.Complexity.FramedCNF.normalizeNat, hl]

-- Once the frame is over, the scan reads the rest of the input without output.
private theorem scan_vertStep_done (s : Bool × Option Bool) :
    ∀ rest, scan vertStep vertFinish (true, s) rest = vertFinish (true, s)
  | [] => rfl
  | _ :: rest => by simpa [scan, vertStep] using scan_vertStep_done s rest

-- On a complete frame, the scan copies its payload and remembers its last bit.
private theorem scan_vertStep_frame (q rest : List Bool) (l : Option Bool) :
    scan vertStep vertFinish (false, false, l) (delimit q ++ rest) =
      q ++ scan vertStep vertFinish (true, false, q.getLast?.or l) rest := by
  induction q generalizing l with
  | nil => simp [delimit, scan, vertStep]
  | cons e q ih =>
    simp only [delimit, List.cons_append, scan, vertStep, List.nil_append, ih]
    cases q with
    | nil => simp
    | cons b bs =>
      cases hz : (b :: bs).getLast? with
      | none => simp at hz
      | some z => simp [List.getLast?_cons_cons, hz]

-- The scan sends a raw entry to the canonical binary code of its column.
private theorem scan_vertStep_entry {p : List Bool} {d : ℕ × List Bool}
    (h : bitDecode p = some d) :
    scan vertStep vertFinish (false, false, none) p = encodeNat d.1 := by
  obtain ⟨q, rest, rfl, hq, -⟩ := decoded_pair_parts h
  have hv : decodeNat q = d.1 := Option.some.inj hq
  rw [scan_vertStep_frame, scan_vertStep_done, ← hv,
    ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
  cases hl : q.getLast? with
  | none => simp [vertFinish, Cslib.Complexity.FramedCNF.normalizeNat, hl]
  | some b => cases b <;> simp [vertFinish, Cslib.Complexity.FramedCNF.normalizeNat, hl]

private theorem colCodes_eq {Bp : List Bool} {B : List (ℕ × List Bool)}
    (h : bitDecode Bp = some B) :
    colCodes Bp = (B.map fun d => delimit (encodeNat d.1)).flatten := by
  obtain ⟨ps, rfl, hf⟩ := list_parts h
  rw [colCodes, FrameMap.frameMap_frames]
  congr 1
  clear h
  induction hf with
  | nil => rfl
  | cons hd _ ih => simp [scan_vertStep_entry hd, ih]

-- On the frames of the canonical codes of a list of naturals, the multiplicity check with bound
-- two says that the list has no repeated entry.
private theorem countCheck_codes (vs : List ℕ) :
    FrameCount.countCheck false (vs.map fun v => delimit (encodeNat v)).flatten [true, true] =
      decide vs.Nodup := by
  have hm : (vs.map fun v => delimit (encodeNat v)) = (vs.map encodeNat).map delimit := by
    simp [List.map_map, Function.comp_def]
  have hinj : Function.Injective encodeNat := Function.LeftInverse.injective decode_encodeNat
  rw [hm, FrameCount.countCheck, undelimitBlocks_flatten_delimit]
  simp only [List.all_map, Function.comp_def, List.count_map_of_injective _ _ hinj]
  rw [Bool.eq_iff_iff, List.all_eq_true, decide_eq_true_iff, List.nodup_iff_count_le_one]
  have hb (a : ℕ) : (decide ([true, true].length ≤ vs.count a) == false) = true ↔
      vs.count a ≤ 1 := by
    simp only [List.length_cons, List.length_nil, beq_false, Bool.not_eq_true',
      decide_eq_false_iff_not, not_le]
    omega
  constructor
  · intro h a
    by_cases ha : a ∈ vs
    · exact (hb a).mp (h a ha)
    · rw [List.count_eq_zero_of_not_mem ha]
      omega
  · intro h a _
    exact (hb a).mpr (h a)

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : DecodingOfLinearCodesInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨rows, y, K⟩ := i
  obtain ⟨R, B⟩ := c
  obtain ⟨hrows, hyK⟩ := decode_pair_fields hx
  obtain ⟨hy, hK⟩ := decode_pair_fields hyK
  obtain ⟨hR, hB⟩ := decode_pair_fields hw
  have eK := decodeNat_eq_of_decode hK
  have hrow : allF rowRaw (firstFrame (afterFrame x)) (firstFrame x) =
      rows.all fun row => decide (row.length = y.length) := by
    refine allF_decode hrows fun p row hp => ?_
    rw [rowRaw, all2_decode (Q := fun _ _ => true) hp hy fun _ _ _ _ _ _ => rfl]
    simp
  have hfalse : allF falseRaw [] (firstFrame (afterFrame x)) = y.all fun b => !b := by
    refine allF_decode hy fun p b hp => ?_
    rw [falseRaw, bool_eq_of_decode hp]
    cases b <;> rfl
  have hlt :
      allF ltRaw (firstFrame x) (firstFrame w) = R.all fun r => decide (r < rows.length) := by
    refine allF_decode hR fun p r hp => ?_
    rw [ltRaw, frameLt_decode hrows, decodeNat_eq_of_decode hp]
  have hcols : all2 (fun _ _ _ => true) [] (firstFrame (afterFrame x)) (afterFrame w) =
      decide (y.length = B.length) := by
    rw [all2_decode (Q := fun _ _ => true) hy hB fun _ _ _ _ _ _ => rfl]
    simp
  have hent : allF entryRaw (delimit (firstFrame x) ++ (delimit (firstFrame (afterFrame x)) ++
      firstFrame w)) (afterFrame w) = B.all (entryOk rows R y.length) :=
    allF_decode hB fun d dd hd => entryRaw_eq hrows hy hR hd
  simp only [checkRaw, check, hrow, isEmpty_eq_decide, eK, hfalse, hlt, natCodes_eq hR,
    countCheck_codes, frameCountEq_decode hR, hcols, colCodes_eq hB, hent]
  rw [← countCheck_codes (B.map Prod.fst), List.map_map]
  rfl

private theorem verify_of_decode {x w : List Bool} {i : DecodingOfLinearCodesInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    verify (x, w) = check i c := by
  simp [verify, hx, hw, checkRaw_eq hx hw]

private theorem verify_of_decode_none_left {x : List Bool}
    (hx : bitDecode (α := DecodingOfLinearCodesInstance) x = none) (w : List Bool) :
    verify (x, w) = false := by
  simp [verify, hx]

private theorem verify_of_decode_none_right {w : List Bool}
    (hw : bitDecode (α := Certificate) w = none) (x : List Bool) : verify (x, w) = false := by
  simp [verify, hw]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hnil := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hT : IsPolyTime fun _ : List Bool => true := by
    simpa [Function.comp_def] using hnil.comp polyIsEmpty
  have hRow : IsPolyTime fun s => rowRaw (firstFrame s) (afterFrame s) :=
    polyAll2 (P := fun _ _ _ => true) hT hnil hA hF
  have hFalse : IsPolyTime fun s => falseRaw (firstFrame s) (afterFrame s) :=
    polyNatEq hA (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [false, true])
  have hLt : IsPolyTime fun s => ltRaw (firstFrame s) (afterFrame s) := polyFrameLt hA hF
  have hCell : IsPolyTime fun s =>
      cellRaw (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s)) :=
    polyNatEq (polyFrameAt (hF.comp hA) (polyFrameAt (hA.comp hF) (hF.comp hF))) (hA.comp hA)
  have hPar : IsPolyTime parityRaw := polyScan _ _ _
  have hEntry : IsPolyTime fun s => entryRaw (firstFrame s) (afterFrame s) :=
    combine Bool.and (combine Bool.and (polyFrameLt (hA.comp hF) ((hF.comp hA).comp hF))
      (polyAll2 hCell (polyPack (hF.comp hF) (hA.comp hF)) ((hF.comp hA).comp hA) (hA.comp hA)))
      (((hA.comp hA).comp hPar).comp polyIsEmpty)
  have hRows := hX.comp hF
  have hy := (hX.comp hA).comp hF
  have hK := (hX.comp hA).comp hA
  have hR := hW.comp hF
  have hB := hW.comp hA
  have hc2 := MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst [true, true]
  have hdR : IsPolyTime fun s =>
      FrameCount.countCheck false (natCodes (firstFrame (W s))) [true, true] :=
    (polyPair (hR.comp (FrameMap.polyFrameMap _ _ _)) hc2).comp
      (FrameCount.isPolyTime_countCheck false)
  have hdB : IsPolyTime fun s =>
      FrameCount.countCheck false (colCodes (afterFrame (W s))) [true, true] :=
    (polyPair (hB.comp (FrameMap.polyFrameMap _ _ _)) hc2).comp
      (FrameCount.isPolyTime_countCheck false)
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and (polyAllF hRow hy hRows)
      (polyNotB (hK.comp polyIsEmpty))) (polyAllF hFalse hnil hy)) (polyAllF hLt hRows hR)) hdR)
    (polyFrameCountEq hK hR)) (polyAll2 (P := fun _ _ _ => true) hT hnil hy hB)) hdB)
    (polyAllF hEntry (polyPack hRows (polyPack hy hR)) hB)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable DecodingOfLinearCodesInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      (polyDecodable_prod (polyDecodable_list polyDecodable_bool) polyDecodable_nat)
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat
        (polyDecodable_list polyDecodable_bool)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify]

/-! ### Membership in NP -/

/-- **EXACT-WEIGHT CODEWORD belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem exactWeightCodeword_mem_NP :
    exactWeightCodewordDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := DecodingOfLinearCodesInstance) x with
  | none =>
    simp [exactWeightCodewordDec, hx, verify_of_decode_none_left hx]
  | some i =>
    simp only [exactWeightCodewordDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨c, hc, h₁, h₂, h₃, h₄⟩ := check_complete hw hf
      refine ⟨bitEncode c, ?_, ?_⟩
      · simpa using length_certificate_le hx h₁ h₂ h₃ h₄
      · rw [verify_of_decode hx (bitDecode_bitEncode _)]
        exact hc
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := Certificate) w with
      | none => simp [verify_of_decode_none_right hw] at hv
      | some c =>
        rw [verify_of_decode hx hw] at hv
        exact check_sound hv

end MetaMathlibExt.Complexity.NPComplete.ExactWeightCodeword
