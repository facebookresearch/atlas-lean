/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.DecodingOfLinearCodesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolyTimeKit.Basic
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# DECODING OF LINEAR CODES belongs to NP

A certificate is a triple `(S, J, B)`: a list `S` of row indices, a list `J` of column indices, and
for each column index `j` the list of the entries in column `j` of the rows listed in `S`. The
check `check i (S, J, B)` asks that the instance is well formed, that `S` has at most `K` entries,
that `J` has `m` entries, all below `m`, and that for each column index `j` with list `bs`, `bs`
lists the entries `a_{s j}` for `s` in `S`, in order, and the exclusive or of `bs` is `y_j`. The
verifier also asks that the entries of `J` are distinct, so that `J` lists every
column. The vector `x` whose entry `r` is the number of occurrences of `r` in `S`, read in
`ZMod 2`, then has at most `K` nonzero entries and satisfies `x ᵥ* A = y`.

* `check_sound`, `check_complete`: a passing certificate with distinct column indices gives a
  well-formed feasible instance, and a well-formed instance with a vector `x` of at most `K`
  nonzero entries and `x ᵥ* A = y` passes the certificate built from `x` (`certificateOf`), which
  has at most `16 (|w| + 1)²` bits on an encoding `w` of the instance (`length_certificateOf_le`).
* `checkPoly`: polynomial-time list operations check the entries and column indices.
  Comparing `J` with its deduplication tests distinctness on the decoded numbers.
* `decodingOfLinearCodes_mem_NP`: DECODING OF LINEAR CODES belongs to NP.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes

open Matrix
open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolyTimeKit
open DecodedInputTests (mem_NP_of_checks)
open Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The check on decoded instances -/

/-- The certificate `(S, J, B)`: a list `S` of row indices, a list `J` of column indices, and a list
`B` of lists of bits. -/
private abbrev Certificate := List ℕ × List ℕ × List (List Bool)

/-- The exclusive or of a list of bits. -/
private def parity (bs : List Bool) : Bool := bs.foldr xor false

/-- Row `s` of the rows `rows` has an entry in column `j`, and that entry is `b`. -/
private def entryOk (rows : List (List Bool)) (j s : ℕ) (b : Bool) : Bool :=
  decide (s < rows.length) && decide (j < (rows.getD s []).length) &&
    (b == (rows.getD s []).getD j false)

/-- The list `bs` for the column index `j`: `j < |y|`; `S` and `bs` have the same length; for each
position `k`, row `S[k]` of `rows` has an entry in column `j`, equal to `bs[k]`; and the exclusive
or of `bs` is entry `j` of `y`. -/
private def columnOk (rows : List (List Bool)) (y : List Bool) (S : List ℕ) (j : ℕ)
    (bs : List Bool) : Bool :=
  decide (j < y.length) &&
    (decide (S.length = bs.length) && (S.zip bs).all fun p => entryOk rows j p.1 p.2) &&
    (parity bs == y.getD j false)

/-- The check of a certificate `(S, J, B)` against a decoded instance `(rows, y, K)`: every row has
`|y|` entries, `0 < K`, `|S| ≤ K`, `|J| = |y|`, and `J` and `B` have equally many entries, the
list of `B` at each position passing `columnOk` for the index of `J` at that position. -/
private def check (i : DecodingOfLinearCodesInstance) (c : Certificate) : Bool :=
  i.1.all (fun row => decide (row.length = i.2.1.length)) && decide (0 < i.2.2) &&
    decide (c.1.length ≤ i.2.2) && decide (c.2.1.length = i.2.1.length) &&
    (decide (c.2.1.length = c.2.2.length) &&
      (c.2.1.zip c.2.2).all fun p => columnOk i.1 i.2.1 c.1 p.1 p.2)

/-! ### Soundness -/

/-- The vector whose entry `r` is the number of occurrences of `r` in `S`, read in `ZMod 2`. -/
private def maskOf (n : ℕ) (S : List ℕ) : Fin n → ZMod 2 := fun r => (S.count r.val : ZMod 2)

private theorem parity_eq (bs : List Bool) :
    (if parity bs then 1 else 0 : ZMod 2) =
      (bs.map fun b => if b then (1 : ZMod 2) else 0).sum := by
  induction bs with
  | nil => simp [parity]
  | cons b bs ih =>
    have key : ∀ a c : Bool, (if (a ^^ c) = true then (1 : ZMod 2) else 0) =
        (if a = true then 1 else 0) + (if c = true then 1 else 0) := by decide
    rw [show parity (b :: bs) = (b ^^ parity bs) from rfl, List.map_cons, List.sum_cons, ← ih,
      key]

private theorem parity_map (S : List ℕ) (g : ℕ → Bool) :
    (if parity (S.map g) then 1 else 0 : ZMod 2) =
      (S.map fun s => if g s then (1 : ZMod 2) else 0).sum := by
  rw [parity_eq, List.map_map]
  rfl

/-- Entry `c` of `x ᵥ* A`, for `x` the vector `maskOf` of `S`, is the sum over the entries `s` of
`S` of `1` when row `s` has the entry `true` in column `c`, and `0` otherwise. -/
private theorem maskOf_vecMul (i : DecodingOfLinearCodesInstance) (S : List ℕ)
    (c : Fin i.2.1.length) :
    (maskOf i.1.length S ᵥ* coeffMatrix i) c =
      (S.map fun s => if (i.1.getD s []).getD c false then (1 : ZMod 2) else 0).sum := by
  induction S with
  | nil =>
    have h0 : maskOf i.1.length [] = 0 := by
      funext r
      simp [maskOf]
    simp [h0]
  | cons s S ih =>
    have hm : maskOf i.1.length (s :: S) =
        maskOf i.1.length S + fun r : Fin i.1.length => if (r : ℕ) = s then 1 else 0 := by
      funext r
      simp only [maskOf, List.count_cons, Pi.add_apply]
      by_cases h : (r : ℕ) = s
      · simp [h]
      · simp [h, Ne.symm h]
    rw [hm, add_vecMul, Pi.add_apply, ih, List.map_cons, List.sum_cons, add_comm]
    congr 1
    simp only [vecMul, dotProduct, ite_mul, one_mul, zero_mul, coeffMatrix]
    by_cases hs : s < i.1.length
    · rw [Finset.sum_eq_single ⟨s, hs⟩]
      · simp
      · intro r _ hr
        simp [show (r : ℕ) ≠ s from fun h => hr (Fin.ext h)]
      · simp
    · rw [Finset.sum_eq_zero]
      · simp [List.getElem?_eq_none (not_lt.mp hs)]
      · intro r _
        have : (r : ℕ) ≠ s := by
          have := r.isLt
          omega
        simp [this]

private theorem hammingNorm_maskOf_le (n : ℕ) (S : List ℕ) :
    hammingNorm (maskOf n S) ≤ S.length := by
  refine le_trans ?_ (List.toFinset_card_le S)
  unfold hammingNorm
  refine Finset.card_le_card_of_injOn (fun r => (r : ℕ)) ?_ ?_
  · intro r hr
    have hr' : maskOf n S r ≠ 0 := by simpa using hr
    have hS : (r : ℕ) ∈ S := by
      by_contra h
      exact hr' (by simp [maskOf, List.count_eq_zero_of_not_mem h])
    simpa using hS
  · intro a _ b _ h
    exact Fin.ext h

private theorem mem_of_nodup {J : List ℕ} {m : ℕ} (hn : J.Nodup) (hl : J.length = m)
    (hlt : ∀ j ∈ J, j < m) {c : ℕ} (hc : c < m) : c ∈ J := by
  have hsub : J.toFinset ⊆ Finset.range m := fun j hj =>
    Finset.mem_range.mpr (hlt j (List.mem_toFinset.mp hj))
  have hcard : (Finset.range m).card ≤ J.toFinset.card := by
    rw [Finset.card_range, List.toFinset_card_of_nodup hn, hl]
  rw [← List.mem_toFinset, Finset.eq_of_subset_of_card_le hsub hcard]
  exact Finset.mem_range.mpr hc

/-- **Soundness.** A passing certificate whose column indices are distinct gives a well-formed
instance with a solution `x` of at most `K` nonzero entries. -/
private theorem check_sound {i : DecodingOfLinearCodesInstance} {c : Certificate}
    (h : check i c = true) (hJ : c.2.1.Nodup) :
    WellFormed i ∧ DecodingOfLinearCodesFeasible i := by
  obtain ⟨rows, y, K⟩ := i
  obtain ⟨S, J, B⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hrows, hK⟩, hSK⟩, hJm⟩, hJB, hcols⟩ := h
  have hcol : ∀ j ∈ J, ∃ bs, columnOk rows y S j bs = true := fun j hj => by
    rw [← List.map_fst_zip hJB.le, List.mem_map] at hj
    obtain ⟨⟨j, bs⟩, hbs, rfl⟩ := hj
    exact ⟨bs, hcols _ hbs⟩
  refine ⟨⟨hrows, hK⟩, maskOf rows.length S, (hammingNorm_maskOf_le _ _).trans hSK, ?_⟩
  funext col
  have hJlt : ∀ j ∈ J, j < y.length := fun j hj => by
    obtain ⟨bs, hok⟩ := hcol j hj
    simp only [columnOk, Bool.and_eq_true, decide_eq_true_eq] at hok
    exact hok.1.1
  obtain ⟨bs, hok⟩ := hcol col (mem_of_nodup hJ hJm hJlt col.isLt)
  simp only [columnOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq] at hok
  obtain ⟨⟨-, hl, he⟩, hp⟩ := hok
  have hbs : List.Forall₂ (fun s b => (rows.getD s []).getD col false = b) S bs := by
    refine List.forall₂_iff_zip.mpr ⟨hl, fun hp => ?_⟩
    have := he _ hp
    simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
    exact this.2.symm
  rw [← List.forall₂_map_left_iff (R := (· = ·)), List.forall₂_eq_eq_eq] at hbs
  refine (maskOf_vecMul (rows, y, K) S col).trans ?_
  simp only [target]
  rw [← hp, ← hbs, parity_map]

/-! ### Completeness -/

/-- The indices `r` with `x_r ≠ 0`, in increasing order. -/
private def supportOf {n : ℕ} (x : Fin n → ZMod 2) : List ℕ :=
  ((Finset.univ.filter fun r => x r ≠ 0).sort (· ≤ ·)).map Fin.val

/-- The certificate built from a vector `x`: the indices `r` with `x_r ≠ 0`, in increasing order,
the column indices `0, …, |y| - 1`, and for each column index `j` the list of the entries in column
`j` of the rows with those indices, an entry that does not exist read as `false`. -/
private def certificateOf (i : DecodingOfLinearCodesInstance) (x : Fin i.1.length → ZMod 2) :
    Certificate :=
  (supportOf x, List.range i.2.1.length,
    (List.range i.2.1.length).map fun j => (supportOf x).map fun s => (i.1.getD s []).getD j false)

private theorem length_supportOf {n : ℕ} (x : Fin n → ZMod 2) :
    (supportOf x).length = hammingNorm x := by
  rw [supportOf, List.length_map, Finset.length_sort, hammingNorm]

private theorem maskOf_supportOf {n : ℕ} (x : Fin n → ZMod 2) : maskOf n (supportOf x) = x := by
  funext r
  have hc : (supportOf x).count r.val = if x r ≠ 0 then 1 else 0 := by
    rw [supportOf, List.count_map_of_injective _ _ Fin.val_injective]
    split_ifs with h
    · exact List.count_eq_one_of_mem (Finset.sort_nodup _ _) (by simp [Finset.mem_sort, h])
    · exact List.count_eq_zero_of_not_mem (by simp [Finset.mem_sort, h])
  have key : ∀ a : ZMod 2, ((if a ≠ 0 then 1 else 0 : ℕ) : ZMod 2) = a := by decide
  simp only [maskOf, hc, key]

/-- **Completeness.** A well-formed instance with a solution `x` of at most `K` nonzero entries
passes the certificate built from `x`. -/
private theorem check_complete {i : DecodingOfLinearCodesInstance} (hw : WellFormed i)
    {x : Fin i.1.length → ZMod 2} (hx : hammingNorm x ≤ i.2.2)
    (hxA : x ᵥ* coeffMatrix i = target i) : check i (certificateOf i x) = true := by
  obtain ⟨rows, y, K⟩ := i
  obtain ⟨hrows, hK⟩ := hw
  dsimp only at hrows hK hx
  have hSlt : ∀ s ∈ supportOf x, s < rows.length := fun s hs => by
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hs
    exact r.isLt
  have hpar : ∀ j (hj : j < y.length),
      parity ((supportOf x).map fun s => (rows.getD s []).getD j false) = y.getD j false := by
    intro j hj
    have h1 := maskOf_vecMul (rows, y, K) (supportOf x) ⟨j, hj⟩
    rw [maskOf_supportOf, hxA] at h1
    have h3 : (if y.getD j false then 1 else 0 : ZMod 2) =
        if parity ((supportOf x).map fun s => (rows.getD s []).getD j false) then 1 else 0 := by
      rw [parity_map]
      exact h1
    have key : ∀ a b : Bool, ((if a = true then 1 else 0 : ZMod 2) = if b = true then 1 else 0) →
        a = b := by decide
    exact (key _ _ h3).symm
  simp only [certificateOf, check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨hrows, hK⟩, decide_eq_true ((length_supportOf x).trans_le hx)⟩,
    decide_eq_true List.length_range⟩, decide_eq_true (by simp), fun p hp => ?_⟩
  rw [← List.map_prod_left_eq_zip, List.mem_map] at hp
  obtain ⟨j, hj, rfl⟩ := hp
  rw [List.mem_range] at hj
  simp only [columnOk, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, beq_iff_eq,
    List.length_map]
  refine ⟨⟨hj, trivial, fun q hq => ?_⟩, hpar _ hj⟩
  rw [← List.map_prod_left_eq_zip, List.mem_map] at hq
  obtain ⟨s, hs, rfl⟩ := hq
  have hlt := hSlt _ hs
  have hrow : rows.getD s [] ∈ rows := by
    rw [List.getD_eq_getElem _ _ hlt]
    exact List.getElem_mem hlt
  simp only [entryOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨hlt, by rw [hrows _ hrow]; exact hj⟩, trivial⟩

/-! ### Polynomial time on decoded inputs -/

private theorem checkPoly : PolyRaw fun z : DecodingOfLinearCodesInstance × Certificate =>
    check z.1 z.2 && decide z.2.2.1.Nodup := by
  apply PolyRaw.and_comp
  · simp only [check, ← not_lt, decide_not]
    apply PolyRaw.and_comp (by fun_prop)
    apply PolyRaw.and_comp (by fun_prop)
    apply PolyRaw.all_comp
    · exact (PolyRaw.snd.snd_comp.fst_comp.pair PolyRaw.snd.snd_comp.snd_comp).comp PolyRaw.zip
    simp only [columnOk, Bool.beq_eq_decide_eq]
    apply PolyRaw.and_comp
    · apply PolyRaw.and_comp (by fun_prop)
      apply PolyRaw.and_comp (by fun_prop)
      apply PolyRaw.all_comp
      · exact (PolyRaw.fst.snd_comp.fst_comp.pair PolyRaw.snd.snd_comp).comp PolyRaw.zip
      · simp only [entryOk, Bool.beq_eq_decide_eq]
        fun_prop
    · apply PolyRaw.decide_eq
      · simp only [parity, List.foldr_eq_foldl]
        exact ((PolyRaw.const false).pair PolyRaw.snd.snd_comp).comp
          (PolyRaw.foldl (PolyRaw.boolOp xor PolyRaw.fst PolyRaw.snd) 1 (by simp))
      · fun_prop
  · simp only [← List.dedup_eq_self]
    fun_prop

/-! ### The certificate is short -/

/-- **The certificate is short.** The certificate built from a vector `x` is at most
`16 (|w| + 1)²` bits long on an encoding `w` of the instance. -/
private theorem length_certificateOf_le {w : List Bool} {i : DecodingOfLinearCodesInstance}
    (hw : bitDecode w = some i) (x : Fin i.1.length → ZMod 2) :
    (bitEncode (certificateOf i x)).length ≤ 16 * (w.length + 1) ^ 2 := by
  obtain ⟨rows, y, K⟩ := i
  have hn : rows.length ≤ w.length :=
    decoded_fst_list_length_le hw
  have hm : y.length ≤ w.length :=
    decoded_middle_list_length_le hw
  have hSlen : (supportOf x).length ≤ rows.length := by
    rw [length_supportOf]
    exact (Finset.card_filter_le _ _).trans (Finset.card_fin _).le
  have hSlt : ∀ s ∈ supportOf x, s < rows.length := fun s hs => by
    obtain ⟨r, -, rfl⟩ := List.mem_map.mp hs
    exact r.isLt
  have hS := bounded_nat_list_encode_length_le _ _ hSlen hSlt
  have hJ := bounded_nat_list_encode_length_le
    (List.range y.length) y.length (by simp) (by simp)
  have hB := length_bitEncode_list_le (m := 3 * rows.length)
    (l := (List.range y.length).map fun j =>
      (supportOf x).map fun s => (rows.getD s []).getD j false) (by
        intro bs hbs
        obtain ⟨j, -, rfl⟩ := List.mem_map.mp hbs
        rw [length_bitEncode_bits, List.length_map]
        exact Nat.mul_le_mul_left _ hSlen)
  simp only [length_bitEncode_prod, certificateOf, List.length_map, List.length_range] at hB ⊢
  have h1 : rows.length * (2 * rows.length + 1) ≤ w.length * (2 * w.length + 1) :=
    Nat.mul_le_mul hn (by omega)
  have h2 : y.length * (2 * y.length + 1) ≤ w.length * (2 * w.length + 1) :=
    Nat.mul_le_mul hm (by omega)
  have h3 : y.length * (2 * (3 * rows.length) + 1) ≤ w.length * (6 * w.length + 1) :=
    Nat.mul_le_mul hm (by omega)
  nlinarith

/-- **DECODING OF LINEAR CODES belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem decodingOfLinearCodes_mem_NP :
    decodingOfLinearCodesDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_checks (good := fun i => WellFormed i ∧ DecodingOfLinearCodesFeasible i)
    (check := fun i c => check i c = true ∧ c.2.1.Nodup) (fun _ h => h.comp Decodable.isSome)
    (fun _ h => h.comp Decodable.isSome) (Polynomial.C 16 * (Polynomial.X + 1) ^ 2)
    (fun w => ?_) ⟨_, polyDecodeThen checkPoly.isPolyTime false, fun h => by simp [h]⟩
    (fun _ _ h => check_sound h.1 h.2) ?_
  · cases hw : bitDecode (α := DecodingOfLinearCodesInstance) w <;>
      simp [decodingOfLinearCodesDec, hw]
  · rintro w i hw ⟨hf, v, hv, hvA⟩
    exact ⟨certificateOf i v, ⟨check_complete hf hv hvA, List.nodup_range⟩,
      by simpa using length_certificateOf_le hw v⟩

end MetaMathlibExt.Complexity.NPComplete.DecodingOfLinearCodes
