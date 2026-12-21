/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrixDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Tactic.Linarith

/-!
# CONSECUTIVE ONES SUBMATRIX belongs to NP

For a nonempty list of rows the certificate gives the row count, a permutation of the row
indices, a permutation `τ` of the `K` positions, a permutation `σ` of the `n` columns and a
matrix `B` with one row of `K` entries for each row of `A`. Column `j` of `B` is meant to be
column `σ j` of `A`. The verifier checks that `K ≤ n`, that entry `j` of each row of `B` is the
entry of the same row of `A` in column `σ j`, and, with the grid check of
`CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationMemNP`, that every row of `B`
has consecutive ones in the column order `τ`. The chosen columns, in order, are then
`σ (τ 0), …, σ (τ (K - 1))`. With no rows the binary width and `K` can be enormous, but the
empty certificate suffices: the verifier then only checks `K ≤ n`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrix

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open ConsecutiveBlockMinimization (ConsecutiveBlockMinimizationInstance WellFormed)
open ConsecutiveOnesMatrixAugmentation (order isOrder isOrder_iff polyOrder length_order
  all_order at_order filled grid grid_iff polyGrid shape_iff dimensions)

private abbrev Rows := List (List Bool)

/-! ### Rows of the submatrix -/

-- The context is `δ(U) δ(a) b`: entry `j` of the certificate row `b` is the entry of the input
-- row `a` in the column at position `j` of `U`.
private def same (s j : List Bool) : Bool :=
  (frameAt j (afterFrame (afterFrame s))).headD false ==
    (frameAt (frameAt j (firstFrame s)) (firstFrame (afterFrame s))).headD false

-- The context is `δ(A) δ(B) δ(P) U`: row `r` of `B` agrees with row `r` of `A` at every position
-- in `P`.
private def sameRow (s r : List Bool) : Bool :=
  let P := firstFrame (afterFrame (afterFrame s))
  let U := afterFrame (afterFrame (afterFrame s))
  allF same (delimit U ++ (delimit (frameAt r (firstFrame s)) ++
    frameAt r (firstFrame (afterFrame s)))) P

-- Every row of `B` agrees with `A` on the columns that `U` lists at the positions in `P`.
private def agree (A B R P U : List Bool) : Bool :=
  allF sameRow (delimit A ++ (delimit B ++ (delimit P ++ U))) R

private theorem head_frameAt {x : List Bool} {l : List Bool}
    (h : bitDecode (α := List Bool) x = some l) {j : ℕ} (hj : j < l.length) :
    (frameAt (encodeNat j) x).headD false = l[j] := by
  have hb := frameAt_decode h (j := encodeNat j) (by rwa [decode_encodeNat])
  simp only [decode_encodeNat] at hb
  rw [bool_eq_of_decode hb]
  rfl

private theorem agree_iff {n k : ℕ} {rows B : Rows} {A Bs : List Bool}
    (hA : bitDecode A = some rows) (hB : bitDecode Bs = some B)
    (hw : ∀ row ∈ rows, row.length = n) (hb : ∀ row ∈ B, row.length = k)
    (hl : B.length = rows.length) (hk : k ≤ n)
    (ρ : Equiv.Perm (Fin B.length)) (τ : Equiv.Perm (Fin k)) (σ : Equiv.Perm (Fin n)) :
    agree A Bs (order ρ) (order τ) (order σ) = true ↔
      ∀ (r : Fin B.length) (j : Fin k),
        (B.getD r []).getD j false = (rows.getD r []).getD (σ (Fin.castLE hk j)) false := by
  have hcell (r : Fin B.length) (j : Fin k) :
      same (delimit (order σ) ++ (delimit (frameAt (encodeNat r.val) A) ++
        frameAt (encodeNat r.val) Bs)) (encodeNat j.val) =
      ((B.getD r []).getD j false == (rows.getD r []).getD (σ (Fin.castLE hk j)) false) := by
    have hr : r.val < rows.length := hl ▸ r.isLt
    have hrow : bitDecode (α := List Bool) (frameAt (encodeNat r.val) A) = some rows[r.val] := by
      simpa [decode_encodeNat] using frameAt_decode hA (j := encodeNat r.val)
        (by simpa [decode_encodeNat] using hr)
    have hbrow : bitDecode (α := List Bool) (frameAt (encodeNat r.val) Bs) = some B[r.val] := by
      simpa [decode_encodeNat] using frameAt_decode hB (j := encodeNat r.val)
        (by simp [decode_encodeNat])
    have hat : frameAt (encodeNat j.val) (order σ) = encodeNat (σ (Fin.castLE hk j)).val :=
      at_order σ (Fin.castLE hk j)
    have hb' : j.val < B[r.val].length := by
      rw [hb _ (List.getElem_mem _)]
      exact j.isLt
    have hw' : (σ (Fin.castLE hk j)).val < rows[r.val].length := by
      rw [hw _ (List.getElem_mem _)]
      exact (σ _).isLt
    simp only [same, firstFrame_delimit, afterFrame_delimit, hat, head_frameAt hbrow hb',
      head_frameAt hrow hw', List.getD_eq_getElem _ _ hr, List.getD_eq_getElem _ _ r.isLt,
      List.getD_eq_getElem _ _ hb', List.getD_eq_getElem _ _ hw']
  simp only [agree, all_order, sameRow, firstFrame_delimit, afterFrame_delimit, hcell,
    beq_iff_eq]

private theorem polySame : IsPolyTime fun s => same (firstFrame s) (afterFrame s) := by
  have F := polyFirstFrame
  have T := polyAfterFrame
  exact combine (fun a b => a == b) (polyHead (polyFrameAt T ((F.comp T).comp T)))
    (polyHead (polyFrameAt (polyFrameAt T (F.comp F)) ((F.comp T).comp F)))

private theorem polyAgree {A B R P U : List Bool → List Bool} (hA : IsPolyTime A)
    (hB : IsPolyTime B) (hR : IsPolyTime R) (hP : IsPolyTime P) (hU : IsPolyTime U) :
    IsPolyTime fun s => agree (A s) (B s) (R s) (P s) (U s) := by
  have F := polyFirstFrame
  have T := polyAfterFrame
  have hr : IsPolyTime fun s => sameRow (firstFrame s) (afterFrame s) :=
    polyAllF polySame (polyPack (((F.comp T).comp T).comp T)
      (polyPack (polyFrameAt T (F.comp F)) (polyFrameAt T ((F.comp T).comp F))))
      (((F.comp T).comp T).comp F)
  exact polyAllF hr (polyPack hA (polyPack hB (polyPack hP hU))) hR

/-! ### The verifier on bit strings -/

-- N, A and K are the input fields. The certificate supplies the row count M, the row order R,
-- the position order P, the column order U and the rows B of the submatrix.
private def check (N A K M R P U B : List Bool) : Bool :=
  (allF frameCountEq N A && decide (decodeNat [] < decodeNat K)) &&
    !decide (decodeNat N < decodeNat K) &&
    (frameCountEq [] A || (frameCountEq M A && isOrder M R && isOrder K P && isOrder N U &&
      (bitDecode (α := Rows) B).isSome && frameCountEq M B && allF frameCountEq K B &&
      agree A B R P U && grid B R P []))

private def verify (q : List Bool × List Bool) : Bool :=
  let x := q.1
  let w := q.2
  let w₁ := afterFrame w
  let w₂ := afterFrame w₁
  let w₃ := afterFrame w₂
  (bitDecode (α := ConsecutiveBlockMinimizationInstance) x).isSome &&
    check (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
      (firstFrame w) (firstFrame w₁) (firstFrame w₂) (firstFrame w₃) (afterFrame w₃)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have F := polyFirstFrame
  have T := polyAfterFrame
  have X := F.comp hu
  have W := T.comp hu
  have W₃ := ((W.comp T).comp T).comp T
  have N := X.comp F
  have A := (X.comp T).comp F
  have K := (X.comp T).comp T
  have M := W.comp F
  have R := (W.comp T).comp F
  have P := ((W.comp T).comp T).comp F
  have U := W₃.comp F
  have B := W₃.comp T
  have hi : PolyDecodable ConsecutiveBlockMinimizationInstance :=
    polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
        polyDecodable_nat)
  have hr : PolyDecodable Rows := polyDecodable_list (polyDecodable_list polyDecodable_bool)
  have hshape := combine Bool.and (combine Bool.and
    (polyAllF (P := frameCountEq) (polyFrameCountEq F T) N A) (polyNatLt (polyConst []) K))
    (polyNotB (polyNatLt N K))
  have horders := combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameCountEq M A) (polyOrder M R)) (polyOrder K P)) (polyOrder N U)
  have hrows := combine Bool.and (combine Bool.and (combine Bool.and horders (hr _ B))
    (polyFrameCountEq M B)) (polyAllF (P := frameCountEq) (polyFrameCountEq F T) K B)
  have hchecks := combine Bool.and (combine Bool.and hrows (polyAgree A B R P U))
    (polyGrid B R P (polyConst []))
  have h := combine Bool.and (hi _ X) (combine Bool.and hshape
    (combine Bool.or (polyFrameCountEq (polyConst []) A) hchecks))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, check]

private theorem decode_nil : bitDecode (α := List (ℕ × ℕ)) [] = some [] :=
  bitDecode_bitEncode ([] : List (ℕ × ℕ))

private theorem wellFormed_iff {i : ConsecutiveBlockMinimizationInstance} {N A K : List Bool}
    (hn : decodeNat N = i.1) (ha : bitDecode A = some i.2.1) (hk : decodeNat K = i.2.2) :
    (allF frameCountEq N A && decide (decodeNat [] < decodeNat K)) = true ↔ WellFormed i :=
  shape_iff hn ha hk

private theorem sound {i : ConsecutiveBlockMinimizationInstance} {N A K M R P U B : List Bool}
    (hn : decodeNat N = i.1) (ha : bitDecode A = some i.2.1) (hk : decodeNat K = i.2.2)
    (h : check N A K M R P U B = true) :
    WellFormed i ∧ ConsecutiveOnesSubmatrixFeasible i := by
  rw [check, Bool.and_eq_true, Bool.and_eq_true, wellFormed_iff hn ha hk, Bool.or_eq_true] at h
  obtain ⟨⟨hw, hkn⟩, h⟩ := h
  rw [Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hn, hk] at hkn
  refine ⟨hw, ?_⟩
  rcases h with h | h
  · rw [frameCountEq_decode ha, decide_eq_true_eq] at h
    have hzero : i.2.1.length = 0 := h
    refine ⟨Fin.castLE hkn, Fin.castLE_injective hkn, fun row hrow => ?_⟩
    simp [List.eq_nil_of_length_eq_zero hzero] at hrow
  simp only [Bool.and_eq_true, frameCountEq_decode ha, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm, hr⟩, hp⟩, hu⟩, hb⟩, hmb⟩, hlen⟩, hag⟩, hg⟩ := h
  obtain ⟨B', hB⟩ := Option.isSome_iff_exists.mp hb
  rw [frameCountEq_decode hB, decide_eq_true_eq] at hmb
  have hlenB : ∀ row ∈ B', row.length = i.2.2 := by
    rw [allF_decode hB (Q := fun row => decide (row.length = i.2.2))] at hlen
    · simpa using hlen
    · intro b row hb
      rw [frameCountEq_decode hb, hk]
  have hl : B'.length = i.2.1.length := hmb.trans hm.symm
  obtain ⟨ρ, rfl⟩ := (isOrder_iff hmb.symm).mp hr
  obtain ⟨τ, rfl⟩ := (isOrder_iff hk).mp hp
  obtain ⟨σ, rfl⟩ := (isOrder_iff hn).mp hu
  rw [agree_iff ha hB hw.1 hlenB hl hkn ρ τ σ] at hag
  rw [grid_iff (i := (i.2.2, B', 1)) ⟨hlenB, Nat.one_pos⟩ hB decode_nil ρ τ] at hg
  refine ⟨fun j => σ (Fin.castLE hkn (τ j)), fun a b hab => ?_, fun row hrow => ?_⟩
  · exact τ.injective (Fin.castLE_injective hkn (σ.injective hab))
  obtain ⟨r, rfl⟩ := List.get_of_mem hrow
  have hrB : r.val < B'.length := by rw [hl]; exact r.isLt
  have hcol (j : Fin i.2.2) :
      (i.2.1.get r).getD (σ (Fin.castLE hkn (τ j))) false =
        filled (i.2.2, B', 1) [] (Fin.cast hl.symm r) (τ j) := by
    have h := hag (Fin.cast hl.symm r) (τ j)
    simp only [Fin.val_cast, List.getD_eq_getElem _ _ r.isLt, List.getD_eq_getElem _ _ hrB] at h
    simp only [filled, ConsecutiveOnesMatrixAugmentation.entry, List.get_eq_getElem,
      Fin.val_cast, List.contains_nil, Bool.or_false, h]
  intro j₁ j₂ j₃ h₁₂ h₂₃ h₁ h₃
  dsimp only at h₁ h₃ ⊢
  rw [hcol] at h₁ h₃ ⊢
  exact hg _ j₁ j₂ j₃ h₁₂ h₂₃ h₁ h₃

/-! ### Short certificates -/

-- An injective map `Fin k → Fin n` is the start of a permutation of `Fin n`.
private theorem exists_perm {k n : ℕ} (hk : k ≤ n) {f : Fin k → Fin n}
    (hf : Function.Injective f) : ∃ σ : Equiv.Perm (Fin n), ∀ j, σ (Fin.castLE hk j) = f j := by
  classical
  let e : {x // x ∈ Set.range (Fin.castLE hk)} ≃ {x // x ∈ Set.range f} :=
    (Equiv.ofInjective _ (Fin.castLE_injective hk)).symm.trans (Equiv.ofInjective f hf)
  refine ⟨e.extendSubtype, fun j => ?_⟩
  rw [Equiv.extendSubtype_apply_of_mem e _ ⟨j, rfl⟩]
  have h := Equiv.ofInjective_symm_apply (Fin.castLE_injective hk) j
  simp only [e, Equiv.trans_apply, h, Equiv.ofInjective_apply]

-- The rows of `A` restricted to the columns `f 0, …, f (k - 1)`.
private def restrict {k n : ℕ} (rows : Rows) (f : Fin k → Fin n) : Rows :=
  rows.map fun row => List.ofFn fun j => row.getD (f j) false

private def pack (m : ℕ) {k n : ℕ} (σ : Equiv.Perm (Fin n)) (B : Rows) : List Bool :=
  delimit (encodeNat m) ++ (delimit (order (Equiv.refl (Fin m))) ++
    (delimit (order (Equiv.refl (Fin k))) ++ (delimit (order σ) ++ bitEncode B)))

private theorem length_restrict {k n : ℕ} (rows : Rows) (f : Fin k → Fin n) :
    (restrict rows f).length = rows.length :=
  List.length_map _

private theorem restrict_rows {k n : ℕ} {rows : Rows} {f : Fin k → Fin n} :
    ∀ row ∈ restrict rows f, row.length = k := by
  intro row hrow
  obtain ⟨a, -, rfl⟩ := List.mem_map.mp hrow
  exact List.length_ofFn

private theorem length_pack {i : ConsecutiveBlockMinimizationInstance} {x : List Bool}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hm : i.2.1.length ≠ 0) (hk : i.2.2 ≤ i.1)
    (σ : Equiv.Perm (Fin i.1)) (f : Fin i.2.2 → Fin i.1) :
    (pack (restrict i.2.1 f).length (k := i.2.2) σ (restrict i.2.1 f)).length ≤
      20 * (x.length + 1) ^ 2 := by
  obtain ⟨hr, hc, hrc⟩ := dimensions hx hw hm
  have hl := length_restrict i.2.1 f
  have ho {n : ℕ} (π : Equiv.Perm (Fin n)) (h : n ≤ x.length) :
      (order π).length ≤ x.length * (2 * x.length + 1) :=
    (length_order π).trans (Nat.mul_le_mul h (by omega))
  have h₁ := ho (Equiv.refl (Fin (restrict i.2.1 f).length)) (hl ▸ hr)
  have h₂ := ho (Equiv.refl (Fin i.2.2)) (hk.trans hc)
  have h₃ := ho σ hc
  have hB := MaximumLeafSpanningTree.length_encode_list_le (restrict i.2.1 f)
    (B := 3 * i.2.2) (by
      intro row hrow
      rw [length_bitEncode_bits, restrict_rows row hrow])
  rw [hl] at hB
  have hkm : i.2.1.length * i.2.2 ≤ x.length :=
    (Nat.mul_le_mul_left _ hk).trans hrc
  have h₄ : (restrict i.2.1 f).length.size ≤ x.length :=
    Nat.size_le.mpr ((hl ▸ hr).trans_lt Nat.lt_two_pow_self)
  simp only [pack, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  nlinarith

private theorem complete {i : ConsecutiveBlockMinimizationInstance} {x : List Bool}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hf : ConsecutiveOnesSubmatrixFeasible i) :
    ∃ w : List Bool, w.length ≤ 20 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨ha, hk⟩ := decode_pair_fields ht
  have hN : decodeNat (firstFrame x) = i.1 := Option.some.inj hn
  have hK : decodeNat (afterFrame (afterFrame x)) = i.2.2 := Option.some.inj hk
  have hshape := (wellFormed_iff (i := i) hN ha hK).mpr hw
  obtain ⟨f, hfi, hc⟩ := hf
  have hkn : i.2.2 ≤ i.1 := by simpa using Fintype.card_le_of_injective f hfi
  have hlt : (!decide (decodeNat (firstFrame x) < decodeNat (afterFrame (afterFrame x)))) =
      true := by
    rw [hN, hK]
    simpa using hkn
  by_cases hm : i.2.1.length = 0
  · refine ⟨[], Nat.zero_le _, ?_⟩
    simp only [verify, hx, Option.isSome_some, Bool.true_and, check, hshape, hlt,
      frameCountEq_decode ha]
    rw [Bool.or_eq_true, hm]
    exact Or.inl rfl
  obtain ⟨σ, hσ⟩ := exists_perm hkn hfi
  have hB := bitDecode_bitEncode (restrict i.2.1 f)
  have hlB := length_restrict i.2.1 f
  have hrowB : ∀ row ∈ restrict i.2.1 f, row.length = i.2.2 := restrict_rows
  refine ⟨pack (restrict i.2.1 f).length (k := i.2.2) σ (restrict i.2.1 f),
    length_pack hx hw hm hkn σ f, ?_⟩
  have hcount : allF frameCountEq (afterFrame (afterFrame x)) (bitEncode (restrict i.2.1 f)) =
      true := by
    rw [allF_decode hB (Q := fun row => decide (row.length = i.2.2))]
    · simpa using hrowB
    · intro b row hb
      rw [frameCountEq_decode hb, hK]
  simp only [verify, hx, Option.isSome_some, Bool.true_and, check, hshape, hlt, pack,
    firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, Bool.and_eq_true,
    frameCountEq_decode ha, frameCountEq_decode hB, decode_encodeNat, hB, hlB.symm,
    isOrder_iff (decode_encodeNat (restrict i.2.1 f).length), isOrder_iff hK, isOrder_iff hN,
    hcount, agree_iff ha hB hw.1 hrowB hlB hkn,
    grid_iff (i := (i.2.2, restrict i.2.1 f, 1)) ⟨hrowB, Nat.one_pos⟩ hB decode_nil,
    decide_true, exists_apply_eq_apply', true_and, and_true]
  right
  refine ⟨fun r j => ?_, fun r x y z hxy hyz h₁ h₃ => ?_⟩
  · have hr : r.val < i.2.1.length := hlB ▸ r.isLt
    rw [List.getD_eq_getElem _ _ r.isLt, List.getD_eq_getElem _ _ hr, hσ]
    simp only [restrict, List.getElem_map]
    rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
  · have hr : r.val < i.2.1.length := hlB ▸ r.isLt
    have key (j : Fin i.2.2) : filled (i.2.2, restrict i.2.1 f, 1) [] r ((Equiv.refl _) j) =
        i.2.1[r.val].getD (f j) false := by
      rw [Equiv.refl_apply]
      simp only [filled, ConsecutiveOnesMatrixAugmentation.entry, List.contains_nil,
        Bool.or_false]
      rw [List.get_eq_getElem]
      simp only [restrict, List.getElem_map]
      rw [List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]
    rw [key] at h₁ h₃ ⊢
    exact hc _ (List.getElem_mem hr) x y z hxy hyz h₁ h₃

/-- **CONSECUTIVE ONES SUBMATRIX belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem consecutiveOnesSubmatrix_mem_NP :
    consecutiveOnesSubmatrixDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := ConsecutiveBlockMinimizationInstance) x with
  | none => simp [consecutiveOnesSubmatrixDec, hx, verify]
  | some i =>
    simp only [consecutiveOnesSubmatrixDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      simpa using complete hx hw hf
    · rintro ⟨w, _, hv⟩
      obtain ⟨hn, ht⟩ := decode_pair_fields hx
      obtain ⟨ha, hk⟩ := decode_pair_fields ht
      simp only [verify, hx, Option.isSome_some, Bool.true_and] at hv
      exact sound (i := i) (Option.some.inj hn) ha (Option.some.inj hk) hv

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesSubmatrix
