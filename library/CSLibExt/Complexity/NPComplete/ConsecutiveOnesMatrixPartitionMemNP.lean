/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartitionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.ClosureCertificatesRaw
import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationMemNP
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Tactic.Linarith

/-!
# CONSECUTIVE ONES MATRIX PARTITION belongs to NP

For a nonempty list of rows the certificate gives the row count, a permutation of the row
indices, one permutation of the column indices for each group, and two lists of pairs of natural
numbers. A row belongs to the first group if its index is absent from the first coordinates of
all pairs in the first list. The verifier checks that no row index occurs in both lists. It uses
`CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationMemNP` to check that, after
setting the cells named by each list to one, every row has consecutive ones in that group's
column order. Thus each row is checked unmodified for its own group. For completeness, each
list fills all rows of the opposite group with ones, so they constrain no column order.
With no rows the binary width can be enormous, but the empty certificate suffices.
-/

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartition

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open ConsecutiveOnesMatrixAugmentation (order isOrder isOrder_iff polyOrder length_order filled
  grid grid_iff polyGrid)
open ClosureCertificatesRaw (fstEqRaw anyF_fstEqRaw_eq polyFstEqRaw)

private abbrev Instance := ConsecutiveOnesMatrixPartitionInstance
private abbrev Cells := List (ℕ × ℕ)

/-! ### Rows with listed cells -/

-- The same matrix as an instance of CONSECUTIVE ONES MATRIX AUGMENTATION, for its grid check.
private abbrev aug (i : Instance) :
    ConsecutiveOnesMatrixAugmentation.ConsecutiveOnesMatrixAugmentationInstance :=
  (i.1, i.2, 1)

private theorem aug_wellFormed {i : Instance} (hw : WellFormed i) :
    ConsecutiveOnesMatrixAugmentation.WellFormed (aug i) :=
  ⟨hw, Nat.one_pos⟩

private theorem filled_eq {i : Instance} {d : Cells} {r : Fin i.2.length}
    (h : ∀ q ∈ d, q.1 ≠ r.val) (c : Fin i.1) : filled (aug i) d r c = entry i r c := by
  have hn : (r.val, c.val) ∉ d := fun hm => h _ hm rfl
  simp [filled, ConsecutiveOnesMatrixAugmentation.entry, entry, hn]

-- For a frame `p` of the first list: no frame of the second list `E` starts with the same row.
private def apart (E p : List Bool) : Bool :=
  !anyF fstEqRaw (firstFrame p) E

private theorem apart_iff {D E : List Bool} {d e : Cells} (hD : bitDecode D = some d)
    (hE : bitDecode E = some e) : allF apart E D = true ↔ ∀ p ∈ d, ∀ q ∈ e, q.1 ≠ p.1 := by
  rw [allF_decode hD (Q := fun p => !e.any fun q => decide (q.1 = p.1))]
  · simp
  · rintro b ⟨p₁, p₂⟩ hb
    rw [apart, anyF_fstEqRaw_eq _ hE,
      (Option.some.inj (decode_pair_fields hb).1 : decodeNat (firstFrame b) = p₁)]

private theorem polyApart : IsPolyTime fun s => apart (firstFrame s) (afterFrame s) :=
  polyNotB (polyAnyF (P := fstEqRaw) (polyFstEqRaw polyFirstFrame polyAfterFrame)
    (polyAfterFrame.comp polyFirstFrame) polyFirstFrame)

/-! ### The verifier on bit strings -/

-- N and A are the input fields. The certificate supplies the row count M, the row order R,
-- the column orders U and V and the cell lists D and E.
private def check (N A M R U V D E : List Bool) : Bool :=
  allF frameCountEq N A &&
    (frameCountEq [] A || (frameCountEq M A && isOrder M R && isOrder N U && isOrder N V &&
      (bitDecode (α := Cells) D).isSome && (bitDecode (α := Cells) E).isSome &&
      allF apart E D && grid A R U D && grid A R V E))

private def verify (q : List Bool × List Bool) : Bool :=
  let x := q.1
  let w := q.2
  let w₁ := afterFrame w
  let w₂ := afterFrame w₁
  let w₃ := afterFrame w₂
  let w₄ := afterFrame w₃
  (bitDecode (α := Instance) x).isSome &&
    check (firstFrame x) (afterFrame x) (firstFrame w) (firstFrame w₁) (firstFrame w₂)
      (firstFrame w₃) (firstFrame w₄) (afterFrame w₄)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have F := polyFirstFrame
  have T := polyAfterFrame
  have X := F.comp hu
  have W := T.comp hu
  have W₄ := (((W.comp T).comp T).comp T).comp T
  have N := X.comp F
  have A := X.comp T
  have M := W.comp F
  have R := (W.comp T).comp F
  have U := ((W.comp T).comp T).comp F
  have V := (((W.comp T).comp T).comp T).comp F
  have D := W₄.comp F
  have E := W₄.comp T
  have hi : PolyDecodable Instance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_list (polyDecodable_list polyDecodable_bool))
  have hd : PolyDecodable Cells := polyDecodable_list
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have horders := combine Bool.and (combine Bool.and (combine Bool.and
    (polyFrameCountEq M A) (polyOrder M R)) (polyOrder N U)) (polyOrder N V)
  have hcells := combine Bool.and (combine Bool.and (combine Bool.and horders (hd _ D))
    (hd _ E)) (polyAllF polyApart E D)
  have hgrids := combine Bool.and (combine Bool.and hcells (polyGrid A R U D))
    (polyGrid A R V E)
  have h := combine Bool.and (hi _ X) (combine Bool.and
    (polyAllF (P := frameCountEq) (polyFrameCountEq F T) N A)
    (combine Bool.or (polyFrameCountEq (polyConst []) A) hgrids))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, check]

private theorem shape_iff {i : Instance} {N A : List Bool} (hn : decodeNat N = i.1)
    (ha : bitDecode A = some i.2) : allF frameCountEq N A = true ↔ WellFormed i := by
  rw [allF_decode ha (Q := fun row => decide (row.length = i.1))]
  · simp [WellFormed]
  · intro b row hb
    rw [frameCountEq_decode hb, hn]

private theorem sound {i : Instance} {N A M R U V D E : List Bool} (hn : decodeNat N = i.1)
    (ha : bitDecode A = some i.2) (h : check N A M R U V D E = true) :
    WellFormed i ∧ ConsecutiveOnesMatrixPartitionFeasible i := by
  rw [check, Bool.and_eq_true, shape_iff hn ha, Bool.or_eq_true] at h
  obtain ⟨hw, h⟩ := h
  refine ⟨hw, ?_⟩
  rcases h with h | h
  · rw [frameCountEq_decode ha, decide_eq_true_eq] at h
    have hzero : i.2.length = 0 := h
    refine ⟨fun _ => true, ⟨Equiv.refl _, fun r => ?_⟩, ⟨Equiv.refl _, fun r => ?_⟩⟩ <;>
    · have := r.isLt
      omega
  simp only [Bool.and_eq_true, frameCountEq_decode ha, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hm, hr⟩, hu⟩, hv⟩, hd⟩, he⟩, hap⟩, hg₁⟩, hg₂⟩ := h
  obtain ⟨ρ, rfl⟩ := (isOrder_iff hm.symm).mp hr
  obtain ⟨σ, rfl⟩ := (isOrder_iff hn).mp hu
  obtain ⟨τ, rfl⟩ := (isOrder_iff hn).mp hv
  obtain ⟨d, hD⟩ := Option.isSome_iff_exists.mp hd
  obtain ⟨e, hE⟩ := Option.isSome_iff_exists.mp he
  rw [grid_iff (i := aug i) (aug_wellFormed hw) ha hD ρ σ] at hg₁
  rw [grid_iff (i := aug i) (aug_wellFormed hw) ha hE ρ τ] at hg₂
  have hsep := (apart_iff hD hE).mp hap
  refine ⟨fun r => !d.any fun p => decide (p.1 = r.val), ⟨σ, fun r x y z hxy hyz h₁ h₃ => ?_⟩,
    ⟨τ, fun r x y z hxy hyz h₁ h₃ => ?_⟩⟩
  · rw [Bool.and_eq_true] at h₁ h₃ ⊢
    have hfree : ∀ q ∈ d, q.1 ≠ r.val := by
      simpa using h₁.1
    have hy := hg₁ r x y z hxy hyz (by rw [filled_eq hfree]; exact h₁.2)
      (by rw [filled_eq hfree]; exact h₃.2)
    rw [filled_eq hfree] at hy
    exact ⟨h₁.1, hy⟩
  · rw [Bool.and_eq_true] at h₁ h₃ ⊢
    have hfree : ∀ q ∈ e, q.1 ≠ r.val := by
      obtain ⟨p, hp, hpr⟩ : ∃ p ∈ d, p.1 = r.val := by simpa using h₁.1
      intro q hq
      rw [← hpr]
      exact hsep p hp q hq
    have hy := hg₂ r x y z hxy hyz (by rw [filled_eq hfree]; exact h₁.2)
      (by rw [filled_eq hfree]; exact h₃.2)
    rw [filled_eq hfree] at hy
    exact ⟨h₁.1, hy⟩

/-! ### Short certificates -/

-- The cells of the rows that `g` sends to `b`.
private noncomputable def cells (i : Instance) (g : Fin i.2.length → Bool) (b : Bool) :
    Finset (Fin i.2.length × Fin i.1) :=
  Finset.univ.filter fun p => g p.1 = b

private noncomputable def cellList (i : Instance) (g : Fin i.2.length → Bool) (b : Bool) : Cells :=
  (cells i g b).toList.map fun p => (p.1.val, p.2.val)

private theorem mem_cellList {i : Instance} {g : Fin i.2.length → Bool} {b : Bool} {q : ℕ × ℕ} :
    q ∈ cellList i g b ↔ ∃ p : Fin i.2.length × Fin i.1, g p.1 = b ∧ (p.1.val, p.2.val) = q := by
  simp [cellList, cells]

private theorem filled_cellList {i : Instance} (g : Fin i.2.length → Bool) (b : Bool)
    (r : Fin i.2.length) (c : Fin i.1) :
    filled (aug i) (cellList i g b) r c = (entry i r c || decide (g r = b)) := by
  have hm : (r.val, c.val) ∈ cellList i g b ↔ g r = b := by
    rw [mem_cellList]
    constructor
    · rintro ⟨⟨r', c'⟩, hg, he⟩
      obtain ⟨h₁, -⟩ := Prod.mk.injEq _ _ _ _ ▸ he
      rwa [← Fin.ext h₁]
    · exact fun h => ⟨(r, c), h, rfl⟩
  rw [filled, Bool.eq_iff_iff, Bool.or_eq_true, Bool.or_eq_true, List.contains_iff_mem, hm,
    decide_eq_true_eq]
  rfl

private def pack (m : ℕ) {n : ℕ} (σ τ : Equiv.Perm (Fin n)) (d e : Cells) : List Bool :=
  delimit (encodeNat m) ++ (delimit (order (Equiv.refl (Fin m))) ++ (delimit (order σ) ++
    (delimit (order τ) ++ (delimit (bitEncode d) ++ bitEncode e))))

-- With at least one row, both dimensions and the number of cells are raw-input bounded.
private theorem dimensions {i : Instance} {x : List Bool} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hm : i.2.length ≠ 0) :
    i.2.length ≤ x.length ∧ i.1 ≤ x.length ∧ i.2.length * i.1 ≤ x.length := by
  obtain ⟨n, rows⟩ := i
  change ∀ row ∈ rows, row.length = n at hw
  dsimp only at hm ⊢
  obtain ⟨N, A, rfl, _, ha⟩ := decoded_pair_parts hx
  have hl := decoded_list_length_le ha
  have hs := sum_le_of_decode (List.length (α := Bool)) (fun _ _ h => decoded_list_length_le h) ha
  rw [List.map_congr_left hw, List.map_const', List.sum_replicate, smul_eq_mul] at hs
  have hn : n ≤ rows.length * n := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm)
  simp only [List.length_append, length_delimit]
  omega

private theorem length_cellList {i : Instance} {x : List Bool} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hm : i.2.length ≠ 0) (g : Fin i.2.length → Bool) (b : Bool) :
    (bitEncode (cellList i g b)).length ≤ x.length * (6 * x.length + 3) := by
  obtain ⟨hr, hc, hrc⟩ := dimensions hx hw hm
  have hsize {a : ℕ} (ha : a < x.length) : a.size ≤ x.length :=
    Nat.size_le.mpr (ha.trans Nat.lt_two_pow_self)
  have hl := MaximumLeafSpanningTree.length_encode_list_le (cellList i g b)
    (B := 3 * x.length + 1) (by
      intro q hq
      obtain ⟨⟨r, c⟩, -, rfl⟩ := mem_cellList.mp hq
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have := hsize (r.isLt.trans_le hr)
      have := hsize (c.isLt.trans_le hc)
      dsimp only
      omega)
  have hcard : (cellList i g b).length ≤ x.length := by
    rw [cellList, List.length_map, Finset.length_toList]
    exact ((cells i g b).card_le_univ.trans (by simp)).trans hrc
  exact hl.trans (Nat.mul_le_mul hcard (by omega))

private theorem length_pack {i : Instance} {x : List Bool} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hm : i.2.length ≠ 0) (g : Fin i.2.length → Bool)
    (σ τ : Equiv.Perm (Fin i.1)) :
    (pack i.2.length σ τ (cellList i g false) (cellList i g true)).length ≤
      40 * (x.length + 1) ^ 2 := by
  obtain ⟨hr, hc, -⟩ := dimensions hx hw hm
  have ho {n : ℕ} (π : Equiv.Perm (Fin n)) (h : n ≤ x.length) :
      (order π).length ≤ x.length * (2 * x.length + 1) :=
    (length_order π).trans (Nat.mul_le_mul h (by omega))
  have h₁ := ho (Equiv.refl _) hr
  have h₂ := ho σ hc
  have h₃ := ho τ hc
  have h₄ := length_cellList hx hw hm g false
  have h₅ := length_cellList hx hw hm g true
  have h₆ : i.2.length.size ≤ x.length := Nat.size_le.mpr (hr.trans_lt Nat.lt_two_pow_self)
  simp only [pack, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  nlinarith

private theorem complete {i : Instance} {x : List Bool} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : ConsecutiveOnesMatrixPartitionFeasible i) :
    ∃ w : List Bool, w.length ≤ 40 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨hn, ha⟩ := decode_pair_fields hx
  have hshape := (shape_iff (Option.some.inj hn) ha).mpr hw
  by_cases hm : i.2.length = 0
  · refine ⟨[], Nat.zero_le _, ?_⟩
    simp only [verify, hx, Option.isSome_some, Bool.true_and, check, hshape,
      frameCountEq_decode ha]
    rw [Bool.or_eq_true, hm]
    exact Or.inl rfl
  obtain ⟨g, ⟨σ, hσ⟩, ⟨τ, hτ⟩⟩ := hf
  refine ⟨pack i.2.length σ τ (cellList i g false) (cellList i g true),
    length_pack hx hw hm g σ τ, ?_⟩
  have hD := bitDecode_bitEncode (cellList i g false)
  have hE := bitDecode_bitEncode (cellList i g true)
  simp only [verify, hx, Option.isSome_some, Bool.true_and, check, hshape, pack,
    firstFrame_delimit, afterFrame_delimit, Bool.or_eq_true, Bool.and_eq_true,
    frameCountEq_decode ha, decode_encodeNat, decide_true, hD, hE,
    isOrder_iff (decode_encodeNat i.2.length), isOrder_iff (Option.some.inj hn),
    grid_iff (i := aug i) (aug_wellFormed hw) ha hD,
    grid_iff (i := aug i) (aug_wellFormed hw) ha hE,
    apart_iff hD hE, filled_cellList]
  refine Or.inr ⟨⟨⟨⟨⟨⟨⟨⟨_, rfl⟩, _, rfl⟩, _, rfl⟩, trivial⟩, trivial⟩, ?_⟩, ?_⟩, ?_⟩
  · intro p hp q hq he
    obtain ⟨⟨r, c⟩, hr, rfl⟩ := mem_cellList.mp hp
    obtain ⟨⟨r', c'⟩, hr', rfl⟩ := mem_cellList.mp hq
    have : r' = r := Fin.ext he
    subst this
    simp_all
  · intro r x y z hxy hyz h₁ h₃
    cases hg : g r
    · simp
    · simpa [hg] using hσ r x y z hxy hyz (by simpa [hg] using h₁) (by simpa [hg] using h₃)
  · intro r x y z hxy hyz h₁ h₃
    cases hg : g r
    · simpa [hg] using hτ r x y z hxy hyz (by simpa [hg] using h₁) (by simpa [hg] using h₃)
    · simp

/-- **CONSECUTIVE ONES MATRIX PARTITION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem consecutiveOnesMatrixPartition_mem_NP :
    consecutiveOnesMatrixPartitionDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [consecutiveOnesMatrixPartitionDec, hx, verify]
  | some i =>
    simp only [consecutiveOnesMatrixPartitionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      simpa using complete hx hw hf
    · rintro ⟨w, _, hv⟩
      obtain ⟨hn, ha⟩ := decode_pair_fields hx
      simp only [verify, hx, Option.isSome_some, Bool.true_and] at hv
      exact sound (Option.some.inj hn) ha hv

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixPartition
