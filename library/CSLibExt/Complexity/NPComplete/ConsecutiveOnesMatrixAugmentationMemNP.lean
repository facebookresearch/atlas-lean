/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentationDefs
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.MaximumLeafSpanningTreeMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.Karp.SubsetSumDigits
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameCount
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.Linarith

/-!
# CONSECUTIVE ONES MATRIX AUGMENTATION belongs to NP

For a nonempty list of rows the certificate gives the row count, a permutation of the row
indices, a permutation of the column indices and a list of cells to set to one. The two
permutations supply bounded loops over all indices. The column list also gives the column
at each position of the proposed ordering. The verifier checks every row and every triple
of positions in that ordering. Repeated or out-of-range changes cannot help: each actual
change needs a distinct list entry. With no rows the binary width can be enormous, but the
empty certificate suffices.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open Cslib.Complexity.PolynomialEncoding.StreamScan
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)

private abbrev Instance := ConsecutiveOnesMatrixAugmentationInstance
private abbrev Changes := List (ℕ × ℕ)

/-! ### Framed permutations -/

-- The values of a permutation of `Fin n`, in order, as a list of frames. Shared with other
-- consecutive-ones verifiers.
def order {n : ℕ} (σ : Equiv.Perm (Fin n)) : List Bool :=
  ((List.ofFn fun j => encodeNat (σ j).val).map delimit).flatten

-- Only the two index lists in the certificate have to be canonical. Otherwise the same
-- number could pass the multiplicity check in two different representations.
private def indexOk (N a : List Bool) : Bool :=
  decide (a.getLast? ≠ some false) && decide (decodeNat a < decodeNat N)

-- Whether `xs` is `order σ` for a permutation `σ` of `Fin (decodeNat N)` (`isOrder_iff`).
@[no_expose] def isOrder (N xs : List Bool) : Bool :=
  frameCountEq N xs && allF indexOk N xs && FrameCount.countCheck false xs [true, true]

theorem isOrder_iff {N xs : List Bool} {n : ℕ} (hn : decodeNat N = n) :
    isOrder N xs = true ↔ ∃ σ : Equiv.Perm (Fin n), xs = order σ := by
  constructor
  · intro h
    obtain ⟨bs, hb⟩ : ∃ bs, undelimitBlocks xs = some bs := by
      cases he : undelimitBlocks xs with
      | none => simp [isOrder, frameCountEq, he] at h
      | some bs => exact ⟨bs, rfl⟩
    simp only [isOrder, frameCountEq, allF, FrameCount.countCheck, hb, hn, indexOk,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.length_cons, List.length_nil,
      beq_iff_eq, decide_eq_false_iff_not, not_le] at h
    obtain ⟨⟨hl, hc⟩, hu⟩ := h
    clear hn
    subst n
    have hnd : bs.Nodup := by
      apply List.nodup_iff_count_eq_one.mpr
      intro a ha
      have := hu a ha
      have := List.count_pos_iff.mpr ha
      omega
    let f : Fin bs.length → Fin bs.length := fun j =>
      ⟨decodeNat (bs.get j), (hc _ (bs.get_mem j)).2⟩
    have he (j : Fin bs.length) : encodeNat (f j).val = bs.get j := by
      change encodeNat (decodeNat _) = _
      rw [← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
        Cslib.Complexity.FramedCNF.normalizeNat, ite_eq_right (hc _ (bs.get_mem j)).1]
    have hi : Function.Injective f := by
      intro j k hjk
      apply hnd.injective_get
      rw [← he j, ← he k, hjk]
    refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp hi), ?_⟩
    change xs = ((List.ofFn fun j => encodeNat (f j).val).map delimit).flatten
    simp only [he, List.ofFn_get, blocks_decode_sound hb]
  · rintro ⟨σ, rfl⟩
    let b := fun j => encodeNat (σ j).val
    have hnd : (List.ofFn b).Nodup := by
      apply List.nodup_ofFn.mpr
      intro j k h
      apply σ.injective
      apply Fin.ext
      simpa [b, decode_encodeNat] using congrArg decodeNat h
    change isOrder N ((List.ofFn b).map delimit).flatten = true
    simp only [isOrder, frameCountEq, allF, FrameCount.countCheck, undelimitBlocks_flatten_delimit,
      hn, List.length_ofFn, decide_true, Bool.true_and, Bool.and_eq_true, List.all_eq_true]
    constructor
    · rw [List.forall_mem_ofFn_iff]
      intro j
      simp [indexOk, b, Cslib.Complexity.Karp.EmitSS.encodeNat_getLast, decode_encodeNat, hn]
    · intro a ha
      rw [List.count_eq_one_of_mem hnd ha]
      rfl

-- A check on every frame of `order σ` is a check at every index of `Fin n`. Shared with other
-- consecutive-ones verifiers.
theorem all_order {n : ℕ} (σ : Equiv.Perm (Fin n))
    (P : List Bool → List Bool → Bool) (c : List Bool) :
    allF P c (order σ) = true ↔ ∀ j : Fin n, P c (encodeNat j.val) = true := by
  simp only [allF, order, undelimitBlocks_flatten_delimit, List.all_eq_true,
    List.forall_mem_ofFn_iff]
  constructor
  · intro h j
    simpa using h (σ.symm j)
  · exact fun h j => h (σ j)

-- The frame of `order σ` at index `j` is `σ j`. Shared with other consecutive-ones verifiers.
theorem at_order {n : ℕ} (σ : Equiv.Perm (Fin n)) (j : Fin n) :
    frameAt (encodeNat j.val) (order σ) = encodeNat (σ j).val := by
  rw [frameAt, order, undelimitBlocks_flatten_delimit]
  simp [decode_encodeNat, List.getD_eq_getElem?_getD]

theorem polyOrder {d xs : List Bool → List Bool} (hd : IsPolyTime d)
    (hxs : IsPolyTime xs) : IsPolyTime fun s => isOrder (d s) (xs s) := by
  have hlast (a : List Bool) (q : Option Bool) :
      scan (fun _ b => (some b, [])) (fun t => [decide (t ≠ some false)]) q a =
        [decide (a.getLast?.or q ≠ some false)] := by
    induction a generalizing q with
    | nil => rfl
    | cons b a ih => simp only [scan, ih, List.getLast?_cons, Option.or_some, Option.some_or,
        List.nil_append]
  have hcan : IsPolyTime fun s => decide ((afterFrame s).getLast? ≠ some false) := by
    simpa only [hlast, Function.comp_apply, Option.or_none, List.headD_cons] using
      polyHead (polyAfterFrame.comp
        (polyScan (fun _ b => (some b, [])) (fun t => [decide (t ≠ some false)]) none))
  have hi : IsPolyTime fun s => indexOk (firstFrame s) (afterFrame s) :=
    combine Bool.and hcan (polyNatLt polyAfterFrame polyFirstFrame)
  exact combine Bool.and (combine Bool.and (polyFrameCountEq hd hxs) (polyAllF hi hd hxs))
    ((polyPair hxs (polyConst [true, true])).comp (FrameCount.isPolyTime_countCheck false))

/-! ### Reading the augmented matrix -/

-- The matrix `A` with the cells listed in `d` set to one.
def filled (i : ConsecutiveOnesMatrixAugmentationInstance) (d : List (ℕ × ℕ))
    (r : Fin i.2.1.length) (c : Fin i.1) : Bool :=
  entry i r c || d.contains (r.val, c.val)

-- The context carries the column permutation, the original row, its index and the changes.
private def rowData (U row r D : List Bool) := delimit U ++ (delimit row ++ (delimit r ++ D))

private def cell (s j : List Bool) : Bool :=
  let c := frameAt j (firstFrame s)
  let rd := afterFrame (afterFrame s)
  (frameAt c (firstFrame (afterFrame s))).headD false ||
    anyF (fun k p => decide (decodeNat (firstFrame k) = decodeNat (firstFrame p)) &&
      decide (decodeNat (afterFrame k) = decodeNat (afterFrame p)))
      (delimit (firstFrame rd) ++ c) (afterFrame rd)

private def triple (s z : List Bool) : Bool :=
  let y := firstFrame s
  let x := firstFrame (afterFrame s)
  let t := afterFrame (afterFrame s)
  decide (decodeNat y < decodeNat x) || decide (decodeNat z < decodeNat y) ||
    !cell t x || !cell t z || cell t y

private def middle (s y : List Bool) : Bool :=
  allF triple (delimit y ++ s) (firstFrame (afterFrame s))

private def leftEnd (s x : List Bool) : Bool :=
  allF middle (delimit x ++ s) (firstFrame s)

private def rowCheck (s r : List Bool) : Bool :=
  let U := firstFrame (afterFrame s)
  allF leftEnd (rowData U (frameAt r (firstFrame s)) r (afterFrame (afterFrame s))) U

-- Every row of `filled` has consecutive ones in the column order `U` (`grid_iff`).
@[no_expose] def grid (A R U D : List Bool) : Bool :=
  allF rowCheck (delimit A ++ (delimit U ++ D)) R

private theorem cell_eq {i : Instance} {A D : List Bool} {d : Changes}
    (hw : WellFormed i) (hA : bitDecode A = some i.2.1) (hD : bitDecode D = some d)
    (σ : Equiv.Perm (Fin i.1)) (r : Fin i.2.1.length) (j : Fin i.1) :
    cell (rowData (order σ) (frameAt (encodeNat r.val) A) (encodeNat r.val) D)
      (encodeNat j.val) = filled i d r (σ j) := by
  have hr : bitDecode (frameAt (encodeNat r.val) A) = some (i.2.1.get r) := by
    simpa [decode_encodeNat] using frameAt_decode hA (j := encodeNat r.val)
      (by simp [decode_encodeNat])
  have hc : (σ j).val < (i.2.1.get r).length := by
    rw [hw.1 _ (List.get_mem _ _)]
    exact (σ j).isLt
  have hb := frameAt_decode hr (j := encodeNat (σ j).val) (by rwa [decode_encodeNat])
  simp only [decode_encodeNat] at hb
  simp only [cell, rowData, firstFrame_delimit, afterFrame_delimit, at_order,
    bool_eq_of_decode hb, List.headD_cons, filled, entry, List.getD_eq_getElem _ _ hc]
  congr 1
  rw [← List.any_beq', anyF_decode hD]
  rintro p ⟨a, b⟩ hp
  obtain ⟨ha, hb'⟩ := decode_pair_fields hp
  rw [Bool.eq_iff_iff]
  simp only [firstFrame_delimit, afterFrame_delimit, decode_encodeNat, Option.some.inj ha,
    Option.some.inj hb', Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Prod.mk.injEq]
  simp only [eq_comm]

theorem grid_iff {i : ConsecutiveOnesMatrixAugmentationInstance} {A D : List Bool}
    {d : List (ℕ × ℕ)} (hw : WellFormed i) (hA : bitDecode A = some i.2.1)
    (hD : bitDecode D = some d)
    (ρ : Equiv.Perm (Fin i.2.1.length)) (σ : Equiv.Perm (Fin i.1)) :
    grid A (order ρ) (order σ) D = true ↔
      ∀ (r : Fin i.2.1.length) (x y z : Fin i.1), x ≤ y → y ≤ z →
        filled i d r (σ x) = true → filled i d r (σ z) = true → filled i d r (σ y) = true := by
  have he := cell_eq hw hA hD σ
  unfold rowData at he
  simp only [grid, all_order, rowCheck, firstFrame_delimit, afterFrame_delimit, leftEnd,
    middle, triple, rowData, decode_encodeNat, he]
  simp [imp_iff_not_or, or_assoc]

private theorem polyCell {s j : List Bool → List Bool} (hs : IsPolyTime s) (hj : IsPolyTime j) :
    IsPolyTime fun x => cell (s x) (j x) := by
  have F := polyFirstFrame
  have T := polyAfterFrame
  have hc := polyFrameAt hj (hs.comp F)
  have hrd := (hs.comp T).comp T
  exact combine Bool.or (polyHead (polyFrameAt hc ((hs.comp T).comp F)))
    (polyAnyF (P := fun k p => decide (decodeNat (firstFrame k) = decodeNat (firstFrame p)) &&
        decide (decodeNat (afterFrame k) = decodeNat (afterFrame p)))
      (combine Bool.and (polyNatEq (F.comp F) (T.comp F)) (polyNatEq (F.comp T) (T.comp T)))
      (polyPack (hrd.comp F) hc) (hrd.comp T))

theorem polyGrid {A R U D : List Bool → List Bool} (hA : IsPolyTime A)
    (hR : IsPolyTime R) (hU : IsPolyTime U) (hD : IsPolyTime D) :
    IsPolyTime fun s => grid (A s) (R s) (U s) (D s) := by
  have F := polyFirstFrame
  have T := polyAfterFrame
  have hx := (F.comp T).comp F
  have hy := F.comp F
  have ht := (F.comp T).comp T
  have h₃ : IsPolyTime fun s => triple (firstFrame s) (afterFrame s) :=
    combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
      (polyNatLt hy hx) (polyNatLt T hy)) (polyNotB (polyCell ht hx)))
      (polyNotB (polyCell ht T))) (polyCell ht hy)
  have h₂ : IsPolyTime fun s => middle (firstFrame s) (afterFrame s) :=
    polyAllF h₃ (polyPack T F) hx
  have h₁ : IsPolyTime fun s => leftEnd (firstFrame s) (afterFrame s) :=
    polyAllF h₂ (polyPack T F) hy
  have hr : IsPolyTime fun s => rowCheck (firstFrame s) (afterFrame s) :=
    polyAllF h₁ (polyPack hx (polyPack (polyFrameAt T hy) (polyPack T ht))) hx
  exact polyAllF hr (polyPack hA (polyPack hU hD)) hR

/-! ### The verifier on bit strings -/

-- N, A and K are the input fields. The certificate supplies the row count M, the two
-- index lists R and U, and the changes D. Only the field values matter for soundness:
-- even an incomplete outer frame is harmless if its extracted fields pass these checks.
private def check (N A K M R U D : List Bool) : Bool :=
  (allF frameCountEq N A && decide (decodeNat [] < decodeNat K)) &&
    (frameCountEq [] A || (frameCountEq M A && isOrder M R && isOrder N U &&
      (bitDecode (α := Changes) D).isSome && !frameLt K D && grid A R U D))

private def verify (q : List Bool × List Bool) : Bool :=
  let x := q.1
  let w := q.2
  (bitDecode (α := Instance) x).isSome &&
    check (firstFrame x) (firstFrame (afterFrame x)) (afterFrame (afterFrame x))
      (firstFrame w) (firstFrame (afterFrame w)) (firstFrame (afterFrame (afterFrame w)))
      (afterFrame (afterFrame (afterFrame w)))

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have X := polyFirstFrame.comp hu
  have W := polyAfterFrame.comp hu
  have N := X.comp polyFirstFrame
  have A := (X.comp polyAfterFrame).comp polyFirstFrame
  have K := (X.comp polyAfterFrame).comp polyAfterFrame
  have M := W.comp polyFirstFrame
  have R := (W.comp polyAfterFrame).comp polyFirstFrame
  have U := ((W.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have D := ((W.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have hi : PolyDecodable Instance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      polyDecodable_nat)
  have hd : PolyDecodable Changes := polyDecodable_list
    (polyDecodable_prod polyDecodable_nat polyDecodable_nat)
  have hshape := combine Bool.and
    (polyAllF (P := frameCountEq) (polyFrameCountEq polyFirstFrame polyAfterFrame) N A)
    (polyNatLt (polyConst []) K)
  have horders := combine Bool.and (combine Bool.and (polyFrameCountEq M A) (polyOrder M R))
    (polyOrder N U)
  have hgrid := combine Bool.and (combine Bool.and (combine Bool.and horders (hd _ D))
    (polyNotB (polyFrameLt K D))) (polyGrid A R U D)
  have h := combine Bool.and (hi _ X) (combine Bool.and hshape
    (combine Bool.or (polyFrameCountEq (polyConst []) A) hgrid))
  refine polyFromRaw h fun ⟨x, w⟩ => ?_
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    unframeBits_encode, verify, check]

-- The input fields pass the shape test exactly for a well-formed instance. Shared with other
-- consecutive-ones verifiers.
theorem shape_iff {i : ConsecutiveOnesMatrixAugmentationInstance} {N A K : List Bool}
    (hn : decodeNat N = i.1) (ha : bitDecode A = some i.2.1) (hk : decodeNat K = i.2.2) :
    (allF frameCountEq N A && decide (decodeNat [] < decodeNat K)) = true ↔ WellFormed i := by
  have he : allF frameCountEq N A = i.2.1.all fun a => decide (a.length = i.1) := by
    rw [allF_decode ha]
    intro b a hb
    rw [frameCountEq_decode hb, hn]
  rw [he, hk, show decodeNat [] = 0 from rfl]
  simp [WellFormed]

private theorem sound {i : Instance} {N A K M R U D : List Bool} (hn : decodeNat N = i.1)
    (ha : bitDecode A = some i.2.1) (hk : decodeNat K = i.2.2)
    (h : check N A K M R U D = true) :
    WellFormed i ∧ ConsecutiveOnesMatrixAugmentationFeasible i := by
  rw [check, Bool.and_eq_true, shape_iff (i := i) hn ha hk, Bool.or_eq_true] at h
  obtain ⟨hw, h⟩ := h
  refine ⟨hw, ?_⟩
  rcases h with h | h
  · rw [frameCountEq_decode ha, decide_eq_true_eq] at h
    have hzero : i.2.1.length = 0 := h
    refine ⟨entry i, fun _ _ => id, ?_, Equiv.refl _, fun r => ?_⟩
    · simp
    · have := r.isLt
      omega
  simp only [Bool.and_eq_true, frameCountEq_decode ha, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨hm, hr⟩, hu⟩, hd⟩, hbudget⟩, hg⟩ := h
  obtain ⟨ρ, rfl⟩ := (isOrder_iff hm.symm).mp hr
  obtain ⟨σ, rfl⟩ := (isOrder_iff hn).mp hu
  obtain ⟨d, hD⟩ := Option.isSome_iff_exists.mp hd
  rw [frameLt_decode hD, hk, Bool.not_eq_true', decide_eq_false_iff_not, not_lt] at hbudget
  refine ⟨filled i d, fun r c hrc => by simp [filled, hrc], ?_, σ,
    (grid_iff hw ha hD ρ σ).mp hg⟩
  refine le_trans ?_ ((List.toFinset_card_le d).trans hbudget)
  apply Finset.card_le_card_of_injOn (fun p => (p.1.val, p.2.val))
  · intro p hp
    obtain ⟨_, h₁, h₂⟩ := Finset.mem_filter.mp hp
    simpa [filled, h₁] using h₂
  · intro p _ q _ he
    exact Prod.ext (Fin.ext (congrArg Prod.fst he)) (Fin.ext (congrArg Prod.snd he))

/-! ### Short certificates -/

private def pack {n : ℕ} (σ : Equiv.Perm (Fin n)) (d : Changes) (rows : ℕ) : List Bool :=
  delimit (encodeNat rows) ++ (delimit (order (Equiv.refl (Fin rows))) ++
    (delimit (order σ) ++ bitEncode d))

theorem length_order {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (order σ).length ≤ n * (2 * n + 1) := by
  have he : order σ = bitEncode (List.ofFn fun j => (σ j).val) := by
    change order σ = (((List.ofFn fun j => (σ j).val).map bitEncode).map delimit).flatten
    rw [List.map_ofFn]
    rfl
  rw [he]
  apply bounded_nat_list_encode_length_le _ n (by simp)
  rw [List.forall_mem_ofFn_iff]
  exact fun j => (σ j).isLt

-- With at least one row, both dimensions and the number of cells are raw-input bounded. Shared
-- with other consecutive-ones verifiers.
theorem dimensions {i : ConsecutiveOnesMatrixAugmentationInstance} {x : List Bool}
    (hx : bitDecode x = some i) (hw : WellFormed i) (hm : i.2.1.length ≠ 0) :
    i.2.1.length ≤ x.length ∧ i.1 ≤ x.length ∧ i.2.1.length * i.1 ≤ x.length := by
  obtain ⟨n, rows, k⟩ := i
  have hm' := decoded_middle_list_length_le hx
  obtain ⟨N, t, rfl, _, ht⟩ := decoded_pair_parts hx
  obtain ⟨A, K, rfl, ha, _⟩ := decoded_pair_parts ht
  have hs := sum_le_of_decode (List.length (α := Bool)) (fun _ _ h => decoded_list_length_le h) ha
  have he : rows.map List.length = rows.map (fun _ => n) := List.map_congr_left hw.1
  rw [he, List.map_const', List.sum_replicate, smul_eq_mul] at hs
  have hl : n ≤ rows.length * n := Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm)
  refine ⟨hm', ?_, ?_⟩ <;> simp only [List.length_append, length_delimit] <;> omega

private theorem length_pack {i : Instance} {x : List Bool} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hm : i.2.1.length ≠ 0) (σ : Equiv.Perm (Fin i.1))
    (s : Finset (Fin i.2.1.length × Fin i.1)) :
    (pack σ (s.toList.map fun p => (p.1.val, p.2.val)) i.2.1.length).length ≤
      20 * (x.length + 1) ^ 2 := by
  obtain ⟨hr, hc, hrc⟩ := dimensions hx hw hm
  have hsize {a : ℕ} (ha : a ≤ x.length) : a.size ≤ x.length :=
    Nat.size_le.mpr (ha.trans_lt Nat.lt_two_pow_self)
  have hd := MaximumLeafSpanningTree.length_encode_list_le
    (s.toList.map fun p => (p.1.val, p.2.val)) (B := 3 * x.length + 1) (by
      intro a ha
      obtain ⟨⟨r, c⟩, _, rfl⟩ := List.mem_map.mp ha
      rw [BinaryNatEncoding.bitEncode_pair_nat_length]
      have := hsize (r.isLt.le.trans hr)
      have := hsize (c.isLt.le.trans hc)
      dsimp only
      omega)
  rw [List.length_map, Finset.length_toList] at hd
  have hs : s.card ≤ x.length := (show s.card ≤ i.2.1.length * i.1 by
    simpa using s.card_le_univ).trans hrc
  have ho {n : ℕ} (τ : Equiv.Perm (Fin n)) (h : n ≤ x.length) :
      (order τ).length ≤ x.length * (2 * x.length + 1) :=
    (length_order τ).trans (Nat.mul_le_mul h (by omega))
  have h₁ := ho (Equiv.refl _) hr
  have h₂ := ho σ hc
  have h₃ := hd.trans (Nat.mul_le_mul_right _ hs)
  have h₄ := hsize hr
  simp only [pack, List.length_append, length_delimit, BinaryNatEncoding.length_encodeNat]
  nlinarith

private theorem complete {i : Instance} {x : List Bool} (hx : bitDecode x = some i)
    (hw : WellFormed i) (hf : ConsecutiveOnesMatrixAugmentationFeasible i) :
    ∃ w : List Bool, w.length ≤ 20 * (x.length + 1) ^ 2 ∧ verify (x, w) = true := by
  obtain ⟨hn, ht⟩ := decode_pair_fields hx
  obtain ⟨ha, hk⟩ := decode_pair_fields ht
  have hshape := (shape_iff (i := i) (Option.some.inj hn) ha (Option.some.inj hk)).mpr hw
  by_cases hm : i.2.1.length = 0
  · refine ⟨[], Nat.zero_le _, ?_⟩
    simp only [verify, hx, Option.isSome_some, Bool.true_and, check, hshape, frameCountEq_decode ha]
    rw [Bool.or_eq_true, hm]
    exact Or.inl rfl
  obtain ⟨B, hkeep, hcost, σ, hσ⟩ := hf
  let s := Finset.univ.filter fun p : Fin i.2.1.length × Fin i.1 =>
    entry i p.1 p.2 = false ∧ B p.1 p.2 = true
  let d := s.toList.map fun p => (p.1.val, p.2.val)
  have hd : d.length ≤ i.2.2 := by simpa [d] using (show s.card ≤ i.2.2 from hcost)
  have he : filled i d = B := by
    funext r c
    have hmem : (r.val, c.val) ∈ d ↔ entry i r c = false ∧ B r c = true := by
      refine Iff.trans (b := (r, c) ∈ s) ?_ (by simp [s])
      simp only [d, List.mem_map, Finset.mem_toList, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨a, b⟩, hab, ha', hb'⟩
        exact (Prod.ext (Fin.ext ha') (Fin.ext hb') : (a, b) = (r, c)) ▸ hab
      · exact fun h => ⟨(r, c), h, rfl, rfl⟩
    rw [filled, Bool.eq_iff_iff, Bool.or_eq_true, List.contains_iff_mem, hmem]
    cases h : entry i r c with
    | false => simp
    | true => simp [hkeep r c h]
  refine ⟨pack σ d i.2.1.length, length_pack hx hw hm σ s, ?_⟩
  simp only [verify, hx, Option.isSome_some, Bool.true_and, check, hshape, pack,
    firstFrame_delimit, afterFrame_delimit]
  rw [Bool.or_eq_true]
  right
  have hD := bitDecode_bitEncode d
  simp only [Bool.and_eq_true, frameCountEq_decode ha, decode_encodeNat, decide_true,
    isOrder_iff (decode_encodeNat i.2.1.length), isOrder_iff (Option.some.inj hn), hD,
    Option.isSome_some, frameLt_decode hD, Option.some.inj hk, Bool.not_eq_true',
    decide_eq_false_iff_not, not_lt, grid_iff hw ha hD, he, true_and, and_true]
  exact ⟨⟨⟨⟨_, rfl⟩, ⟨_, rfl⟩⟩, hd⟩, hσ⟩

/-- **CONSECUTIVE ONES MATRIX AUGMENTATION belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem consecutiveOnesMatrixAugmentation_mem_NP :
    consecutiveOnesMatrixAugmentationDec ∈ Cslib.Complexity.NP := by
  refine ⟨Polynomial.C 20 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [consecutiveOnesMatrixAugmentationDec, hx, verify]
  | some i =>
    simp only [consecutiveOnesMatrixAugmentationDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      simpa using complete hx hw hf
    · rintro ⟨w, _, hv⟩
      obtain ⟨hn, ht⟩ := decode_pair_fields hx
      obtain ⟨ha, hk⟩ := decode_pair_fields ht
      simp only [verify, hx, Option.isSome_some, Bool.true_and] at hv
      exact sound (i := i) (Option.some.inj hn) ha (Option.some.inj hk) hv

end MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation
