/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BBalancedCut
import CSLibExt.Complexity.NPComplete.DirectedTwoCommodityIntegralFlowMemNP
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.Karp.CliqueEmit
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Algebra.BigOperators.Group.List.Basic

/-!
# QUOTIENT CUT belongs to NP

The certificate tags each vertex weight with a side. Matching the weights in order bounds the
certificate size even when the vertex count is given in binary. We sum the weights of each side
and the costs of edges with different tags. Both sides must have positive weight, and the cost
must be at most the binary bound times each weight. No division or rounding is needed.
-/

namespace MetaMathlibExt.Complexity.NPComplete.QuotientCut

@[expose] public section

/-- An instance: the vertex count `n`, the vertex weights, the edges `(u, v, c(e))`, and the
bound `K`. -/
abbrev QuotientCutInstance := ℕ × List ℕ × List (ℕ × ℕ × ℕ) × ℕ

/-- The same graph, weights, costs and bound as a `b`-balanced-cut instance, with `b = 1/2`. -/
def toBBalancedCut (i : QuotientCutInstance) : BBalancedCut.BBalancedCutInstance :=
  (i.1, i.2.1, i.2.2.1, (1, 2), i.2.2.2)

/-- Well-formedness of an instance (`BBalancedCut.WellFormed`): one weight per vertex; every
edge joins two different vertices below `n`, with at most one edge per unordered pair; and
`0 < K`. -/
def WellFormed (i : QuotientCutInstance) : Prop :=
  BBalancedCut.WellFormed (toBBalancedCut i)

/-- Some cut `C ⊆ V` has `min {w(C), w(V − C)} > 0` and quotient at most `K`. -/
def QuotientCutFeasible (i : QuotientCutInstance) : Prop :=
  ∃ C : Finset ℕ, (∀ v ∈ C, v < i.1) ∧
    0 < min (BBalancedCut.weight (toBBalancedCut i) C)
      (BBalancedCut.weight (toBBalancedCut i) (Finset.range i.1 \ C)) ∧
    BBalancedCut.cutCost (toBBalancedCut i) C ≤
      i.2.2.2 * min (BBalancedCut.weight (toBBalancedCut i) C)
        (BBalancedCut.weight (toBBalancedCut i) (Finset.range i.1 \ C))

open Classical in
/-- QUOTIENT CUT as a decision problem over bitstrings. -/
noncomputable def quotientCutDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := QuotientCutInstance) x with
  | some i => decide (WellFormed i ∧ QuotientCutFeasible i)
  | none => false

end

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (Bits polyConst polyFromRaw)
open DirectedTwoCommodityIntegralFlow (Reads Checks readSelf readConst total unpack)

private abbrev Edge := ℕ × ℕ × ℕ
private abbrev Cert := List (Bool × ℕ)
private abbrev Input := QuotientCutInstance × Cert

private def tag (c : Cert) (v : ℕ) : Bool := (c.getD v (false, 0)).1

private def weight (c : Cert) (b : Bool) : ℕ := total c (fun a => a.1 = b) Prod.snd

private def cost (es : List Edge) (c : Cert) : ℕ :=
  total es (fun e => tag c e.1 ≠ tag c e.2.1) (fun e => e.2.2)

private def check (i : QuotientCutInstance) (c : Cert) : Prop :=
  WellFormed i ∧ c.map Prod.snd = i.2.1 ∧
    0 < min (weight c true) (weight c false) ∧
    cost i.2.2.1 c ≤ i.2.2.2 * min (weight c true) (weight c false)

private def verify (p : Bits × Bits) : Bool :=
  match bitDecode (α := QuotientCutInstance) p.1, bitDecode (α := Cert) p.2 with
  | some i, some c =>
    letI : Decidable (check i c) := by
      unfold check WellFormed BBalancedCut.WellFormed toBBalancedCut
      infer_instance
    decide (check i c)
  | _, _ => false

/-! ### Reading a cut from the tags -/

private def side (c : Cert) (b : Bool) : Finset ℕ :=
  (Finset.range c.length).filter fun v => tag c v = b

private theorem mem_side (c : Cert) (v : ℕ) : decide (v ∈ side c true) = tag c v := by
  by_cases hv : v < c.length
  · simp [side, hv]
  · have hn : v ∉ side c true := by simp [side, hv]
    simp [hn, tag, List.getD, hv]

private theorem weight_eq {i : QuotientCutInstance} {c : Cert} (h : c.map Prod.snd = i.2.1)
    (b : Bool) : weight c b = BBalancedCut.weight (toBBalancedCut i) (side c b) := by
  let f := fun a : Bool × ℕ => if a.1 = b then a.2 else 0
  have hs := List.sum_toFinset (fun v => f (c.getD v (false, 0)))
    (List.nodup_range (n := c.length))
  rw [List.toFinset_range, ← Function.comp_def, ← List.map_map,
    Cslib.Complexity.Karp.EmitClique.map_getD_range] at hs
  change (c.map f).sum = _
  rw [← hs, BBalancedCut.weight, side, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v hv
  have hv' := Finset.mem_range.mp hv
  simp [f, tag, toBBalancedCut, ← h, List.getElem?_eq_getElem hv']

private theorem cost_eq (i : QuotientCutInstance) (c : Cert) :
    cost i.2.2.1 c = BBalancedCut.cutCost (toBBalancedCut i) (side c true) := by
  simp [cost, total, List.sum_map_ite, BBalancedCut.cutCost, toBBalancedCut, mem_side]

private theorem check_iff {i : QuotientCutInstance} {c : Cert} (hi : WellFormed i)
    (h : c.map Prod.snd = i.2.1) : check i c ↔
      0 < min (BBalancedCut.weight (toBBalancedCut i) (side c true))
        (BBalancedCut.weight (toBBalancedCut i) (Finset.range i.1 \ side c true)) ∧
      BBalancedCut.cutCost (toBBalancedCut i) (side c true) ≤
        i.2.2.2 * min (BBalancedCut.weight (toBBalancedCut i) (side c true))
          (BBalancedCut.weight (toBBalancedCut i) (Finset.range i.1 \ side c true)) := by
  have hl : c.length = i.1 := by simpa [← h] using (show i.2.1.length = i.1 from hi.1)
  have hc : side c false = Finset.range i.1 \ side c true := by
    ext v
    simp [side, hl]
    tauto
  simp only [check, hi, h, true_and, weight_eq h, cost_eq, hc]

private theorem exists_check (i : QuotientCutInstance) :
    WellFormed i ∧ QuotientCutFeasible i ↔ ∃ c, check i c := by
  constructor
  · rintro ⟨hi, C, hC, hp, hk⟩
    let c : Cert := (List.range i.2.1.length).map fun v => (decide (v ∈ C), i.2.1.getD v 0)
    have h : c.map Prod.snd = i.2.1 := by
      simpa [c, Function.comp_def] using Cslib.Complexity.Karp.EmitClique.map_getD_range i.2.1 0
    have he : side c true = C := by
      ext v
      by_cases hv : v < i.2.1.length
      · simp [side, tag, c, hv]
      · have hn : v ∉ C := fun hm => hv (by rw [show i.2.1.length = i.1 from hi.1]; exact hC v hm)
        simp [side, c, hv, hn]
    exact ⟨c, (check_iff hi h).mpr (by rw [he]; exact ⟨hp, hk⟩)⟩
  · rintro ⟨c, hc⟩
    have hl : c.length = i.1 := by
      simpa [← hc.2.1] using (show i.2.1.length = i.1 from hc.1.1)
    exact ⟨hc.1, side c true, fun v hv => hl ▸ Finset.mem_range.mp (Finset.mem_filter.mp hv).1,
      (check_iff hc.1 hc.2.1).mp hc⟩

private theorem short {x : Bits} {i : QuotientCutInstance} {c : Cert}
    (hx : bitDecode x = some i) (h : c.map Prod.snd = i.2.1) :
    (bitEncode c).length ≤ 9 * x.length := by
  have len (l : Cert) :
      (bitEncode l).length = (bitEncode (l.map Prod.snd)).length + 6 * l.length := by
    induction l with
    | nil => rfl
    | cons a l ih =>
      change (delimit (delimit [a.1] ++ bitEncode a.2) ++ bitEncode l).length =
        (delimit (bitEncode a.2) ++ bitEncode (l.map Prod.snd)).length + 6 * (l.length + 1)
      simp only [List.length_append, length_delimit, List.length_cons, List.length_nil]; omega
  have hw : bitDecode (firstFrame (afterFrame x)) = some i.2.1 :=
    (decode_pair_fields (decode_pair_fields hx).2).1
  have hl := congrArg List.length h
  rw [List.length_map] at hl
  rw [len, h, hl]
  refine (Nat.add_le_add (decoded_list_nat_encode_length_le hw)
    (Nat.mul_le_mul_left 6 (decoded_list_length_le hw))).trans ?_
  have := length_frames (afterFrame x)
  have := length_afterFrame_le x
  omega

/-! ### Polynomial-time checks on arbitrary decodable strings -/

section

variable {α : Type} [BitstringEncoding α]

private theorem edgeEq {f g : α → Edge} (hf : Reads f) (hg : Reads g) :
    Checks fun a => f a = g a := by
  simpa only [Prod.ext_iff] using (hf.fst.eq hg.fst).and
    ((hf.snd.fst.eq hg.snd.fst).and (hf.snd.snd.eq hg.snd.snd))

private theorem readCount : Reads fun z : Input × Edge => z.1.1.2.2.1.count z.2 := by
  have eq (l : List Edge) (e : Edge) : l.count e = total l (· = e) (fun _ => 1) := by
    have h (a : Edge) : (a == e) = decide (a = e) := Bool.eq_iff_iff.mpr (by simp)
    simp [total, List.sum_map_ite, List.count_eq_length_filter, h]
  simp only [eq]
  have hr := readSelf (α := (Input × Edge) × Edge)
  have he := (readSelf (α := Input × Edge)).fst.fst.snd.snd.fst
  exact he.totalOf (P := fun z e => e = z.2) (edgeEq hr.snd hr.fst.snd)
    (polyConst (bitEncode (1 : ℕ))) (fun b => by change 1 ≤ b.length + 1; omega)
    (fun _ => bitDecode_bitEncode 1)

private theorem checkLength {f : α → List ℕ} {g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Checks fun a => (f a).length = g a := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  exact ⟨_, polyFrameCountEq k h, fun hx => by
    rw [frameCountEq_decode (e hx), Option.some.inj (d hx), decide_eq_true_eq]⟩

private theorem boolEq {f g : α → Bool} (hf : Reads f) (hg : Reads g) :
    Checks fun a => f a = g a := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  refine ⟨_, IsPolyTime.combine (fun x y : Bool => x == y) (polyHead h) (polyHead k), ?_⟩
  intro x a hx
  simp [bool_eq_of_decode (e hx), bool_eq_of_decode (d hx)]

private theorem readTag {f : α → Cert} {g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Reads fun a => tag (f a) (g a) := by
  obtain ⟨c, h, e⟩ := hf
  obtain ⟨v, k, d⟩ := hg
  refine ⟨_, polyIte (polyFrameLt k h) ((polyFrameAt k h).comp polyFirstFrame)
    (polyConst [false]), ?_⟩
  intro x a hx
  have hv : decodeNat (v x) = g a := Option.some.inj (d hx)
  simp only [Function.comp_apply, frameLt_decode (e hx), decide_eq_true_eq]
  split
  · rename_i hi
    have ht := (decode_pair_fields (frameAt_decode (e hx) hi)).1
    rw [← hv]
    simpa [tag, List.getElem?_eq_getElem hi] using ht
  · rename_i hi
    rw [← hv]
    simp only [tag, List.getD, List.getElem?_eq_none (not_lt.mp hi), Option.getD_none]
    rfl

private theorem readMul {f g : α → ℕ} (hf : Reads f) (hg : Reads g) :
    Reads fun a => f a * g a := by
  obtain ⟨_, h, e⟩ := hf
  obtain ⟨_, k, d⟩ := hg
  exact ⟨_, polyEncodeMul h k, fun hx => by
    rw [Option.some.inj (e hx), Option.some.inj (d hx)]; exact bitDecode_bitEncode _⟩

end

-- Check distinct records by counting each occurrence, then rule out distinct records
-- with the same endpoints in either order. A raw frame comparison would miss aliases.
private theorem checkWF : Checks fun z : Input => WellFormed z.1 := by
  have hi := (readSelf (α := Input)).fst
  have hr := readSelf (α := Input × Edge)
  have he := hi.snd.snd.fst
  have hn := hr.fst.fst.fst
  have hE := hr.fst.fst.snd.snd.fst
  have hu := hr.snd.fst
  have hv := hr.snd.snd.fst
  have hs := readSelf (α := (Input × Edge) × Edge)
  have a := hs.fst.snd
  have b := hs.snd
  have same := (a.fst.eq b.fst).and (a.snd.fst.eq b.snd.fst)
  have flip := (a.fst.eq b.snd.fst).and (a.snd.fst.eq b.fst)
  simp only [WellFormed, BBalancedCut.WellFormed, toBBalancedCut,
    List.nodup_iff_count_eq_one, Nat.zero_lt_one, Nat.reduceMul, le_refl, true_and,
    or_iff_not_imp_left]
  exact (checkLength hi.snd.fst hi.fst).and ((he.all (readCount.eq (readConst 1))).and
    ((he.all ((hu.lt hn).and ((hv.lt hn).and (hu.eq hv).not))).and
      ((he.all (hE.all ((same.not.imp flip).imp (edgeEq a b)))).and
        ((readConst 0).lt hi.snd.snd.snd))))

private theorem readWeight (b : Bool) : Reads fun z : Input => weight z.2 b := by
  have hr := readSelf (α := Input × Bool × ℕ)
  have hc : Reads fun _ : Input × Bool × ℕ => b :=
    ⟨_, polyConst (bitEncode b), fun _ => bitDecode_bitEncode b⟩
  exact (readSelf (α := Input)).snd.totalOf (P := fun _ e => e.1 = b)
    (boolEq hr.snd.fst hc) polyAfterFrame (fun x => (length_afterFrame_le x).trans (by omega))
    (fun hx => (decode_pair_fields hx).2)

private theorem readCost : Reads fun z : Input => cost z.1.2.2.1 z.2 := by
  have hr := readSelf (α := Input × Edge)
  have hu := readTag hr.fst.snd hr.snd.fst
  have hv := readTag hr.fst.snd hr.snd.snd.fst
  exact (readSelf (α := Input)).fst.snd.snd.fst.totalOf
    (P := fun z e => tag z.2 e.1 ≠ tag z.2 e.2.1) (boolEq hu hv).not
    (polyAfterFrame.comp polyAfterFrame) (fun x => (length_afterFrame_le _).trans
      ((length_afterFrame_le x).trans (by omega))) (fun hx => (decode_pair_fields
        (decode_pair_fields hx).2).2)

private theorem checkPoly : Checks fun z : Input => check z.1 z.2 := by
  have hi := readSelf (α := Input)
  have hr := readSelf (α := (Bool × ℕ) × ℕ)
  have hm : Checks fun z : Input => z.2.map Prod.snd = z.1.2.1 := by
    have h := hi.snd.both (p := fun e n => e.2 = n) hi.fst.snd.fst (hr.fst.snd.eq hr.snd)
    simpa only [← List.forall₂_map_left_iff, List.forall₂_eq_eq_eq] using h
  have hk := hi.fst.snd.snd.snd
  have ht := readWeight true
  have hf := readWeight false
  simp only [check, lt_min_iff, mul_min_of_nonneg _ _ (Nat.zero_le _), le_min_iff]
  exact checkWF.and (hm.and ((((readConst 0).lt ht).and ((readConst 0).lt hf)).and
    ((readCost.le (readMul hk ht)).and (readCost.le (readMul hk hf)))))

private theorem polyVerify : IsPolyTime verify := by
  obtain ⟨r, hr, er⟩ := checkPoly
  have he := polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat
    polyDecodable_nat)
  have hi : PolyDecodable QuotientCutInstance := polyDecodable_prod polyDecodable_nat
    (polyDecodable_prod (polyDecodable_list polyDecodable_nat)
      (polyDecodable_prod (polyDecodable_list he) polyDecodable_nat))
  have hc : PolyDecodable Cert := polyDecodable_list (polyDecodable_prod polyDecodable_bool
    polyDecodable_nat)
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hp := IsPolyTime.combine Bool.and (hi _ hx)
    (IsPolyTime.combine Bool.and (hc _ hw) ((polyPack hx hw).comp hr))
  refine polyFromRaw hp fun ⟨x, w⟩ => ?_
  have enc : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [enc, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]
  cases h : bitDecode (α := QuotientCutInstance) x with
  | none => rfl
  | some i =>
    cases d : bitDecode (α := Cert) w with
    | none => rfl
    | some c =>
      rw [Bool.eq_iff_iff]
      simpa only [Option.isSome_some, Bool.true_and, decide_eq_true_eq] using er (unpack h d)

/-- **QUOTIENT CUT belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem quotientCut_mem_NP :
    quotientCutDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 9 * Polynomial.X, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := QuotientCutInstance) x with
  | none => simp [quotientCutDec, hx, verify]
  | some i =>
    simp only [quotientCutDec, hx, decide_eq_true_eq, exists_check]
    constructor
    · rintro ⟨c, h⟩
      exact ⟨bitEncode c, by simpa using short hx h.2.1, by simp [verify, hx, h]⟩
    · rintro ⟨w, _, hw⟩
      cases hc : bitDecode (α := Cert) w with
      | none => simp [verify, hx, hc] at hw
      | some c => exact ⟨c, by simpa [verify, hx, hc] using hw⟩

end MetaMathlibExt.Complexity.NPComplete.QuotientCut
