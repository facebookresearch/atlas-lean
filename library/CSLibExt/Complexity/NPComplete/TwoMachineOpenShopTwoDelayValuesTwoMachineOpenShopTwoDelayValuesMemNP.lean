/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValuesDefs
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Iteration
import Mathlib.Tactic.Ring

/-!
# Membership in NP for two-machine open shop with two delay values

`twoMachineOpenShopTwoDelayValues_mem_NP` verifies a certificate listing the two
processing intervals of every job. Checking each interval against the deadline
bounds the bit length of all four endpoints. The verifier compares each row with
all later rows to check for machine conflicts.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValues

open TwoMachineFlowShopTwoDelayValues (TwoMachineFlowShopTwoDelayValuesInstance WellFormed)
open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyFromRaw)

section Helpers

private abbrev Instance := TwoMachineFlowShopTwoDelayValuesInstance
private abbrev Job := ℕ × ℕ × ℕ
private abbrev Interval := ℕ × ℕ
private abbrev Row := Interval × Interval
private abbrev Bits := List Bool

private abbrev inOrder (a b : Interval) : Prop := a.2 ≤ b.1 ∨ b.2 ≤ a.1

private abbrev disjoint (r s : Row) : Prop := inOrder r.1 s.1 ∧ inOrder r.2 s.2

private def rowOK (t u k : ℕ) (j : Job) (r : Row) : Bool :=
  (decide (j.2.2 = t) || decide (j.2.2 = u)) &&
    (decide (r.1.1 + j.1 = r.1.2) && decide (r.2.1 + j.2.1 = r.2.2)) &&
    (!decide (k < r.1.2) && !decide (k < r.2.2)) &&
    (!decide (r.2.1 < r.1.2 + j.2.2) || !decide (r.1.1 < r.2.2 + j.2.2))

private def Valid (i : Instance) (rs : List Row) : Prop :=
  List.Forall₂ (fun j r => rowOK i.1 i.2.1 i.2.2.2 j r = true) i.2.2.1 rs ∧
    rs.Pairwise disjoint

private theorem rowOK_iff {t u k : ℕ} {j : Job} {r : Row} :
    rowOK t u k j r = true ↔
      ((j.2.2 = t ∨ j.2.2 = u) ∧
        (r.1.1 + j.1 = r.1.2 ∧ r.2.1 + j.2.1 = r.2.2)) ∧
      (r.1.2 ≤ k ∧ r.2.2 ≤ k) ∧
      (r.1.2 + j.2.2 ≤ r.2.1 ∨ r.2.2 + j.2.2 ≤ r.1.1) := by
  simp only [rowOK, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, Nat.not_lt, and_assoc]

private theorem valid_sound {i : Instance} {rs : List Row} (h : Valid i rs) :
    WellFormed i ∧ TwoMachineOpenShopTwoDelayValuesFeasible i := by
  obtain ⟨hrows, hdisj⟩ := h
  obtain ⟨hlen, hrow⟩ := List.forall₂_iff_get.mp hrows
  let atIndex (j : ℕ) := rs.getD j ((0, 0), (0, 0))
  have localOK (j : ℕ) (hj : j < i.2.2.1.length) :=
    rowOK_iff.mp (show rowOK i.1 i.2.1 i.2.2.2 (i.2.2.1.getD j (0, 0, 0))
      (atIndex j) = true by
        have hr : j < rs.length := hlen ▸ hj
        change rowOK i.1 i.2.1 i.2.2.2 (i.2.2.1.getD j (0, 0, 0))
          (rs.getD j ((0, 0), (0, 0))) = true
        rw [List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hr]
        exact hrow j hj hr)
  have apart (j k : ℕ) (hj : j < i.2.2.1.length) (hk : k < i.2.2.1.length) (hn : j ≠ k) :
      disjoint (atIndex j) (atIndex k) := by
    have hj' : j < rs.length := hlen ▸ hj
    have hk' : k < rs.length := hlen ▸ hk
    have hp := List.pairwise_iff_getElem.mp hdisj
    simp only [atIndex, List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hk']
    rcases lt_or_gt_of_ne hn with hjk | hkj
    · exact hp j k hj' hk' hjk
    · simpa only [disjoint, inOrder, or_comm] using hp k j hk' hj' hkj
  refine ⟨?_, fun j => (atIndex j).1.1, fun j => (atIndex j).2.1, ?_, ?_, ?_, ?_⟩
  · intro job hj
    obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hj
    simpa only [List.getD_eq_getElem _ _ hj'] using (localOK j hj').1.1
  · intro j hj
    rw [(localOK j hj).1.2.1, (localOK j hj).1.2.2]
    exact (localOK j hj).2.1
  · intro j hj k hk hn
    rw [(localOK j hj).1.2.1, (localOK k hk).1.2.1]
    exact (apart j k hj hk hn).1
  · intro j hj k hk hn
    rw [(localOK j hj).1.2.2, (localOK k hk).1.2.2]
    exact (apart j k hj hk hn).2
  · intro j hj
    rw [(localOK j hj).1.2.1, (localOK j hj).1.2.2]
    exact (localOK j hj).2.2

private theorem valid_complete {i : Instance} (hw : WellFormed i)
    (hf : TwoMachineOpenShopTwoDelayValuesFeasible i) : ∃ rs, Valid i rs := by
  obtain ⟨a, b, hK, h₁, h₂, hd⟩ := hf
  let row (j : Fin i.2.2.1.length) : Row :=
    ((a j, a j + i.2.2.1[j.val].1), (b j, b j + i.2.2.1[j.val].2.1))
  refine ⟨List.ofFn row, List.forall₂_iff_get.mpr ⟨by simp, ?_⟩,
    List.pairwise_iff_getElem.mpr ?_⟩
  · intro j hj _
    have h := hK j hj
    have h' := hd j hj
    rw [List.getD_eq_getElem _ _ hj] at h h'
    rw [List.get_ofFn, rowOK_iff]
    exact ⟨⟨hw _ (List.getElem_mem hj), rfl, rfl⟩, h, h'⟩
  · intro j k hj hk hjk
    have hj' : j < i.2.2.1.length := by simpa using hj
    have hk' : k < i.2.2.1.length := by simpa using hk
    have h := h₁ j hj' k hk' hjk.ne
    have h' := h₂ j hj' k hk' hjk.ne
    rw [List.getD_eq_getElem _ _ hj', List.getD_eq_getElem _ _ hk'] at h h'
    simpa only [List.getElem_ofFn, row, disjoint, inOrder] using And.intro h h'

private theorem row_bits_le (r : Row) {k : ℕ}
    (h₁ : r.1.1 ≤ r.1.2) (h₂ : r.1.2 ≤ k) (h₃ : r.2.1 ≤ r.2.2) (h₄ : r.2.2 ≤ k) :
    (delimit (bitEncode r)).length ≤ 18 * k.size + 9 := by
  have ha := Nat.size_le_size (h₁.trans h₂)
  have hb := Nat.size_le_size h₂
  have hc := Nat.size_le_size (h₃.trans h₄)
  have hd := Nat.size_le_size h₄
  change (delimit (delimit (bitEncode r.1) ++ bitEncode r.2)).length ≤ _
  simp only [length_delimit, List.length_append, BinaryNatEncoding.bitEncode_pair_nat_length]
  omega

private theorem witness_length {i : Instance} {rs : List Row} {x : Bits}
    (hx : bitDecode x = some i) (hr : Valid i rs) :
    (bitEncode rs).length ≤ 27 * (x.length + 1) ^ 2 := by
  obtain ⟨_, hrest⟩ := decode_pair_fields hx
  obtain ⟨_, hparts⟩ := decode_pair_fields hrest
  obtain ⟨hjobs, hk⟩ := decode_pair_fields hparts
  have hK := Cslib.Complexity.FramedCNF.length_normalizeNat_le
    (afterFrame (afterFrame (afterFrame x)))
  have hdecode : decodeNat (afterFrame (afterFrame (afterFrame x))) = i.2.2.2 :=
    Option.some.inj hk
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hdecode,
    BinaryNatEncoding.length_encodeNat] at hK
  have htail := (length_afterFrame_le (afterFrame (afterFrame x))).trans
    ((length_afterFrame_le (afterFrame x)).trans (length_afterFrame_le x))
  have hsize := hK.trans (Nat.add_le_add_right htail 1)
  have hcount := decoded_list_length_le hjobs
  have hframes := length_frames (afterFrame (afterFrame x))
  obtain ⟨hlen, hrow⟩ := List.forall₂_iff_get.mp hr.1
  have hjobBits : (firstFrame (afterFrame (afterFrame x))).length ≤
      (afterFrame (afterFrame x)).length := by omega
  have hrs : rs.length ≤ x.length :=
    hlen.symm.le.trans (hcount.trans (hjobBits.trans
      ((length_afterFrame_le (afterFrame x)).trans (length_afterFrame_le x))))
  have each (r : Row) (hm : r ∈ rs) : (delimit (bitEncode r)).length ≤ 27 * (x.length + 1) := by
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hj' : j < i.2.2.1.length := hlen.symm ▸ hj
    have h : rowOK i.1 i.2.1 i.2.2.2 i.2.2.1[j] rs[j] = true := hrow j hj' hj
    obtain ⟨⟨_, ha, hb⟩, ⟨hc, hd⟩, _⟩ := rowOK_iff.mp h
    refine (row_bits_le rs[j] ?_ hc ?_ hd).trans ?_
    · omega
    · omega
    · omega
  have sumBound (ys : List Row) (h : ∀ r ∈ ys,
      (delimit (bitEncode r)).length ≤ 27 * (x.length + 1)) :
      (bitEncode ys).length ≤ ys.length * (27 * (x.length + 1)) := by
    induction ys with
    | nil => exact Nat.zero_le _
    | cons r ys ih =>
      have hhead := h r List.mem_cons_self
      have htail := ih (fun s hs => h s (List.mem_cons_of_mem _ hs))
      change (delimit (bitEncode r) ++ bitEncode ys).length ≤ (ys.length + 1) * _
      rw [List.length_append, Nat.add_mul, Nat.one_mul]
      omega
  calc
    _ ≤ rs.length * (27 * (x.length + 1)) := sumBound _ each
    _ ≤ (x.length + 1) * (27 * (x.length + 1)) :=
      Nat.mul_le_mul_right _ (hrs.trans (Nat.le_succ _))
    _ = 27 * (x.length + 1) ^ 2 := by ring

private def readInterval (x : Bits) : Interval :=
  (decodeNat (firstFrame x), decodeNat (afterFrame x))

private def readRow (x : Bits) : Row := (readInterval (firstFrame x), readInterval (afterFrame x))

private theorem readInterval_of_decode {x : Bits} {r : Interval} (h : bitDecode x = some r) :
    readInterval x = r :=
  Prod.ext (Option.some.inj (decode_pair_fields h).1) (Option.some.inj (decode_pair_fields h).2)

private theorem readRow_of_decode {x : Bits} {r : Row} (h : bitDecode x = some r) :
    readRow x = r :=
  Prod.ext (readInterval_of_decode (decode_pair_fields h).1)
    (readInterval_of_decode (decode_pair_fields h).2)

private def localCheck (x j r : Bits) : Bool :=
  rowOK (decodeNat (firstFrame x)) (decodeNat (firstFrame (afterFrame x)))
    (decodeNat (afterFrame (afterFrame (afterFrame x))))
    (decodeNat (firstFrame j), readInterval (afterFrame j)) (readRow r)

private def compatible (a b : Bits) : Bool :=
  let u := readRow a
  let v := readRow b
  (!decide (v.1.1 < u.1.2) || !decide (u.1.1 < v.1.2)) &&
    (!decide (v.2.1 < u.2.2) || !decide (u.2.1 < v.2.2))

private theorem compatible_of_decode {a b : Bits} {r s : Row}
    (ha : bitDecode a = some r) (hb : bitDecode b = some s) :
    compatible a b = decide (disjoint r s) := by
  apply Bool.eq_iff_iff.mpr
  simp only [compatible, readRow_of_decode ha, readRow_of_decode hb, disjoint, inOrder,
    Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
    decide_eq_true_eq, Nat.not_lt]

-- A conflicting first row is retained, so subsequent steps keep the same nonempty state.
private def advance (w : Bits) : Bits :=
  if allF compatible (firstFrame w) (afterFrame w) then afterFrame w else w

private def noConflicts (w : Bits) : Bool :=
  (advance^[(bitEncode w).length + 1] w).isEmpty

private theorem scan_rows {bs : List Bits} {rs : List Row}
    (h : List.Forall₂ (fun b r => bitDecode b = some r) bs rs)
    {n : ℕ} (hn : rs.length ≤ n) :
    advance^[n] (bs.map delimit).flatten = [] ↔ rs.Pairwise disjoint := by
  induction h generalizing n with
  | nil =>
    simp [Function.iterate_fixed (show advance [] = [] from rfl)]
  | @cons b r bs rs hb hrest ih =>
    cases n with
    | zero => simp at hn
    | succ n =>
      let tail := (bs.map delimit).flatten
      have htail : bitDecode tail = some rs := by
        change (undelimitBlocks tail).bind (List.mapM bitDecode) = some rs
        rw [undelimitBlocks_flatten_delimit, Option.bind_some]
        exact List.mapM_eq_some_iff_forall₂.mpr hrest
      have htest : allF compatible b tail = true ↔ ∀ s ∈ rs, disjoint r s := by
        rw [allF_decode (Q := fun s => decide (disjoint r s)) htail
          (fun _ _ hs => compatible_of_decode hb hs)]
        simp [List.all_eq_true]
      have hstep : advance (delimit b ++ tail) =
          if allF compatible b tail then tail else delimit b ++ tail := by
        simp only [advance, firstFrame_delimit, afterFrame_delimit]
      change advance^[n + 1] (delimit b ++ tail) = [] ↔ (r :: rs).Pairwise disjoint
      rw [List.pairwise_cons, ← htest]
      by_cases hpass : allF compatible b tail = true
      · rw [Function.iterate_succ_apply, hstep, ite_eq_left hpass, ih (by simpa using hn)]
        simp [hpass]
      · rw [ite_eq_right hpass] at hstep
        rw [Function.iterate_fixed hstep]
        cases b <;> simp [delimit, hpass]

private theorem noConflicts_iff {w : Bits} {rs : List Row} (h : bitDecode w = some rs) :
    noConflicts w = true ↔ rs.Pairwise disjoint := by
  have hcount := decoded_list_length_le h
  change (undelimitBlocks w).bind (List.mapM bitDecode) = some rs at h
  obtain ⟨bs, hb, hrs⟩ := Option.bind_eq_some_iff.mp h
  have hn : rs.length ≤ (bitEncode w).length + 1 := by
    rw [length_bitEncode_bits]
    omega
  simpa only [noConflicts, List.isEmpty_iff, ← blocks_decode_sound hb] using
    (scan_rows (List.mapM_eq_some_iff_forall₂.mp hrs) hn)

private def verify (z : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) z.1).isSome &&
    (bitDecode (α := List Row) z.2).isSome &&
    all2 localCheck z.1 (firstFrame (afterFrame (afterFrame z.1))) z.2 &&
    noConflicts z.2

private theorem verify_spec {x w : Bits} {i : Instance} {rs : List Row}
    (hx : bitDecode x = some i) (hw : bitDecode w = some rs) :
    verify (x, w) = true ↔ Valid i rs := by
  obtain ⟨ht, hr⟩ := decode_pair_fields hx
  obtain ⟨hu, hs⟩ := decode_pair_fields hr
  obtain ⟨hj, hk⟩ := decode_pair_fields hs
  have hlocal := all2_decode (P := localCheck) (c := x) (Q := rowOK i.1 i.2.1 i.2.2.2)
    hj hw (fun p q j r hp hq => by
      obtain ⟨ha, hb⟩ := decode_pair_fields hp
      rw [localCheck, Option.some.inj ht, Option.some.inj hu, Option.some.inj hk,
        Option.some.inj ha, readInterval_of_decode hb, readRow_of_decode hq])
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, hlocal, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true, noConflicts_iff hw, Valid, List.forall₂_iff_zip,
    Prod.forall]

private theorem polyLe {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun w => !decide (decodeNat (b w) < decodeNat (a w)) :=
  polyNotB (polyNatLt hb ha)

private theorem polySumEq {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun w => decide (decodeNat (a w) + decodeNat (b w) = decodeNat (c w)) := by
  convert polyNatEq (polyEncodeAdd ha hb) hc using 2 with w
  rw [Bool.eq_iff_iff, decide_eq_true_eq, decide_eq_true_eq, decode_encodeNat]

private theorem polySumLe {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun w => !decide (decodeNat (c w) < decodeNat (a w) + decodeNat (b w)) := by
  convert polyLe (polyEncodeAdd ha hb) hc using 2 with w
  rw [Bool.eq_iff_iff, Bool.not_eq_true', Bool.not_eq_true',
    decide_eq_false_iff_not, decide_eq_false_iff_not, decode_encodeNat]

private theorem polyLocalCheck :
    IsPolyTime fun w => localCheck (firstFrame w) (firstFrame (afterFrame w))
      (afterFrame (afterFrame w)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have t := F.comp F
  have u := (F.comp A).comp F
  have k := ((F.comp A).comp A).comp A
  have job := A.comp F
  have delay := (job.comp A).comp A
  have row := A.comp A
  have m₁ := row.comp F
  have m₂ := row.comp A
  have s₁ := m₁.comp F
  have s₂ := m₂.comp F
  have f₁ := m₁.comp A
  have f₂ := m₂.comp A
  have allowed := combine Bool.or (polyNatEq delay t) (polyNatEq delay u)
  have ends := combine Bool.and
    (polySumEq s₁ (job.comp F) f₁)
    (polySumEq s₂ ((job.comp A).comp F) f₂)
  have deadline := combine Bool.and (polyLe f₁ k) (polyLe f₂ k)
  have order := combine Bool.or (polySumLe f₁ delay s₂) (polySumLe f₂ delay s₁)
  exact combine Bool.and (combine Bool.and (combine Bool.and allowed ends) deadline) order

private theorem polyNoConflicts : IsPolyTime noConflicts := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have check {f g : Bits → Bits} (hf : IsPolyTime f) (hg : IsPolyTime g) :
      IsPolyTime fun w =>
        !decide ((readInterval (g w)).1 < (readInterval (f w)).2) ||
          !decide ((readInterval (f w)).1 < (readInterval (g w)).2) :=
    combine Bool.or (polyLe (hf.comp A) (hg.comp F)) (polyLe (hg.comp A) (hf.comp F))
  have pc : IsPolyTime fun w => compatible (firstFrame w) (afterFrame w) :=
    combine Bool.and (check (F.comp F) (A.comp F)) (check (F.comp A) (A.comp A))
  have step : IsPolyTime advance :=
    polyIte (polyAllF pc F A) A ⟨Turing.idComputableInPolyTime _⟩
  refine (step.iterate 0 ?_).comp polyIsEmpty
  intro w
  have h := length_afterFrame_le w
  rw [length_bitEncode_bits, length_bitEncode_bits]
  unfold advance
  split <;> omega

private theorem polyVerify : IsPolyTime verify := by
  have n := polyDecodable_nat
  have iv := polyDecodable_prod n n
  have input := polyDecodable_prod n (polyDecodable_prod n
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod n iv)) n))
  have cert := polyDecodable_list (polyDecodable_prod iv iv)
  have unpack : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have x := polyFirstFrame.comp unpack
  have w := polyAfterFrame.comp unpack
  have jobs := ((x.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame
  have h := combine Bool.and (combine Bool.and (combine Bool.and (input _ x)
    (cert _ w)) (polyAll2 polyLocalCheck x jobs w)) (w.comp polyNoConflicts)
  refine polyFromRaw h ?_
  rintro ⟨a, b⟩
  rw [show bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

end Helpers

/-- **TWO-MACHINE OPEN SHOP WITH TWO DELAY VALUES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoMachineOpenShopTwoDelayValues_mem_NP :
    twoMachineOpenShopTwoDelayValuesDec ∈ Cslib.Complexity.NP
    := by
  refine ⟨Polynomial.C 27 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [twoMachineOpenShopTwoDelayValuesDec, verify, hx]
  | some i =>
    simp only [twoMachineOpenShopTwoDelayValuesDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨rs, hr⟩ := valid_complete hw hf
      exact ⟨bitEncode rs, by simpa using witness_length hx hr,
        (verify_spec hx (bitDecode_bitEncode rs)).mpr hr⟩
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := List Row) w with
      | none => simp [verify, hw] at hv
      | some rs => exact valid_sound ((verify_spec hx hw).mp hv)

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValues
