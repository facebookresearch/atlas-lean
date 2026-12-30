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
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesMemNP
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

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
open Cslib.Complexity.PolynomialEncoding.Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_prod)

section Helpers

private abbrev Instance := TwoMachineFlowShopTwoDelayValuesInstance
private abbrev Job := ℕ × ℕ × ℕ
private abbrev Interval := ℕ × ℕ
private abbrev Row := Interval × Interval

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

private theorem witness_length {i : Instance} {rs : List Row} {x : List Bool}
    (hx : bitDecode x = some i) (hr : Valid i rs) :
    (bitEncode rs).length ≤ 27 * (x.length + 1) ^ 2 := by
  have hrest := (decode_pair_fields hx).2
  have hjobs := (decoded_middle_list_length_le hrest).trans (length_afterFrame_le x)
  have hk := (decode_pair_fields (decode_pair_fields hrest).2).2
  have hsize := Cslib.Complexity.FramedCNF.length_normalizeNat_le
    (afterFrame (afterFrame (afterFrame x)))
  rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, Option.some.inj hk,
    BinaryNatEncoding.length_encodeNat] at hsize
  have htail := (length_afterFrame_le (afterFrame (afterFrame x))).trans
    ((length_afterFrame_le (afterFrame x)).trans (length_afterFrame_le x))
  obtain ⟨hlen, hrow⟩ := List.forall₂_iff_get.mp hr.1
  have hrs := hlen.symm.le.trans (hjobs.trans (Nat.le_succ _))
  refine (list_bound (a := 9 * (x.length + 1) + 4) hrs ?_).trans ?_
  · intro r hm
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hm
    have hj' : j < i.2.2.1.length := hlen.symm ▸ hj
    have h : rowOK i.1 i.2.1 i.2.2.2 i.2.2.1[j] rs[j] = true := hrow j hj' hj
    obtain ⟨⟨_, ha, hb⟩, ⟨hc, hd⟩, _⟩ := rowOK_iff.mp h
    have bound {a : ℕ} (h : a ≤ i.2.2.2) : a.size ≤ x.length + 1 :=
      (Nat.size_le_size h).trans (hsize.trans (Nat.succ_le_succ htail))
    simp only [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have := bound hc
    have := bound hd
    have := bound (a := rs[j].1.1) (by omega)
    have := bound (a := rs[j].2.1) (by omega)
    omega
  · unfold listSize
    nlinarith

private theorem checkValid : DecodedInputTests.Checks (fun x : Instance × List Row =>
    Valid x.1 x.2) := by
  have x := Readable.input (Γ := Instance × List Row)
  apply DecodedInputTests.Checks.and
  · refine BusRouting.Reads.zip x.fst.snd.snd.fst x.snd
      (p := fun z j r => rowOK z.1.1 z.1.2.1 z.1.2.2.2 j r = true) ?_
    have z := Readable.input (Γ := (Instance × List Row) × Job × Row)
    have i := z.fst.fst
    have j := z.snd.fst
    have r := z.snd.snd
    have d := j.snd.snd
    have allowed := (Test.eq d i.fst).or (Test.eq d i.snd.fst)
    have ends := (Test.eq (r.fst.fst.add j.fst) r.fst.snd).and
      (Test.eq (r.snd.fst.add j.snd.fst) r.snd.snd)
    have deadline := (Test.le r.fst.snd i.snd.snd.snd).and (Test.le r.snd.snd i.snd.snd.snd)
    have order := (Test.le (r.fst.snd.add d) r.snd.fst).or (Test.le (r.snd.snd.add d) r.fst.fst)
    simp only [rowOK_iff]
    exact (allowed.and ends).and (deadline.and order)
  · refine MinimumSpanningTreeDeletingKEdges.Reads.pairwise (s := disjoint) x.snd ?_
    have z := Readable.input (Γ := Row × Row)
    have ordered {a b : Row × Row → Interval} (ha : Readable a) (hb : Readable b) :
        Test (fun y => inOrder (a y) (b y)) :=
      (Test.le ha.snd hb.fst).or (Test.le hb.snd ha.fst)
    exact (ordered z.fst.fst z.snd.fst).and (ordered z.fst.snd z.snd.snd)

end Helpers

/-- **TWO-MACHINE OPEN SHOP WITH TWO DELAY VALUES belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoMachineOpenShopTwoDelayValues_mem_NP :
    twoMachineOpenShopTwoDelayValuesDec ∈ Cslib.Complexity.NP
    := by
  have n := polyDecodable_nat
  have iv := polyDecodable_prod n n
  have input := polyDecodable_prod n (polyDecodable_prod n
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod n iv)) n))
  have cert := polyDecodable_list (polyDecodable_prod iv iv)
  refine DecodedInputTests.mem_NP_of_checks (check := Valid)
    (good := fun i => WellFormed i ∧ TwoMachineOpenShopTwoDelayValuesFeasible i)
    input cert (Polynomial.C 27 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    checkValid (fun _ _ => valid_sound) (fun x i hx h => ?_)
  · cases hx : bitDecode (α := Instance) x <;> simp [twoMachineOpenShopTwoDelayValuesDec, hx]
  · obtain ⟨rs, hr⟩ := valid_complete h.1 h.2
    exact ⟨rs, hr, by simpa using witness_length hx hr⟩

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopTwoDelayValues
