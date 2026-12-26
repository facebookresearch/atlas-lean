/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.RectilinearSteinerTree.Certificate
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdgesMemNP
import CSLibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraphMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import CSLibExt.Computability.Complexity.PolynomialEncoding.NatPair
import Mathlib.Tactic.Linarith

/-!
# Polynomial verification of rectilinear Steiner trees

Read the two ends of each edge as signed coordinates. Moving the smaller cross sums
to the opposite side of the cost equation leaves just binary addition and comparison.
The number of records is quadratic and every field has polynomial bit length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open MetaMathlibExt.Complexity.NPComplete.MinimumSpanningTreeDeletingKEdges
open MetaMathlibExt.Complexity.NPComplete.MaximumWeightConnectedSubgraph
  (size_decodeNat_le length_encode_list_le)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open Cslib.Complexity.PolynomialEncoding FrameLoop StreamScan ListChecks
open Rooted

private abbrev Inputs := RectilinearSteinerTreeInstance × Code × List Entry

variable {X : Type} [BitstringEncoding X]

/-- Lift `polyEncodeAdd` to the two natural fields read from a decoded input. -/
private theorem readsAdd {a b : X → ℕ} (ha : Reads a) (hb : Reads b) :
    Reads (fun x ↦ a x + b x) := by
  obtain ⟨_, h, e⟩ := ha
  obtain ⟨_, k, d⟩ := hb
  refine ⟨_, polyEncodeAdd h k, fun hx ↦ ?_⟩
  rw [Option.some.inj (e hx), Option.some.inj (d hx)]
  exact bitDecode_bitEncode _

/-- Choose both extrema of two binary fields with `polyIte` and `polyNatLt`. -/
private theorem readsMinMax {a b : X → ℕ} (ha : Reads a) (hb : Reads b) :
    Reads (fun x ↦ min (a x) (b x)) ∧ Reads (fun x ↦ max (a x) (b x)) := by
  obtain ⟨_, h, e⟩ := ha
  obtain ⟨_, k, d⟩ := hb
  refine ⟨⟨_, polyIte (polyNatLt h k) h k, ?_⟩, ⟨_, polyIte (polyNatLt h k) k h, ?_⟩⟩ <;>
    intro s x hx <;> simp only [decide_eq_true_eq, Option.some.inj (e hx),
      Option.some.inj (d hx)] <;> split <;> (first | rw [e hx] | rw [d hx]) <;> congr 1 <;> omega

/-- Apply `Reads.eq` to the four natural fields of the two codes using `Tests.and`. -/
private theorem testCode {a b : X → Code} (ha : Reads a) (hb : Reads b) :
    Tests (fun x ↦ a x = b x) := by
  refine (((ha.fst.fst.eq hb.fst.fst).and (ha.fst.snd.eq hb.fst.snd)).and
    ((ha.snd.fst.eq hb.snd.fst).and (ha.snd.snd.eq hb.snd.snd))).congr ?_
  intro x
  simp only [Prod.ext_iff]

private theorem testSite {a b : X → Code} (ha : Reads a) (hb : Reads b) :
    Tests (fun x ↦ site (a x) = site (b x)) := by
  refine (((readsAdd ha.fst.fst hb.fst.snd).eq (readsAdd hb.fst.fst ha.fst.snd)).and
    ((readsAdd ha.snd.fst hb.snd.snd).eq (readsAdd hb.snd.fst ha.snd.snd))).congr ?_
  intro x
  simp only [site, Prod.mk.injEq, toInt]
  omega

private theorem testStep : Tests (fun x : Entry × Entry ↦ step x.1 x.2) := by
  have q := Reads.input (α := Entry × Entry)
  have a := q.fst.fst.fst.fst
  have b := q.fst.fst.fst.snd
  obtain ⟨xl, xh⟩ := readsMinMax (readsAdd a.fst.fst b.fst.snd) (readsAdd b.fst.fst a.fst.snd)
  obtain ⟨yl, yh⟩ := readsMinMax (readsAdd a.snd.fst b.snd.snd) (readsAdd b.snd.fst a.snd.snd)
  refine ((readsAdd (readsAdd q.fst.snd xl) yl).eq (readsAdd (readsAdd q.snd.snd xh) yh)).congr ?_
  intro x
  rw [step, decide_eq_true_iff]
  simp only [len, site, rectilinear, toInt, abs_eq_max_neg]
  omega

/-- Apply `polyChainToRaw` with the signed cost test on consecutive entries. -/
private theorem testChain {l : X → List Entry} (hl : Reads l) :
    Tests (fun x ↦ chainTo step (l x) 0) := by
  obtain ⟨f, hf, spec⟩ := testStep
  obtain ⟨g, hg, eg⟩ := hl
  let P (_ u v : Bits) := f (delimit u ++ v)
  have hp : IsPolyTime (fun s ↦
      P (firstFrame s) (firstFrame (afterFrame s)) (afterFrame (afterFrame s))) :=
    (polyPack (polyAfterFrame.comp polyFirstFrame) (polyAfterFrame.comp polyAfterFrame)).comp hf
  refine ⟨_, polyChainToRaw hp (polyConst []) hg (polyConst (bitEncode (0 : Entry))), ?_⟩
  intro s x hx
  have eq (u v : Bits) (a b : Entry) (hu : bitDecode u = some a) (hv : bitDecode v = some b) :
      P [] u v = step a b := Bool.eq_iff_iff.mpr (spec (pack_ok hu hv))
  rw [chainToRaw_eq (eg hx) (bitDecode_bitEncode (0 : Entry)) eq]

private theorem testEntries :
    Tests (fun x : Inputs ↦ WellFormed x.1 ∧ accepts x.1 x.2.1 x.2.2) := by
  have h := Reads.input (α := Inputs)
  have c := h.snd.snd
  have e := (Reads.input (α := Inputs × Entry)).snd
  have u := (Reads.input (α := (Inputs × Entry) × Entry)).snd
  have parent := (testCode e.fst.fst.snd (h.snd.fst.pre (γ := Entry))).neg
  have existsParent := (c.pre (γ := Entry)).existsMem
    (r := fun x u ↦ u.1.1.1 = x.2.1.1.2 ∧ u.1.2 < x.2.1.2)
    ((testCode u.fst.fst.fst e.fst.fst.snd.pre).and (u.fst.snd.lt e.fst.snd.pre))
  have checks := c.all (r := fun x e ↦ e.2 ≤ x.1.2 ∧
    ¬ (e.1.1.2 ≠ x.2.1 ∧ ¬ ∃ u ∈ x.2.2, u.1.1.1 = e.1.1.2 ∧ u.1.2 < e.1.2))
    ((e.snd.le h.fst.snd.pre).and (parent.and existsParent.neg).neg)
  have cov := h.fst.fst.all (r := fun x z ↦ ∃ e ∈ x.2.2, site e.1.1.1 = site z)
    ((c.pre (γ := Code)).existsMem (r := fun x e ↦ site e.1.1.1 = site x.2)
      (testSite (Reads.input (α := (Inputs × Code) × Entry)).snd.fst.fst.fst
        (Reads.input (α := Inputs × Code)).snd.pre))
  refine (((Reads.const 0).lt h.fst.snd).and (((testChain c).and checks).and cov)).congr ?_
  intro x
  simp only [WellFormed, accepts, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    Bool.or_eq_true, decide_eq_true_eq]
  simp only [not_and_or, not_not]

private theorem machine :
    ∃ V : Bits × Bits → Bool, IsPolyTime V ∧ ∀ x w, V (x, w) ↔
      ∃ i r c, bitDecode x = some i ∧ bitDecode w = some (r, c) ∧ WellFormed i ∧
        accepts i r c := by
  obtain ⟨F, hf, spec⟩ := testEntries
  let V := fun q : Bits × Bits ↦
    (bitDecode (α := RectilinearSteinerTreeInstance) q.1).isSome &&
    (bitDecode (α := Code × List Entry) q.2).isSome && F (delimit q.1 ++ q.2)
  refine ⟨V, ?_, ?_⟩
  · have pair := polyDecodable_prod polyDecodable_nat polyDecodable_nat
    have code : PolyDecodable Code := polyDecodable_prod pair pair
    have hinst := polyDecodable_prod (polyDecodable_list code) polyDecodable_nat
    have link : PolyDecodable Link := polyDecodable_prod (polyDecodable_prod code code)
      polyDecodable_nat
    have cert := polyDecodable_prod code (polyDecodable_list (polyDecodable_prod link
      polyDecodable_nat))
    have hu : IsPolyTime unframeBits := polyBlocks _ _ _
    have a := polyFirstFrame.comp hu
    have b := polyAfterFrame.comp hu
    have h := IsPolyTime.combine Bool.and
      (IsPolyTime.combine Bool.and (hinst _ a) (cert _ b)) ((polyPack a b).comp hf)
    refine polyFromRaw h ?_
    rintro ⟨x, w⟩
    have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
    simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
      unframeBits_encode, V]
  · intro x w
    simp only [V, Bool.and_eq_true]
    constructor
    · rintro ⟨⟨hi, hc⟩, hv⟩
      obtain ⟨i, hx⟩ := Option.isSome_iff_exists.mp hi
      obtain ⟨⟨r, c⟩, hw⟩ := Option.isSome_iff_exists.mp hc
      exact ⟨i, r, c, hx, hw, (spec (pack_ok hx hw)).mp hv⟩
    · rintro ⟨i, r, c, hx, hw, hv⟩
      exact ⟨⟨by simp [hx], by simp [hw]⟩, (spec (pack_ok hx hw)).mpr hv⟩

private theorem certShort {x : Bits} {i : RectilinearSteinerTreeInstance}
    (hx : bitDecode x = some i) (h : RectilinearSteinerTreeFeasible i) :
    ∃ r c, accepts i r c ∧ (bitEncode (r, c)).length ≤ 1000 * (x.length + 1) ^ 4 := by
  let width (p : ℕ × ℕ) := p.1.size + p.2.size
  let size (z : Code) := max (width z.1) (width z.2)
  have hl := decoded_fst_list_length_le hx
  obtain ⟨p, t, hx', hp, ht⟩ := decoded_pair_parts hx
  have plen : x.length = 2 * p.length + 1 + t.length := by
    rw [hx', List.length_append, length_delimit]
  have kb : i.2.size ≤ x.length + 1 := by
    have h := size_decodeNat_le t
    rw [Option.some.inj ht] at h
    omega
  have small : ∀ z ∈ i.1, size z ≤ x.length + 1 := by
    have localBound (b : Bits) (z : Code) (hz : bitDecode b = some z) :
        size z - 1 ≤ b.length := by
      obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts hz
      have left := NatPair.decoded_payload_length_le hu
      have right := NatPair.decoded_payload_length_le hv
      simp only [BinaryNatEncoding.length_encodeNat] at left right
      rw [List.length_append, length_delimit]
      exact Nat.sub_le_iff_le_add.mpr (max_le (left.trans (by omega)) (right.trans (by omega)))
    have sum := sum_le_of_decode (fun z ↦ size z - 1) localBound hp
    intro z hz
    have := (List.le_sum_of_mem
      (List.mem_map_of_mem (f := fun z ↦ size z - 1) hz)).trans sum
    omega
  have recombine (a : Code) (ha : a ∈ i.1) (b : Code) (hb : b ∈ i.1) :
      size (a.1, b.2) ≤ x.length + 1 :=
    max_le ((le_max_left _ _).trans (small a ha)) ((le_max_right _ _).trans (small b hb))
  obtain ⟨r, c, pass, hc, hr, fields⟩ := cert_complete h (fun z ↦ size z ≤ x.length + 1)
    (by simp [size, width]) recombine
  have siteBound (z : Code) (hz : size z ≤ x.length + 1) :
      (bitEncode z).length ≤ 6 * x.length + 10 := by
    change (delimit (bitEncode z.1) ++ bitEncode z.2).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length]
    simp only [size, width] at hz
    omega
  have square := Nat.pow_le_pow_left hl 2
  have entryBound (e : Entry) (he : e ∈ c) :
      (bitEncode e).length ≤ 200 * (x.length + 1) ^ 2 := by
    obtain ⟨ha, hb, hd, hk⟩ := fields e he
    have ha' := siteBound _ ha
    have hb' := siteBound _ hb
    have hd' : e.1.2.size ≤ x.length ^ 2 :=
      (Nat.size_le_size (hd.trans square)).trans (Nat.size_le.mpr Nat.lt_two_pow_self)
    have hk' := (Nat.size_le_size hk).trans kb
    change (delimit (delimit (delimit (bitEncode e.1.1.1) ++ bitEncode e.1.1.2) ++
      bitEncode e.1.2) ++ bitEncode e.2).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    nlinarith
  have count : c.length ≤ (x.length + 1) ^ 2 := by nlinarith
  have length := (length_encode_list_le _ c entryBound).trans (Nat.mul_le_mul_right _ count)
  refine ⟨r, c, pass, ?_⟩
  change (delimit (bitEncode r) ++ bitEncode c).length ≤ _
  rw [List.length_append, length_delimit]
  nlinarith [siteBound _ hr]

/-- The bitstring language of integer rectilinear Steiner trees with a positive budget
belongs to NP, with malformed encodings rejected. -/
public theorem rectilinearSteinerTree_mem_NP :
    rectilinearSteinerTreeDec ∈ MetaMathlibExt.ComplexityTheory.NP := by
  classical
  obtain ⟨V, time, spec⟩ := machine
  refine ⟨Polynomial.C 1000 * (Polynomial.X + 1) ^ 4, V, time, fun x ↦ ?_⟩
  constructor
  · cases hx : bitDecode (α := RectilinearSteinerTreeInstance) x with
    | none => simp [rectilinearSteinerTreeDec, hx]
    | some i =>
      simp only [rectilinearSteinerTreeDec, hx, decide_eq_true_eq]
      rintro ⟨wf, h⟩
      obtain ⟨r, c, hc, bound⟩ := certShort hx h
      exact ⟨bitEncode (r, c), by simpa using bound,
        (spec _ _).mpr ⟨i, r, c, hx, bitDecode_bitEncode _, wf, hc⟩⟩
  · rintro ⟨w, -, hw⟩
    obtain ⟨i, r, c, hx, -, wf, hc⟩ := (spec x w).mp hw
    simp only [rectilinearSteinerTreeDec, hx, decide_eq_true_eq]
    exact ⟨wf, cert_sound hc⟩

end MetaMathlibExt.Complexity.NPComplete.RectilinearSteinerTree
