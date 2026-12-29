/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletionDefs
import CSLibExt.Complexity.NPComplete.BusRoutingMemNP
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange

/-!
# Unit jobs on eligible parallel machines: NP membership for total completion time

The certificate lists a machine and a positive **completion** time per job. Distinct pairs
exclude collisions, and strict increase along arcs certifies acyclicity as well as precedence.
The second part of the certificate repeats the time column with its sum. Checking the
sum on decoded lists avoids iterating up to the binary bound.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletion

open MultiPurposeJobShopThreeJobs (Operation opLength eligible)
open UnitFlowShopPrecedenceMakespan (Prec)
open BitstringEncoding Computability DecodedInputTests
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit
open MinimumEquivalentDigraph (size_decodeNat_le exists_polyNodupPairs)
open Readable (input)

private abbrev Input := MultipurposeParallelPrecedenceTotalCompletionInstance
private abbrev JobIndex (i : Input) := Fin i.1.2.1.length
private abbrev Slot := ℕ × ℕ

private def fits (m : ℕ) (job : List (ℕ × List ℕ)) (s : Slot) : Bool :=
  decide (job.length = 1) && decide (0 < s.2) && job.all fun o =>
    decide (o.1 = 1) && decide (s.1 ∈ o.2) && o.2.all fun a => decide (0 < a) && !decide (m < a)

private theorem fits_iff {m : ℕ} {job : List (ℕ × List ℕ)} {s : Slot} :
    fits m job s = true ↔ job.length = 1 ∧ 0 < s.2 ∧
      ∀ o ∈ job, o.1 = 1 ∧ s.1 ∈ o.2 ∧ ∀ a ∈ o.2, 1 ≤ a ∧ a ≤ m := by
  simp [fits, and_assoc, Nat.succ_le_iff]

private def Admissible (i : Input) (f : JobIndex i → Slot) : Prop :=
  0 < i.1.1 ∧ Function.Injective f ∧ (∀ j, fits i.1.1 (i.1.2.1.get j) (f j)) ∧
    (∀ a ∈ i.2, ∃ (h : a.1 < i.1.2.1.length) (k : a.2 < i.1.2.1.length),
      (f ⟨a.1, h⟩).2 < (f ⟨a.2, k⟩).2) ∧ (∑ j, (f j).2) ≤ i.1.2.2

-- Under the single-operation condition, projecting an operation to its job is a bijection.
private def jobEquiv (i : Input) (h : ∀ j : JobIndex i, (i.1.2.1.get j).length = 1) :
    Operation i.1 ≃ JobIndex i where
  toFun := Sigma.fst
  invFun j := ⟨j, ⟨0, by rw [h]; decide⟩⟩
  left_inv := by
    rintro ⟨j, k⟩
    have hk := h j
    apply Sigma.mk.inj_iff.mpr
    refine ⟨rfl, heq_of_eq ?_⟩
    apply Fin.ext
    change 0 = k.val
    omega
  right_inv _ := rfl

private theorem of_admissible {i : Input} {f : JobIndex i → Slot} (hf : Admissible i f) :
    WellFormed i ∧ MultipurposeParallelPrecedenceTotalCompletionFeasible i := by
  obtain ⟨hm, hinj, hfit, harcs, hsum⟩ := hf
  have fit (j) := fits_iff.mp (hfit j)
  have one (j) := (fit j).1
  let e := jobEquiv i one
  have op (t : Operation i.1) := (fit t.1).2.2 _ (List.get_mem _ t.2)
  have unit (t) : opLength i.1 t = 1 := (op t).1
  have pos (t : Operation i.1) := (fit t.1).2.1
  have inc {j k : JobIndex i} (h : Prec i.2 j k) : (f j).2 < (f k).2 := by
    obtain ⟨_, _, lt⟩ := harcs (j.val, k.val) h
    exact lt
  have path {j k : JobIndex i} (h : Relation.TransGen (Prec i.2) j k) : (f j).2 < (f k).2 := by
    induction h with
    | single h => exact inc h
    | tail _ h ih => exact lt_trans ih (inc h)
  refine ⟨⟨hm, ⟨rfl, ?_, ?_, ?_⟩, ?_, ?_, fun j h => (lt_irrefl _ (path h))⟩,
    fun t => (f t.1).1, fun t => (f t.1).2 - 1, ⟨fun t => (op t).2.1, ?_, ?_⟩, ?_, ?_⟩
  · intro job hj
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    exact List.ne_nil_of_length_eq_add_one (one j)
  · intro job hj o ho
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    exact List.ne_nil_of_mem ((fit j).2.2 o ho).2.1
  · intro job hj o ho
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    exact ((fit j).2.2 o ho).2.2
  · intro job hj
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hj
    exact ⟨one j, fun o ho => ((fit j).2.2 o ho).1⟩
  · intro a ha
    obtain ⟨h, k, _⟩ := harcs a ha
    exact ⟨h, k⟩
  · intro t u hne he _ _
    have hd : (f t.1).2 ≠ (f u.1).2 := fun h => hne (e.injective (hinj (Prod.ext he h)))
    simp only [unit]
    have := pos t
    have := pos u
    omega
  · intro j k l h
    have := one j
    omega
  · intro t u h
    have := inc h
    have := pos t
    simp only [unit]
    omega
  · refine le_of_eq_of_le (Fintype.sum_equiv e _ _ ?_) hsum
    intro t
    change _ = (f t.1).2
    rw [unit, Nat.sub_add_cancel (pos t)]

private theorem to_admissible {i : Input} (hw : WellFormed i)
    (hs : MultipurposeParallelPrecedenceTotalCompletionFeasible i) :
    ∃ f, Admissible i f := by
  obtain ⟨a, σ, ⟨ha, hn, _⟩, hp, hsum⟩ := hs
  have one (j : JobIndex i) := (hw.2.2.1 _ (List.get_mem _ j)).1
  have unit (t : Operation i.1) : opLength i.1 t = 1 :=
    (hw.2.2.1 _ (List.get_mem _ t.1)).2 _ (List.get_mem _ t.2)
  let e := jobEquiv i one
  let f (j : JobIndex i) : Slot := (a (e.symm j), σ (e.symm j) + 1)
  refine ⟨f, hw.1, ?_, ?_, ?_, ?_⟩
  · intro j k he
    by_contra h
    obtain ⟨hm, ht⟩ := Prod.mk.inj he
    have H := hn (e.symm j) (e.symm k) (e.symm.injective.ne h) hm
      (by rw [unit]; decide) (by rw [unit]; decide)
    rw [unit, unit] at H
    omega
  · intro j
    refine fits_iff.mpr ⟨one j, Nat.succ_pos _, ?_⟩
    intro o ho
    obtain ⟨k, rfl⟩ := List.mem_iff_get.mp ho
    have hk : (⟨j, k⟩ : Operation i.1) = e.symm j := e.injective (e.apply_symm_apply j).symm
    refine ⟨unit ⟨j, k⟩, ?_, hw.2.1.2.2.2 _ (List.get_mem _ j) _ (List.get_mem _ k)⟩
    change a (e.symm j) ∈ eligible i.1 ⟨j, k⟩
    rw [hk]
    exact ha _
  · intro arc h
    obtain ⟨hj, hk⟩ := hw.2.2.2.1 arc h
    refine ⟨hj, hk, ?_⟩
    have H := hp (e.symm ⟨arc.1, hj⟩) (e.symm ⟨arc.2, hk⟩) h
    rw [unit] at H
    exact Nat.succ_lt_succ H
  · refine le_of_eq_of_le (Fintype.sum_equiv e.symm _ _ ?_) hsum
    intro j
    rw [unit]

/-! ### Checking the two columns of the certificate -/

private abbrev Cert := List Slot × ℕ × List ℕ

private def tapeFor (ts : List ℕ) := bitEncode (ts.sum, ts)

private def accepts (i : Input) (c : Cert) : Bool :=
  let ts := c.2.2
  decide (c.1.Nodup ∧ ts.sum = c.2.1 ∧ 0 < i.1.1 ∧
    (i.1.2.1.length = c.1.length ∧ ∀ p ∈ i.1.2.1.zip c.1, fits i.1.1 p.1 p.2 = true) ∧
    c.1.map Prod.snd = ts ∧
    (∀ a ∈ i.2, a.1 < ts.length ∧ a.2 < ts.length ∧ ts.getD a.1 0 < ts.getD a.2 0) ∧
    c.2.1 ≤ i.1.2.2)

private theorem fits_zip_iff (i : Input) (S : List Slot) :
    (i.1.2.1.length = S.length ∧ ∀ p ∈ i.1.2.1.zip S, fits i.1.1 p.1 p.2 = true) ↔
      List.Forall₂ (fun job s => fits i.1.1 job s = true) i.1.2.1 S := by
  simp only [List.forall₂_iff_zip, Prod.forall]

-- The executable entry point for raw input and certificate examples.
private def verify (q : List Bool × List Bool) : Bool :=
  match bitDecode q.1, bitDecode q.2 with
  | some i, some c => accepts i c
  | _, _ => false

private theorem checksAccepts : Checks (fun p : Input × Cert => accepts p.1 p.2 = true) := by
  simp only [accepts, decide_eq_true_eq, fits_zip_iff]
  have h := input (Γ := Input × Cert)
  have slots := h.snd.fst
  have ts := h.snd.snd.snd
  apply Test.and
  · obtain ⟨_, ht, et⟩ := exists_polyNodupPairs
    obtain ⟨_, hs, es⟩ := slots
    exact ⟨_, hs.comp ht, fun s p hp => et _ _ (es s p hp)⟩
  apply Test.and (Test.eq ts.sum h.snd.snd.fst)
  apply Test.and (Test.lt (.const 0) h.fst.fst.fst)
  apply Test.and
  · apply BusRouting.Reads.zip h.fst.fst.snd.fst slots
    simp only [fits_iff]
    apply Test.and (Test.eq input.snd.fst.len (.const 1))
    apply Test.and (Test.lt (.const 0) input.snd.snd.snd)
    apply Test.all input.snd.fst
    apply Test.and (Test.eq input.snd.fst (.const 1))
    apply Test.and (Test.mem input.fst.snd.snd.fst input.snd.snd)
    apply Test.all input.snd.snd
    exact (Test.le (.const 1) input.snd).and (Test.le input.snd h.fst.fst.fst.lift.lift.lift)
  apply Test.and
  · simp only [← List.forall₂_eq_eq_eq (α := ℕ), List.forall₂_map_left_iff]
    apply BusRouting.Reads.zip slots ts
    exact Test.eq input.snd.fst.snd input.snd.snd
  apply Test.and
  · apply Test.all h.fst.snd
    apply Test.and (Test.lt input.snd.fst ts.len.lift)
    apply Test.and (Test.lt input.snd.snd ts.len.lift)
    exact Test.lt (ts.lift.get input.snd.fst 0) (ts.lift.get input.snd.snd 0)
  exact Test.le h.snd.snd.fst h.fst.fst.snd.snd

private theorem jobs_iff (i : Input) (S : List Slot) :
    List.Forall₂ (fun job s => fits i.1.1 job s = true) i.1.2.1 S ↔
      ∃ f : JobIndex i → Slot, S = List.ofFn f ∧ ∀ j, fits i.1.1 (i.1.2.1.get j) (f j) := by
  rw [List.forall₂_iff_get]
  constructor
  · rintro ⟨hlen, h⟩
    refine ⟨fun j => S[j.val]'(hlen ▸ j.isLt), ?_, fun j => h _ j.isLt _⟩
    apply List.ext_getElem (by simp [hlen])
    intro k hk hk'
    simp
  · rintro ⟨f, rfl, h⟩
    refine ⟨by simp, fun k hk hk' => ?_⟩
    rw [List.get_ofFn]
    exact h ⟨k, hk⟩

private theorem arcs_iff {n : ℕ} (t : Fin n → ℕ) (a : ℕ × ℕ) :
    (a.1 < (List.ofFn t).length ∧ a.2 < (List.ofFn t).length ∧
      (List.ofFn t).getD a.1 0 < (List.ofFn t).getD a.2 0) ↔
      ∃ (h : a.1 < n) (k : a.2 < n), t ⟨a.1, h⟩ < t ⟨a.2, k⟩ := by
  by_cases h : a.1 < n <;> by_cases k : a.2 < n <;>
    simp [List.getD_eq_getElem?_getD, h, k]

private def certificate {i : Input} (f : JobIndex i → Slot) : Cert :=
  let ts := List.ofFn fun j => (f j).2
  (List.ofFn f, ts.sum, ts)

private theorem accepts_iff (i : Input) (c : Cert) :
    accepts i c = true ↔ ∃ f, Admissible i f ∧ c = certificate f := by
  obtain ⟨S, b, ts⟩ := c
  simp only [accepts, decide_eq_true_eq, fits_zip_iff, jobs_iff i]
  constructor
  · rintro ⟨hn, rfl, hpos, ⟨f, rfl, hf⟩, rfl, harc, hb⟩
    rw [List.map_ofFn] at harc hb ⊢
    rw [List.sum_ofFn] at hb
    exact ⟨f, ⟨hpos, List.nodup_ofFn.mp hn, hf, fun a ha => (arcs_iff _ a).mp (harc a ha), hb⟩,
      rfl⟩
  · rintro ⟨f, ⟨hpos, hinj, hf, harc, hb⟩, he⟩
    obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    exact ⟨List.nodup_ofFn.mpr hinj, rfl, hpos, ⟨f, rfl, hf⟩, List.map_ofFn,
      fun a ha => (arcs_iff _ a).mpr (harc a ha), by rw [List.sum_ofFn]; exact hb⟩

open Polynomial BinaryNatEncoding

-- The bound is in the bit length of the actual input, not the magnitudes of m or K.
private theorem certificate_length {x : List Bool} {i : Input} (hx : bitDecode x = some i)
    {f : JobIndex i → Slot} (hf : Admissible i f) :
    (bitEncode (certificate f)).length ≤ (C 24 * (X + 1) ^ 2 : Polynomial ℕ).eval x.length := by
  have hmp := (decode_pair_fields hx).1
  obtain ⟨hm, hr⟩ := decode_pair_fields hmp
  have hk := (decode_pair_fields hr).2
  have hn := decoded_middle_list_length_le hmp
  have hl := length_frames x
  have hm' := size_decodeNat_le (firstFrame (firstFrame x))
  have hk' := size_decodeNat_le (afterFrame (afterFrame (firstFrame x)))
  rw [Option.some.inj hm] at hm'
  rw [Option.some.inj hk] at hk'
  have := length_frames (firstFrame x)
  have := length_frames (afterFrame (firstFrame x))
  have n : i.1.2.1.length ≤ x.length := hn.trans (by omega)
  have m : i.1.1.size ≤ x.length + 1 := hm'.trans (by omega)
  have k : i.1.2.2.size ≤ x.length + 1 := hk'.trans (by omega)
  let ts := List.ofFn fun j => (f j).2
  have total : ts.sum ≤ i.1.2.2 := by
    unfold ts
    rw [List.sum_ofFn]
    exact hf.2.2.2.2
  have time (t : ℕ) (ht : t ∈ ts) : t.size ≤ x.length + 1 :=
    (Nat.size_le_size ((List.le_sum_of_mem ht).trans total)).trans k
  have machine (j : JobIndex i) : (f j).1.size ≤ x.length + 1 := by
    obtain ⟨h, _, H⟩ := fits_iff.mp (hf.2.2.1 j)
    obtain ⟨o, ho⟩ := List.exists_mem_of_ne_nil _ (List.ne_nil_of_length_eq_add_one h)
    obtain ⟨_, ha, hb⟩ := H o ho
    exact (Nat.size_le_size (hb _ ha).2).trans m
  have slots : (bitEncode (List.ofFn f)).length ≤ x.length * (2 * (3 * x.length + 4) + 1) := by
    apply le_trans (length_bitEncode_list_le (m := 3 * x.length + 4) ?_)
    · exact Nat.mul_le_mul_right _ (by simpa using n)
    intro a ha
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
    rw [length_bitEncode_prod, length_bitEncode, length_bitEncode]
    have := machine j
    have := time (f j).2 (List.mem_ofFn.mpr ⟨j, rfl⟩)
    omega
  have times := (list_nat_encode_length_le ts _ time).trans
    (Nat.mul_le_mul_right _ (show ts.length ≤ x.length by simpa [ts] using n))
  have sumSize := (Nat.size_le_size total).trans k
  change (delimit (bitEncode (List.ofFn f)) ++ tapeFor ts).length ≤ _
  simp only [tapeFor, length_bitEncode_prod, List.length_append, length_delimit, length_bitEncode,
    eval_mul, eval_C, eval_pow, eval_add, eval_X, eval_one]
  nlinarith

/-- **`PMPM|prec; pᵢ = 1|∑Cᵢ` belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem multipurposeParallelPrecedenceTotalCompletion_mem_NP :
    multipurposeParallelPrecedenceTotalCompletionDec ∈ Cslib.Complexity.NP := by
  classical
  have hi : PolyDecodable Input := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  have hc : PolyDecodable Cert := by
    repeat' first | exact polyDecodable_nat | apply polyDecodable_prod | apply polyDecodable_list
  refine mem_NP_of_checks (check := fun i c => accepts i c = true)
    (good := fun i => WellFormed i ∧ MultipurposeParallelPrecedenceTotalCompletionFeasible i)
    hi hc (C 24 * (X + 1) ^ 2) (fun x => ?_) checksAccepts (fun i c h => ?_) (fun x i hx hg => ?_)
  · cases hx : bitDecode (α := Input) x <;>
      simp [multipurposeParallelPrecedenceTotalCompletionDec, hx]
  · obtain ⟨f, hf, -⟩ := (accepts_iff i c).mp h
    exact of_admissible hf
  · obtain ⟨f, hf⟩ := to_admissible hg.1 hg.2
    exact ⟨certificate f, (accepts_iff _ _).mpr ⟨f, hf, rfl⟩, certificate_length hx hf⟩

end MetaMathlibExt.Complexity.NPComplete.MultipurposeParallelPrecedenceTotalCompletion
