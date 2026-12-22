/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.SingleMachineWeightedCompletionWithRejectionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryArithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Single-machine weighted completion with rejection belongs to NP

The witness supplies indices for the verification loops, acceptance flags, start times and
prefix costs in input order. Closure under successor up to the job count forces coverage even
when indices repeat. Each step checks the increase in the prefix cost by binary arithmetic;
there is no loop up to the numerical budget. A pairwise check excludes overlaps.

Zero weights mean that the budget need not bound start times. Cap each start by the total
processing time of earlier accepted jobs to obtain a witness of quadratic bit length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.SingleMachineWeightedCompletionWithRejection

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyFromRaw)
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)

private abbrev Bits := List Bool
private abbrev Instance := SingleMachineWeightedCompletionWithRejectionInstance

-- The three data columns are total lookups: even a malformed column defines a schedule
-- candidate, since a missing frame gives zero. Only the index list needs a decoding check.
private def chosen (w : Bits) (j : ℕ) : Bool :=
  decide (0 < decodeNat (frameAt (encodeNat j) (firstFrame (afterFrame w))))

private def start (w : Bits) (j : ℕ) : Bits :=
  frameAt (encodeNat j) (firstFrame (afterFrame (afterFrame w)))

private def budget (w : Bits) (j : ℕ) : Bits :=
  frameAt (encodeNat j) (afterFrame (afterFrame (afterFrame w)))

private def entry (x : Bits) (j : ℕ) : Bits := frameAt (encodeNat j) (firstFrame x)

private def finish (x w : Bits) (j : ℕ) : Bits :=
  encodeNat (decodeNat (start w j) + decodeNat (firstFrame (entry x j)))

private def charge (x w : Bits) (j : ℕ) : Bits :=
  if chosen w j then
    encodeNat (decodeNat (firstFrame (afterFrame (entry x j))) * decodeNat (finish x w j))
  else afterFrame (afterFrame (entry x j))

private def apart (x w : Bits) (j k : ℕ) : Bool :=
  decide (j = k) || !chosen w j || !chosen w k ||
    !decide (decodeNat (start w k) < decodeNat (finish x w j)) ||
    !decide (decodeNat (start w j) < decodeNat (finish x w k))

private def covered (x w a : Bits) : Bool :=
  !frameLt a (firstFrame x) ||
    anyF (fun u v => decide (decodeNat u = decodeNat v)) a (firstFrame w)

private def row (x w : Bits) (j : ℕ) : Bool :=
  frameLt (encodeNat j) (firstFrame x) && covered x w (encodeNat (j + 1)) &&
    decide (0 < decodeNat (firstFrame (entry x j))) &&
    !decide (decodeNat (budget w (j + 1)) < decodeNat (budget w j) + decodeNat (charge x w j)) &&
    !decide (decodeNat (afterFrame x) < decodeNat (budget w (j + 1))) &&
    allF (fun c b => apart (firstFrame c) (firstFrame (afterFrame c))
      (decodeNat (afterFrame (afterFrame c))) (decodeNat b))
      (delimit x ++ (delimit w ++ encodeNat j)) (firstFrame w)

private def verify (p : Bits × Bits) : Bool :=
  (bitDecode (α := Instance) p.1).isSome && (bitDecode (α := List ℕ) (firstFrame p.2)).isSome &&
    covered p.1 p.2 [] && allF (fun c b => row (firstFrame c) (afterFrame c) (decodeNat b))
      (delimit p.1 ++ p.2) (firstFrame p.2)

/-! ## Polynomial time on all inputs -/

private theorem polyCovered {x w a : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w)
    (ha : IsPolyTime a) : IsPolyTime fun s => covered (x s) (w s) (a s) :=
  combine Bool.or (polyNotB (polyFrameLt ha (hx.comp polyFirstFrame)))
    (polyAnyF (P := fun u v => decide (decodeNat u = decodeNat v))
      (polyNatEq polyFirstFrame polyAfterFrame) ha (hw.comp polyFirstFrame))

private theorem polyChosen {w j : Bits → Bits} (hw : IsPolyTime w) (hj : IsPolyTime j) :
    IsPolyTime fun s => chosen (w s) (decodeNat (j s)) :=
  polyNatLt (polyConst []) (polyFrameAt (polyEncodeAdd hj (polyConst []))
    ((hw.comp polyAfterFrame).comp polyFirstFrame))

private theorem polyStart {w j : Bits → Bits} (hw : IsPolyTime w) (hj : IsPolyTime j) :
    IsPolyTime fun s => start (w s) (decodeNat (j s)) :=
  polyFrameAt (polyEncodeAdd hj (polyConst []))
    (((hw.comp polyAfterFrame).comp polyAfterFrame).comp polyFirstFrame)

private theorem polyApart : IsPolyTime fun s => apart (firstFrame (firstFrame s))
    (firstFrame (afterFrame (firstFrame s))) (decodeNat (afterFrame (afterFrame (firstFrame s))))
    (decodeNat (afterFrame s)) := by
  have hw := (polyFirstFrame.comp polyAfterFrame).comp polyFirstFrame
  have hj := (polyFirstFrame.comp polyAfterFrame).comp polyAfterFrame
  have hk := polyAfterFrame
  have hp := (polyFirstFrame.comp polyFirstFrame).comp polyFirstFrame
  have hf {a : Bits → Bits} (ha : IsPolyTime a) :=
    polyEncodeAdd (polyStart hw ha)
      ((polyFrameAt (polyEncodeAdd ha (polyConst [])) hp).comp polyFirstFrame)
  exact combine Bool.or (combine Bool.or (combine Bool.or
    (combine Bool.or (polyNatEq hj hk) (polyNotB (polyChosen hw hj)))
    (polyNotB (polyChosen hw hk))) (polyNotB (polyNatLt (polyStart hw hk) (hf hj))))
    (polyNotB (polyNatLt (polyStart hw hj) (hf hk)))

private theorem polyLtAdd {a b d : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hd : IsPolyTime d) : IsPolyTime fun s =>
      decide (decodeNat (a s) < decodeNat (b s) + decodeNat (d s)) := by
  simpa only [decode_encodeNat] using polyNatLt ha (polyEncodeAdd hb hd)

private theorem polyRow : IsPolyTime fun s => row (firstFrame (firstFrame s))
    (afterFrame (firstFrame s)) (decodeNat (afterFrame s)) := by
  have hx := polyFirstFrame.comp polyFirstFrame
  have hw := polyFirstFrame.comp polyAfterFrame
  have hj := polyEncodeAdd polyAfterFrame (polyConst [])
  have hn := polyEncodeAdd polyAfterFrame (polyConst (encodeNat 1))
  have hitems := hx.comp polyFirstFrame
  have he := polyFrameAt hj hitems
  have hp := he.comp polyFirstFrame
  have hc := polyIte (polyChosen hw polyAfterFrame)
    (polyEncodeMul ((he.comp polyAfterFrame).comp polyFirstFrame)
      (polyEncodeAdd (polyStart hw polyAfterFrame) hp))
    ((he.comp polyAfterFrame).comp polyAfterFrame)
  have hb := ((hw.comp polyAfterFrame).comp polyAfterFrame).comp polyAfterFrame
  have hcost := polyLtAdd (polyFrameAt hn hb) (polyFrameAt hj hb) hc
  have hfirst := combine Bool.and (polyFrameLt hj hitems) (polyCovered hx hw hn)
  exact combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and hfirst (polyNatLt (polyConst []) hp)) (polyNotB hcost))
    (polyNotB (polyNatLt (hx.comp polyAfterFrame) (polyFrameAt hn hb))))
    (polyAllF (P := fun c b => apart (firstFrame c) (firstFrame (afterFrame c))
      (decodeNat (afterFrame (afterFrame c))) (decodeNat b)) polyApart
        (polyPack hx (polyPack hw hj)) (hw.comp polyFirstFrame))

private theorem pair_frame {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) : bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hi : PolyDecodable Instance := polyDecodable_prod (polyDecodable_list
    (polyDecodable_prod polyDecodable_nat (polyDecodable_prod polyDecodable_nat polyDecodable_nat)))
      polyDecodable_nat
  have hd := combine Bool.and (hi _ hx) (polyDecodable_list polyDecodable_nat _
    (hw.comp polyFirstFrame))
  have hr := polyAllF (P := fun c b => row (firstFrame c) (afterFrame c) (decodeNat b))
    polyRow (polyPack hx hw) (hw.comp polyFirstFrame)
  refine polyFromRaw (combine Bool.and (combine Bool.and hd (polyCovered hx hw (polyConst [])))
    hr) ?_
  rintro ⟨x, w⟩
  simp [verify, pair_frame, StreamScan.unframeBits_encode]

/-! ## Coverage and decoded checks -/

variable {x w : Bits} {i : Instance} {ids : List ℕ}

private theorem covered_iff (hx : bitDecode x = some i) (hw : bitDecode (firstFrame w) = some ids)
    (a : Bits) : covered x w a ↔ (decodeNat a < i.1.length → decodeNat a ∈ ids) := by
  unfold covered
  rw [frameLt_decode (decode_pair_fields hx).1, anyF_decode (Q := fun j => decide (decodeNat a = j))
    hw (fun _ _ hb => by rw [show decodeNat _ = _ from Option.some.inj hb])]
  simp [imp_iff_not_or]

private theorem verify_iff (hx : bitDecode x = some i) (hw : bitDecode (firstFrame w) = some ids) :
    verify (x, w) ↔ (0 < i.1.length → 0 ∈ ids) ∧ ∀ j ∈ ids, j < i.1.length ∧
      (j + 1 < i.1.length → j + 1 ∈ ids) ∧ 0 < decodeNat (firstFrame (entry x j)) ∧
      decodeNat (budget w j) + decodeNat (charge x w j) ≤ decodeNat (budget w (j + 1)) ∧
      decodeNat (budget w (j + 1)) ≤ i.2 ∧ ∀ k ∈ ids, apart x w j k := by
  have hk : decodeNat (afterFrame x) = i.2 := Option.some.inj (decode_pair_fields hx).2
  simp only [verify, hx, hw, Option.isSome_some, Bool.true_and, Bool.and_eq_true]
  rw [covered_iff hx hw, allF_decode (Q := row x w) hw (by
    intro b j h
    have he : decodeNat b = j := Option.some.inj h
    simp only [firstFrame_delimit, afterFrame_delimit, he]), List.all_eq_true]
  refine and_congr Iff.rfl (forall_congr' fun j => forall_congr' fun _ => ?_)
  unfold row
  rw [allF_decode (Q := apart x w j) hw (by
    intro b k h
    have he : decodeNat b = k := Option.some.inj h
    simp only [firstFrame_delimit, afterFrame_delimit, decode_encodeNat, he])]
  simp only [Bool.and_eq_true, and_assoc, covered_iff hx hw,
    frameLt_decode (decode_pair_fields hx).1, decode_encodeNat, decide_eq_true_eq,
    Bool.not_eq_true', decide_eq_false_iff_not, not_lt, hk, List.all_eq_true]

private def cost (i : Instance) (S : Finset (Job i)) (σ : Job i → ℕ) (j : Job i) : ℕ :=
  if j ∈ S then weight i j * (σ j + processingTime i j) else penalty i j

private theorem sum_cost (S : Finset (Job i)) (σ : Job i → ℕ) :
    ∑ j, cost i S σ j = ∑ j ∈ S, weight i j * (σ j + processingTime i j) +
      ∑ j ∈ Sᶜ, penalty i j := by
  rw [← Finset.sum_add_sum_compl S]
  exact congrArg₂ (· + ·) (Finset.sum_congr rfl fun j hj => ite_eq_left hj)
    (Finset.sum_congr rfl fun j hj => ite_eq_right (Finset.mem_compl.mp hj))

private theorem fields (hx : bitDecode x = some i) (j : Job i) :
    decodeNat (firstFrame (entry x j)) = processingTime i j ∧
    decodeNat (firstFrame (afterFrame (entry x j))) = weight i j ∧
    decodeNat (afterFrame (afterFrame (entry x j))) = penalty i j := by
  have he : bitDecode (entry x j) = some (i.1.get j) := by
    have h := frameAt_decode (decode_pair_fields hx).1 (j := encodeNat j.val)
      (by simp)
    simpa [entry, List.get_eq_getElem] using h
  obtain ⟨hp, hr⟩ := decode_pair_fields he
  obtain ⟨hw, he⟩ := decode_pair_fields hr
  exact ⟨Option.some.inj hp, Option.some.inj hw, Option.some.inj he⟩

variable {S : Finset (Job i)} {σ : Job i → ℕ}

private theorem charge_eq (hx : bitDecode x = some i) (j : Job i)
    (hs : chosen w j ↔ j ∈ S) (ht : decodeNat (start w j) = σ j) :
    decodeNat (charge x w j) = cost i S σ j := by
  obtain ⟨hp, hw, he⟩ := fields hx j
  simp only [charge, finish, hs, ht, hp, hw, he, decode_encodeNat, cost, apply_ite decodeNat]

private theorem apart_iff (hx : bitDecode x = some i) (hs : ∀ j : Job i, chosen w j ↔ j ∈ S)
    (ht : ∀ j : Job i, decodeNat (start w j) = σ j) (j k : Job i) :
    apart x w j k ↔ (j ≠ k → j ∈ S → k ∈ S →
      σ j + processingTime i j ≤ σ k ∨ σ k + processingTime i k ≤ σ j) := by
  simp only [apart, finish, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    ← Bool.not_eq_true, hs, ht, decode_encodeNat, (fields hx j).1, (fields hx k).1,
    Fin.val_inj, not_lt]
  tauto

private def spent (S : Finset (Job i)) (σ : Job i → ℕ) (n : ℕ) : ℕ :=
  ∑ j : Job i with j.val < n, cost i S σ j

private theorem spent_next (S : Finset (Job i)) (σ : Job i → ℕ) (j : Job i) :
    spent S σ (j.val + 1) = spent S σ j + cost i S σ j := by
  have h : Finset.univ.filter (fun k : Job i => k.val < j.val + 1) =
      insert j (Finset.univ.filter fun k : Job i => k.val < j.val) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  unfold spent
  rw [h, Finset.sum_insert (by simp), add_comm]

private theorem sound (hx : bitDecode x = some i) (hw : bitDecode (firstFrame w) = some ids)
    (hv : verify (x, w)) :
    WellFormed i ∧ SingleMachineWeightedCompletionWithRejectionFeasible i := by
  obtain ⟨hzero, hr⟩ := (verify_iff hx hw).mp hv
  have hmem (j : ℕ) (hj : j < i.1.length) : j ∈ ids := by
    induction j with
    | zero => exact hzero hj
    | succ j ih => exact (hr j (ih (by omega))).2.1 hj
  let S := Finset.univ.filter fun j : Job i => chosen w j
  let σ := fun j : Job i => decodeNat (start w j)
  have hs (j : Job i) : chosen w j ↔ j ∈ S := by simp [S]
  have ht (j : Job i) : decodeNat (start w j) = σ j := rfl
  have hpos (j : Job i) : 0 < processingTime i j := by
    rw [← (fields hx j).1]
    exact (hr _ (hmem _ j.isLt)).2.2.1
  have sep (a b : Fin S.card) (hne : a ≠ b) :=
    let j := S.orderEmbOfFin rfl a
    let k := S.orderEmbOfFin rfl b
    (apart_iff hx hs ht j k).mp ((hr _ (hmem _ j.isLt)).2.2.2.2.2 _ (hmem _ k.isLt))
      (fun he => hne ((S.orderEmbOfFin rfl).injective he)) (S.orderEmbOfFin_mem rfl a)
      (S.orderEmbOfFin_mem rfl b)
  refine ⟨?_, S, σ, ⟨?_, ?_⟩, ?_⟩
  · intro a ha
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp ha
    exact hpos j
  · intro a b he
    dsimp only at he
    by_contra hne
    have := sep a b hne
    have := hpos (S.orderEmbOfFin rfl a)
    have := hpos (S.orderEmbOfFin rfl b)
    omega
  · intro a b hlt
    dsimp only at hlt ⊢
    have := sep b a (by rintro rfl; exact lt_irrefl _ hlt)
    omega
  · have hb (n : ℕ) (hn : n ≤ i.1.length) :
        spent S σ n ≤ decodeNat (budget w n) ∧ spent S σ n ≤ i.2 := by
      induction n with
      | zero => simp [spent]
      | succ n ih =>
        let j : Job i := ⟨n, hn⟩
        obtain ⟨-, -, -, hstep, hbound, -⟩ := hr _ (hmem n hn)
        have hn' := (Nat.add_le_add_right (ih (by omega)).1 (decodeNat (charge x w j))).trans hstep
        rw [charge_eq hx j (hs j) (ht j)] at hn'
        have h := (spent_next S σ j).le.trans hn'
        exact ⟨h, h.trans hbound⟩
    rw [← sum_cost]
    simpa [spent] using (hb _ le_rfl).2

/-! ## Producing a certificate -/

private def Separated (S : Finset (Job i)) (σ : Job i → ℕ) : Prop :=
  ∀ j k : Job i, j ≠ k → j ∈ S → k ∈ S →
    σ j + processingTime i j ≤ σ k ∨ σ k + processingTime i k ≤ σ j

-- Capping both sides of a precedence constraint preserves it: the later job's cap includes
-- the earlier job's processing time as well as everything counted by the earlier cap.
private theorem bounded_schedule (hf : SingleMachineWeightedCompletionWithRejectionFeasible i) :
    ∃ (S : Finset (Job i)) (τ : Job i → ℕ), Separated S τ ∧ (∑ j, cost i S τ j) ≤ i.2 ∧
      ∀ j, τ j ≤ ∑ k, processingTime i k := by
  obtain ⟨S, σ, ⟨hinj, hseq⟩, hcost⟩ := hf
  let earlier := fun j => S.filter (fun k => σ k < σ j)
  let τ := fun j => min (σ j) (∑ k ∈ earlier j, processingTime i k)
  have hle (j) : τ j ≤ σ j := min_le_left _ _
  have step (a b : Fin S.card) (hlt : σ (S.orderEmbOfFin rfl a) < σ (S.orderEmbOfFin rfl b)) :
      τ (S.orderEmbOfFin rfl a) + processingTime i (S.orderEmbOfFin rfl a) ≤
        τ (S.orderEmbOfFin rfl b) := by
    let j := S.orderEmbOfFin rfl a
    let k := S.orderEmbOfFin rfl b
    refine le_min ((Nat.add_le_add_right (hle j) _).trans (hseq b a hlt)) ?_
    have hsub : insert j (earlier j) ⊆ earlier k := by
      intro t ht
      rcases Finset.mem_insert.mp ht with rfl | ht
      · exact Finset.mem_filter.mpr ⟨S.orderEmbOfFin_mem rfl a, hlt⟩
      · obtain ⟨hs, h⟩ := Finset.mem_filter.mp ht
        exact Finset.mem_filter.mpr ⟨hs, h.trans hlt⟩
    refine le_trans ?_ (Finset.sum_le_sum_of_subset hsub)
    rw [Finset.sum_insert (by simp [earlier]), add_comm]
    exact Nat.add_le_add_left (min_le_right _ _) _
  refine ⟨S, τ, ?_, ?_, fun j => (min_le_right _ _).trans
    (Finset.sum_le_sum_of_subset (Finset.subset_univ _))⟩
  · intro j k hne hj hk
    obtain ⟨a, rfl⟩ : j ∈ Set.range (S.orderEmbOfFin rfl) := by simpa using hj
    obtain ⟨b, rfl⟩ : k ∈ Set.range (S.orderEmbOfFin rfl) := by simpa using hk
    rcases lt_or_gt_of_ne (show σ (S.orderEmbOfFin rfl a) ≠ σ (S.orderEmbOfFin rfl b) from
      fun he => hne (congrArg _ (hinj he))) with h | h
    · exact Or.inl (step a b h)
    · exact Or.inr (step b a h)
  · rw [sum_cost]
    exact le_trans (Nat.add_le_add_right (Finset.sum_le_sum fun j _ =>
      Nat.mul_le_mul_left _ (Nat.add_le_add_right (hle j) _)) _) hcost

private def certificate (S : Finset (Job i)) (σ : Job i → ℕ) : Bits :=
  bitEncode (List.range i.1.length, List.ofFn (fun j : Job i => if j ∈ S then (1 : ℕ) else 0),
    List.ofFn σ, List.ofFn fun j : Fin (i.1.length + 1) => spent S σ j)

private theorem lookup {n : ℕ} (f : Fin n → ℕ) (j : Fin n) :
    decodeNat (frameAt (encodeNat j.val) (bitEncode (List.ofFn f))) = f j := by
  have h := frameAt_decode (bitDecode_bitEncode (List.ofFn f)) (j := encodeNat j.val) (by simp)
  have he : decodeNat (frameAt (encodeNat j.val) (bitEncode (List.ofFn f))) = _ :=
    Option.some.inj h
  simpa using he

private theorem spent_le (hc : (∑ j, cost i S σ j) ≤ i.2) (n : ℕ) : spent S σ n ≤ i.2 :=
  (Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)).trans hc

private theorem complete (hx : bitDecode x = some i) (hwf : WellFormed i)
    (hsep : Separated S σ) (hc : (∑ j, cost i S σ j) ≤ i.2) : verify (x, certificate S σ) := by
  let w := certificate S σ
  have hw : bitDecode (firstFrame w) = some (List.range i.1.length) := by
    simp only [w, certificate, pair_frame, firstFrame_delimit, bitDecode_bitEncode]
  have hs (j : Job i) : chosen w j ↔ j ∈ S := by
    simp only [chosen, w, certificate, pair_frame, firstFrame_delimit, afterFrame_delimit, lookup,
      decide_eq_true_eq]
    by_cases h : j ∈ S <;> simp [h]
  have ht (j : Job i) : decodeNat (start w j) = σ j := by
    simp only [start, w, certificate, pair_frame, firstFrame_delimit, afterFrame_delimit, lookup]
  have hb (n : ℕ) (hn : n ≤ i.1.length) : decodeNat (budget w n) = spent S σ n := by
    simp only [budget, w, certificate, pair_frame, afterFrame_delimit]
    exact lookup (fun j : Fin (i.1.length + 1) => spent S σ j) ⟨n, by omega⟩
  apply (verify_iff hx hw).mpr
  refine ⟨List.mem_range.mpr, fun n hn => ?_⟩
  let j : Job i := ⟨n, List.mem_range.mp hn⟩
  refine ⟨j.isLt, List.mem_range.mpr, ?_, ?_, ?_, ?_⟩
  · exact (fields hx j).1.symm ▸ hwf _ (List.get_mem i.1 j)
  · rw [hb n j.isLt.le, hb (n + 1) j.isLt]
    exact (Nat.add_le_add_left (charge_eq hx j (hs j) (ht j)).le _).trans (spent_next S σ j).ge
  · rw [hb (n + 1) j.isLt]
    exact spent_le hc _
  · intro k hk
    exact (apart_iff hx hs ht j ⟨k, List.mem_range.mp hk⟩).mpr (hsep _ _)

/-! ## Bit length, including noncanonical inputs -/

private theorem input_sizes (hx : bitDecode x = some i) :
    i.2.size ≤ x.length + 1 ∧ (∑ j, processingTime i j).size ≤ x.length + x.length := by
  have hbits (p : Bits) : (decodeNat p).size ≤ p.length + 1 := by
    simpa only [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] using Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  obtain ⟨hj, hk⟩ := decode_pair_fields hx
  constructor
  · rw [← show decodeNat (afterFrame x) = i.2 from Option.some.inj hk]
    exact (hbits _).trans (Nat.add_le_add_right (length_afterFrame_le _) _)
  have hs := sum_le_of_decode (fun a : ℕ × ℕ × ℕ => a.1.size) (by
    intro b a ha
    obtain ⟨p, r, rfl, hp, -⟩ := decoded_pair_parts ha
    rw [← show decodeNat p = a.1 from Option.some.inj hp, List.length_append, length_delimit]
    have := hbits p
    omega) hj
  have hp (j : Job i) : processingTime i j ≤ 2 ^ x.length := by
    have hh := (List.le_sum_of_mem (List.mem_map_of_mem (List.get_mem _ j))).trans hs
    have := length_frames x
    exact (Nat.size_le.mp (show (i.1.get j).1.size ≤ x.length by omega)).le
  rw [Nat.size_le, pow_add]
  calc
    _ ≤ ∑ _ : Job i, 2 ^ x.length := Finset.sum_le_sum fun j _ => hp j
    _ = i.1.length * 2 ^ x.length := by simp [Job]
    _ < _ := Nat.mul_lt_mul_of_pos_right
      ((decoded_fst_list_length_le hx).trans_lt Nat.lt_two_pow_self) (by positivity)

private theorem short (hx : bitDecode x = some i) (hc : (∑ j, cost i S σ j) ≤ i.2)
    (ht : ∀ j, σ j ≤ ∑ k, processingTime i k) :
    (certificate S σ).length ≤ 40 * (x.length + 1) ^ 2 := by
  obtain ⟨hk, hp⟩ := input_sizes hx
  have hn := decoded_fst_list_length_le hx
  have hcol {n : ℕ} (f : Fin n → ℕ) (hl : n ≤ x.length + 1)
      (hb : ∀ j, (f j).size ≤ 2 * x.length + 1) :
      (bitEncode (List.ofFn f)).length ≤ (x.length + 1) * (2 * (2 * x.length + 1) + 1) := by
    apply (list_nat_encode_length_le _ _ ?_).trans (Nat.mul_le_mul_right _ (by simpa using hl))
    simpa only [List.forall_mem_ofFn_iff] using hb
  have hflags := hcol (fun j : Job i => if j ∈ S then (1 : ℕ) else 0) (by omega) (by
    intro j
    split <;> simp)
  have hstart := hcol σ (by omega) fun j => ((Nat.size_le_size (ht j)).trans hp).trans (by omega)
  have hspent := hcol (fun j : Fin (i.1.length + 1) => spent S σ j) (by omega) fun j =>
    ((Nat.size_le_size (spent_le hc j)).trans hk).trans (by omega)
  have hids := bounded_nat_list_encode_length_le (List.range i.1.length) x.length
    (by simpa using hn) fun _ hj => (List.mem_range.mp hj).trans_le hn
  simp only [certificate, pair_frame, List.length_append, length_delimit]
  nlinarith

/-- **SINGLE-MACHINE SCHEDULING WITH REJECTION (weighted completion time) belongs to NP.** A
yes-instance has a polynomially bounded certificate checkable in polynomial time. -/
public theorem singleMachineWeightedCompletionWithRejection_mem_NP :
    singleMachineWeightedCompletionWithRejectionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 40 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Instance) x with
  | none => simp [singleMachineWeightedCompletionWithRejectionDec, hx, verify]
  | some i =>
    simp only [singleMachineWeightedCompletionWithRejectionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hwf, hf⟩
      obtain ⟨S, σ, hsep, hc, ht⟩ := bounded_schedule hf
      exact ⟨certificate S σ, by simpa using short hx hc ht, complete hx hwf hsep hc⟩
    · rintro ⟨w, -, hv⟩
      cases hw : bitDecode (α := List ℕ) (firstFrame w) with
      | none => simp [verify, hw] at hv
      | some ids => exact sound hx hw hv

end MetaMathlibExt.Complexity.NPComplete.SingleMachineWeightedCompletionWithRejection
