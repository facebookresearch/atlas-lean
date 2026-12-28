/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBufferDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.FramedCNF.NormalizeMachine
import CSLibExt.Computability.Complexity.Karp.SubsetSumComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan
import Mathlib.Data.Finset.Max
import Mathlib.Data.List.OfFn

/-!
# TWO-PROCESSOR FLOW-SHOP WITH BOUNDED BUFFER belongs to NP

The certificate assigns each nonempty waiting interval a buffer slot. A pairwise check
suffices: intervals using the same slot must not overlap. Conversely, removing a job with
latest waiting start and then putting it back gives a slot assignment under the pointwise
capacity bound. This avoids a loop up to the binary deadline or the buffer bound.

Each row carries a job index, both start/finish pairs and a slot number. To ensure coverage
even for identical jobs, the verifier requires a row for `k - 1` whenever `k` is a positive
row index or the positive job count. It checks all rows, but does not require unique indices:
picking any one row per job works. The constructed certificate has one row per job and at
most `46 (|x| + 1)²` bits on input `x`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBuffer

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

/-! ### Assigning slots to waiting intervals -/

private theorem slots {n B : ℕ} (l r : Fin n → ℕ)
    (h : ∀ u, (Finset.univ.filter fun j => l j ≤ u ∧ u < r j).card ≤ B)
    (S : Finset (Fin n)) : ∃ c : Fin n → ℕ,
      (∀ j ∈ S, c j ≤ B ∧ (l j < r j → c j < B)) ∧
      ∀ j ∈ S, ∀ k ∈ S, j ≠ k → ∀ u, l j ≤ u → u < r j → l k ≤ u → u < r k → c j ≠ c k := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases hs : S.Nonempty
    · obtain ⟨a, ha, hmax⟩ := S.exists_max_image l hs
      obtain ⟨c, hc, hsep⟩ := ih _ (Finset.erase_ssubset ha)
      let A := Finset.univ.filter fun j => l j ≤ l a ∧ l a < r j
      have free : ∃ d, (d ≤ B ∧ (l a < r a → d < B)) ∧
          ∀ k ∈ S, k ≠ a → l a < r k → d ≠ c k := by
        by_cases hne : l a < r a
        · have hmem : a ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl, hne⟩
          have hlt : ((A.erase a).image c).card < (Finset.range B).card := by
            rw [Finset.card_range]
            exact lt_of_le_of_lt Finset.card_image_le
              ((Finset.card_lt_card (Finset.erase_ssubset hmem)).trans_le (h (l a)))
          obtain ⟨d, hd, hd'⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
          have hdb := Finset.mem_range.mp hd
          refine ⟨d, ⟨hdb.le, fun _ => hdb⟩, fun k hk hka hr he => hd' ?_⟩
          exact Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hka,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmax k hk, hr⟩⟩, he.symm⟩
        · refine ⟨B, ⟨le_rfl, fun hl => (hne hl).elim⟩, fun k hk hka hr => ?_⟩
          exact ((hc k (Finset.mem_erase.mpr ⟨hka, hk⟩)).2 ((hmax k hk).trans_lt hr)).ne'
      obtain ⟨d, hd, fresh⟩ := free
      refine ⟨Function.update c a d, ?_, ?_⟩
      · intro j hj
        by_cases hj' : j = a
        · simpa [hj'] using hd
        · simpa [hj'] using hc j (Finset.mem_erase.mpr ⟨hj', hj⟩)
      · intro j hj k hk hjk u hjl hjr hkl hkr
        by_cases hja : j = a
        · subst j
          simpa [hjk.symm] using fresh k hk hjk.symm (hjl.trans_lt hkr)
        by_cases hka : k = a
        · subst k
          simpa [hja] using (fresh j hj hja (hkl.trans_lt hjr)).symm
        simpa [hja, hka] using hsep j (Finset.mem_erase.mpr ⟨hja, hj⟩) k
          (Finset.mem_erase.mpr ⟨hka, hk⟩) hjk u hjl hjr hkl hkr
    · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

/-! ### The decoded verifier -/

private abbrev Inst := TwoProcessorFlowShopBoundedBufferInstance
private abbrev Row := ℕ × (ℕ × ℕ) × (ℕ × ℕ) × ℕ
private abbrev Cert := ℕ × List Row

private def predOk (C : List Row) (k : ℕ) : Bool :=
  decide (k = 0) || C.any fun p => decide (p.1 + 1 = k)

private def timesOk (D B : ℕ) (job : ℕ × ℕ) (p : Row) : Bool :=
  let a := p.2.1
  let b := p.2.2.1
  decide (a.1 + job.1 = a.2) && decide (b.1 + job.2 = b.2) &&
    !decide (b.1 < a.2) && !decide (D < b.2) &&
    (decide (a.2 = b.1) || decide (p.2.2.2 < B))

private def separate (a b : ℕ × ℕ) : Bool :=
  (decide (a.1 < b.1) && !decide (b.1 < a.2)) ||
    (decide (b.1 < a.1) && !decide (a.1 < b.2))

private def compatible (p q : Row) : Bool :=
  decide (p.1 = q.1) || (separate p.2.1 q.2.1 && separate p.2.2.1 q.2.2.1 &&
    (!decide (p.2.2.2 = q.2.2.2) || decide (p.2.1.2 = p.2.2.1.1) ||
      decide (q.2.1.2 = q.2.2.1.1) || !decide (q.2.1.2 < p.2.2.1.1) ||
      !decide (p.2.1.2 < q.2.2.1.1)))

private def check (i : Inst) (w : Cert) : Bool :=
  decide (0 < i.2.1) && decide (w.1 = i.1.length) && predOk w.2 w.1 &&
    w.2.all fun p => predOk w.2 p.1 && (decide (p.1 < i.1.length) &&
      timesOk i.2.1 i.2.2 (i.1.getD p.1 (0, 0)) p) && w.2.all (compatible p)

private theorem covered {C : List Row} (hc : ∀ p ∈ C, predOk C p.1 = true)
    {n : ℕ} (hn : predOk C n = true) (j : ℕ) (hj : j < n) : ∃ p ∈ C, p.1 = j := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [predOk, Bool.or_eq_true, decide_eq_true_eq, Nat.succ_ne_zero, false_or,
      List.any_eq_true, Nat.add_right_cancel_iff] at hn
    obtain ⟨p, hp, he⟩ := hn
    by_cases h : j = n
    · exact ⟨p, hp, he.trans h.symm⟩
    · exact ih (he ▸ hc p hp) (by omega)

private theorem sound {i : Inst} {w : Cert} (h : check i w = true) :
    WellFormed i ∧ TwoProcessorFlowShopBoundedBufferFeasible i := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨hw, hn⟩, hp⟩, hall⟩ := h
  have hex (j : Fin i.1.length) : ∃ p ∈ w.2, p.1 = j.val :=
    covered (fun p h => (hall p h).1.1) hp j.val (hn.symm ▸ j.isLt)
  choose f hf hi using hex
  let s (j : Fin i.1.length) := (f j).2.1.1
  let t (j : Fin i.1.length) := (f j).2.2.1.1
  let l (j : Fin i.1.length) := s j + (i.1.get j).1
  let c (j : Fin i.1.length) := (f j).2.2.2
  have times (j : Fin i.1.length) := (hall _ (hf j)).1.2.2
  simp only [timesOk, hi, List.getD_eq_getElem _ _ (Fin.isLt _), Bool.and_eq_true,
    Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at times
  have sep (j k : Fin i.1.length) (hjk : j ≠ k) :
      s j ≠ s k ∧ t j ≠ t k ∧ (s k < s j → l k ≤ s j) ∧
      (t k < t j → t k + (i.1.get k).2 ≤ t j) ∧
      (∀ u, l j ≤ u → u < t j → l k ≤ u → u < t k → c j ≠ c k) := by
    have hpq := (hall _ (hf j)).2 _ (hf k)
    simp only [compatible, separate, hi, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not] at hpq
    have := mt (@Fin.ext _ j k) hjk
    have hj := times j
    have hk := times k
    simp only [l, s, t, c, List.get_eq_getElem]
    rcases hpq with he | ⟨⟨h₁, h₂⟩, h₃⟩
    · contradiction
    refine ⟨by omega, by omega, by omega, by omega, ?_⟩
    intro u
    omega
  have bounds (j : Fin i.1.length) : l j ≤ t j ∧ t j + (i.1.get j).2 ≤ i.2.1 ∧
      (l j < t j → c j < i.2.2) := by
    have := times j
    simp only [l, s, t, c, List.get_eq_getElem]
    omega
  refine ⟨hw, s, t, ⟨fun j k he => by_contra fun hne => (sep j k hne).1 he,
    fun j k he => by_contra fun hne => (sep j k hne).2.1 he,
    fun j k hlt => (sep j k (ne_of_apply_ne s hlt.ne')).2.2.1 hlt,
    fun j k hlt => (sep j k (ne_of_apply_ne t hlt.ne')).2.2.2.1 hlt,
    fun j => Set.disjoint_left.mpr fun _ ha hb =>
      (not_lt_of_ge ((bounds j).1.trans hb.1)) ha.2,
    fun j => ⟨(bounds j).1.trans ((Nat.le_add_right _ _).trans (bounds j).2.1),
      (bounds j).2.1⟩, fun j => (bounds j).1⟩, fun u => ?_⟩
  refine le_trans (Finset.card_le_card_of_injOn c (t := Finset.range i.2.2) ?_ ?_)
    (Finset.card_range _).le
  · intro j hj
    obtain ⟨_, hl, hr⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_range.mpr ((bounds j).2.2 (hl.trans_lt hr))
  · intro j hj k hk he
    obtain ⟨_, hjl, hjr⟩ := Finset.mem_filter.mp hj
    obtain ⟨_, hkl, hkr⟩ := Finset.mem_filter.mp hk
    exact by_contra fun hne => (sep j k hne).2.2.2.2 u hjl hjr hkl hkr he

/-! ### Constructing a short certificate -/

private theorem rows_length (C : List Row) (a : ℕ)
    (h : ∀ p ∈ C, p.1.size ≤ a ∧ p.2.1.1.size ≤ a ∧ p.2.1.2.size ≤ a ∧
      p.2.2.1.1.size ≤ a ∧ p.2.2.1.2.size ≤ a ∧ p.2.2.2.size ≤ a) :
    (bitEncode C).length ≤ C.length * (30 * a + 15) := by
  induction C with
  | nil => exact Nat.zero_le _
  | cons p C ih =>
    have hp := h p (by simp)
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem _ hq))
    change (delimit (delimit (bitEncode p.1) ++ (delimit (bitEncode p.2.1) ++
      (delimit (bitEncode p.2.2.1) ++ bitEncode p.2.2.2))) ++ bitEncode C).length ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.bitEncode_pair_nat_length,
      BinaryNatEncoding.length_bitEncode, List.length_cons]
    rw [Nat.succ_mul C.length]
    omega

private theorem input_bounds {x : List Bool} {i : Inst} (hx : bitDecode x = some i) :
    i.1.length ≤ x.length ∧ i.2.1.size ≤ x.length + 1 ∧ i.2.2.size ≤ x.length + 1 := by
  have bound {p : List Bool} {n : ℕ} (hn : bitDecode p = some n) : n.size ≤ p.length + 1 := by
    have he : decodeNat p = n := Option.some.inj hn
    rw [← he, ← BinaryNatEncoding.length_encodeNat,
      ← Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode]
    exact Cslib.Complexity.FramedCNF.length_normalizeNat_le p
  refine ⟨decoded_fst_list_length_le hx, ?_⟩
  obtain ⟨_, _, rfl, _, h⟩ := decoded_pair_parts hx
  obtain ⟨_, _, rfl, hD, hB⟩ := decoded_pair_parts h
  simp only [List.length_append, length_delimit]
  exact ⟨(bound hD).trans (by omega), (bound hB).trans (by omega)⟩

private theorem complete {x : List Bool} {i : Inst} (hx : bitDecode x = some i)
    (hw : WellFormed i) (h : TwoProcessorFlowShopBoundedBufferFeasible i) :
    ∃ w : Cert, (bitEncode w).length ≤ 46 * (x.length + 1) ^ 2 ∧ check i w = true := by
  obtain ⟨s, t, ⟨his, hit, hs, ht, _, hd, hp⟩, hb⟩ := h
  let l (j : Fin i.1.length) := s j + (i.1.get j).1
  let r (j : Fin i.1.length) := t j + (i.1.get j).2
  obtain ⟨c, hc, hsep⟩ := slots l t hb Finset.univ
  let f (j : Fin i.1.length) : Row := (j.val, (s j, l j), (t j, r j), c j)
  let C := List.ofFn f
  refine ⟨(i.1.length, C), ?_, ?_⟩
  · obtain ⟨hn, hD, hB⟩ := input_bounds hx
    have hsize (k : ℕ) (hk : k ≤ i.1.length) : k.size ≤ x.length + 1 := by
      have hks : k.size ≤ k := Nat.size_le.2 Nat.lt_two_pow_self
      omega
    have hl := rows_length C (x.length + 1) (by
      intro p hmem
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmem
      have htime {k : ℕ} (hk : k ≤ i.2.1) := (Nat.size_le_size hk).trans hD
      exact ⟨hsize _ j.isLt.le, htime ((Nat.le_add_right _ _).trans (hd j).1),
        htime (hd j).1, htime ((Nat.le_add_right _ _).trans (hd j).2), htime (hd j).2,
        (Nat.size_le_size (hc j (Finset.mem_univ _)).1).trans hB⟩)
    rw [show C.length = i.1.length from List.length_ofFn] at hl
    have hlen := hl.trans (Nat.mul_le_mul_right _ hn)
    change (delimit (bitEncode i.1.length) ++ bitEncode C).length ≤ _
    rw [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
    have := hsize _ le_rfl
    nlinarith
  · have hpred (k : ℕ) (hk : k ≤ i.1.length) : predOk C k = true := by
      cases k with
      | zero => simp [predOk]
      | succ k =>
        rw [predOk, Bool.or_eq_true, List.any_eq_true]
        exact Or.inr ⟨f ⟨k, hk⟩, List.mem_ofFn.mpr ⟨_, rfl⟩, decide_eq_true rfl⟩
    simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨⟨hw, trivial⟩, hpred _ le_rfl⟩, fun p hmem => ?_⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmem
    refine ⟨⟨hpred _ j.isLt.le, j.isLt, ?_⟩, fun q hq => ?_⟩
    · have hl : l j ≤ t j := hp j
      have hr : r j ≤ i.2.1 := (hd j).2
      have hslot := (hc j (Finset.mem_univ _)).2
      simp only [f, timesOk, List.getD_eq_getElem _ _ j.isLt, Bool.and_eq_true,
        Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨⟨⟨⟨rfl, rfl⟩, not_lt.mpr hl⟩, not_lt.mpr hr⟩, hl.eq_or_lt.imp_right hslot⟩
    · obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hq
      rw [compatible, Bool.or_eq_true, decide_eq_true_eq]
      by_cases hjk : j = k
      · exact Or.inl (by rw [hjk])
      right
      simp only [f, separate, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq,
        Bool.not_eq_true', decide_eq_false_iff_not]
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rcases lt_or_gt_of_ne (his.ne hjk) with hlt | hlt
        · exact Or.inl ⟨hlt, not_lt.mpr (hs k j hlt)⟩
        · exact Or.inr ⟨hlt, not_lt.mpr (hs j k hlt)⟩
      · rcases lt_or_gt_of_ne (hit.ne hjk) with hlt | hlt
        · exact Or.inl ⟨hlt, not_lt.mpr (ht k j hlt)⟩
        · exact Or.inr ⟨hlt, not_lt.mpr (ht j k hlt)⟩
      · have hj : l j ≤ t j := hp j
        have hk : l k ≤ t k := hp k
        have := hsep j (Finset.mem_univ _) k (Finset.mem_univ _) hjk (max (l j) (l k))
        omega

/-! ### Checking the original bit strings, including noncanonical encodings -/

private abbrev Bits := List Bool

private def readTimes (p : Bits) : ℕ × ℕ := (decodeNat (firstFrame p), decodeNat (afterFrame p))

private def readRow (p : Bits) : Row :=
  (decodeNat (firstFrame p), readTimes (firstFrame (afterFrame p)),
    readTimes (firstFrame (afterFrame (afterFrame p))),
    decodeNat (afterFrame (afterFrame (afterFrame p))))

private def rawPred (C k : Bits) : Bool :=
  decide (decodeNat k = 0) || anyF (fun n p => decide (decodeNat (firstFrame p) + 1 =
    decodeNat n)) k C

private def rawLocal (x p : Bits) : Bool :=
  frameLt (firstFrame p) (firstFrame x) &&
    timesOk (decodeNat (firstFrame (afterFrame x))) (decodeNat (afterFrame (afterFrame x)))
      (readTimes (frameAt (firstFrame p) (firstFrame x))) (readRow p)

private def rawCheck (x w : Bits) : Bool :=
  decide (0 < decodeNat (firstFrame (afterFrame x))) && frameCountEq (firstFrame w) (firstFrame x)
    && rawPred (afterFrame w) (firstFrame w) &&
    allF (fun ctx p => rawPred (afterFrame ctx) (firstFrame p) && rawLocal (firstFrame ctx) p &&
      allF (fun a b => compatible (readRow a) (readRow b)) p (afterFrame ctx))
      (delimit x ++ afterFrame w) (afterFrame w)

private def verify (q : Bits × Bits) : Bool :=
  (bitDecode (α := Inst) q.1).isSome && (bitDecode (α := Cert) q.2).isSome && rawCheck q.1 q.2

private theorem readTimes_eq {x : Bits} {a : ℕ × ℕ} (h : bitDecode x = some a) :
    readTimes x = a := by
  obtain ⟨h₁, h₂⟩ := decode_pair_fields h
  exact Prod.ext (Option.some.inj h₁) (Option.some.inj h₂)

private theorem readRow_eq {p : Bits} {a : Row} (h : bitDecode p = some a) : readRow p = a := by
  obtain ⟨hk, h'⟩ := decode_pair_fields h
  obtain ⟨hs, h''⟩ := decode_pair_fields h'
  obtain ⟨ht, hc⟩ := decode_pair_fields h''
  exact Prod.ext (Option.some.inj hk) (Prod.ext (readTimes_eq hs)
    (Prod.ext (readTimes_eq ht) (Option.some.inj hc)))

private theorem rawPred_eq {w : Bits} {C : List Row} (h : bitDecode w = some C) (k : Bits) :
    rawPred w k = predOk C (decodeNat k) := by
  unfold rawPred predOk
  congr 1
  apply anyF_decode h
  intro p a ha
  have hk : decodeNat (firstFrame p) = a.1 := Option.some.inj (decode_pair_fields ha).1
  rw [hk]

private theorem rawLocal_eq {x p : Bits} {i : Inst} {a : Row}
    (hx : bitDecode x = some i) (ha : bitDecode p = some a) :
    rawLocal x p = (decide (a.1 < i.1.length) && timesOk i.2.1 i.2.2 (i.1.getD a.1 (0, 0)) a) := by
  obtain ⟨hj, ht⟩ := decode_pair_fields hx
  have hk : decodeNat (firstFrame p) = a.1 := Option.some.inj (decode_pair_fields ha).1
  unfold rawLocal
  have hd : decodeNat (firstFrame (afterFrame x)) = i.2.1 := congrArg Prod.fst (readTimes_eq ht)
  have hb : decodeNat (afterFrame (afterFrame x)) = i.2.2 := congrArg Prod.snd (readTimes_eq ht)
  rw [frameLt_decode hj, hk, readRow_eq ha, hd, hb]
  by_cases h : a.1 < i.1.length
  · have he := frameAt_decode hj (j := firstFrame p) (by rwa [hk])
    simp only [hk] at he
    rw [readTimes_eq he, List.getD_eq_getElem _ _ h]
  · simp [h]

private theorem rawCheck_eq {x w : Bits} {i : Inst} {z : Cert} (hx : bitDecode x = some i)
    (hw : bitDecode w = some z) : rawCheck x w = check i z := by
  obtain ⟨hj, ht⟩ := decode_pair_fields hx
  obtain ⟨hn, hC⟩ := decode_pair_fields hw
  have hD : decodeNat (firstFrame (afterFrame x)) = i.2.1 :=
    Option.some.inj (decode_pair_fields ht).1
  have hN : decodeNat (firstFrame w) = z.1 := Option.some.inj hn
  unfold rawCheck check
  simp only [hD, frameCountEq_decode hj, rawPred_eq hC, hN, eq_comm (a := i.1.length)]
  congr 1
  apply allF_decode hC
  intro p a ha
  have hk : decodeNat (firstFrame p) = a.1 := Option.some.inj (decode_pair_fields ha).1
  rw [firstFrame_delimit, afterFrame_delimit, rawPred_eq hC, hk, rawLocal_eq hx ha]
  congr 1
  apply allF_decode hC
  intro q b hb
  rw [readRow_eq ha, readRow_eq hb]

/-! ### Polynomial time on bit strings -/

open Cslib.Complexity FramedCNF Karp in
-- Supply both summands to the SUBSET-SUM verifier, with both mask bits set.
private theorem polySum {a b c : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b)
    (hc : IsPolyTime c) :
    IsPolyTime fun s => decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
  have hn := NormalizeMachine.isPolyTime_normalizeNat
  have henc : IsPolyTime fun s =>
      encodeSS [decodeNat (a s), decodeNat (b s)] (decodeNat (c s)) := by
    simpa only [Function.comp_def, encodeSS, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, normalizeNat_eq_encode_decode] using
      polyPack (hc.comp hn) (polyPack (ha.comp hn) ((hb.comp hn).comp StreamScan.polyDelimit))
  have h := (StreamScan.polyPair henc (polyConst [true, true])).comp isPolyTime_ssCheck
  have he (s : Bits) : SSVerify.ssCheck
      (encodeSS [decodeNat (a s), decodeNat (b s)] (decodeNat (c s))) [true, true] =
      decide (decodeNat (a s) + decodeNat (b s) = decodeNat (c s)) := by
    rw [Bool.eq_iff_iff, SSVerify.ssCheck_encode]
    simp [SSVerify.pick]
  simpa only [Function.comp_def, he] using h

private theorem polyPred {C k : Bits → Bits} (hC : IsPolyTime C) (hk : IsPolyTime k) :
    IsPolyTime fun s => rawPred (C s) (k s) := by
  have hy : IsPolyTime fun s => decide (decodeNat (firstFrame (afterFrame s)) + 1 =
      decodeNat (firstFrame s)) :=
    polySum (polyAfterFrame.comp polyFirstFrame) (polyConst [true]) polyFirstFrame
  exact combine Bool.or (polyNatEq hk (polyConst [])) (polyAnyF
    (P := fun n p => decide (decodeNat (firstFrame p) + 1 = decodeNat n)) hy hk hC)

private theorem polyLocal {x p : Bits → Bits} (hx : IsPolyTime x) (hp : IsPolyTime p) :
    IsPolyTime fun s => rawLocal (x s) (p s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hk := hp.comp F
  have hj := polyFrameAt hk (hx.comp F)
  have hs := (hp.comp A).comp F
  have ht := ((hp.comp A).comp A).comp F
  have hc := ((hp.comp A).comp A).comp A
  have hadd := combine Bool.and (polySum (hs.comp F) (hj.comp F) (hs.comp A))
    (polySum (ht.comp F) (hj.comp A) (ht.comp A))
  have hpre := polyNotB (polyNatLt (ht.comp F) (hs.comp A))
  have hdead := polyNotB (polyNatLt ((hx.comp A).comp F) (ht.comp A))
  have hslot := combine Bool.or (polyNatEq (hs.comp A) (ht.comp F))
    (polyNatLt hc ((hx.comp A).comp A))
  exact combine Bool.and (polyFrameLt hk (hx.comp F)) (combine Bool.and
    (combine Bool.and (combine Bool.and hadd hpre) hdead) hslot)

private theorem polySeparate {a b : Bits → Bits} (ha : IsPolyTime a) (hb : IsPolyTime b) :
    IsPolyTime fun s => separate (readTimes (a s)) (readTimes (b s)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  exact combine Bool.or
    (combine Bool.and (polyNatLt (ha.comp F) (hb.comp F))
      (polyNotB (polyNatLt (hb.comp F) (ha.comp A))))
    (combine Bool.and (polyNatLt (hb.comp F) (ha.comp F))
      (polyNotB (polyNatLt (ha.comp F) (hb.comp A))))

private theorem polyCompatible : IsPolyTime fun s =>
    compatible (readRow (firstFrame s)) (readRow (afterFrame s)) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have pa := (F.comp A).comp F
  have pb := ((F.comp A).comp A).comp F
  have pc := ((F.comp A).comp A).comp A
  have qa := (A.comp A).comp F
  have qb := ((A.comp A).comp A).comp F
  have qc := ((A.comp A).comp A).comp A
  have hslot := combine Bool.or (combine Bool.or (combine Bool.or (combine Bool.or
    (polyNotB (polyNatEq pc qc)) (polyNatEq (pa.comp A) (pb.comp F)))
    (polyNatEq (qa.comp A) (qb.comp F))) (polyNotB (polyNatLt (qa.comp A) (pb.comp F))))
    (polyNotB (polyNatLt (pa.comp A) (qb.comp F)))
  exact combine Bool.or (polyNatEq (F.comp F) (A.comp F)) (combine Bool.and
    (combine Bool.and (polySeparate pa qa) (polySeparate pb qb)) hslot)

private theorem polyRaw {x w : Bits → Bits} (hx : IsPolyTime x) (hw : IsPolyTime w) :
    IsPolyTime fun s => rawCheck (x s) (w s) := by
  have F := polyFirstFrame
  have A := polyAfterFrame
  have hg := combine Bool.and (polyNatLt (polyConst []) ((hx.comp A).comp F))
    (polyFrameCountEq (hw.comp F) (hx.comp F))
  have hc := polyAllF (P := fun p q => compatible (readRow p) (readRow q))
    polyCompatible A (F.comp A)
  have hr := combine Bool.and (combine Bool.and (polyPred (F.comp A) (A.comp F))
    (polyLocal (F.comp F) A)) hc
  unfold rawCheck
  refine combine Bool.and (combine Bool.and hg (polyPred (hw.comp A) (hw.comp F))) ?_
  exact polyAllF hr (polyPack hx (hw.comp A)) (hw.comp A)

private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime StreamScan.unframeBits := StreamScan.polyBlocks _ _ _
  have hx := polyFirstFrame.comp hu
  have hw := polyAfterFrame.comp hu
  have hn := polyDecodable_nat
  have ht := polyDecodable_prod hn hn
  have hi : PolyDecodable Inst := polyDecodable_prod (polyDecodable_list ht) ht
  have hr : PolyDecodable Row := polyDecodable_prod hn (polyDecodable_prod ht
    (polyDecodable_prod ht hn))
  have hc : PolyDecodable Cert := polyDecodable_prod hn (polyDecodable_list hr)
  have h := combine Bool.and (combine Bool.and (hi _ hx) (hc _ hw)) (polyRaw hx hw)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun ⟨x, w⟩ => ?_
  rw [show bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w from rfl]
  simp only [Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    StreamScan.unframeBits_encode, verify]

/-- **TWO-PROCESSOR FLOW-SHOP WITH BOUNDED BUFFER belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorFlowShopBoundedBuffer_mem_NP :
    twoProcessorFlowShopBoundedBufferDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 46 * (Polynomial.X + 1) ^ 2, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := Inst) x with
  | none => simp [twoProcessorFlowShopBoundedBufferDec, hx, verify]
  | some i =>
    simp only [twoProcessorFlowShopBoundedBufferDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, hf⟩
      obtain ⟨z, hlen, hz⟩ := complete hx hw hf
      refine ⟨bitEncode z, by simpa using hlen, ?_⟩
      simp [verify, hx, rawCheck_eq hx (bitDecode_bitEncode z), hz]
    · rintro ⟨w, _, hv⟩
      cases hw : bitDecode (α := Cert) w with
      | none => simp [verify, hw] at hv
      | some z =>
        apply sound (w := z)
        simpa [verify, hx, hw, rawCheck_eq hx hw] using hv

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBuffer
