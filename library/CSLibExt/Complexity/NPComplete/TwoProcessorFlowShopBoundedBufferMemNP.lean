/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBufferDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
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

open MetaMathlibExt BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding Decoded FrameLoop
open Cslib.Complexity.PolyTimeKit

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
  · have hn := decoded_fst_list_length_le hx
    obtain ⟨hd', hb'⟩ := decode_pair_fields (decode_pair_fields hx).2
    have hD := Cslib.Complexity.FramedCNF.length_normalizeNat_le (firstFrame (afterFrame x))
    have hB := Cslib.Complexity.FramedCNF.length_normalizeNat_le (afterFrame (afterFrame x))
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode,
      BinaryNatEncoding.length_encodeNat] at hD hB
    rw [Option.some.inj hd'] at hD
    rw [Option.some.inj hb'] at hB
    have := length_frames x
    have := length_frames (afterFrame x)
    have hl : (bitEncode C).length ≤ listSize x.length (15 * (x.length + 1) + 7) := by
      refine list_bound (by simpa [C] using hn) ?_
      intro p hmem
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hmem
      have htime {k : ℕ} (hk : k ≤ i.2.1) := (Nat.size_le_size hk).trans hD
      have hs₁ := htime ((Nat.le_add_right _ _).trans (hd j).1)
      have he₁ := htime (hd j).1
      have hs₂ := htime ((Nat.le_add_right _ _).trans (hd j).2)
      have he₂ := htime (hd j).2
      have hslot := (Nat.size_le_size (hc j (Finset.mem_univ _)).1).trans hB
      have hindex := size_le_self j.val
      simp only [f, l, r, length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
      omega
    rw [length_bitEncode_prod, BinaryNatEncoding.length_bitEncode]
    have := size_le_self i.1.length
    unfold listSize at hl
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

/-! ### Polynomial-time checks on decoded rows -/

-- Executable form of the decoded check for bit-string examples.
private def verify (q : List Bool × List Bool) : Bool :=
  match bitDecode q.1, bitDecode q.2 with
  | some i, some w => check i w
  | _, _ => false

private theorem checkPoly : DecodedInputTests.Checks
    (fun z : Inst × Cert => check z.1 z.2 = true) := by
  have pred {α : Type} [BitstringEncoding α] {rows : α → List Row} {k : α → ℕ}
      (hr : Readable rows) (hk : Readable k) : Test fun z => predOk (rows z) (k z) = true := by
    simp only [predOk, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true]
    apply Test.or (Test.eq hk (.const 0))
    apply Test.ex hr
    exact Test.eq (Readable.input.snd.fst.add (.const 1)) hk.lift
  have h : Readable (fun z : Inst × Cert => z) := .input
  have jobs := h.fst.fst
  have rows := h.snd.snd
  change Test (fun z : Inst × Cert => check z.1 z.2 = true)
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  apply Test.and (((Test.lt (.const 0) h.fst.snd.fst).and (Test.eq h.snd.fst jobs.len)).and
    (pred rows h.snd.fst))
  apply Test.all rows
  have p : Readable (fun z : (Inst × Cert) × Row => z.2) := Readable.input.snd
  apply Test.and
  · apply Test.and (pred rows.lift p.fst)
    apply Test.and (Test.lt p.fst jobs.len.lift)
    have job := jobs.lift.get p.fst (0, 0)
    have a := p.snd.fst
    have b := p.snd.snd.fst
    simp only [timesOk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
    have durations := (Test.eq (a.fst.add job.fst) a.snd).and (Test.eq (b.fst.add job.snd) b.snd)
    exact ((durations.and (Test.le a.snd b.fst)).and (Test.le b.snd h.fst.snd.fst.lift)).and
      ((Test.eq a.snd b.fst).or (Test.lt p.snd.snd.snd h.fst.snd.snd.lift))
  · apply Test.all rows.lift
    have sep {α : Type} [BitstringEncoding α] {a b : α → ℕ × ℕ}
        (ha : Readable a) (hb : Readable b) : Test fun z => separate (a z) (b z) = true := by
      simp only [separate, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
        decide_eq_false_iff_not, not_lt]
      exact ((Test.lt ha.fst hb.fst).and (Test.le ha.snd hb.fst)).or
        ((Test.lt hb.fst ha.fst).and (Test.le hb.snd ha.fst))
    have q : Readable (fun z : ((Inst × Cert) × Row) × Row => z.2) := Readable.input.snd
    have a := p.snd.fst.lift (β := Row)
    have b := p.snd.snd.fst.lift (β := Row)
    have c := q.snd.fst
    have d := q.snd.snd.fst
    simp only [compatible, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt]
    apply Test.or (Test.eq p.fst.lift q.fst)
    apply Test.and ((sep a c).and (sep b d))
    have diff := (Test.eq p.snd.snd.snd.lift q.snd.snd.snd).not
    exact (((diff.or (Test.eq a.snd b.fst)).or (Test.eq c.snd d.fst)).or
      (Test.le b.fst c.snd)).or (Test.le d.fst a.snd)

/-- **TWO-PROCESSOR FLOW-SHOP WITH BOUNDED BUFFER belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem twoProcessorFlowShopBoundedBuffer_mem_NP :
    twoProcessorFlowShopBoundedBufferDec ∈ Cslib.Complexity.NP := by
  classical
  have hn := polyDecodable_nat
  have ht := polyDecodable_prod hn hn
  have hi : PolyDecodable Inst := polyDecodable_prod (polyDecodable_list ht) ht
  have hr : PolyDecodable Row := polyDecodable_prod hn (polyDecodable_prod ht
    (polyDecodable_prod ht hn))
  have hc : PolyDecodable Cert := polyDecodable_prod hn (polyDecodable_list hr)
  refine DecodedInputTests.mem_NP_of_checks
    (good := fun i => WellFormed i ∧ TwoProcessorFlowShopBoundedBufferFeasible i)
    (check := fun i w => check i w = true) hi hc (Polynomial.C 46 * (Polynomial.X + 1) ^ 2)
    (fun x => ?_) checkPoly (fun _ _ => sound) ?_
  · cases hx : bitDecode (α := Inst) x <;> simp [twoProcessorFlowShopBoundedBufferDec, hx]
  · intro x i hx hg
    obtain ⟨w, hlen, hw⟩ := complete hx hg.1 hg.2
    exact ⟨w, hw, by simpa using hlen⟩

end MetaMathlibExt.Complexity.NPComplete.TwoProcessorFlowShopBoundedBuffer
