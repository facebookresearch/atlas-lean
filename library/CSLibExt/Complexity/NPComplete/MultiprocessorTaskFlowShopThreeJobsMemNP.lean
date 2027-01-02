/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobsDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.DecodedInputTests
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.Decoded
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds
import Mathlib.Order.Interval.Set.Disjoint

/-!
# MPT flow shop with three jobs belongs to NP

A certificate gives the table of start times `σ j s`, the number `r` of stages and a list of
stage indices. The verifier checks that the list holds exactly the indices `0, …, r - 1` (it
contains `0`, lies below `r`, and holds `s + 1` with every `s < r - 1`), so that it can range over
the stages without counting up to `r`. For every operation it computes the finishing time
`σ j s + p_js` by binary addition and checks that it is at most `K`, that the next operation of
the job starts no earlier, and that two different operations whose machine sets share a machine
occupy disjoint intervals. A missing table entry reads as zero. Every start time of a schedule
meeting `K` is at most `K`, so a yes-instance has a certificate of quadratic length.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobs

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop Decoded
open Cslib.Complexity.PolyTimeKit (length_bitEncode_list_le size_le_self)
open MultipurposeFlowShopThreeJobs (MultipurposeFlowShopThreeJobsInstance Job Stage processingTime)
open MultipurposeFlowShopPrecedenceMakespan (StagesWellFormed completionTime)
open MultiprocessorTaskFlowShopPrecedenceMakespan (IsMPTFlowShopSchedule)

-- Two half-open intervals of naturals are disjoint when one of them is empty or one ends before
-- the other starts.
private theorem disjoint_Ico_iff (a b c d : ℕ) :
    Disjoint (Finset.Ico a b) (Finset.Ico c d) ↔ (b ≤ a ∨ d ≤ c) ∨ (b ≤ c ∨ d ≤ a) := by
  rw [← Finset.disjoint_coe, Finset.coe_Ico, Finset.coe_Ico, Set.Ico_disjoint_Ico]
  omega

/-! ### The certificate check -/

-- The table of start times, the number of stages and a list of stage indices.
private abbrev Certificate := List (List ℕ) × ℕ × List ℕ

private abbrev Input := MultipurposeFlowShopThreeJobsInstance × Certificate

-- An entry of a table, zero when missing.
private def entry (T : List (List ℕ)) (j s : ℕ) : ℕ := (T.getD j []).getD s 0

-- Three jobs, `n` stages, and one processing time per job and stage.
private def Sizes (i : MultipurposeFlowShopThreeJobsInstance) (n : ℕ) : Prop :=
  i.2.2.1.length = 3 ∧ i.2.1.length = n ∧ ∀ row ∈ i.2.2.1, row.length = n

-- Every machine set is nonempty and names machines below `m`.
private def MachineSets (i : MultipurposeFlowShopThreeJobsInstance) : Prop :=
  ∀ M ∈ i.2.1, (∃ k ∈ M, k = k) ∧ ∀ k ∈ M, k < i.1

-- `l` holds exactly the indices below `n`, for `n ≥ 1`.
private def Covers (n : ℕ) (l : List ℕ) : Prop :=
  0 ∈ l ∧ ∀ s ∈ l, s < n ∧ (s + 1 < n → s + 1 ∈ l)

private theorem Covers.mem_of_lt {n : ℕ} {l : List ℕ} (h : Covers n l) : ∀ s, s < n → s ∈ l
  | 0, _ => h.1
  | s + 1, hs => (h.2 s (h.mem_of_lt s (Nat.lt_of_succ_lt hs))).2 hs

-- Two listed stages with the same machines are the same stage.
private def Distinct (i : MultipurposeFlowShopThreeJobsInstance) (l : List ℕ) : Prop :=
  ∀ s ∈ l, ∀ t ∈ l, (∀ k ∈ i.2.1.getD s [], k ∈ i.2.1.getD t []) →
    (∀ k ∈ i.2.1.getD t [], k ∈ i.2.1.getD s []) → s = t

-- The start times meet the bound, the stage order and the machine conflicts.
private def Timetable (i : MultipurposeFlowShopThreeJobsInstance) (l : List ℕ)
    (T : List (List ℕ)) : Prop :=
  ∀ j ∈ List.range 3, ∀ s ∈ l,
    entry T j s + entry i.2.2.1 j s ≤ i.2.2.2 ∧
      (∀ t ∈ l, s + 1 = t → entry T j s + entry i.2.2.1 j s ≤ entry T j t) ∧
      ∀ k ∈ List.range 3, ∀ t ∈ l, (∃ q ∈ i.2.1.getD s [], q ∈ i.2.1.getD t []) →
        (j = k ∧ s = t) ∨
          Disjoint (Finset.Ico (entry T j s) (entry T j s + entry i.2.2.1 j s))
            (Finset.Ico (entry T k t) (entry T k t + entry i.2.2.1 k t))

private def Accepts (z : Input) : Prop :=
  Sizes z.1 z.2.2.1 ∧ MachineSets z.1 ∧ Covers z.2.2.1 z.2.2.2 ∧ Distinct z.1 z.2.2.2 ∧
    Timetable z.1 z.2.2.2 z.2.1

private theorem testAccepts : Test Accepts := by
  unfold Accepts Timetable entry
  simp only [disjoint_Ico_iff]
  unfold Sizes MachineSets Covers Distinct
  apply_rules (maxDepth := 800) [Test.and, Test.or, Test.all, Test.ex, Test.imp, Test.mem,
    Test.eq, Test.lt, Test.le, Readable.input, Readable.const, Readable.get, Readable.len,
    Readable.add, Readable.fst, Readable.snd]

/-! ### Soundness and completeness of the check -/

private theorem shape_iff_wellFormed (i : MultipurposeFlowShopThreeJobsInstance) (n : ℕ)
    (l : List ℕ) : Sizes i n ∧ MachineSets i ∧ Covers n l ∧ Distinct i l ↔
      i.2.1.length = n ∧ Covers n l ∧ WellFormed i := by
  unfold Sizes MachineSets Distinct WellFormed MultipurposeFlowShopThreeJobs.WellFormed
    StagesWellFormed
  have hmem {l : List ℕ} (hc : Covers n l) (s : ℕ) : s ∈ l ↔ s < n :=
    ⟨fun hs => (hc.2 s hs).1, hc.mem_of_lt s⟩
  constructor
  · rintro ⟨⟨h3, hn, hrows⟩, hsets, hc, hd⟩
    refine ⟨hn, hc, ⟨⟨List.ne_nil_of_length_pos (hn ▸ (hc.2 0 hc.1).1), fun M hM =>
      (hsets M hM).2, ?_⟩, h3, fun row hrow => (hrows row hrow).trans hn.symm⟩, fun M hM => ?_⟩
    · rw [List.nodup_iff_injective_get]
      intro s t hst
      have hs : s.val ∈ l := (hmem hc _).mpr (hn ▸ by simpa using s.isLt)
      have ht : t.val ∈ l := (hmem hc _).mpr (hn ▸ by simpa using t.isLt)
      simp only [List.get_eq_getElem, List.getElem_map] at hst
      have es : i.2.1.getD s.val [] = i.2.1[s.val]'(by simpa using s.isLt) :=
        List.getD_eq_getElem _ _ _
      have et : i.2.1.getD t.val [] = i.2.1[t.val]'(by simpa using t.isLt) :=
        List.getD_eq_getElem _ _ _
      apply Fin.ext
      apply hd _ hs _ ht
      · intro k hk
        rw [es] at hk
        rw [et, ← List.mem_toFinset, ← hst, List.mem_toFinset]
        exact hk
      · intro k hk
        rw [et] at hk
        rw [es, ← List.mem_toFinset, hst, List.mem_toFinset]
        exact hk
    · obtain ⟨k, hk, -⟩ := (hsets M hM).1
      exact List.ne_nil_of_mem hk
  · rintro ⟨hn, hc, ⟨⟨-, hk, hd⟩, h3, hrows⟩, hne⟩
    refine ⟨⟨h3, hn, fun row hrow => (hrows row hrow).trans hn⟩,
      fun M hM => ⟨?_, hk M hM⟩, hc, ?_⟩
    · obtain ⟨k, hk'⟩ := List.exists_mem_of_ne_nil M (hne M hM)
      exact ⟨k, hk', rfl⟩
    · intro s hs t ht hsub hsup
      have hs' : s < i.2.1.length := hn ▸ (hmem hc s).mp hs
      have ht' : t < i.2.1.length := hn ▸ (hmem hc t).mp ht
      rw [List.getD_eq_getElem _ _ hs', List.getD_eq_getElem _ _ ht'] at hsub hsup
      have he : (i.2.1.map List.toFinset)[s]'(by simpa using hs') =
          (i.2.1.map List.toFinset)[t]'(by simpa using ht') := by
        simp only [List.getElem_map]
        ext k
        simp only [List.mem_toFinset]
        exact ⟨hsub k, hsup k⟩
      exact (hd.getElem_inj_iff).mp he

-- The conditions on the operation of job `j` in stage `s`, with start times read from `T`.
private def OpOk (i : MultipurposeFlowShopThreeJobsInstance) (T : List (List ℕ)) (j : Job i)
    (s : Stage i) : Prop :=
  entry T j s + processingTime i j s ≤ i.2.2.2 ∧
    (∀ t : Stage i, s.val + 1 = t.val → entry T j s + processingTime i j s ≤ entry T j t) ∧
    ∀ (k : Job i) (t : Stage i), (∃ q ∈ i.2.1.get s, q ∈ i.2.1.get t) →
      (j.val = k.val ∧ s.val = t.val) ∨
        Disjoint (Finset.Ico (entry T j s) (entry T j s + processingTime i j s))
          (Finset.Ico (entry T k t) (entry T k t + processingTime i k t))

private theorem timetable_iff {i : MultipurposeFlowShopThreeJobsInstance} {l : List ℕ}
    (hw : WellFormed i) (hc : Covers i.2.1.length l) (T : List (List ℕ)) :
    Timetable i l T ↔ ∀ j s, OpOk i T j s := by
  have hj (P : ℕ → Prop) : (∀ j ∈ List.range 3, P j) ↔ ∀ j : Job i, P j := by
    rw [← hw.1.2.1]
    exact ⟨fun h j => h j (List.mem_range.mpr j.isLt), fun h j hj => h ⟨j, List.mem_range.mp hj⟩⟩
  have hs (P : ℕ → Prop) : (∀ s ∈ l, P s) ↔ ∀ s : Stage i, P s := by
    refine ⟨fun h s => h s (hc.mem_of_lt s s.isLt), fun h s hs => ?_⟩
    exact h ⟨s, (hc.2 s hs).1⟩
  have hμ (s : Stage i) : i.2.1.getD s.val [] = i.2.1.get s := List.getD_eq_getElem _ _ _
  have hp (j : Job i) (s : Stage i) : entry i.2.2.1 j s = processingTime i j s := by
    rw [entry, List.getD_eq_getElem _ _ j.isLt]
    rfl
  simp only [Timetable, OpOk, hj, hs, hμ, hp]

private theorem sound {i : MultipurposeFlowShopThreeJobsInstance} {c : Certificate}
    (h : Accepts (i, c)) : WellFormed i ∧ MultiprocessorTaskFlowShopThreeJobsFeasible i := by
  obtain ⟨T, n, l⟩ := c
  obtain ⟨hz, hm, hc, hd, ht⟩ := h
  obtain ⟨rfl, -, hw⟩ := (shape_iff_wellFormed i n l).mp ⟨hz, hm, hc, hd⟩
  have ok := (timetable_iff hw hc T).mp ht
  refine ⟨hw, fun j s => entry T j s, ⟨fun j s hs => ?_, fun j s k t hne hq => ?_⟩, fun j => ?_⟩
  · exact (ok j s).2.1 ⟨s.val + 1, hs⟩ rfl
  · obtain ⟨q, hq₁, hq₂⟩ := hq
    exact ((ok j s).2.2 k t ⟨q, hq₁, hq₂⟩).resolve_left fun he =>
      hne (Prod.ext (Fin.ext he.1) (Fin.ext he.2))
  · exact Finset.sup_le fun s _ => (ok j s).1

-- The table of a function of the jobs and stages.
private def tableOf {J S : ℕ} (f : Fin J → Fin S → ℕ) : List (List ℕ) :=
  (List.finRange J).map fun j => (List.finRange S).map (f j)

private theorem entry_tableOf {J S : ℕ} (f : Fin J → Fin S → ℕ) (j : Fin J) (s : Fin S) :
    f j s = entry (tableOf f) j s := by
  have hj : j.val < (tableOf f).length := by simp [tableOf]
  have hs : s.val < ((tableOf f)[j.val]'hj).length := by simp [tableOf]
  rw [entry, List.getD_eq_getElem _ _ hj, List.getD_eq_getElem _ _ hs]
  simp [tableOf]

private def certificateOf (i : MultipurposeFlowShopThreeJobsInstance)
    (σ : Job i → Stage i → ℕ) : Certificate :=
  (tableOf σ, i.2.1.length, List.range i.2.1.length)

private theorem complete {i : MultipurposeFlowShopThreeJobsInstance} (hw : WellFormed i)
    {σ : Job i → Stage i → ℕ} (hs : IsMPTFlowShopSchedule i.2.1 (processingTime i) σ)
    (hk : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    Accepts (i, certificateOf i σ) := by
  have hc : Covers i.2.1.length (List.range i.2.1.length) := by
    refine ⟨List.mem_range.mpr (List.length_pos_iff.mpr hw.1.1.1), fun s hs => ?_⟩
    exact ⟨List.mem_range.mp hs, fun h => List.mem_range.mpr h⟩
  obtain ⟨hz, hm, -, hd⟩ := (shape_iff_wellFormed _ _ _).mpr ⟨rfl, hc, hw⟩
  refine ⟨hz, hm, hc, hd, (timetable_iff hw hc _).mpr fun j s => ?_⟩
  simp only [OpOk, certificateOf, ← entry_tableOf]
  refine ⟨le_trans (Finset.le_sup (f := fun t => σ j t + processingTime i j t)
    (Finset.mem_univ s)) (hk j), fun t ht => ?_, fun k t hq => ?_⟩
  · have hlt : s.val + 1 < i.2.1.length := ht ▸ t.isLt
    have he : (⟨s.val + 1, hlt⟩ : Stage i) = t := Fin.ext ht
    exact he ▸ hs.1 j s hlt
  · by_cases he : (j, s) = (k, t)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      exact Or.inl ⟨rfl, rfl⟩
    · obtain ⟨q, hq₁, hq₂⟩ := hq
      exact Or.inr (hs.2 j s k t he ⟨q, hq₁, hq₂⟩)

/-! ### The length of the certificate -/

private theorem certificate_length_le {i : MultipurposeFlowShopThreeJobsInstance}
    {x : List Bool} (hx : bitDecode x = some i) (hw : WellFormed i) {σ : Job i → Stage i → ℕ}
    (hk : ∀ j, completionTime (processingTime i) σ j ≤ i.2.2.2) :
    (bitEncode (certificateOf i σ)).length ≤ 60 * (x.length + 1) ^ 2 := by
  set y := x.length + 1 with hy
  have hr : i.2.1.length ≤ y := (decoded_middle_list_length_le hx).trans (Nat.le_succ _)
  obtain ⟨m, μ, P, K⟩ := i
  obtain ⟨a, b, rfl, -, hb⟩ := decoded_pair_parts hx
  obtain ⟨c, d, rfl, -, hd⟩ := decoded_pair_parts hb
  obtain ⟨e, f, rfl, -, hf⟩ := decoded_pair_parts hd
  have hK : K.size ≤ y := by
    refine le_trans ?_ (show f.length + 1 ≤ y by simp [hy]; omega)
    rw [← Option.some.inj hf, ← BinaryNatEncoding.length_encodeNat]
    exact Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode f ▸
      Cslib.Complexity.FramedCNF.length_normalizeNat_le f
  have hrow : ∀ row ∈ tableOf σ, (bitEncode row).length ≤ y * (2 * y + 1) := by
    intro row hrow
    obtain ⟨j, -, rfl⟩ := List.mem_map.mp hrow
    refine (list_nat_encode_length_le _ y fun v hv => ?_).trans ?_
    · obtain ⟨s, -, rfl⟩ := List.mem_map.mp hv
      have hb : σ j s + processingTime (m, μ, P, K) j s ≤ K :=
        le_trans (Finset.le_sup (f := fun t => σ j t + processingTime (m, μ, P, K) j t)
          (Finset.mem_univ s)) (hk j)
      exact (Nat.size_le_size ((Nat.le_add_right _ _).trans hb)).trans hK
    · rw [List.length_map, List.length_finRange]
      exact Nat.mul_le_mul_right _ hr
  have ht := length_bitEncode_list_le hrow
  have hrange := bounded_nat_list_encode_length_le (List.range μ.length) y
    (by simpa using hr) fun v hv => (List.mem_range.mp hv).trans_le hr
  have hn : (bitEncode μ.length).length ≤ y := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (size_le_self _).trans hr
  have h3 : (tableOf σ).length = 3 := by simpa [tableOf] using hw.1.2.1
  rw [h3] at ht
  refine (pair_bound ht (pair_bound hn hrange)).trans ?_
  unfold pairSize
  have hy1 : 1 ≤ y := Nat.succ_pos _
  nlinarith

/-! ### The verifier -/

-- Keep the raw check available for the malformed-input test. The decoding guard rejects
-- malformed pairs without evaluating the chosen polynomial-time test.
private noncomputable def testAccepts.run : List Bool → Bool := Classical.choose testAccepts

private def verify (g : List Bool → Bool) (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := Input) (delimit q.1 ++ q.2)).isSome && g (delimit q.1 ++ q.2)

/-- **MPT FLOW SHOP WITH THREE JOBS (`FMPT|n = 3|C_max`) belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem multiprocessorTaskFlowShopThreeJobs_mem_NP :
    multiprocessorTaskFlowShopThreeJobsDec ∈ Cslib.Complexity.NP := by
  classical
  have hi : PolyDecodable MultipurposeFlowShopThreeJobsInstance := by
    apply_rules [polyDecodable_prod, polyDecodable_list, polyDecodable_nat]
  have hc : PolyDecodable Certificate := by
    apply_rules [polyDecodable_prod, polyDecodable_list, polyDecodable_nat]
  refine DecodedInputTests.mem_NP_of_checks (check := fun i c => Accepts (i, c))
    (good := fun i => WellFormed i ∧ MultiprocessorTaskFlowShopThreeJobsFeasible i)
    hi hc (Polynomial.C 60 * (Polynomial.X + 1) ^ 2) (fun x => ?_)
    testAccepts (fun _ _ h => sound h) ?_
  · cases hx : bitDecode (α := MultipurposeFlowShopThreeJobsInstance) x <;>
      simp [multiprocessorTaskFlowShopThreeJobsDec, hx]
  · rintro x i hx ⟨hw, σ, hs, hk⟩
    exact ⟨certificateOf i σ, complete hw hs hk, by simpa using certificate_length_le hx hw hk⟩

end MetaMathlibExt.Complexity.NPComplete.MultiprocessorTaskFlowShopThreeJobs
