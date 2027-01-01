/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Transcriptomics.RibosomePSiteOffset

/-!
# Two-step P-site offset estimation and the TIS accuracy score

The input reads range over the length bins under consideration. Only the reads retained by the
flanking filter contribute to the estimate and the score. Neither stage breaks ties within an
extremity.
-/

@[expose] public section

namespace Domains.Biology.Transcriptomics.RibosomePSiteOffset

variable {FL : ℕ} {reads : Multiset Read} {t5 t3 c : ℕ → ℤ} {m5 m3 : ℤ}

private theorem assigned_zero (h : IsTwoStepEstimate FL reads t5 t3 m5 m3 c) :
    let e := optimalExtremity (readOffsets FL reads t5) (readOffsets FL reads t3) m5 m3
    0 < pSiteProfile e c (reads.filter (Read.Retained FL)) 0 := by
  intro e
  let o := optimalOffset (readOffsets FL reads t5) (readOffsets FL reads t3) m5 m3
  have hm : o ∈ readOffsets FL reads (e.pick t5 t3) := by
    have hp : readOffsets FL reads (e.pick t5 t3) =
        e.pick (readOffsets FL reads t5) (readOffsets FL reads t3) := by cases e <;> rfl
    rw [hp]
    exact (isMode_optimalOffset h.mode5 h.mode3).1
  obtain ⟨r, hr, ht⟩ := Multiset.mem_map.mp hm
  obtain ⟨hr, hk⟩ := Multiset.mem_filter.mp hr
  have hc : c r.length = e.pick t5 t3 r.length := (h.corrected r hr hk).1 ht
  -- Express the selected offset from the 5' end, even if the 3' end won.
  let off := e.pick c (fun L => (L : ℤ) - 1 - c L)
  have hmax : IsTemporaryOffset5 FL reads r.length (off r.length) := by
    unfold off
    cases he : e with
    | fivePrime =>
      rw [he] at hc
      rw [Extremity.pick, hc]
      exact h.temporary5 r hr hk
    | threePrime =>
      rw [he] at hc
      rw [Extremity.pick, hc]
      exact (isTemporaryOffset3_iff _ _ _ _).mp (h.temporary3 r hr hk)
  have hpos : 0 < profile5 FL reads r.length r.fivePrime :=
    Multiset.card_pos_iff_exists_mem.mpr ⟨r, Multiset.mem_filter.mpr ⟨hr, hk, rfl, rfl⟩⟩
  obtain ⟨s, hs⟩ := Multiset.card_pos_iff_exists_mem.mp
    (hpos.trans_le (hmax.2 _ ((retained_iff_mem_window5 FL r).mp hk)))
  obtain ⟨hs, hkeep, hlen, hend⟩ := Multiset.mem_filter.mp hs
  refine Multiset.card_pos_iff_exists_mem.mpr ⟨s, Multiset.mem_filter.mpr
    ⟨Multiset.mem_filter.mpr ⟨hs, hkeep⟩, ?_⟩⟩
  have heq : pSite e c s = pSite .fivePrime off s := by
    unfold off
    cases e with
    | fivePrime => rfl
    | threePrime => exact pSite_threePrime c s
  rw [heq, pSite, hlen, hend, neg_add_cancel]

/-- For fixed temporary offsets and candidate modes, a correction exists precisely when
both offsets maximize their profiles in each retained length bin, the modes are valid, and
each bin that disagrees with the winning mode has a strict peak at the selected end. No
peak is needed in a bin that agrees. This criterion is derived here. -/
theorem exists_isTwoStepEstimate_iff :
    let s5 := readOffsets FL reads t5
    let s3 := readOffsets FL reads t3
    let e := optimalExtremity s5 s3 m5 m3
    let o := optimalOffset s5 s3 m5 m3
    (∃ c, IsTwoStepEstimate FL reads t5 t3 m5 m3 c) ↔
      (∀ r ∈ reads, r.Retained FL → IsTemporaryOffset5 FL reads r.length (t5 r.length)) ∧
      (∀ r ∈ reads, r.Retained FL → IsTemporaryOffset3 FL reads r.length (t3 r.length)) ∧
      s5.IsMode m5 ∧ s3.IsMode m3 ∧
      ∀ r ∈ reads, r.Retained FL → e.pick t5 t3 r.length ≠ o →
        (localMaxDistances FL reads r.length e).Nonempty := by
  intro s5 s3 e o
  constructor
  · rintro ⟨c, h⟩
    exact ⟨h.temporary5, h.temporary3, h.mode5, h.mode3, fun r hr hk hn =>
      ⟨c r.length, ((h.corrected r hr hk).2 hn).1⟩⟩
  rintro ⟨ht5, ht3, hm5, hm3, hpeak⟩
  have ex (L : ℕ) : ∃ d, ∀ r ∈ reads, r.Retained FL → r.length = L →
      IsCorrectedOffset (localMaxDistances FL reads L e) o (e.pick t5 t3 L) d := by
    by_cases hL : ∃ r ∈ reads, r.Retained FL ∧ r.length = L
    · obtain ⟨r, hr, hk, rfl⟩ := hL
      obtain ⟨d, hd⟩ := exists_isCorrectedOffset (localMaxDistances_finite FL reads r.length e)
        o _ (hpeak r hr hk)
      exact ⟨d, fun _ _ _ _ => hd⟩
    · exact ⟨0, fun r hr hk he => (hL ⟨r, hr, hk, he⟩).elim⟩
  exact ⟨fun L => (ex L).choose, ht5, ht3, hm5, hm3,
    fun r hr hk => (ex r.length).choose_spec r hr hk rfl⟩

variable {K : Type*} [Field K]

/-- **Two-step P-site offset estimation and the TIS accuracy score.** For reads in the
chosen length range, `f` counts the retained reads at their assigned P-sites and `s` is the
in-frame count on `[0, 14]` divided by that on `[-15, 14]`. Both use one two-step estimate:
length-specific global maxima, modes weighted by retained reads (5' wins equal frequencies),
and a nearest strict local maximum for each length differing from the winning mode. All
choices within ties are allowed.

Source: F. Lauria, T. Tebaldi, P. Bernabò, E. J. N. Groen, T. H. Gillingwater, G. Viero,
*riboWaltz: Optimization of ribosome P-site positioning in ribosome profiling data*, PLoS
Computational Biology 14 (2018) e1006169, Design and implementation (P-site offset computation
and correction) and Results (TIS accuracy score) (not read; unverified). -/
def IsTwoStepTISScore (FL : ℕ) (reads : Multiset Read) (f : ℤ → ℕ) (s : K) : Prop :=
  ∃ t5 t3 m5 m3 c, IsTwoStepEstimate FL reads t5 t3 m5 m3 c ∧
    f = pSiteProfile (optimalExtremity (readOffsets FL reads t5) (readOffsets FL reads t3) m5 m3)
      c (reads.filter (Read.Retained FL)) ∧ s = tisAccuracyScore (fun x => (f x : K))

/-- Every two-step assignment puts a retained read at zero and has a positive in-frame
denominator. Its score is one exactly when there are no upstream in-frame assignments in
the window. Increasing the upstream in-frame counts, at least one strictly, while keeping
the downstream in-frame counts fixed strictly lowers the score. Derived here. -/
theorem IsTwoStepTISScore.spec [LinearOrder K] [IsStrictOrderedRing K]
    {f : ℤ → ℕ} {s : K} (h : IsTwoStepTISScore FL reads f s) :
    0 < f 0 ∧ 0 < ∑ x ∈ tisWindowFrame, (f x : K) ∧
      (s = 1 ↔ ∀ x ∈ upstreamFrame, f x = 0) ∧
      ∀ g : ℤ → ℕ, (∀ x ∈ downstreamFrame, g x = f x) → (∀ x ∈ upstreamFrame, f x ≤ g x) →
        (∃ x ∈ upstreamFrame, f x < g x) → tisAccuracyScore (fun x => (g x : K)) < s := by
  obtain ⟨t5, t3, m5, m3, c, he, hf, rfl⟩ := h
  have h0 : 0 < f 0 := hf.symm ▸ assigned_zero he
  have hpos (w : Finset ℤ) (hw : 0 ∈ w) : 0 < ∑ x ∈ w, (f x : K) :=
    Finset.sum_pos' (fun _ _ => Nat.cast_nonneg _) ⟨0, hw, Nat.cast_pos.mpr h0⟩
  have hd := hpos downstreamFrame (by decide)
  refine ⟨h0, hpos tisWindowFrame (by decide), ?_, ?_⟩
  · rw [tisAccuracyScore_eq_one_iff (fun _ _ => Nat.cast_nonneg _) hd]
    simp only [Nat.cast_eq_zero]
  · rintro g hdown hle ⟨x, hx, hlt⟩
    exact tisAccuracyScore_lt_of_upstream_lt (fun _ _ => Nat.cast_nonneg _) hd
      (fun y hy => congrArg Nat.cast (hdown y hy)) (fun y hy => Nat.cast_le.mpr (hle y hy))
      ⟨x, hx, Nat.cast_lt.mpr hlt⟩

end Domains.Biology.Transcriptomics.RibosomePSiteOffset
