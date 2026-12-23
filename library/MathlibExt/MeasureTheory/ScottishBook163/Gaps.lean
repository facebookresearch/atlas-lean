/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.Avoidance
public import MathlibExt.MeasureTheory.ScottishBook163.Projection

/-!
# Keeping an unchanged interval after each surviving mark

For a finite index set `I` and `s` windows with union `U`, there is a subset `J` with
`|I ∖ U| ≤ |J| + s`. For every `m < n` in `J`, some `b` in `I` satisfies `m < b ≤ n` and
`(m,b]` misses `U`.

Let `ν` be monotone and let `x` be a level-`k` thin mark for `ν`. If `x` has at least `4 * s`
indices and at least half of them lie outside `U`, then under any prefix-preserving map fixing
coordinates outside `U`, the preimage of its carrier is the carrier of a level-`k` thin mark
of weight at most `x.weight * 4 ^ exponent k`.

## References

* [M. Talagrand, *Maharam's problem* (§5, Lemma 5.5, Case 3)][talagrand2006maharam]
-/

@[expose] public section

open Finset
open scoped NNReal

namespace MathlibExt.MeasureTheory.Talagrand

/-- After deleting at most one predecessor per window, consecutive gaps starting at retained
marks avoid every window. -/
theorem exists_clean_gaps {s : ℕ} (w : Fin s → Window) (I : Finset ℕ) :
    let U := univ.biUnion fun j ↦ Ioc (w j).left (w j).right
    ∃ J ⊆ I, (I \ U).card ≤ J.card + s ∧ ∀ m ∈ J, ∀ n ∈ J, m < n →
      ∃ b ∈ I, m < b ∧ b ≤ n ∧ ∀ i, m < i → i ≤ b → i ∉ U := by
  classical
  let U := univ.biUnion fun j ↦ Ioc (w j).left (w j).right
  let A (j : Fin s) := I.filter (· ≤ (w j).left)
  let pred (j : Fin s) := if h : (A j).Nonempty then (A j).max' h else 0
  let P := univ.image pred
  let J := (I \ U) \ P
  have hJI : J ⊆ I := sdiff_subset.trans sdiff_subset
  have hP : P.card ≤ s := by simpa [P] using card_image_le (s := univ) (f := pred)
  refine ⟨J, hJI, ?_, ?_⟩
  · have hsub : I \ U ⊆ J ∪ P := by
      intro x hx
      by_cases hp : x ∈ P
      · exact mem_union_right _ hp
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx, hp⟩)
    exact (card_le_card hsub).trans ((card_union_le J P).trans (Nat.add_le_add_left hP _))
  · intro m hm n hn hmn
    let K := I.filter (m < ·)
    have hnK : n ∈ K := mem_filter.mpr ⟨hJI hn, hmn⟩
    have hK : K.Nonempty := ⟨n, hnK⟩
    let b := K.min' hK
    have hb := mem_filter.mp (K.min'_mem hK)
    refine ⟨b, hb.1, hb.2, K.min'_le n hnK, ?_⟩
    intro i hmi hib hiU
    obtain ⟨j, _, hj⟩ := mem_biUnion.mp hiU
    obtain ⟨hleft, hright⟩ := mem_Ioc.mp hj
    have hmU := (mem_sdiff.mp (mem_sdiff.mp hm).1).2
    have hml : m ≤ (w j).left := by
      by_contra! hl
      exact hmU (mem_biUnion.mpr ⟨j, mem_univ _, mem_Ioc.mpr ⟨hl, hmi.le.trans hright⟩⟩)
    have hmA : m ∈ A j := mem_filter.mpr ⟨hJI hm, hml⟩
    have hA : (A j).Nonempty := ⟨m, hmA⟩
    have hpA : pred j ∈ A j := by simpa [pred, hA] using (A j).max'_mem hA
    have hmp : m < pred j := by
      refine lt_of_le_of_ne ?_ fun e ↦
        (mem_sdiff.mp hm).2 (e ▸ mem_image_of_mem pred (mem_univ j))
      simpa [pred, hA] using (A j).le_max' m hmA
    have hpK : pred j ∈ K := mem_filter.mpr ⟨(mem_filter.mp hpA).1, hmp⟩
    exact (K.min'_le _ hpK).not_gt (((mem_filter.mp hpA).2.trans_lt hleft).trans_le hib)

/-- A thin mark with at least half its indices outside the modified windows can be pulled
back, losing at most a factor `4 ^ exponent k` in price when there are at least four indices
per window. This is the thin-mark case of the induction's preimage bound. -/
theorem pull_thin_after_windows {s k : ℕ} (w : Fin s → Window) {x : Mark Event}
    {ν : Event → ENNReal} (hν : Monotone ν) (hx : x ∈ thinFamily k ν)
    {f : Point → Point} (hp : PreservesPrefixes f)
    (hfix : ∀ y i, i ∉ univ.biUnion (fun j ↦ Ioc (w j).left (w j).right) → f y i = y i)
    (hs : 4 * s ≤ x.indices.card)
    (hout : x.indices.card ≤
      2 * (x.indices \ univ.biUnion (fun j ↦ Ioc (w j).left (w j).right)).card) :
    ∃ y ∈ thinFamily k ν, y.carrier = pull f hp.continuous x.carrier ∧
      y.weight ≤ x.weight * (4 : ℝ≥0) ^ exponent k := by
  obtain ⟨hne, hzero, hcard, hw, hthin⟩ := hx
  obtain ⟨J, hJI, hJsize, hclean⟩ := exists_clean_gaps w x.indices
  have hfour : x.indices.card ≤ 4 * J.card := by omega
  have hpos : 0 < J.card := by have hi := card_pos.mpr hne; omega
  let y : Mark Event := ⟨pull f hp.continuous x.carrier, J,
    x.weight * ((x.indices.card : ℝ≥0) / J.card) ^ exponent k⟩
  refine ⟨y, ⟨card_pos.mp hpos, fun h ↦ hzero (hJI h), (card_le_card hJI).trans hcard, ?_, ?_⟩,
    rfl, ?_⟩
  · change x.weight * ((x.indices.card : ℝ≥0) / J.card) ^ exponent k = price k (thinBudget k) J.card
    rw [hw]
    exact (price_restrict _ _ _ _ (card_ne_zero.mpr hne)).symm
  · intro m hm n hn hmn
    obtain ⟨b, hb, hmb, hbn, hgap⟩ := hclean m hm n hn hmn
    exact ((hthin m (hJI hm) b hb hmb).pull_fixed hν hmb.le hp.continuous hp
      (fun a i hmi hib ↦ hfix a i (hgap i hmi hib))).mono_right hbn
  · have hratio : (x.indices.card : ℝ≥0) / J.card ≤ 4 :=
      (div_le_iff₀ (by exact_mod_cast hpos)).mpr (by exact_mod_cast hfour)
    exact mul_le_mul_of_nonneg_left (NNReal.rpow_le_rpow hratio (by unfold exponent; positivity))
      zero_le

end MathlibExt.MeasureTheory.Talagrand
