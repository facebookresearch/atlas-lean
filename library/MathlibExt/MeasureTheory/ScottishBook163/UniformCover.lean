/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.ScottishBook163.RankCover

/-!
# Uniform covers at a limiting layer

Suppose each clopen `E i` in a sequence is independent of the prefix through rank `m`, and every
finite initial union costs less than `4` at layer `k`. For every `δ > 0` there is a clopen `C`
independent of the same prefix, of cost at most `8`, such that each `E i \ C` costs at most `δ`.

## References

* [M. Talagrand, *Maharam's problem* (§6, Lemma 6.5)][talagrand2006maharam]
-/

@[expose] public section

open Finset Filter
open scoped NNReal ENNReal Topology

namespace MathlibExt.MeasureTheory.Talagrand

/-- A prefix-independent sequence with uniformly cheap finite unions can be covered up to
arbitrarily small individual remainders by one prefix-independent clopen of cost at most eight. -/
theorem uniform_cover (k m : ℕ) (E : ℕ → Event) (hf : ∀ i, Free m (E i))
    (hl : ∀ N, cost k ((range N).sup E) < 4) {δ : ℝ≥0} (hδ : 0 < δ) :
    ∃ C : Event, Free m C ∧ cost k C ≤ 8 ∧ ∀ i, cost k (E i \ C) ≤ δ := by
  classical
  have cheap (N : ℕ) : ∃ F : Finset (Mark Event), Covers (limitFamily k) ((range N).sup E) F ∧
      (∑ x ∈ F, x.weight) < 4 := by
    have he : limitCost k ((range N).sup E) < 4 := by rw [← coe_cost]; exact_mod_cast hl N
    obtain ⟨F, hF, hw⟩ := coverCost_lt_iff.mp he
    exact ⟨F, hF, by exact_mod_cast hw⟩
  choose F hF hw using cheap
  choose Q hQ hsum hcov using fun N ↦ blocks_of_cover m (F N) (hF N).1 (hw N)
  have stable (r : ℕ) : ∃ b : Event, ∀ᶠ N in levels.toFilter, Q N r = b := by
    have he : ∀ᶠ N in levels.toFilter, ∃ b ∈ {X : Event | AtRank r X}, Q N r = b :=
      Eventually.of_forall fun N ↦ ⟨Q N r, (hQ N r).2, rfl⟩
    obtain ⟨b, _, hb⟩ := (Ultrafilter.eventually_exists_mem_iff (finite_atRank r)).mp he
    exact ⟨b,hb⟩
  choose b hb using stable
  have hs (S : Finset ℕ) := (eventually_all_finset S).mpr fun r _ ↦ hb r
  have hsum' (S : Finset ℕ) : ∑ r ∈ S, cost k (b r) ≤ 8 := by
    obtain ⟨N, he⟩ := (hs S).exists
    calc _ = ∑ r ∈ S, cost k (Q N r) := sum_congr rfl (fun r hr ↦ congrArg (cost k) (he r hr).symm)
         _ ≤ _ := hsum N S
  have hfree (r : ℕ) : Free m (b r) := by
    obtain ⟨N, he⟩ := (hb r).exists
    exact he ▸ (hQ N r).1
  have heach (i : ℕ) : ∃ j, E i ≤ (range (j + 1)).sup b := by
    obtain ⟨j, hj⟩ := exists_rank (E i)
    let J := max m j
    have he : ∀ᶠ N in levels.toFilter, i < N := Ultrafilter.of_le atTop (eventually_gt_atTop i)
    obtain ⟨N, hiN, heq⟩ := (he.and (hs (range (J + 1)))).exists
    have h := hcov N (E i) J (le_max_left _ _) (hf i) (hj.mono (le_max_right _ _))
      ((le_sup (f := E) (mem_range.mpr hiN)).trans (hF N).2)
    exact ⟨J, h.trans (Finset.sup_le fun r hr ↦ (heq r hr).symm ▸ le_sup (f := b) hr)⟩
  let v (r : ℕ) := cost k (b r)
  obtain ⟨M, htail⟩ := ((NNReal.tendsto_sum_nat_add v).eventually_lt_const hδ).exists
  let C := (range M).sup b
  refine ⟨C, Free.finset_sup _ _ (fun r _ ↦ hfree r), (cost_sup_finset _ _ _).trans (hsum' _), ?_⟩
  intro i
  obtain ⟨j, hj⟩ := heach i
  let Z := (range (j + 1)).sup (fun r ↦ b (r + M))
  have hZ : E i \ C ≤ Z := by
    rw [sdiff_le_iff]
    apply hj.trans
    refine Finset.sup_le fun r hr ↦ ?_
    by_cases h : r < M
    · exact (le_sup (f := b) (mem_range.mpr h)).trans le_sup_left
    · have hlt : r - M < j + 1 := (Nat.sub_le _ _).trans_lt (mem_range.mp hr)
      have hle := le_sup (f := fun r ↦ b (r + M)) (mem_range.mpr hlt)
      rw [Nat.sub_add_cancel (Nat.le_of_not_gt h)] at hle
      exact hle.trans le_sup_right
  refine ((cost_mono _ hZ).trans (cost_sup_finset _ _ _)).trans ?_
  have hshift : Summable (fun i ↦ v (i + M)) := by
    apply NNReal.summable_of_sum_range_le (c := 8)
    intro N
    let e : ℕ ↪ ℕ := ⟨(· + M), add_left_injective M⟩
    simpa only [Finset.sum_map, Function.Embedding.coeFn_mk, e] using hsum' ((range N).map e)
  exact (hshift.sum_le_tsum (range (j + 1)) (fun _ _ ↦ zero_le)).trans htail.le

end MathlibExt.MeasureTheory.Talagrand
