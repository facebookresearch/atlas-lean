/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.SemigroupPrimes.CircleAverage
import Mathlib.Topology.UrysohnsLemma

/-!
# Initial arcs of the residue circle

For coprime generators `1 < c < d`, fix `t ≥ 0` and `0 ≤ b ≤ 1`. To estimate
the logarithmic mass of primes up to `tcd` with normalized residue at most `b`
as `c` grows, approximate open intervals from below by continuous functions on
the circle. Applying this on both sides avoids assumptions on endpoint masses.
-/

@[expose] public noncomputable section

namespace MetaMathlibExt.SemigroupPrimes.Generators

open Filter Topology Real Finset MeasureTheory AddCircle

private theorem arc_minorant {a b u : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hu : u < b - a) :
    ∃ f : C(UnitAddCircle, ℝ), u < ∫ x, f x ∂haarAddCircle ∧
      (∀ x, f x ∈ Set.Icc (0 : ℝ) 1) ∧
      ∀ x ∈ Set.Ico (0 : ℝ) 1, (x ≤ a ∨ b ≤ x) → f x = 0 := by
  by_cases hu' : u < 0
  · exact ⟨0, by simpa, by simp, by simp⟩
  let δ := (b - a - u) / 4
  have hd : 0 < δ := by unfold δ; linarith
  have hw : u < b - δ - (a + δ) := by unfold δ; linarith
  have hl : a + δ ≤ b - δ := by linarith
  let e := fun x : ℝ => (x : UnitAddCircle)
  have he : Continuous e := AddCircle.continuous_mk' 1
  let s := Set.Icc 0 a ∪ Set.Icc b 1
  let t := Set.Icc (a + δ) (b - δ)
  have hs : IsClosed (e '' s) := ((isCompact_Icc.union isCompact_Icc).image he).isClosed
  have ht : IsClosed (e '' t) := (isCompact_Icc.image he).isClosed
  have dis : Disjoint (e '' s) (e '' t) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, ⟨hy, hy'⟩, hxy⟩
    rcases hx with ⟨h, h'⟩ | ⟨h, h'⟩
    · have hi : x ∈ Set.Ico 0 (0 + (1 : ℝ)) := ⟨h, by linarith⟩
      have hj : y ∈ Set.Ico 0 (0 + (1 : ℝ)) := ⟨by linarith, by linarith⟩
      linarith [(coe_eq_coe_iff_of_mem_Ico hj hi).mp hxy]
    · have hi : x ∈ Set.Ioc 0 (0 + (1 : ℝ)) := ⟨by linarith, by linarith⟩
      have hj : y ∈ Set.Ioc 0 (0 + (1 : ℝ)) := ⟨by linarith, by linarith⟩
      linarith [(coe_eq_coe_iff_of_mem_Ioc hj hi).mp hxy]
  obtain ⟨f, hf, hg, h⟩ := exists_continuous_zero_one_of_isClosed hs ht dis
  refine ⟨f, ?_, h, fun x hx hx' => hf (Set.mem_image_of_mem e ?_)⟩
  · rw [integral_haarAddCircle, inv_one, one_smul, ← UnitAddCircle.intervalIntegral_preimage 0,
      zero_add]
    have hm := intervalIntegral.integral_mono_interval (by linarith : 0 ≤ a + δ) hl
      (by linarith : b - δ ≤ 1) (μ := volume) (f := fun x : ℝ => f (e x))
      (ae_of_all _ fun x => (h _).1) ((f.continuous.comp he).intervalIntegrable _ _)
    have hi : (∫ x in (a + δ)..(b - δ), f (e x)) = b - δ - (a + δ) := by
      have hj : Set.EqOn (fun x => f (e x)) (fun _ => (1 : ℝ)) (Set.uIcc (a + δ) (b - δ)) := by
        rw [Set.uIcc_of_le hl]
        exact fun x hx => hg (Set.mem_image_of_mem e hx)
      rw [intervalIntegral.integral_congr hj, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    exact hw.trans_le (hi ▸ hm)
  · exact hx'.elim (fun he => Or.inl ⟨hx.1, he⟩) (fun he => Or.inr ⟨he, hx.2.le⟩)

/-- The primes up to `⌊tcd⌋₊` whose normalized residue for the coprime generators `1 < c < d` is
at most `b`. -/
def arc (g : Generators) (t b : ℝ) :=
  (⌊t * g.area⌋₊.primesLE).filter (fun n => g.position n ≤ b)

/-- The sum of the real natural logarithms of the members of `s`, with `log 0 = 0`. -/
def mass (s : Finset ℕ) := ∑ n ∈ s, log n

private theorem arc_raw {b t : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (ht : 0 < t) :
    Tendsto (fun g : Generators => mass (g.arc t b) / (t * g.area)) large (𝓝 b) := by
  rw [tendsto_order]
  constructor
  · intro u hu
    obtain ⟨f, h, hf, he⟩ := arc_minorant (a := 0) le_rfl hb.2 (by simpa : u < b - 0)
    filter_upwards [(tendsto_real_average ht f).eventually_const_lt h] with g hg
    refine hg.trans_le (div_le_div_of_nonneg_right ?_ (mul_pos ht g.area_pos).le)
    rw [mass, arc, sum_filter]
    refine sum_le_sum fun n _ => ?_
    have hp := Real.log_natCast_nonneg n
    split
    · exact mul_le_of_le_one_right hp (hf _).2
    · next h' =>
        rw [he _ (g.position_mem n) (Or.inr (le_of_not_ge h')), mul_zero]
  · intro u hu
    obtain ⟨f, h, hf, he⟩ := arc_minorant hb.1 le_rfl (show 1 - u < 1 - b by linarith)
    have hm : (∫ x, (1 - f : C(UnitAddCircle, ℝ)) x ∂haarAddCircle) < u := by
      have hi : Integrable f haarAddCircle := by
        simpa using f.continuous.continuousOn.integrableOn_compact
          (μ := (haarAddCircle : Measure UnitAddCircle)) isCompact_univ
      simp only [ContinuousMap.sub_apply, ContinuousMap.one_apply,
        integral_sub (integrable_const _) hi, integral_const, probReal_univ, one_smul]
      linarith
    filter_upwards [(tendsto_real_average ht (1 - f)).eventually_lt_const hm] with g hg
    refine lt_of_le_of_lt (div_le_div_of_nonneg_right ?_ (mul_pos ht g.area_pos).le) hg
    rw [mass, arc, sum_filter]
    refine sum_le_sum fun n _ => ?_
    have hp := Real.log_natCast_nonneg n
    rw [ContinuousMap.sub_apply, ContinuousMap.one_apply]
    split
    · next h' =>
        rw [he _ (g.position_mem n) (Or.inl h'), sub_zero, mul_one]
    · exact mul_nonneg hp (sub_nonneg.mpr (hf _).2)

/-- For fixed `0 ≤ b ≤ 1` and `0 ≤ t`, the sum of `log p` over primes up to
`tcd` with residue coordinate at most `b`, divided by `cd`, tends to `tb`
as `c` grows uniformly over larger coprime `d`. -/
theorem arc_limit {b t : ℝ} (hb : b ∈ Set.Icc (0 : ℝ) 1) (ht : 0 ≤ t) :
    Tendsto (fun g : Generators => mass (g.arc t b) / g.area) large (𝓝 (t * b)) := by
  rcases ht.eq_or_lt with rfl | ht
  · simpa [mass, arc] using (tendsto_const_nhds (x := (0 : ℝ)) (f := large))
  refine ((arc_raw hb ht).const_mul t).congr (fun g => ?_)
  rw [mul_comm t g.area, ← div_div, mul_div_cancel₀ _ ht.ne']

end MetaMathlibExt.SemigroupPrimes.Generators
