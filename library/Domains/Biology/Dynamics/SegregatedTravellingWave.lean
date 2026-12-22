/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Algebra.Support

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import MathlibExt.Analysis.Calculus.IntervalInverseDerivative

/-!
# Segregated travelling waves of a multi-phenotype pressure model

The existence theorem is
`WantedExt.Biology.SegregatedTravellingWaveWanted.exists_segregatedTravellingWave`.
-/

@[expose] public section

namespace WantedExt.Biology.SegregatedTravellingWaveWanted

open MeasureTheory Filter Topology Set

/-- The occupied open band of phenotype `i + 1`; phenotype one extends to minus infinity.
There are `k + 2` phenotypes, indexed from zero in Lean. -/
def waveBand (k : ℕ) (z : Fin (k + 2) → ℝ) (i : Fin (k + 2)) : Set ℝ :=
  if i = 0 then Iio (z i) else Ioo (z (i - 1)) (z i)

/-- A segregated travelling wave for the weighted-pressure model. The densities are zero
at interfaces; their weighted sum agrees almost everywhere with the continuous pressure
representative. Pressure is twice continuously differentiable inside bands and may have kinks
at their endpoints.
The weak equation is `-c nᵢ' - μᵢ (nᵢ p')' = αᵢ G(p) nᵢ`, including transmission across
interfaces, tested against continuously differentiable functions of compact support. -/
structure IsSegregatedTravellingWave (k : ℕ) (ω μ α M : Fin (k + 2) → ℝ)
    (G : ℝ → ℝ) (pbar c : ℝ) (z : Fin (k + 2) → ℝ)
    (n : Fin (k + 2) → ℝ → ℝ) (p : ℝ → ℝ) : Prop where
  speed_pos : 0 < c
  interface_zero : z 0 = 0
  interfaces_ordered : StrictMono z
  density_nonneg : ∀ i x, 0 ≤ n i x
  density_pos : ∀ i x, x ∈ waveBand k z i → 0 < n i x
  density_zero : ∀ i x, x ∉ waveBand k z i → n i x = 0
  density_continuous : ∀ i, ContinuousOn (n i) (waveBand k z i)
  density_decreasing : ∀ i, StrictAntiOn (n i) (waveBand k z i)
  mass_integrable : ∀ i, i ≠ 0 → IntegrableOn (n i) (waveBand k z i)
  mass_eq : ∀ i, i ≠ 0 → ∫ x in waveBand k z i, n i x = M i
  pressure_eq : ∀ᵐ x ∂volume, p x = ∑ i, ω i * n i x
  pressure_rear : Tendsto p atBot (𝓝 pbar)
  pressure_continuous : Continuous p
  pressure_pos : ∀ x, x < z (Fin.last (k + 1)) → 0 < p x
  pressure_decreasing : StrictAntiOn p (Iio (z (Fin.last (k + 1))))
  pressure_zero : ∀ x, z (Fin.last (k + 1)) ≤ x → p x = 0
  pressure_smooth : ∀ i, ContDiffOn ℝ 2 p (waveBand k z i)
  pressure_at_zero : p 0 = Real.sqrt
    (2 * c * ∑ j ∈ Finset.univ.erase 0, ω j * M j / μ j)
  interface_slopes : ∀ i j, i.val + 1 = j.val →
    HasDerivWithinAt p (-c / μ i) (Iic (z i)) (z i) ∧
      HasDerivWithinAt p (-c / μ j) (Ici (z i)) (z i)
  wave_equation : ∀ (i : Fin (k + 2)) (φ : ℝ → ℝ),
    ContDiff ℝ 1 φ → HasCompactSupport φ →
      Integrable (fun x => (c * n i x + μ i * n i x * deriv p x) * deriv φ x) ∧
      Integrable (fun x => α i * G (p x) * n i x * φ x) ∧
      (∫ x, (c * n i x + μ i * n i x * deriv p x) * deriv φ x) =
        ∫ x, α i * G (p x) * n i x * φ x

section Helpers

variable {k : ℕ}

/-- At consecutive interfaces the squared pressure drops by the contribution of one band. -/
private lemma sum_after_eq_add {a : Fin (k + 2) → ℝ} {i j : Fin (k + 2)}
    (hij : i.val + 1 = j.val) :
    (∑ l ∈ Finset.univ.filter (i < ·), a l) =
      a j + ∑ l ∈ Finset.univ.filter (j < ·), a l := by
  classical
  have hfilter : Finset.univ.filter (i < ·) =
      insert j (Finset.univ.filter (j < ·)) := by
    ext l
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [Fin.lt_def, Fin.lt_def, ← Fin.val_inj]
    omega
  rw [hfilter, Finset.sum_insert (by simp)]

/-- The position of an interface is the sum of the widths of the preceding bands. -/
private lemma front_geometry (a : Fin (k + 2) → ℝ) (ha : ∀ j, j ≠ 0 → 0 < a j)
    (μ : Fin (k + 2) → ℝ) (hμ : ∀ j, 0 < μ j) {c : ℝ} (hc : 0 < c) :
    ∃ q z : Fin (k + 2) → ℝ, z 0 = 0 ∧ StrictMono z ∧ (∀ i, 0 ≤ q i) ∧
      q (Fin.last (k + 1)) = 0 ∧
      q 0 = Real.sqrt (2 * c * ∑ j ∈ Finset.univ.erase 0, a j) ∧
      ∀ i j, i.val + 1 = j.val →
        q i ^ 2 = q j ^ 2 + 2 * c * a j ∧
        z j = z i + μ j * (q i - q j) / c := by
  classical
  let q : Fin (k + 2) → ℝ := fun i =>
    Real.sqrt (2 * c * ∑ j ∈ Finset.univ.filter (i < ·), a j)
  have hq (i : Fin (k + 2)) : 0 ≤ q i := Real.sqrt_nonneg _
  have hsq (i : Fin (k + 2)) :
      q i ^ 2 = 2 * c * ∑ j ∈ Finset.univ.filter (i < ·), a j := by
    apply Real.sq_sqrt
    apply mul_nonneg (by positivity)
    apply Finset.sum_nonneg
    intro j hj
    have hij : i < j := (Finset.mem_filter.mp hj).2
    exact (ha j (ne_of_gt ((Fin.zero_le i).trans_lt hij))).le
  have hdrop (i j : Fin (k + 2)) (hij : i.val + 1 = j.val) :
      q i ^ 2 = q j ^ 2 + 2 * c * a j := by
    rw [hsq, hsq, sum_after_eq_add hij]
    ring
  let width : Fin (k + 2) → ℝ := fun j => μ j * (q (j - 1) - q j) / c
  let z : Fin (k + 2) → ℝ := fun i =>
    ∑ j ∈ Finset.univ.filter (fun j => j ≠ 0 ∧ j ≤ i), width j
  have hstep (i j : Fin (k + 2)) (hij : i.val + 1 = j.val) : z j = z i + width j := by
    have hfilter : Finset.univ.filter (fun l => l ≠ 0 ∧ l ≤ j) =
        insert j (Finset.univ.filter (fun l => l ≠ 0 ∧ l ≤ i)) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      simp only [Fin.le_def, Fin.ext_iff]
      have hl : l ≠ 0 ↔ 0 < l.val := Fin.pos_iff_ne_zero.symm
      simp only [hl]
      omega
    have hji : ¬j ≤ i := by
      rw [Fin.le_def]
      omega
    dsimp [z]
    rw [hfilter, Finset.sum_insert (by simp [hji]), add_comm]
  refine ⟨q, z, ?_, ?_, hq, ?_, ?_, ?_⟩
  · change (∑ j ∈ Finset.univ.filter (fun j => j ≠ 0 ∧ j ≤ 0), width j) = 0
    simp
  · apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hij : i.castSucc.val + 1 = i.succ.val := rfl
    have hi : i.succ - 1 = i.castSucc := by
      apply Fin.ext
      rw [Fin.val_sub_one_of_ne_zero (Fin.succ_ne_zero i)]
      simp
    have hq_lt : q i.succ < q i.castSucc := by
      have hs := hdrop i.castSucc i.succ hij
      have hp : 0 < 2 * c * a i.succ := by
        have := ha _ (Fin.succ_ne_zero i)
        positivity
      by_contra! hn
      have hmul : q i.castSucc ^ 2 ≤ q i.succ ^ 2 := by
        rw [sq, sq]
        exact mul_le_mul hn hn (hq _) ((hq _).trans hn)
      linarith
    rw [hstep _ _ hij]
    have hw : 0 < width i.succ := by
      dsimp [width]
      rw [hi]
      exact div_pos (mul_pos (hμ _) (sub_pos.mpr hq_lt)) hc
    linarith
  · simp [q, not_lt_of_ge (Fin.le_last _)]
  · have hfilter : Finset.univ.filter ((0 : Fin (k + 2)) < ·) = Finset.univ.erase 0 := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, Finset.mem_erase, true_and, and_true]
      exact Fin.pos_iff_ne_zero
    simp only [q, hfilter]
  · intro i j hij
    refine ⟨hdrop i j hij, ?_⟩
    have hj : j ≠ 0 := by
      intro hz
      simp [hz] at hij
    have hjpred : j - 1 = i := by
      apply Fin.ext
      rw [Fin.val_sub_one_of_ne_zero hj]
      omega
    rw [hstep i j hij]
    simp [width, hjpred]

/-- The pressure in the passive bands is the sum of their clipped linear drops. -/
private lemma front_pressure {q z μ : Fin (k + 2) → ℝ} {c : ℝ}
    (hc : 0 < c) (hμ : ∀ j, 0 < μ j) (hz : StrictMono z)
    (hqend : q (Fin.last (k + 1)) = 0)
    (hw : ∀ i j, i.val + 1 = j.val → z j = z i + μ j * (q i - q j) / c) :
    ∃ p : ℝ → ℝ, Continuous p ∧ Antitone p ∧
      StrictAntiOn p (Icc (z 0) (z (Fin.last (k + 1)))) ∧
      (∀ x ≤ z 0, p x = q 0) ∧ (∀ x ≥ z (Fin.last (k + 1)), p x = 0) ∧
      ∀ j : Fin (k + 2), j ≠ 0 → ∀ x ∈ Icc (z (j - 1)) (z j),
        p x = q (j - 1) - (c / μ j) * (x - z (j - 1)) := by
  classical
  have hpred (j : Fin (k + 2)) (hj : j ≠ 0) : (j - 1).val + 1 = j.val := by
    rw [Fin.val_sub_one_of_ne_zero hj]
    have hpos : 0 < j.val := Fin.pos_iff_ne_zero.mpr hj
    omega
  have hprev (j : Fin (k + 2)) (hj : j ≠ 0) : j - 1 < j := by
    rw [Fin.lt_def]
    have := hpred j hj
    omega
  have htel (i : Fin (k + 2)) :
      (∑ j ∈ Finset.univ.filter (i < ·), (q (j - 1) - q j)) = q i := by
    induction i using Fin.reverseInduction with
    | last =>
      simp [hqend, not_lt_of_ge (Fin.le_last _)]
    | cast i ih =>
      have hstep : i.castSucc.val + 1 = i.succ.val := rfl
      have hsub : i.succ - 1 = i.castSucc := by
        apply Fin.ext
        rw [Fin.val_sub_one_of_ne_zero (Fin.succ_ne_zero i)]
        simp
      rw [sum_after_eq_add hstep, hsub, ih, sub_add_cancel]
  let ramp (j : Fin (k + 2)) (x : ℝ) : ℝ :=
    (c / μ j) * max 0 (min (z j - z (j - 1)) (z j - x))
  let p : ℝ → ℝ := fun x => ∑ j ∈ Finset.univ.filter ((0 : Fin (k + 2)) < ·), ramp j x
  have hfull (j : Fin (k + 2)) (hj : j ≠ 0) {x : ℝ} (hx : x ≤ z (j - 1)) :
      ramp j x = q (j - 1) - q j := by
    have hdiff : 0 ≤ z j - z (j - 1) := sub_nonneg.mpr (hz (hprev j hj)).le
    dsimp [ramp]
    rw [min_eq_left (sub_le_sub_left hx _), max_eq_right hdiff, hw _ _ (hpred j hj)]
    field_simp [hc.ne', (hμ j).ne']
    ring
  have hzero (j : Fin (k + 2)) {x : ℝ} (hx : z j ≤ x) : ramp j x = 0 := by
    dsimp [ramp]
    rw [max_eq_left ((min_le_right _ _).trans (sub_nonpos.mpr hx)), mul_zero]
  have hanti (j : Fin (k + 2)) : Antitone (ramp j) := by
    intro x y hxy
    exact mul_le_mul_of_nonneg_left
      (max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_left hxy _)))
      (div_nonneg hc.le (hμ j).le)
  refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold p
    apply continuous_finsetSum
    intro j _
    dsimp [ramp]
    fun_prop
  · intro x y hxy
    exact Finset.sum_le_sum (fun j _ => hanti j hxy)
  · intro x hx y hy hxy
    let candidates := Finset.univ.filter (fun j : Fin (k + 2) => y ≤ z j)
    have hn : candidates.Nonempty := ⟨Fin.last (k + 1),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy.2⟩⟩
    let j := candidates.min' hn
    have hj_mem : j ∈ candidates := Finset.min'_mem candidates hn
    have hjy : y ≤ z j := (Finset.mem_filter.mp hj_mem).2
    have hy0 : z 0 < y := hx.1.trans_lt hxy
    have hj0 : j ≠ 0 := by
      intro he
      exact hy0.not_ge (he ▸ hjy)
    have hprev_y : z (j - 1) < y := by
      by_contra! hle
      have hm : j ≤ j - 1 :=
        Finset.min'_le candidates _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩)
      exact (hprev j hj0).not_ge hm
    have hjlt : ramp j y < ramp j x := by
      dsimp [ramp]
      apply mul_lt_mul_of_pos_left _ (div_pos hc (hμ j))
      rw [min_eq_right (sub_le_sub_left hprev_y.le _), max_eq_right (sub_nonneg.mpr hjy)]
      refine lt_of_lt_of_le (lt_min ?_ ?_) (le_max_right _ _)
      · exact sub_lt_sub_left hprev_y _
      · exact sub_lt_sub_left hxy _
    apply Finset.sum_lt_sum (fun i _ => hanti i hxy.le)
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.pos_iff_ne_zero.mpr hj0⟩, hjlt⟩
  · intro x hx
    dsimp [p]
    rw [← htel 0]
    apply Finset.sum_congr rfl
    intro j hj
    have hj' := (Finset.mem_filter.mp hj).2
    exact hfull j hj'.ne' (hx.trans (hz.monotone (Fin.zero_le _)))
  · intro x hx
    dsimp [p]
    apply Finset.sum_eq_zero
    intro j _
    exact hzero j ((hz.monotone (Fin.le_last j)).trans hx)
  · intro j hj x hx
    have hsubset : Finset.univ.filter (j - 1 < ·) ⊆
        Finset.univ.filter ((0 : Fin (k + 2)) < ·) := by
      intro i hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (Fin.zero_le _).trans_lt (Finset.mem_filter.mp hi).2⟩
    have htrim : p x = ∑ i ∈ Finset.univ.filter (j - 1 < ·), ramp i x := by
      symm
      apply Finset.sum_subset hsubset
      intro i _ hi
      have hi' : i ≤ j - 1 := by
        by_contra! hi'
        exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi'⟩)
      exact hzero i ((hz.monotone hi').trans hx.1)
    rw [htrim, sum_after_eq_add (hpred j hj)]
    have htail : (∑ i ∈ Finset.univ.filter (j < ·), ramp i x) = q j := by
      rw [← htel j]
      apply Finset.sum_congr rfl
      intro i hi
      have hji : j < i := (Finset.mem_filter.mp hi).2
      have hi0 : i ≠ 0 := ne_of_gt ((Fin.zero_le j).trans_lt hji)
      have hjprev : j ≤ i - 1 := by
        rw [Fin.le_def]
        have he := hpred i hi0
        have hh : j.val < i.val := hji
        omega
      exact hfull i hi0 (hx.2.trans (hz.monotone hjprev))
    rw [htail]
    dsimp [ramp]
    rw [min_eq_right (sub_le_sub_left hx.1 _), max_eq_right (sub_nonneg.mpr hx.2),
      hw _ _ (hpred j hj)]
    field_simp [hc.ne', (hμ j).ne']
    ring

/-- An affine band has the prescribed mass when its endpoint pressures have the
corresponding squared difference. -/
private lemma front_mass {a b left right c μ ω M : ℝ} (hab : a ≤ b)
    (hc : 0 < c) (hμ : 0 < μ) (hω : 0 < ω)
    (hwidth : b = a + μ * (left - right) / c)
    (hdrop : left ^ 2 = right ^ 2 + 2 * c * (ω * M / μ)) :
    IntegrableOn (fun x => (left - (c / μ) * (x - a)) / ω) (Ioo a b) ∧
      ∫ x in Ioo a b, (left - (c / μ) * (x - a)) / ω = M := by
  have hcont : Continuous (fun x => (left - (c / μ) * (x - a)) / ω) := by fun_prop
  refine ⟨hcont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self, ?_⟩
  have hprim (x : ℝ) :
      HasDerivAt (fun t => (left * (t - a) - (c / μ) * (t - a) ^ 2 / 2) / ω)
        ((left - (c / μ) * (x - a)) / ω) x := by
    convert ((((hasDerivAt_id x).sub_const a).const_mul left).sub
      (((((hasDerivAt_id x).sub_const a).pow 2).const_mul (c / μ)).div_const 2)).div_const ω
      using 1
    · funext t
      dsimp [id]
    · simp only [id_eq]
      ring
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hprim x)
      (hcont.intervalIntegrable a b)]
  have hdrop' : μ * (left ^ 2 - right ^ 2) = 2 * c * ω * M := by
    field_simp [hμ.ne'] at hdrop
    linear_combination hdrop
  rw [hwidth]
  field_simp [hc.ne', hμ.ne', hω.ne']
  linear_combination μ * hdrop'

/-- A pressure that is affine on a closed band has the corresponding interior
derivative and both one-sided derivatives from inside the band. -/
private lemma affine_band_derivatives {p : ℝ → ℝ} {a b left c μ : ℝ} (hab : a < b)
    (hp : ∀ x ∈ Icc a b, p x = left - (c / μ) * (x - a)) :
    (∀ x ∈ Ioo a b, HasDerivAt p (-c / μ) x) ∧
      HasDerivWithinAt p (-c / μ) (Ici a) a ∧
      HasDerivWithinAt p (-c / μ) (Iic b) b := by
  let affine : ℝ → ℝ := fun t => left - (c / μ) * (t - a)
  have hder (x : ℝ) : HasDerivAt affine (-c / μ) x := by
    have hd := (hasDerivAt_const x left).sub
      (((hasDerivAt_id x).sub_const a).const_mul (c / μ))
    have heq : (fun _ : ℝ => left) - (fun t => (c / μ) * (id t - a)) = affine := rfl
    simpa only [heq, mul_one, zero_sub, neg_div] using hd
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    apply (hder x).congr_of_eventuallyEq
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact hp y hy
  · apply (hder a).hasDerivWithinAt.congr_of_eventuallyEq _ (hp a ⟨le_rfl, hab.le⟩)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hab)] with x hx hxb
    exact hp x ⟨hx, hxb.le⟩
  · apply (hder b).hasDerivWithinAt.congr_of_eventuallyEq _ (hp b ⟨hab.le, le_rfl⟩)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Ioi_mem_nhds hab)] with x hx hxa
    exact hp x ⟨hxa.le, hx⟩

/-- In a passive band the moving-frame flux vanishes pointwise, including off the band. -/
private lemma passive_wave_equation {s : Set ℝ} {p n : ℝ → ℝ} {c μ : ℝ}
    (hμ : μ ≠ 0) (hp : ∀ x ∈ s, deriv p x = -c / μ)
    (hn : ∀ x ∉ s, n x = 0) (φ : ℝ → ℝ) :
    Integrable (fun x => (c * n x + μ * n x * deriv p x) * deriv φ x) ∧
      (∫ x, (c * n x + μ * n x * deriv p x) * deriv φ x) = 0 := by
  have hflux : (fun x => (c * n x + μ * n x * deriv p x) * deriv φ x) = fun _ => 0 := by
    funext x
    by_cases hx : x ∈ s
    · rw [hp x hx]
      field_simp [hμ]
      ring
    · simp [hn x hx]
  simp [hflux]

/-- A function cannot cross zero from below if it is nonincreasing whenever it is positive. -/
private lemma nonpos_of_deriv_nonpos_on_pos {u d : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t)
    (h0 : u 0 ≤ 0) (hd : ∀ s ∈ Icc 0 t, HasDerivAt u (d s) s)
    (hsign : ∀ s ∈ Ioo 0 t, 0 < u s → d s ≤ 0) : u t ≤ 0 := by
  by_contra! hpos
  have hcont : ContinuousOn u (Icc 0 t) :=
    fun s hs => (hd s hs).continuousAt.continuousWithinAt
  let Z := Icc 0 t ∩ u ⁻¹' Iic 0
  have hZ : IsCompact Z := isCompact_Icc.of_isClosed_subset
    (hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
  have hlast : sSup Z ∈ Z := hZ.sSup_mem ⟨0, ⟨le_rfl, ht⟩, h0⟩
  have hlower : 0 ≤ sSup Z := hlast.1.1
  have hupper : sSup Z ≤ t := hlast.1.2
  have hlast_val : u (sSup Z) ≤ 0 := hlast.2
  have hsubset : Icc (sSup Z) t ⊆ Icc 0 t :=
    fun s hs => ⟨hlower.trans hs.1, hs.2⟩
  have hanti : AntitoneOn u (Icc (sSup Z) t) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hcont.mono hsubset)
    · intro s hs
      exact (hd s (hsubset (interior_subset hs))).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Icc] at hs
      have hst : s ∈ Ioo 0 t := ⟨hlower.trans_lt hs.1, hs.2⟩
      rw [(hd s (hsubset ⟨hs.1.le, hs.2.le⟩)).deriv]
      apply hsign s hst
      by_contra! hbad
      exact hs.1.not_ge (le_csSup hZ.bddAbove ⟨⟨hst.1.le, hst.2.le⟩, hbad⟩)
  exact hpos.not_ge ((hanti ⟨le_rfl, hupper⟩ ⟨hupper, le_rfl⟩ hupper).trans hlast_val)

/-- For a nonnegative speed, increasing the forcing by at most a constant increases
the squared flux by at most that constant times the elapsed pressure drop. -/
private lemma rear_flux_compare {u v f g : ℝ → ℝ} {c t B : ℝ}
    (hc : 0 ≤ c) (ht : 0 ≤ t) (hB : 0 ≤ B) (h0 : u 0 ≤ v 0)
    (hu : ∀ s ∈ Icc 0 t, HasDerivAt u (2 * f s - 2 * c * Real.sqrt (u s)) s)
    (hv : ∀ s ∈ Icc 0 t, HasDerivAt v (2 * g s - 2 * c * Real.sqrt (v s)) s)
    (hfg : ∀ s ∈ Ioo 0 t, 2 * f s - 2 * g s ≤ B) :
    u t ≤ v t + B * t := by
  let w : ℝ → ℝ := u - v - fun s => B * s
  let d : ℝ → ℝ := fun s =>
    (2 * f s - 2 * c * Real.sqrt (u s)) - (2 * g s - 2 * c * Real.sqrt (v s)) - B
  have h0w : w 0 ≤ 0 := by simpa [w, Pi.sub_apply] using h0
  have hd (s : ℝ) (hs : s ∈ Icc 0 t) : HasDerivAt w (d s) s := by
    simpa [w, d] using ((hu s hs).sub (hv s hs)).sub ((hasDerivAt_id s).const_mul B)
  have hsign (s : ℝ) (hs : s ∈ Ioo 0 t) (hw : 0 < w s) : d s ≤ 0 := by
    have hsB := mul_nonneg hB hs.1.le
    have huv : v s ≤ u s := by
      change u s - v s - B * s > 0 at hw
      linarith
    have hroot := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt huv) (show 0 ≤ 2 * c by positivity)
    dsimp [d]
    linarith [hfg s hs]
  have hw := nonpos_of_deriv_nonpos_on_pos ht h0w hd hsign
  change u t - v t - B * t ≤ 0 at hw
  linarith

/-- On any interval of existence, a positive source keeps the squared flux positive.
A linear upper bound on that source yields a quadratic bound on the flux near the rear state. -/
private lemma rear_flux_bounds {u f : ℝ → ℝ} {c T L : ℝ}
    (hc : 0 ≤ c) (h0 : u 0 = 0)
    (hu : ∀ s ∈ Icc 0 T, HasDerivAt u (2 * f s - 2 * c * Real.sqrt (u s)) s)
    (hf : ∀ s ∈ Ioo 0 T, 0 < f s ∧ f s ≤ L * s) :
    (∀ s ∈ Icc 0 T, 0 ≤ u s ∧ u s ≤ L * s ^ 2) ∧
      ∀ s ∈ Ioo 0 T, 0 < u s := by
  have hnonneg (s : ℝ) (hs : s ∈ Icc 0 T) : 0 ≤ u s := by
    have hz (r : ℝ) (_ : r ∈ Icc 0 s) :
        HasDerivAt (fun _ : ℝ => (0 : ℝ))
          (2 * (0 : ℝ) - 2 * c * Real.sqrt 0) r := by
      simpa using (hasDerivAt_const r (0 : ℝ))
    have h := rear_flux_compare (u := fun _ => 0) (v := u) (f := fun _ => 0) (g := f)
      hc hs.1 le_rfl (by rw [h0]) hz (fun r hr => hu r ⟨hr.1, hr.2.trans hs.2⟩)
      (fun r hr => by linarith [(hf r ⟨hr.1, hr.2.trans_le hs.2⟩).1])
    simpa using h
  refine ⟨?_, ?_⟩
  · intro s hs
    refine ⟨hnonneg s hs, ?_⟩
    let v : ℝ → ℝ := fun r => L * r ^ 2
    let g : ℝ → ℝ := fun r => L * r + c * Real.sqrt (v r)
    have hv (r : ℝ) (_ : r ∈ Icc 0 s) :
        HasDerivAt v (2 * g r - 2 * c * Real.sqrt (v r)) r := by
      convert ((hasDerivAt_id r).pow 2).const_mul L using 1
      · funext t
        rfl
      · dsimp [g]
        ring
    have h := rear_flux_compare (u := u) (v := v) (f := f) (g := g)
      hc hs.1 le_rfl (by simp [h0, v]) (fun r hr => hu r ⟨hr.1, hr.2.trans hs.2⟩) hv
      (fun r hr => by
        have hm := mul_nonneg hc (Real.sqrt_nonneg (v r))
        have hf' := (hf r ⟨hr.1, hr.2.trans_le hs.2⟩).2
        dsimp [g]
        linarith)
    simpa [v] using h
  · intro s hs
    have hs' : s ∈ Icc 0 T := ⟨hs.1.le, hs.2.le⟩
    by_contra! hle
    have hz : u s = 0 := le_antisymm hle (hnonneg s hs')
    have hmin : IsLocalMin u s := by
      filter_upwards [Icc_mem_nhds hs.1 hs.2] with r hr
      rw [hz]
      exact hnonneg r hr
    have hd := hmin.deriv_eq_zero
    rw [(hu s hs').deriv, hz, Real.sqrt_zero, mul_zero, sub_zero] at hd
    linarith [(hf s hs).1]

/-- The square-root term can be regularized by a uniformly close, globally Lipschitz map. -/
private lemma sqrt_lipschitz_approx (δ : ℝ) (hδ : 0 < δ) :
    ∃ ρ : ℝ → ℝ, ∃ K : NNReal, LipschitzWith K ρ ∧
      ∀ x, 0 ≤ ρ x ∧ Real.sqrt x - δ ≤ ρ x ∧ ρ x ≤ Real.sqrt x := by
  let a : ℝ → ℝ := fun x => Real.sqrt (max x 0 + δ ^ 2)
  have ha (x : ℝ) : δ ≤ a x := by
    rw [← Real.sqrt_sq hδ.le]
    apply Real.sqrt_le_sqrt
    linarith [le_max_right x 0]
  have hs (x : ℝ) : a x ^ 2 = max x 0 + δ ^ 2 :=
    Real.sq_sqrt (add_nonneg (le_max_right _ _) (sq_nonneg _))
  have hmax : LipschitzWith 1 (fun x : ℝ => max x 0) := by
    simpa only [id_eq, max_eq_left (show (0 : NNReal) ≤ 1 by positivity)] using
      (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).max (LipschitzWith.const (0 : ℝ))
  refine ⟨fun x => a x - δ, ⟨1 / (2 * δ), by positivity⟩, ?_, ?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    change |a x - δ - (a y - δ)| ≤ (1 / (2 * δ)) * |x - y|
    have hcancel : a x - δ - (a y - δ) = a x - a y := by ring
    rw [hcancel, one_div, ← div_eq_inv_mul, le_div_iff₀ (by positivity : 0 < 2 * δ)]
    calc |a x - a y| * (2 * δ) ≤ |a x - a y| * (a x + a y) :=
          mul_le_mul_of_nonneg_left (by linarith [ha x, ha y]) (abs_nonneg _)
      _ = |max x 0 - max y 0| := by
        rw [← abs_of_nonneg (show 0 ≤ a x + a y by linarith [ha x, ha y]), ← abs_mul]
        congr 1
        linear_combination hs x - hs y
      _ ≤ |x - y| := by simpa [Real.dist_eq] using hmax.dist_le_mul x y
  · intro x
    have hmaxsq : Real.sqrt x ^ 2 = max x 0 := by
      by_cases hx : 0 ≤ x
      · rw [max_eq_left hx, Real.sq_sqrt hx]
      · rw [max_eq_right (le_of_not_ge hx), Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)]
        norm_num
    refine ⟨sub_nonneg.mpr (ha x), ?_, ?_⟩
    · have : Real.sqrt x ≤ a x := Real.sqrt_le_sqrt (by linarith [le_max_left x 0, sq_nonneg δ])
      linarith
    · have hroot := Real.sqrt_nonneg x
      have hax : a x ≤ Real.sqrt x + δ := by
        by_contra! hh
        have hp := mul_pos (sub_pos.mpr hh) (show 0 < a x + (Real.sqrt x + δ) by
          linarith [ha x])
        nlinarith [hs x, hmaxsq, mul_nonneg hroot hδ.le]
      linarith

/-- The bounded Picard–Lindelöf construction on a neighborhood of the prescribed interval. -/
private lemma bounded_picard {F : ℝ → ℝ → ℝ} {T : ℝ} (hT : 0 ≤ T) (A K : NNReal)
    (hc : Continuous (Function.uncurry F)) (hlip : ∀ s, LipschitzWith K (F s))
    (hA : ∀ s ∈ Icc (-1) (T + 1), ∀ x, ‖F s x‖ ≤ (A : ℝ)) :
    ∃ v : ℝ → ℝ, Continuous v ∧ v 0 = 0 ∧
      ∀ s ∈ Icc 0 T, HasDerivAt v (F s (v s)) s := by
  let t₀ : Icc (-1) (T + 1) := ⟨0, by constructor <;> linarith⟩
  have hPL : IsPicardLindelof F t₀ 0 (A * ⟨T + 1, by linarith⟩) 0 A K := by
    refine ⟨fun s _ => (hlip s).lipschitzOnWith, ?_, fun s hs x _ => hA s hs x, ?_⟩
    · intro x _
      exact (hc.comp (continuous_id.prodMk continuous_const)).continuousOn
    · change (A : ℝ) * max (T + 1 - 0) (0 - -1) ≤ (A : ℝ) * (T + 1) - 0
      rw [sub_zero, zero_sub, neg_neg, max_eq_left (by linarith), sub_zero]
  obtain ⟨u, hu, hd⟩ := hPL.exists_eq_forall_mem_Icc_hasDerivWithinAt
    (Metric.mem_closedBall_self (by simp : (0 : ℝ) ≤ ((0 : NNReal) : ℝ)))
  let clamp (s : ℝ) := max (-1) (min (T + 1) s)
  have hm (s : ℝ) : clamp s ∈ Icc (-1) (T + 1) :=
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have he {s : ℝ} (hs : s ∈ Icc (-1) (T + 1)) : clamp s = s := by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  have hcont : ContinuousOn u (Icc (-1) (T + 1)) := fun s hs => (hd s hs).continuousWithinAt
  refine ⟨u ∘ clamp, ?_, ?_, ?_⟩
  · exact hcont.comp_continuous (by dsimp [clamp]; fun_prop) hm
  · change u 0 = 0 at hu
    change u (clamp 0) = 0
    rw [he (show (0 : ℝ) ∈ Icc (-1) (T + 1) from t₀.property)]
    exact hu
  · intro s hs
    have hn : Icc (-1) (T + 1) ∈ 𝓝 s :=
      Icc_mem_nhds (by linarith [hs.1]) (by linarith [hs.2])
    have h := (hd s (mem_of_mem_nhds hn)).hasDerivAt hn
    simp only [Function.comp_apply, he (mem_of_mem_nhds hn)]
    apply h.congr_of_eventuallyEq
    filter_upwards [hn] with t ht
    simp only [Function.comp_apply, he ht]

/-- The dissipative scalar equation for the squared flux has a solution for every
nonnegative pressure drop. Regularized solutions converge by the comparison estimate. -/
private lemma rear_flux_exists {f : ℝ → ℝ} (hf : Continuous f) {c T : ℝ} (hc : 0 ≤ c)
    (hT : 0 ≤ T) :
    ∃ u : ℝ → ℝ, u 0 = 0 ∧
      ∀ s ∈ Icc 0 T, HasDerivAt u (2 * f s - 2 * c * Real.sqrt (u s)) s := by
  let δ : ℕ → ℝ := fun m => 1 / ((m : ℝ) + 1)
  have hδ (m : ℕ) : 0 < δ m := by dsimp [δ]; positivity
  have hδ_lim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose ρ K hlip hclose using fun m => sqrt_lipschitz_approx (δ m) (hδ m)
  let field (m : ℕ) (s x : ℝ) : ℝ := 2 * f s - 2 * c * ρ m x
  obtain ⟨C, hC⟩ := isCompact_Icc.bddAbove_image
    (hf.norm.continuousOn (s := Icc (-1 : ℝ) (T + 1)))
  let B := 2 * max C 0 * T + 1
  have happ (m : ℕ) :
      ∃ u : ℝ → ℝ, Continuous u ∧ u 0 = 0 ∧
        ∀ s ∈ Icc 0 T, HasDerivAt u (field m s (u s)) s := by
    let A : NNReal := ⟨2 * c, by positivity⟩
    let F (s x : ℝ) := field m s (min x B)
    have hF : Continuous (Function.uncurry F) :=
      (continuous_const.mul (hf.comp continuous_fst)).sub
        (continuous_const.mul ((hlip m).continuous.comp (continuous_snd.min continuous_const)))
    have hmin : LipschitzWith 1 (fun x : ℝ => min x B) := by
      simpa only [id_eq, max_eq_left (show (0 : NNReal) ≤ 1 by positivity)] using
        (LipschitzWith.id : LipschitzWith 1 (id : ℝ → ℝ)).min (LipschitzWith.const B)
    have hF_lip (s : ℝ) : LipschitzWith (A * K m) (F s) := by
      apply LipschitzWith.of_dist_le_mul
      intro x y
      have h : F s x - F s y = -(2 * c) * (ρ m (min x B) - ρ m (min y B)) := by
        dsimp [F, field]
        ring
      rw [Real.dist_eq, h, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ 2 * c by positivity),
        NNReal.coe_mul]
      change (2 * c) * |ρ m (min x B) - ρ m (min y B)| ≤ (2 * c) * (K m : ℝ) * dist x y
      have hh := ((hlip m).comp hmin).dist_le_mul x y
      rw [mul_one] at hh
      change dist (ρ m (min x B)) (ρ m (min y B)) ≤ _ at hh
      rw [mul_assoc, ← Real.dist_eq]
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hh (show 0 ≤ 2 * c by positivity)
    have hnorm (x : ℝ) : ‖ρ m (min x B)‖ ≤ Real.sqrt B := by
      rw [Real.norm_eq_abs, abs_of_nonneg (hclose m _).1]
      exact (hclose m _).2.2.trans (Real.sqrt_le_sqrt (min_le_right _ _))
    have hbound (s : ℝ) (hs : s ∈ Icc (-1) (T + 1)) (x : ℝ) :
        ‖F s x‖ ≤ 2 * max C 0 + 2 * c * Real.sqrt B := by
      have hCs : ‖f s‖ ≤ max C 0 :=
        (hC (mem_image_of_mem _ hs)).trans (le_max_left _ _)
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Real.norm_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
        Real.norm_of_nonneg (show 0 ≤ 2 * c by positivity)]
      gcongr
      exact hnorm x
    obtain ⟨u, hucont, hu0, hu⟩ :=
      bounded_picard hT ⟨2 * max C 0 + 2 * c * Real.sqrt B, by positivity⟩ (A * K m)
        hF hF_lip hbound
    have hder (s : ℝ) (hs : s ∈ Icc 0 T) :
        HasDerivAt (fun r => 2 * max C 0 * r - u r) (2 * max C 0 - F s (u s)) s := by
      convert ((hasDerivAt_id s).const_mul (2 * max C 0)).sub (hu s hs) using 1
      · funext r
        rfl
      · ring
    have hanti : MonotoneOn (fun r => 2 * max C 0 * r - u r) (Icc 0 T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
        (((continuous_const.mul continuous_id).sub hucont).continuousOn)
      · intro s hs
        exact (hder s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        have hmem := interior_subset hs
        change 0 ≤ deriv (fun r => 2 * max C 0 * r - u r) s
        rw [(hder s hmem).deriv]
        have hf_le : f s ≤ max C 0 := by
          have hh := hC (mem_image_of_mem _ (show s ∈ Icc (-1) (T + 1) from
            ⟨by linarith [hmem.1], by linarith [hmem.2]⟩))
          rw [Real.norm_eq_abs] at hh
          exact ((le_abs_self _).trans hh).trans (le_max_left _ _)
        have hnon := mul_nonneg hc (hclose m (min (u s) B)).1
        dsimp [F, field]
        linarith
    refine ⟨u, hucont, hu0, fun s hs => ?_⟩
    have hsbound := hanti ⟨le_rfl, hT⟩ hs hs.1
    simp only [mul_zero, hu0, sub_self] at hsbound
    have hlt : u s < B := by
      have hle := mul_le_mul_of_nonneg_left hs.2 (show 0 ≤ 2 * max C 0 by positivity)
      dsimp [B]
      linarith
    simpa only [F, min_eq_left hlt.le] using hu s hs
  choose v hvcont hv0 hv using happ
  have hdiff (m n : ℕ) (s : ℝ) (hs : s ∈ Icc 0 T) :
      dist (v m s) (v n s) ≤ 2 * c * (δ m + δ n) * s := by
    let g (l : ℕ) (t : ℝ) := f t + c * (Real.sqrt (v l t) - ρ l (v l t))
    have hd (l : ℕ) (t : ℝ) (ht : t ∈ Icc 0 s) :
        HasDerivAt (v l) (2 * g l t - 2 * c * Real.sqrt (v l t)) t := by
      convert hv l t ⟨ht.1, ht.2.trans hs.2⟩ using 1
      dsimp [g, field]
      ring
    have hB : 0 ≤ 2 * c * (δ m + δ n) :=
      mul_nonneg (by positivity) (add_nonneg (hδ m).le (hδ n).le)
    have hbound (i j : ℕ) (t : ℝ) :
        2 * g i t - 2 * g j t ≤ 2 * c * δ i := by
      have hi := mul_le_mul_of_nonneg_left
        (show Real.sqrt (v i t) - ρ i (v i t) ≤ δ i by linarith [(hclose i (v i t)).2.1]) hc
      have hj := mul_nonneg hc (sub_nonneg.mpr (hclose j (v j t)).2.2)
      dsimp [g]
      linarith
    have hm := rear_flux_compare hc hs.1 hB (by rw [hv0 m, hv0 n]) (hd m) (hd n)
      (fun t _ => (hbound m n t).trans (by linarith [mul_nonneg hc (hδ n).le]))
    have hn := rear_flux_compare hc hs.1 hB (by rw [hv0 m, hv0 n]) (hd n) (hd m)
      (fun t _ => (hbound n m t).trans (by linarith [mul_nonneg hc (hδ m).le]))
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith
  have hsmall (ε : ℝ) (hε : 0 < ε) :
      ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, ∀ s ∈ Icc 0 T, dist (v m s) (v n s) < ε := by
    have hlim : Tendsto (fun m => 2 * c * δ m * T) atTop (𝓝 0) := by
      simpa only [mul_zero, zero_mul] using (hδ_lim.const_mul (2 * c)).mul_const T
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hlim.eventually (Iio_mem_nhds (half_pos hε)))
    refine ⟨N, ?_⟩
    intro m hm n hn s hs
    have hle := mul_le_mul_of_nonneg_left hs.2
      (mul_nonneg (show 0 ≤ 2 * c by positivity) (add_nonneg (hδ m).le (hδ n).le))
    exact (hdiff m n s hs).trans_lt (hle.trans_lt (by nlinarith [hN m hm, hN n hn]))
  let clamp (s : ℝ) := max 0 (min T s)
  have hclamp (s : ℝ) : clamp s ∈ Icc 0 T :=
    ⟨le_max_left _ _, max_le hT (min_le_left _ _)⟩
  have hclamp_eq {s : ℝ} (hs : s ∈ Icc 0 T) : clamp s = s := by
    simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
  let approx (m : ℕ) (s : ℝ) := v m (clamp s)
  have hpoint (s : ℝ) : ∃ x : ℝ, Tendsto (fun m => approx m s) atTop (𝓝 x) := by
    apply cauchySeq_tendsto_of_complete
    apply Metric.cauchySeq_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hsmall ε hε
    exact ⟨N, fun m hm n hn => hN m hm n hn _ (hclamp s)⟩
  choose u hu using hpoint
  have happrox_cont (m : ℕ) : Continuous (approx m) :=
    (hvcont m).comp (by dsimp [clamp]; fun_prop)
  have hunif : TendstoUniformlyOn approx u atTop univ := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    obtain ⟨N, hN⟩ := hsmall (ε / 2) (half_pos hε)
    filter_upwards [eventually_ge_atTop N] with m hm s _
    have hle : dist (u s) (approx m s) ≤ ε / 2 :=
      le_of_tendsto ((hu s).dist tendsto_const_nhds) (by
        filter_upwards [eventually_ge_atTop N] with n hn
        exact (hN n hn m hm _ (hclamp s)).le)
    exact hle.trans_lt (by linarith)
  have hucont : Continuous u := continuousOn_univ.mp
    (hunif.continuousOn (Frequently.of_forall (fun m => (happrox_cont m).continuousOn)))
  let rhs (s : ℝ) := 2 * f s - 2 * c * Real.sqrt (u s)
  have hrhs : Continuous rhs :=
    (continuous_const.mul hf).sub (continuous_const.mul (Real.continuous_sqrt.comp hucont))
  have hint (s : ℝ) (hs : s ∈ Icc 0 T) : u s = ∫ t in 0..s, rhs t := by
    have hcomp : TendstoUniformlyOn approx u atTop (uIcc 0 s) := hunif.mono (subset_univ _)
    obtain ⟨R, hR⟩ := isCompact_uIcc.bddAbove_image (f := fun t => |u t|)
      (hucont.abs.continuousOn (s := uIcc (0 : ℝ) s))
    have hR' (t : ℝ) (ht : t ∈ uIcc 0 s) : |u t| ≤ R :=
      hR (mem_image_of_mem _ ht)
    have hsqrt := isCompact_Icc.uniformContinuousOn_of_continuous
      (Real.continuous_sqrt.continuousOn (s := Icc (- (max R 0 + 1)) (max R 0 + 1)))
    have hrootlim : TendstoUniformlyOn (fun m t => Real.sqrt (approx m t))
        (fun t => Real.sqrt (u t)) atTop (uIcc 0 s) := by
      rw [Metric.uniformContinuousOn_iff] at hsqrt
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      obtain ⟨η, hη, h⟩ := hsqrt ε hε
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hcomp) _ (lt_min one_pos hη)]
        with m hm t ht
      have hd := hm t ht
      have hd' : |u t - approx m t| < 1 := by
        rw [← Real.dist_eq]
        exact hd.trans_le (min_le_left _ _)
      have hu_mem : u t ∈ Icc (-(max R 0 + 1)) (max R 0 + 1) := by
        have hnon := abs_le.mp (hR' t ht)
        constructor <;> linarith [le_max_left R 0]
      have hv_mem : approx m t ∈ Icc (-(max R 0 + 1)) (max R 0 + 1) := by
        have hnon := abs_le.mp (hR' t ht)
        have hdiff := abs_lt.mp hd'
        constructor <;> linarith [le_max_left R 0]
      exact h _ hu_mem _ hv_mem (hd.trans_le (min_le_right _ _))
    have hρlim : TendstoUniformlyOn (fun m t => ρ m (approx m t))
        (fun t => Real.sqrt (u t)) atTop (uIcc 0 s) := by
      apply Metric.tendstoUniformlyOn_iff.mpr
      intro ε hε
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hrootlim) _ (half_pos hε),
        hδ_lim.eventually (Iio_mem_nhds (half_pos hε))] with m hm he t ht
      have hnear : dist (Real.sqrt (approx m t)) (ρ m (approx m t)) ≤ δ m := by
        rw [Real.dist_eq, abs_le]
        constructor <;> linarith [(hclose m (approx m t)).2.1, (hclose m (approx m t)).2.2, hδ m]
      exact (dist_triangle _ (Real.sqrt (approx m t)) _).trans_lt (by
        linarith [hm t ht, hnear])
    have hfieldlim : TendstoUniformlyOn (fun m t => field m t (approx m t)) rhs atTop
        (uIcc 0 s) := by
      rw [Metric.tendstoUniformlyOn_iff]
      intro ε hε
      have hD : 0 < 2 * c + 1 := by linarith
      filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hρlim) _ (div_pos hε hD)]
        with m hm t ht
      have hmt := hm t ht
      rw [Real.dist_eq] at hmt ⊢
      have he : rhs t - field m t (approx m t) =
          -(2 * c) * (Real.sqrt (u t) - ρ m (approx m t)) := by
        dsimp [rhs, field]
        ring
      rw [he, abs_mul, abs_neg, abs_of_nonneg (show 0 ≤ 2 * c by positivity)]
      have hd := (lt_div_iff₀ hD).mp hmt
      nlinarith [abs_nonneg (Real.sqrt (u t) - ρ m (approx m t))]
    have hI : Tendsto (fun m => ∫ t in 0..s, field m t (approx m t)) atTop
        (𝓝 (∫ t in 0..s, rhs t)) :=
      hfieldlim.tendsto_intervalIntegral_of_continuousOn (Eventually.of_forall (fun m =>
      ((continuous_const.mul hf).sub
        (continuous_const.mul ((hlip m).continuous.comp (happrox_cont m)))).continuousOn))
    have hsub : uIcc 0 s ⊆ Icc 0 T := by
      rw [uIcc_of_le hs.1]
      exact fun _ ht => ⟨ht.1, ht.2.trans hs.2⟩
    have hvint (m : ℕ) : (∫ t in 0..s, field m t (approx m t)) = v m s := calc
      (∫ t in 0..s, field m t (approx m t)) = ∫ t in 0..s, field m t (v m t) := by
        apply intervalIntegral.integral_congr
        intro t ht
        simp only [approx, hclamp_eq (hsub ht)]
      _ = v m s := by
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hv m t (hsub ht))
          (((continuous_const.mul hf).sub
            (continuous_const.mul ((hlip m).continuous.comp (hvcont m)))).intervalIntegrable 0 s),
          hv0 m, sub_zero]
    have hvlim : Tendsto (fun m => v m s) atTop (𝓝 (u s)) := by
      simpa only [approx, hclamp_eq hs] using hu s
    exact tendsto_nhds_unique hvlim (by simpa only [hvint] using hI)
  refine ⟨fun s => ∫ t in 0..s, rhs t, intervalIntegral.integral_same, ?_⟩
  intro s hs
  change HasDerivAt (fun r => ∫ t in 0..r, rhs t)
    (2 * f s - 2 * c * Real.sqrt (∫ t in 0..s, rhs t)) s
  rw [← hint s hs]
  exact intervalIntegral.integral_hasDerivAt_right (hrhs.intervalIntegrable 0 s)
    (hrhs.stronglyMeasurableAtFilter _ _) hrhs.continuousAt

/-- The pressure at the rear interface determines the speed through the passive masses.
The rear flux and the prescribed interface flux agree at an interior pressure. -/
private lemma match_rear_flux {f : ℝ → ℝ} (hf : Continuous f) {T L A : ℝ}
    (hT : 0 < T) (hL : 0 ≤ L) (hA : 0 < A)
    (hsource : ∀ s ∈ Ioo 0 T, 0 < f s ∧ f s ≤ L * s) :
    ∃ c q : ℝ, 0 < c ∧ q ∈ Ioo 0 T ∧ c = q ^ 2 / (2 * A) ∧
      ∃ u : ℝ → ℝ, u 0 = 0 ∧ u (T - q) = (c * q) ^ 2 ∧
        (∀ s ∈ Icc 0 T, HasDerivAt u (2 * f s - 2 * c * Real.sqrt (u s)) s) ∧
        (∀ s ∈ Icc 0 T, 0 ≤ u s ∧ u s ≤ L * s ^ 2) ∧
        ∀ s ∈ Ioo 0 T, 0 < u s := by
  choose U hU0 hU using fun c : ℝ => rear_flux_exists hf (le_max_right c 0) hT.le
  have hd (c : ℝ) (hc : 0 ≤ c) (s : ℝ) (hs : s ∈ Icc 0 T) :
      HasDerivAt (U c) (2 * f s - 2 * c * Real.sqrt (U c s)) s := by
    simpa only [max_eq_left hc] using hU c s hs
  have hb (c : ℝ) (hc : 0 ≤ c) :=
    rear_flux_bounds hc (hU0 c) (hd c hc) hsource
  let C := Real.sqrt (L * T ^ 2)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  have hroot (c : ℝ) (hc : 0 ≤ c) (s : ℝ) (hs : s ∈ Icc 0 T) :
      Real.sqrt (U c s) ≤ C := by
    apply Real.sqrt_le_sqrt
    refine ((hb c hc).1 s hs).2.trans (mul_le_mul_of_nonneg_left ?_ hL)
    rw [sq, sq]
    exact mul_le_mul hs.2 hs.2 hs.1 hT.le
  have hcomp (c d : ℝ) (hc : 0 ≤ c) (hd' : 0 ≤ d) (s : ℝ) (hs : s ∈ Icc 0 T) :
      U c s ≤ U d s + 2 * C * |c - d| * s := by
    let g (t : ℝ) := f t + (c - d) * Real.sqrt (U d t)
    have hv (t : ℝ) (ht : t ∈ Icc 0 s) :
        HasDerivAt (U d) (2 * g t - 2 * c * Real.sqrt (U d t)) t := by
      convert hd d hd' t ⟨ht.1, ht.2.trans hs.2⟩ using 1
      dsimp [g]
      ring
    have he : 0 ≤ 2 * C * |c - d| := by positivity
    apply rear_flux_compare hc hs.1 he (by rw [hU0 c, hU0 d])
      (fun t ht => hd c hc t ⟨ht.1, ht.2.trans hs.2⟩) hv
    intro t ht
    have hroot' := hroot d hd' t ⟨ht.1.le, ht.2.le.trans hs.2⟩
    have h₁ := mul_le_mul_of_nonneg_right (neg_abs_le (c - d)) (Real.sqrt_nonneg (U d t))
    have h₂ := mul_le_mul_of_nonneg_left hroot' (abs_nonneg (c - d))
    dsimp [g]
    nlinarith
  have hdist (c d : ℝ) (hc : 0 ≤ c) (hd' : 0 ≤ d) (s : ℝ) (hs : s ∈ Icc 0 T) :
      dist (U c s) (U d s) ≤ 2 * C * T * |c - d| := by
    have hcd := hcomp c d hc hd' s hs
    have hdc := hcomp d c hd' hc s hs
    rw [abs_sub_comm d c] at hdc
    rw [Real.dist_eq, abs_le]
    have hle := mul_le_mul_of_nonneg_left hs.2
      (show 0 ≤ 2 * C * |c - d| by positivity)
    constructor <;> nlinarith
  let speed (q : ℝ) := q ^ 2 / (2 * A)
  have hspeed_nonneg (q : ℝ) : 0 ≤ speed q := by dsimp [speed]; positivity
  have hspeed : Continuous speed := by dsimp [speed]; fun_prop
  have hcoord (q : ℝ) (hq : q ∈ Icc 0 T) : T - q ∈ Icc 0 T :=
    ⟨sub_nonneg.mpr hq.2, sub_le_self _ hq.1⟩
  let readFlux (q : ℝ) := U (speed q) (T - q)
  have hread : ContinuousOn readFlux (Icc 0 T) := by
    intro q hq
    let F (x : ℝ) := U (speed q) (T - x)
    have hF : ContinuousAt F q :=
      (hd _ (hspeed_nonneg q) _ (hcoord q hq)).continuousAt.comp
        (continuous_const.sub continuous_id).continuousAt
    let D (x : ℝ) := 2 * C * T * |speed x - speed q|
    have hD : Continuous D := continuous_const.mul (hspeed.sub continuous_const).abs
    have hD0 : D q = 0 := by simp [D]
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨δ₁, hδ₁, h₁⟩ := Metric.continuousAt_iff.mp hF _ (half_pos hε)
    obtain ⟨δ₂, hδ₂, h₂⟩ := Metric.continuousAt_iff.mp hD.continuousAt _ (half_pos hε)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, ?_⟩
    intro x hx hdist'
    have hF' := h₁ (hdist'.trans_le (min_le_left _ _))
    have hD' := h₂ (hdist'.trans_le (min_le_right _ _))
    rw [hD0, Real.dist_eq, sub_zero,
      abs_of_nonneg (show 0 ≤ D x by dsimp [D]; positivity)] at hD'
    have hspeed' := hdist _ _ (hspeed_nonneg x) (hspeed_nonneg q) _ (hcoord x hx)
    change dist (readFlux x) (F x) ≤ D x at hspeed'
    change dist (F x) (readFlux q) < ε / 2 at hF'
    exact (dist_triangle _ (F x) _).trans_lt (by linarith)
  let matchGap (q : ℝ) := readFlux q - (speed q * q) ^ 2
  have hgap : ContinuousOn matchGap (Icc 0 T) :=
    hread.sub ((hspeed.mul continuous_id).pow 2).continuousOn
  have hzero_speed : speed 0 = 0 := by simp [speed]
  have hleft : 0 < matchGap 0 := by
    have hmid : T / 2 ∈ Ioo 0 T := ⟨by linarith, by linarith⟩
    have hmono : MonotoneOn (U 0) (Icc 0 T) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _)
      · intro s hs
        exact (hd 0 le_rfl s hs).continuousAt.continuousWithinAt
      · intro s hs
        exact (hd 0 le_rfl s (interior_subset hs)).differentiableAt.differentiableWithinAt
      · intro s hs
        rw [(hd 0 le_rfl s (interior_subset hs)).deriv]
        have hpos := (hsource s (by rwa [interior_Icc] at hs)).1
        simp only [mul_zero, zero_mul, sub_zero]
        positivity
    simpa [matchGap, readFlux, hzero_speed] using
      ((hb 0 le_rfl).2 _ hmid).trans_le
        (hmono ⟨hmid.1.le, hmid.2.le⟩ ⟨hT.le, le_rfl⟩ hmid.2.le)
  have hright : matchGap T < 0 := by
    have hsT : 0 < speed T := by dsimp [speed]; positivity
    have hp : 0 < (speed T * T) ^ 2 := by positivity
    simpa [matchGap, readFlux, hU0] using neg_neg_of_pos hp
  obtain ⟨q, hq, he⟩ := intermediate_value_Icc' hT.le hgap
    (show (0 : ℝ) ∈ Icc (matchGap T) (matchGap 0) from ⟨hright.le, hleft.le⟩)
  have hq0 : 0 < q := hq.1.lt_of_ne fun h => hleft.ne' (h ▸ he)
  have hqT : q < T := hq.2.lt_of_ne fun h => hright.ne (h ▸ he)
  have hspeed_q : 0 < speed q := by dsimp [speed]; positivity
  refine ⟨speed q, q, hspeed_q, ⟨hq0, hqT⟩, rfl, U (speed q), hU0 _, ?_,
    hd _ hspeed_q.le, (hb _ hspeed_q.le).1, (hb _ hspeed_q.le).2⟩
  exact sub_eq_zero.mp he

/-- The pressure-coordinate source is positive in the interior. Its vanishing at the
homeostatic pressure is at least linear in the pressure drop. -/
private lemma rear_source {G : ℝ → ℝ} {T μ α : ℝ}
    (hT : 0 < T) (hμ : 0 < μ) (hα : 0 < α) (hG : G T = 0)
    (hder : ∀ q ∈ Ici (0 : ℝ),
      ∃ d : ℝ, HasDerivWithinAt G d (Ici 0) q ∧ d < 0) :
    ∃ L ≥ 0, ∃ f : ℝ → ℝ, Continuous f ∧
      (∀ s ∈ Icc 0 T, f s = μ * α * (T - s) ^ 2 * G (T - s)) ∧
      ∀ s ∈ Ioo 0 T, 0 < f s ∧ f s ≤ L * s := by
  have hcont : ContinuousOn G (Ici 0) := fun q hq =>
    ((hder q hq).choose_spec.1).continuousWithinAt
  have hneg (q : ℝ) (hq : 0 < q) : ∃ d < 0, HasDerivAt G d q := by
    obtain ⟨d, hd, hdn⟩ := hder q hq.le
    exact ⟨d, hdn, hd.hasDerivAt (Ici_mem_nhds hq)⟩
  have hanti : StrictAntiOn G (Ici 0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ici _) hcont ?_
    intro q hq
    rw [interior_Ici] at hq
    obtain ⟨d, hd, hD⟩ := hneg q hq
    rwa [hD.deriv]
  have hpos (q : ℝ) (hq : q ∈ Ico 0 T) : 0 < G q := by
    rw [← hG]
    exact hanti hq.1 hT.le hq.2
  obtain ⟨d, hd, hD⟩ := hneg T hT
  have hnear : ∀ᶠ q in 𝓝[≠] T, d - 1 < slope G T q :=
    hD.tendsto_slope.eventually (Ioi_mem_nhds (by linarith))
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hnear
  obtain ⟨δ, hδ, hδs⟩ := hnear
  let K := max (1 - d) (G 0 / δ)
  have hK : 0 ≤ K := (by linarith : 0 ≤ 1 - d).trans (le_max_left _ _)
  have hG_bound (q : ℝ) (hq : q ∈ Ioo 0 T) : G q ≤ K * (T - q) := by
    have hqT : 0 < T - q := sub_pos.mpr hq.2
    by_cases hqδ : T - q < δ
    · have hdist : dist q T < δ := by
        rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hq.2), neg_sub]
        exact hqδ
      have hs := hδs hdist (show q ∈ ({T} : Set ℝ)ᶜ from hq.2.ne)
      rw [slope_def_field, hG, sub_zero] at hs
      have hh := (lt_div_iff_of_neg (sub_neg.mpr hq.2)).mp hs
      exact (show G q ≤ (1 - d) * (T - q) by nlinarith).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hqT.le)
    · have hK' : G 0 / δ ≤ K := le_max_right _ _
      calc G q ≤ G 0 := (hanti le_rfl hq.1.le hq.1).le
        _ ≤ K * δ := (div_le_iff₀ hδ).mp hK'
        _ ≤ K * (T - q) := mul_le_mul_of_nonneg_left (le_of_not_gt hqδ) hK
  let L := μ * α * T ^ 2 * K
  let f (s : ℝ) := μ * α * (T - s) ^ 2 * G (max (T - s) 0)
  have hcontG : Continuous (fun s : ℝ => G (max (T - s) 0)) := by
    apply hcont.comp_continuous
    · fun_prop
    · exact fun s => le_max_right (T - s) 0
  have hcontf : Continuous f := by
    dsimp [f]
    exact (continuous_const.mul ((continuous_const.sub continuous_id).pow 2)).mul hcontG
  have hformula (s : ℝ) (hs : s ∈ Icc 0 T) :
      f s = μ * α * (T - s) ^ 2 * G (T - s) := by
    simp [f, max_eq_left (sub_nonneg.mpr hs.2)]
  refine ⟨L, by dsimp [L]; positivity, f, hcontf, hformula, ?_⟩
  intro s hs
  rw [hformula s ⟨hs.1.le, hs.2.le⟩]
  have hq : T - s ∈ Ioo 0 T := ⟨sub_pos.mpr hs.2, sub_lt_self _ hs.1⟩
  have hGpos := hpos (T - s) ⟨hq.1.le, hq.2⟩
  refine ⟨mul_pos (mul_pos (mul_pos hμ hα) (pow_pos hq.1 _)) hGpos, ?_⟩
  have hsub : T - (T - s) = s := by ring
  have hbound := hG_bound _ hq
  rw [hsub] at hbound
  have hsq : (T - s) ^ 2 ≤ T ^ 2 := by
    rw [sq, sq]
    exact mul_le_mul hq.2.le hq.2.le hq.1.le hT.le
  dsimp [L]
  calc μ * α * (T - s) ^ 2 * G (T - s) ≤ μ * α * T ^ 2 * (K * s) := by
        gcongr
    _ = μ * α * T ^ 2 * K * s := by ring

/-- The pressure coordinate has infinite length on the rear side, so its inverse is
defined on the entire closed rear half-line. -/
private lemma rear_pressure {u : ℝ → ℝ} {T q μ L : ℝ}
    (hq : q ∈ Ioo 0 T) (hμ : 0 < μ) (hL : 0 < L)
    (hucont : ContinuousOn u (Ioo 0 T))
    (hupos : ∀ s ∈ Ioo 0 T, 0 < u s)
    (hub : ∀ s ∈ Ioo 0 T, u s ≤ L * s ^ 2) :
    ∃ P : ℝ → ℝ, P 0 = q ∧ Tendsto P atBot (𝓝 T) ∧ StrictAntiOn P (Iic 0) ∧
      ∀ x ≤ 0, P x ∈ Ico q T ∧
        HasDerivWithinAt P (-(Real.sqrt (u (T - P x)) / (μ * P x))) (Iic 0) x := by
  let S := T - q
  have hS : S ∈ Ioo 0 T := ⟨sub_pos.mpr hq.2, sub_lt_self _ hq.1⟩
  let I := Ioc 0 S
  have hI (s : ℝ) (hs : s ∈ I) : s ∈ Ioo 0 T := ⟨hs.1, hs.2.trans_lt hS.2⟩
  let r (s : ℝ) := μ * (T - s) / Real.sqrt (u s)
  have hrpos (s : ℝ) (hs : s ∈ Ioo 0 T) : 0 < r s := by
    exact div_pos (mul_pos hμ (sub_pos.mpr hs.2)) (Real.sqrt_pos.mpr (hupos s hs))
  have hrcont : ContinuousOn r (Ioo 0 T) :=
    (continuousOn_const.mul (continuousOn_const.sub continuousOn_id)).div
      (Real.continuous_sqrt.comp_continuousOn hucont)
      (fun s hs => (Real.sqrt_pos.mpr (hupos s hs)).ne')
  let X (s : ℝ) := ∫ t in S..s, r t
  have hX0 : X S = 0 := intervalIntegral.integral_same
  have hX (s : ℝ) (hs : s ∈ I) : HasDerivAt X (r s) s := by
    have hsub : uIcc S s ⊆ Ioo 0 T := by
      rw [uIcc_of_ge hs.2]
      exact fun t ht => ⟨hs.1.trans_le ht.1, ht.2.trans_lt hS.2⟩
    exact intervalIntegral.integral_hasDerivAt_right ((hrcont.mono hsub).intervalIntegrable)
      (hrcont.stronglyMeasurableAtFilter isOpen_Ioo s (hI s hs))
      (hrcont.continuousAt (isOpen_Ioo.mem_nhds (hI s hs)))
  have hmono : StrictMonoOn X I := by
    refine strictMonoOn_of_deriv_pos (convex_Ioc _ _)
      (fun s hs => (hX s hs).continuousAt.continuousWithinAt) ?_
    intro s hs
    rw [(hX s (interior_subset hs)).deriv]
    exact hrpos s (hI s (interior_subset hs))
  let K := μ * q / Real.sqrt L
  have hK : 0 < K := div_pos (mul_pos hμ hq.1) (Real.sqrt_pos.mpr hL)
  have hlog (s : ℝ) (hs : s ∈ I) : X s ≤ K * Real.log s - K * Real.log S := by
    have hcomp (t : ℝ) (ht : t ∈ Icc s S) : K / t ≤ r t := by
      have htI : t ∈ I := ⟨hs.1.trans_le ht.1, ht.2⟩
      have htpos := htI.1
      have hrtpos := Real.sqrt_pos.mpr (hupos t (hI t htI))
      have hsqrt : Real.sqrt (u t) ≤ Real.sqrt L * t := by
        have hh := Real.sqrt_le_sqrt (hub t (hI t htI))
        rwa [Real.sqrt_mul hL.le, Real.sqrt_sq htpos.le] at hh
      have hqsub : q ≤ T - t := by dsimp [S] at ht; linarith [ht.2]
      apply (div_le_div_iff₀ htpos hrtpos).mpr
      calc K * Real.sqrt (u t) ≤ K * (Real.sqrt L * t) :=
            mul_le_mul_of_nonneg_left hsqrt hK.le
        _ = μ * q * t := by
          dsimp [K]
          field_simp [(Real.sqrt_pos.mpr hL).ne']
        _ ≤ μ * (T - t) * t :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqsub hμ.le) htpos.le
    have sub₁ : uIcc s S ⊆ Ioi (0 : ℝ) := by
      rw [uIcc_of_le hs.2]
      exact fun t ht => hs.1.trans_le ht.1
    have sub₂ : uIcc s S ⊆ Ioo 0 T := by
      rw [uIcc_of_le hs.2]
      exact fun t ht => ⟨hs.1.trans_le ht.1, ht.2.trans_lt hS.2⟩
    have hc : ContinuousOn (fun t : ℝ => K / t) (Ioi 0) :=
      continuousOn_const.div continuousOn_id (fun _ ht => ne_of_gt ht)
    have hint : (∫ t in s..S, K / t) ≤ ∫ t in s..S, r t :=
      intervalIntegral.integral_mono_on hs.2 ((hc.mono sub₁).intervalIntegrable)
        ((hrcont.mono sub₂).intervalIntegrable) hcomp
    have hlog_der (t : ℝ) (ht : t ∈ uIcc s S) :
        HasDerivAt (fun t => K * Real.log t) (K / t) t := by
      simpa only [div_eq_mul_inv] using
        (Real.hasDerivAt_log (ne_of_gt (sub₁ ht))).const_mul K
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hlog_der ((hc.mono sub₁).intervalIntegrable)]
      at hint
    dsimp only [X]
    rw [intervalIntegral.integral_symm]
    linarith
  have hlim : Tendsto X (𝓝[>] (0 : ℝ)) atBot := by
    apply tendsto_atBot.mpr
    intro b
    have hlog_lim : Tendsto (fun s => K * Real.log s) (𝓝[>] 0) atBot :=
      Tendsto.const_mul_atBot hK Real.tendsto_log_nhdsGT_zero
    filter_upwards [Ioo_mem_nhdsGT hS.1, tendsto_atBot.mp hlog_lim (b + K * Real.log S)]
      with s hs hb
    linarith [hlog s ⟨hs.1, hs.2.le⟩]
  have hmaps : MapsTo X I (Iic 0) := by
    intro s hs
    rw [← hX0]
    exact hmono.monotoneOn hs ⟨hS.1, le_rfl⟩ hs.2
  have hsurj : SurjOn X I (Iic 0) := by
    intro x hx
    have hx' : x ≤ 0 := hx
    obtain ⟨s, hs, hsx⟩ :
        ∃ s : ℝ, s ∈ Ioo 0 S ∧ X s ≤ x := by
      have hs : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 S := Ioo_mem_nhdsGT hS.1
      exact (hs.and (tendsto_atBot.mp hlim x)).exists
    have hsubset : Icc s S ⊆ I := fun t ht => ⟨hs.1.trans_le ht.1, ht.2⟩
    obtain ⟨t, ht, htx⟩ := intermediate_value_Icc hs.2.le
      (fun t ht => (hX t (hsubset ht)).continuousAt.continuousWithinAt)
      (show x ∈ Icc (X s) (X S) from ⟨hsx, hX0.symm ▸ hx'⟩)
    exact ⟨t, hsubset ht, htx⟩
  classical
  let v (x : ℝ) := if h : x ∈ Iic (0 : ℝ) then (hsurj h).choose else S
  have hv (x : ℝ) (hx : x ∈ Iic 0) : v x ∈ I ∧ X (v x) = x := by
    simpa only [v, dite_eq_left hx] using (hsurj hx).choose_spec
  have hinv : InvOn v X I (Iic 0) :=
    ⟨fun t ht => hmono.injOn (hv _ (hmaps ht)).1 ht (hv _ (hmaps ht)).2,
      fun x hx => (hv x hx).2⟩
  have hv0 : v 0 = S := by
    simpa only [hX0] using hinv.1 (show S ∈ I from ⟨hS.1, le_rfl⟩)
  have hvmono : StrictMonoOn v (Iic 0) := by
    intro x hx y hy hxy
    apply (hmono.lt_iff_lt (hv x hx).1 (hv y hy).1).mp
    rwa [(hv x hx).2, (hv y hy).2]
  have hvlim : Tendsto v atBot (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    let s := min (ε / 2) S
    have hs : s ∈ I := ⟨lt_min (half_pos hε) hS.1, min_le_right _ _⟩
    filter_upwards [eventually_le_atBot (X s)] with x hx
    have hx0 : x ∈ Iic 0 := hx.trans (hmaps hs)
    have hle : v x ≤ s := by
      rw [← hinv.1 hs]
      exact hvmono.monotoneOn hx0 (hmaps hs) hx
    rw [Real.dist_eq, sub_zero, abs_of_pos (hv x hx0).1.1]
    exact hle.trans_lt ((min_le_left _ _).trans_lt (by linarith))
  let P (x : ℝ) := T - v x
  refine ⟨P, ?_, ?_, ?_, ?_⟩
  · simp [P, hv0, S]
  · simpa [P] using tendsto_const_nhds.sub hvlim
  · intro x hx y hy hxy
    exact sub_lt_sub_left (hvmono hx hy hxy) T
  · intro x hx
    have hx0 : x ∈ Iic 0 := hx
    have hxv := (hv x hx0).1
    have hP : P x ∈ Ico q T := by
      constructor
      · dsimp [P]
        linarith [hxv.2]
      · exact sub_lt_self _ hxv.1
    refine ⟨hP, ?_⟩
    have hD := Real.hasDerivWithinAt_inverse_interval hxv (Or.inl hmono) hmaps
      (fun _ hx => (hv _ hx).1) hinv (hX _ hxv).hasDerivWithinAt
      (hrpos _ (hI _ hxv)).ne'
    rw [(hv x hx0).2] at hD
    have hsub : T - P x = v x := by dsimp [P]; ring
    have heq : (fun _ : ℝ => T) - v = P := rfl
    simpa only [heq, r, inv_div, zero_sub, hsub] using
      (hasDerivWithinAt_const x (Iic 0) T).sub hD

/-- The weak equation on the rear is integration by parts with zero interface flux. -/
private lemma rear_integration_by_parts {W H φ : ℝ → ℝ}
    (hW : ∀ x ≤ 0, HasDerivWithinAt W (-H x) (Iic 0) x) (hW0 : W 0 = 0)
    (hH : ContinuousOn H (Iic 0)) (hφ : ContDiff ℝ 1 φ) (hcφ : HasCompactSupport φ) :
    Integrable ((Iio 0).indicator (fun x => W x * deriv φ x)) ∧
      Integrable ((Iio 0).indicator (fun x => H x * φ x)) ∧
      (∫ x, (Iio 0).indicator (fun x => W x * deriv φ x) x) =
        ∫ x, (Iio 0).indicator (fun x => H x * φ x) x := by
  obtain ⟨b, hb⟩ := hcφ.bddBelow
  let a := min b 0 - 1
  have ha0 : a < 0 := by dsimp [a]; linarith [min_le_right b 0]
  have hab : a < b := by dsimp [a]; linarith [min_le_left b 0]
  have hφzero (x : ℝ) (hx : x ≤ a) : φ x = 0 := by
    by_contra hn
    exact (hx.trans_lt hab).not_ge (hb (subset_tsupport φ hn))
  have hderzero (x : ℝ) (hx : x ≤ a) : deriv φ x = 0 := by
    by_contra hn
    exact (hx.trans_lt hab).not_ge (hb (tsupport_deriv_subset (subset_tsupport _ hn)))
  let F (x : ℝ) := W x * deriv φ x
  let R (x : ℝ) := H x * φ x
  have hWcont : ContinuousOn W (Icc a 0) := fun x hx =>
    (hW x hx.2).continuousWithinAt.mono Icc_subset_Iic_self
  have hF : ContinuousOn F (Icc a 0) := hWcont.mul (hφ.continuous_deriv le_rfl).continuousOn
  have hR : ContinuousOn R (Icc a 0) :=
    (hH.mono Icc_subset_Iic_self).mul hφ.continuous.continuousOn
  have hFi : IntervalIntegrable F volume a 0 := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le ha0.le]
  have hRi : IntervalIntegrable R volume a 0 := by
    apply ContinuousOn.intervalIntegrable
    rwa [uIcc_of_le ha0.le]
  have trim {g : ℝ → ℝ} (hg : ∀ x ≤ a, g x = 0) :
      (Iio 0).indicator g = (Ioo a 0).indicator g := by
    funext x
    by_cases h : x < 0
    · by_cases hax : a < x
      · simp [h, hax]
      · simp [h, hax, hg x (le_of_not_gt hax)]
    · simp [h]
  rw [trim (g := F) (fun x hx => by simp [F, hderzero x hx]),
    trim (g := R) (fun x hx => by simp [R, hφzero x hx])]
  refine ⟨(integrable_indicator_iff measurableSet_Ioo).mpr
    (hF.integrableOn_Icc.mono_set Ioo_subset_Icc_self),
    (integrable_indicator_iff measurableSet_Ioo).mpr
      (hR.integrableOn_Icc.mono_set Ioo_subset_Icc_self), ?_⟩
  simp only [integral_indicator measurableSet_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le ha0.le]
  have hprod : ContinuousOn (fun x => W x * φ x) (Icc a 0) :=
    hWcont.mul hφ.continuous.continuousOn
  have hD (x : ℝ) (hx : x ∈ Ioo a 0) :
      HasDerivWithinAt (fun x => W x * φ x) (F x - R x) (Ioi x) x := by
    have hWx := (hW x hx.2.le).hasDerivAt (Iic_mem_nhds hx.2)
    have hφx := (hφ.differentiable (by norm_num) x).hasDerivAt
    convert (hWx.mul hφx).hasDerivWithinAt using 1
    dsimp [F, R]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ha0.le hprod hD
    (hFi.sub hRi)
  rw [intervalIntegral.integral_sub hFi hRi, hW0, hφzero a le_rfl,
    zero_mul, mul_zero, sub_self] at hi
  exact sub_eq_zero.mp hi

/-- The squared-flux equation gives the derivative of the flux in the moving frame. -/
private lemma rear_flux_derivative {P u f G : ℝ → ℝ} {T q c μ ω α : ℝ}
    (hμ : 0 < μ) (hω : 0 < ω) (hq : 0 < q)
    (hP : ∀ x ≤ 0, P x ∈ Ico q T ∧
      HasDerivWithinAt P (-(Real.sqrt (u (T - P x)) / (μ * P x))) (Iic 0) x)
    (hu : ∀ s ∈ Icc 0 T, HasDerivAt u (2 * f s - 2 * c * Real.sqrt (u s)) s)
    (hu_pos : ∀ s ∈ Ioo 0 T, 0 < u s)
    (hf : ∀ s ∈ Icc 0 T, f s = μ * α * (T - s) ^ 2 * G (T - s)) :
    ∀ x ≤ 0,
      HasDerivWithinAt (fun x => (c * P x - Real.sqrt (u (T - P x))) / ω)
        (-(α * G (P x) * (P x / ω))) (Iic 0) x := by
  intro x hx
  have hpx : 0 < P x := hq.trans_le (hP x hx).1.1
  let s := T - P x
  have hs : s ∈ Ioo 0 T := ⟨sub_pos.mpr (hP x hx).1.2, sub_lt_self _ hpx⟩
  have hs' : s ∈ Icc 0 T := Ioo_subset_Icc_self hs
  let y := Real.sqrt (u s)
  have hy : 0 < y := Real.sqrt_pos.mpr (hu_pos s hs)
  have hcoord : HasDerivWithinAt (fun x => T - P x) (y / (μ * P x)) (Iic 0) x := by
    have hd := (hasDerivWithinAt_const x (Iic 0) T).sub (hP x hx).2
    have he : (fun _ : ℝ => T) - P = fun x => T - P x := rfl
    simpa only [he, zero_sub, neg_neg] using hd
  have hdy := ((Real.hasDerivAt_sqrt (hu_pos s hs).ne').comp _ (hu s hs')).comp_hasDerivWithinAt
    x hcoord
  have h := (((hP x hx).2.const_mul c).sub hdy).div_const ω
  have hf' : f s = μ * α * (P x) ^ 2 * G (P x) := by
    have he : T - s = P x := by dsimp [s]; ring
    rw [hf s hs', he]
  convert h using 1
  · funext t
    rfl
  · change -(α * G (P x) * (P x / ω)) =
      (c * -(y / (μ * P x)) -
        ((1 / (2 * y)) * (2 * f s - 2 * c * y)) * (y / (μ * P x))) / ω
    rw [hf']
    field_simp [hμ.ne', hω.ne', hpx.ne', hy.ne']
    ring

end Helpers

/-- **Segregated travelling waves of a multi-phenotype pressure model**
(Carrillo–Lorenzi–Macfarlane, Theorem 1). For positive pressure weights, strictly increasing
positive mobilities, and proliferation only in phenotype one, every choice of positive
masses for the remaining phenotypes admits a positive-speed travelling wave. Phenotype one
occupies the rear, and phenotypes of increasing mobility occupy successive decreasing bands.
The pressure tends to the homeostatic value at minus infinity, is continuous and decreasing
up to the invading edge, has the stated square-root value at zero, and satisfies both
one-sided slope conditions at every internal interface.

The growth law has negative derivative on nonnegative pressures and vanishes at the positive
homeostatic pressure; `G : ℝ → ℝ` already makes `G 0` finite. There are `k + 2 ≥ 2` phenotypes;
Lean index `i` represents source phenotype `i + 1`. The profiles are classical inside their
bands and solve the travelling-wave equation weakly on the whole line. The open-band support
convention is interpreted using a continuous representative of the almost-everywhere weighted
pressure: assigning zero density at an interface does not assign zero to that representative.

Source: J. A. Carrillo, T. Lorenzi and F. R. Macfarlane,
"Spatial segregation across travelling fronts in individual-based and continuum models for
the growth of heterogeneous cell populations", Bulletin of Mathematical Biology 87 (2025),
77, equations (6)–(9), (13)–(20), Remark 2 and Theorem 1.
https://doi.org/10.1007/s11538-025-01452-y -/
public theorem exists_segregatedTravellingWave (k : ℕ)
    (ω μ α : Fin (k + 2) → ℝ) (G : ℝ → ℝ) (pbar : ℝ)
    (hω : ∀ i, 0 < ω i) (hμ : ∀ i, 0 < μ i) (hμ_order : StrictMono μ)
    (hpbar : 0 < pbar) (hG_home : G pbar = 0)
    (hG_deriv : ∀ q ∈ Ici (0 : ℝ),
      ∃ d : ℝ, HasDerivWithinAt G d (Ici 0) q ∧ d < 0)
    (hα_first : 0 < α 0) (hα_rest : ∀ i, i ≠ 0 → α i = 0)
    (M : Fin (k + 2) → ℝ) (hM : ∀ i, i ≠ 0 → 0 < M i) :
    ∃ (c : ℝ) (z : Fin (k + 2) → ℝ) (n : Fin (k + 2) → ℝ → ℝ) (p : ℝ → ℝ),
      IsSegregatedTravellingWave k ω μ α M G pbar c z n p
    := by
  classical
  let a (j : Fin (k + 2)) := ω j * M j / μ j
  have ha (j : Fin (k + 2)) (hj : j ≠ 0) : 0 < a j :=
    div_pos (mul_pos (hω j) (hM j hj)) ((hμ 0).trans_le (hμ_order.monotone (Fin.zero_le j)))
  let A := ∑ j ∈ Finset.univ.erase (0 : Fin (k + 2)), a j
  have hA : 0 < A := by
    apply Finset.sum_pos'
    · intro j hj
      exact (ha j (Finset.mem_erase.mp hj).1).le
    · exact ⟨(0 : Fin (k + 1)).succ, by simp, ha _ (Fin.succ_ne_zero _)⟩
  obtain ⟨L, hL, f, hf_cont, hf, hsource⟩ :=
    rear_source hpbar (hμ 0) hα_first hG_home hG_deriv
  have hLpos : 0 < L := by
    have hs : pbar / 2 ∈ Ioo 0 pbar := ⟨by linarith, by linarith⟩
    nlinarith [(hsource _ hs).1, (hsource _ hs).2]
  obtain ⟨c, q, hc, hq, hcq, u, -, hu_match, hu, hu_bound, hu_pos⟩ :=
    match_rear_flux hf_cont hpbar hL hA hsource
  obtain ⟨Q, z, hz0, hz, -, hQlast, hQ0, hwidth⟩ := front_geometry a ha μ hμ hc
  have hq0 : Q 0 = q := by
    rw [hQ0]
    change Real.sqrt (2 * c * A) = q
    have hsq : 2 * c * A = q ^ 2 := by
      rw [hcq]
      field_simp [hA.ne']
    rw [hsq, Real.sqrt_sq hq.1.le]
  obtain ⟨F, hFc, -, hFanti, hFleft, hFright, hFaffine⟩ :=
    front_pressure hc hμ hz hQlast (fun i j hij => (hwidth i j hij).2)
  have hu_cont : ContinuousOn u (Ioo 0 pbar) :=
    fun s hs => (hu s (Ioo_subset_Icc_self hs)).continuousAt.continuousWithinAt
  obtain ⟨P, hP0, hPlim, hPanti, hP⟩ :=
    rear_pressure hq (hμ 0) hLpos hu_cont hu_pos
      (fun s hs => (hu_bound s (Ioo_subset_Icc_self hs)).2)
  let p (x : ℝ) := if x ≤ 0 then P x else F x
  have hp_left (x : ℝ) (hx : x ≤ 0) : p x = P x := ite_eq_left hx
  have hp_right (x : ℝ) (hx : 0 ≤ x) : p x = F x := by
    rcases hx.eq_or_lt with he | hl
    · subst x
      rw [hp_left 0 le_rfl, hP0, hFleft 0 hz0.ge, hq0]
    · exact ite_eq_right hl.not_ge
  let e := z (Fin.last (k + 1))
  have he : 0 < e := by
    rw [← hz0]
    apply hz
    change 0 < k + 1
    omega
  have heq_left : EqOn p P (Iic 0) := fun x hx => hp_left x hx
  have heq_right : EqOn p F (Ici 0) := fun x hx => hp_right x hx
  have hPc : ContinuousOn P (Iic 0) := fun x hx => (hP x hx).2.continuousWithinAt
  have hpc : Continuous p := by
    rw [← continuousOn_univ, ← (show Iic (0 : ℝ) ∪ Ici 0 = univ from Iic_union_Ici)]
    exact (continuousOn_union_iff_of_isClosed isClosed_Iic isClosed_Ici).2
      ⟨hPc.congr heq_left, hFc.continuousOn.congr heq_right⟩
  have hp_der_rear (x : ℝ) (hx : x ≤ 0) :
      HasDerivWithinAt p (-(Real.sqrt (u (pbar - p x)) / (μ 0 * p x))) (Iic 0) x := by
    rw [hp_left x hx]
    exact (hP x hx).2.congr heq_left (hp_left x hx)
  have hp_pos (x : ℝ) (hx : x < e) : 0 < p x := by
    by_cases hx0 : x ≤ 0
    · rw [hp_left x hx0]
      exact hq.1.trans_le (hP x hx0).1.1
    · have hxn := le_of_not_ge hx0
      rw [hp_right x hxn, ← hFright e le_rfl]
      exact hFanti ⟨by simpa [hz0] using hxn, hx.le⟩
        ⟨by simpa [hz0] using he.le, le_rfl⟩ hx
  have hp_anti : StrictAntiOn p (Iio e) := by
    intro x hx y hy hxy
    by_cases hy0 : y ≤ 0
    · rw [hp_left x (hxy.le.trans hy0), hp_left y hy0]
      exact hPanti (hxy.le.trans hy0) hy0 hxy
    · have hyn : 0 < y := lt_of_not_ge hy0
      by_cases hx0 : 0 ≤ x
      · rw [hp_right x hx0, hp_right y hyn.le]
        exact hFanti ⟨by simpa [hz0] using hx0, hx.le⟩
          ⟨by simpa [hz0] using hyn.le, hy.le⟩ hxy
      · have hxn : x < 0 := lt_of_not_ge hx0
        rw [hp_left x hxn.le, hp_right y hyn.le]
        have h₁ := hPanti (show x ∈ Iic 0 from hxn.le) (show (0 : ℝ) ∈ Iic 0 from le_rfl) hxn
        have h₂ := hFanti (show (0 : ℝ) ∈ Icc (z 0) e from ⟨hz0.le, he.le⟩)
          ⟨by simpa [hz0] using hyn.le, hy.le⟩ hyn
        rw [hP0] at h₁
        rw [hFleft 0 hz0.ge, hq0] at h₂
        exact h₂.trans h₁
  have hp_zero (x : ℝ) (hx : e ≤ x) : p x = 0 := by
    rw [hp_right x (he.le.trans hx), hFright x hx]
  have hpred (i : Fin (k + 2)) (hi : i ≠ 0) : (i - 1).val + 1 = i.val := by
    rw [Fin.val_sub_one_of_ne_zero hi]
    have hp : 0 < i.val := Fin.pos_iff_ne_zero.mpr hi
    omega
  have hpred_lt (i : Fin (k + 2)) (hi : i ≠ 0) : i - 1 < i := by
    rw [Fin.lt_def]
    have := hpred i hi
    omega
  have hle_pred {i j : Fin (k + 2)} (hij : i < j) (hj : j ≠ 0) : i ≤ j - 1 := by
    rw [Fin.lt_def] at hij
    rw [Fin.le_def]
    have := hpred j hj
    omega
  have hband_right (i : Fin (k + 2)) {x : ℝ} (hx : x ∈ waveBand k z i) : x < z i := by
    by_cases hi : i = 0
    · simpa [waveBand, hi] using hx
    · rw [waveBand, ite_eq_right hi] at hx
      exact hx.2
  have hband_subset (i : Fin (k + 2)) : waveBand k z i ⊆ Iio e :=
    fun x hx => (hband_right i hx).trans_le (hz.monotone (Fin.le_last i))
  have hno_overlap {i j : Fin (k + 2)} {x : ℝ} (hij : i < j)
      (hi : x ∈ waveBand k z i) (hj : x ∈ waveBand k z j) : False := by
    have hj0 := ne_of_gt ((Fin.zero_le _).trans_lt hij)
    have hxlo : z (j - 1) < x := by
      change x ∈ (if j = 0 then Iio (z j) else Ioo (z (j - 1)) (z j)) at hj
      rw [ite_eq_right hj0] at hj
      exact hj.1
    exact (hband_right i hi).not_ge ((hz.monotone (hle_pred hij hj0)).trans hxlo.le)
  have hcover {x : ℝ} (hx : x < e) (hxz : ∀ i, x ≠ z i) : ∃ i, x ∈ waveBand k z i := by
    let candidates := Finset.univ.filter (fun i : Fin (k + 2) => x < z i)
    have hn : candidates.Nonempty := ⟨Fin.last (k + 1),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩
    let j := candidates.min' hn
    have hj : j ∈ candidates := Finset.min'_mem candidates hn
    have hxr : x < z j := (Finset.mem_filter.mp hj).2
    refine ⟨j, ?_⟩
    by_cases hj0 : j = 0
    · simpa [waveBand, hj0] using hxr
    · have hxl : z (j - 1) ≤ x := by
        by_contra! hh
        have hlo : j ≤ j - 1 :=
          Finset.min'_le candidates _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hh⟩)
        exact (hpred_lt j hj0).not_ge hlo
      simpa only [waveBand, ite_eq_right hj0] using
        (show x ∈ Ioo (z (j - 1)) (z j) from ⟨hxl.lt_of_ne (hxz _).symm, hxr⟩)
  let n (i : Fin (k + 2)) := (waveBand k z i).indicator (fun x => p x / ω i)
  have hn_on (i : Fin (k + 2)) {x : ℝ} (hx : x ∈ waveBand k z i) :
      n i x = p x / ω i := indicator_of_mem hx _
  have hn_off (i : Fin (k + 2)) {x : ℝ} (hx : x ∉ waveBand k z i) : n i x = 0 :=
    indicator_of_notMem hx _
  have hfront_affine (j : Fin (k + 2)) (hj : j ≠ 0) (x : ℝ)
      (hx : x ∈ Icc (z (j - 1)) (z j)) :
      p x = Q (j - 1) - (c / μ j) * (x - z (j - 1)) := by
    have hx0 : 0 ≤ x := hz0 ▸ (hz.monotone (Fin.zero_le (j - 1))).trans hx.1
    rw [hp_right x hx0, hFaffine j hj x hx]
  have hfront_der (j : Fin (k + 2)) (hj : j ≠ 0) :=
    affine_band_derivatives (hz (hpred_lt j hj)) (hfront_affine j hj)
  have hmass (j : Fin (k + 2)) (hj : j ≠ 0) :
      IntegrableOn (n j) (waveBand k z j) ∧
        ∫ x in waveBand k z j, n j x = M j := by
    have hw := hwidth (j - 1) j (hpred j hj)
    have hm := front_mass (hz (hpred_lt j hj)).le hc (hμ j) (hω j) hw.2 hw.1
    have hb : waveBand k z j = Ioo (z (j - 1)) (z j) := ite_eq_right hj
    have heq : EqOn (n j) (fun x => (Q (j - 1) - c / μ j * (x - z (j - 1))) / ω j)
        (waveBand k z j) := by
      intro x hx
      have hx' := hb ▸ hx
      rw [hn_on j hx, hfront_affine j hj x (Ioo_subset_Icc_self hx')]
    rw [hb] at heq ⊢
    exact ⟨hm.1.congr_fun (fun x hx => (heq hx).symm) measurableSet_Ioo,
      (setIntegral_congr_fun measurableSet_Ioo (fun x hx => heq hx)).trans hm.2⟩
  have hGcont : ContinuousOn G (Ici 0) :=
    fun t ht => ((hG_deriv t ht).choose_spec.1).continuousWithinAt
  let D (x : ℝ) := -(Real.sqrt (u (pbar - p x)) / (μ 0 * p x))
  have hcoord (x : ℝ) (hx : x ∈ Iio (0 : ℝ)) : pbar - p x ∈ Ioo 0 pbar := by
    rw [hp_left x hx.le]
    exact ⟨sub_pos.mpr (hP x hx.le).1.2, sub_lt_self _ (hq.1.trans_le (hP x hx.le).1.1)⟩
  have hpD (x : ℝ) (hx : x ∈ Iio (0 : ℝ)) : HasDerivAt p (D x) x :=
    (hp_der_rear x hx.le).hasDerivAt (Iic_mem_nhds hx)
  have hpC1 : ContDiffOn ℝ 1 p (Iio 0) := by
    rw [← zero_add (1 : WithTop ℕ∞)]
    apply (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio).2
    refine ⟨fun x hx => (hpD x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    apply contDiffOn_zero.mpr
    have hu' : ContinuousOn (fun x => u (pbar - p x)) (Iio 0) :=
      hu_cont.comp (continuousOn_const.sub hpc.continuousOn) hcoord
    have hD : ContinuousOn D (Iio 0) :=
      ((Real.continuous_sqrt.comp_continuousOn hu').div
        (continuousOn_const.mul hpc.continuousOn)
        (fun x hx => mul_ne_zero (hμ 0).ne' (hp_pos x (hx.trans he)).ne')).neg
    exact hD.congr (fun x hx => (hpD x hx).deriv)
  have hpC2 : ContDiffOn ℝ 2 p (Iio 0) := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num]
    apply (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Iio).2
    refine ⟨hpC1.differentiableOn (by norm_num), by simp, ?_⟩
    have huC : ContDiffOn ℝ 1 u (Ioo 0 pbar) := by
      rw [← zero_add (1 : WithTop ℕ∞)]
      apply (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo).2
      refine ⟨fun x hx => (hu x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt,
        by simp, contDiffOn_zero.mpr ?_⟩
      have hR : ContinuousOn (fun s => 2 * f s - 2 * c * Real.sqrt (u s)) (Ioo 0 pbar) :=
        (continuousOn_const.mul hf_cont.continuousOn).sub
          (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn hu_cont))
      exact hR.congr (fun s hs => (hu s (Ioo_subset_Icc_self hs)).deriv)
    have hu' : ContDiffOn ℝ 1 (fun x => u (pbar - p x)) (Iio 0) :=
      huC.comp (contDiffOn_const.sub hpC1) hcoord
    have hD : ContDiffOn ℝ 1 D (Iio 0) :=
      ((hu'.sqrt (fun x hx => (hu_pos _ (hcoord x hx)).ne')).div
        (contDiffOn_const.mul hpC1)
        (fun x hx => mul_ne_zero (hμ 0).ne' (hp_pos x (hx.trans he)).ne')).neg
    exact hD.congr (fun x hx => (hpD x hx).deriv)
  have hroot : Real.sqrt (u (pbar - q)) = c * q := by
    rw [hu_match, Real.sqrt_sq (mul_nonneg hc.le hq.1.le)]
  have hp0 : p 0 = q := (hp_left 0 le_rfl).trans hP0
  have hrearslope : HasDerivWithinAt p (-c / μ 0) (Iic 0) 0 := by
    have hd := hp_der_rear 0 le_rfl
    rw [hp0, hroot] at hd
    convert hd using 1
    field_simp [(hμ 0).ne', hq.1.ne']
  have hband0 : waveBand k z 0 = Iio 0 := by simp [waveBand, hz0]
  refine ⟨c, z, n, p, {
    speed_pos := hc
    interface_zero := hz0
    interfaces_ordered := hz
    density_nonneg := ?_
    density_pos := ?_
    density_zero := fun i _ => hn_off i
    density_continuous := ?_
    density_decreasing := ?_
    mass_integrable := fun i hi => (hmass i hi).1
    mass_eq := fun i hi => (hmass i hi).2
    pressure_eq := ?_
    pressure_rear := ?_
    pressure_continuous := hpc
    pressure_pos := hp_pos
    pressure_decreasing := hp_anti
    pressure_zero := hp_zero
    pressure_smooth := ?_
    pressure_at_zero := hp0.trans (hq0.symm.trans hQ0)
    interface_slopes := ?_
    wave_equation := ?_ }⟩
  · intro i x
    by_cases hx : x ∈ waveBand k z i
    · rw [hn_on i hx]
      exact div_nonneg (hp_pos x (hband_subset i hx)).le (hω i).le
    · rw [hn_off i hx]
  · intro i x hx
    rw [hn_on i hx]
    exact div_pos (hp_pos x (hband_subset i hx)) (hω i)
  · intro i
    exact (hpc.continuousOn.div_const (ω i)).congr (fun x hx => hn_on i hx)
  · intro i x hx y hy hxy
    rw [hn_on i hx, hn_on i hy]
    exact (div_lt_div_iff_of_pos_right (hω i)).mpr
      (hp_anti (hband_subset i hx) (hband_subset i hy) hxy)
  · have hne : ∀ᵐ x : ℝ ∂volume, ∀ i : Fin (k + 2), x ≠ z i :=
      ae_all_iff.mpr (fun i => volume.ae_ne (z i))
    filter_upwards [hne] with x hx
    by_cases he' : x < e
    · obtain ⟨i, hi⟩ := hcover he' hx
      rw [Finset.sum_eq_single i]
      · rw [hn_on i hi]
        exact (mul_div_cancel₀ _ (hω i).ne').symm
      · intro j _ hji
        have hj : x ∉ waveBand k z j := fun hj => by
          rcases lt_or_gt_of_ne hji with h | h
          · exact hno_overlap h hj hi
          · exact hno_overlap h hi hj
        rw [hn_off j hj, mul_zero]
      · simp
    · rw [hp_zero x (le_of_not_gt he')]
      symm
      apply Finset.sum_eq_zero
      intro j _
      rw [hn_off j (fun hj => he' (hband_subset j hj)), mul_zero]
  · apply hPlim.congr'
    filter_upwards [eventually_le_atBot (0 : ℝ)] with x hx
    exact (hp_left x hx).symm
  · intro i
    by_cases hi : i = 0
    · subst i
      rwa [hband0]
    · rw [waveBand, ite_eq_right hi]
      apply ContDiffOn.congr (f := fun x => Q (i - 1) - (c / μ i) * (x - z (i - 1)))
      · exact (show ContDiff ℝ 2 (fun x => Q (i - 1) - (c / μ i) * (x - z (i - 1))) from
          by fun_prop).contDiffOn
      · exact fun x hx => hfront_affine i hi x (Ioo_subset_Icc_self hx)
  · intro i j hij
    have hj : j ≠ 0 := by
      intro hh
      simp [hh] at hij
    have hjp : j - 1 = i := by
      apply Fin.ext
      have hh := hpred j hj
      omega
    refine ⟨?_, ?_⟩
    · by_cases hi : i = 0
      · rwa [hi, hz0]
      · exact (hfront_der i hi).2.2
    · simpa only [hjp] using (hfront_der j hj).2.1
  · intro i φ hφ hcφ
    by_cases hi : i = 0
    · subst i
      let W (x : ℝ) := (c * P x - Real.sqrt (u (pbar - P x))) / ω 0
      let H (x : ℝ) := α 0 * G (P x) * (P x / ω 0)
      have hW0 : W 0 = 0 := by simp [W, hP0, hroot]
      have hH : ContinuousOn H (Iic 0) := by
        have hcomp := hGcont.comp hPc (fun x hx => (hq.1.trans_le (hP x hx).1.1).le)
        exact (continuousOn_const.mul hcomp).mul (hPc.div_const _)
      have hw := rear_integration_by_parts
        (rear_flux_derivative (hμ 0) (hω 0) hq.1 hP hu hu_pos hf) hW0 hH hφ hcφ
      have hl : (fun x => (c * n 0 x + μ 0 * n 0 x * deriv p x) * deriv φ x) =
          (Iio 0).indicator (fun x => W x * deriv φ x) := by
        funext x
        by_cases hx : x ∈ Iio (0 : ℝ)
        · have hd := (hpD x hx).deriv
          dsimp [D] at hd
          rw [indicator_of_mem hx, hn_on 0 (hband0.symm ▸ hx), hd, hp_left x hx.le]
          dsimp [W]
          have hp' := (hq.1.trans_le (hP x hx.le).1.1).ne'
          field_simp [(hω 0).ne', (hμ 0).ne', hp']
          ring
        · rw [indicator_of_notMem hx, hn_off 0 (hband0.symm ▸ hx)]
          ring
      have hr : (fun x => α 0 * G (p x) * n 0 x * φ x) =
          (Iio 0).indicator (fun x => H x * φ x) := by
        funext x
        by_cases hx : x ∈ Iio (0 : ℝ)
        · rw [indicator_of_mem hx, hn_on 0 (hband0.symm ▸ hx), hp_left x hx.le]
        · rw [indicator_of_notMem hx, hn_off 0 (hband0.symm ▸ hx), mul_zero, zero_mul]
      rw [hl, hr]
      exact hw
    · have hw := passive_wave_equation (hμ i).ne'
        (s := waveBand k z i) (n := n i) (p := p) (c := c)
        (fun x hx => ((hfront_der i hi).1 x
          (by simpa only [waveBand, ite_eq_right hi] using hx)).deriv)
        (fun x hx => hn_off i hx) φ
      refine ⟨hw.1, ?_, ?_⟩
      · simp only [hα_rest i hi, zero_mul]
        exact integrable_zero _ _ _
      · simpa only [hα_rest i hi, zero_mul, integral_zero] using hw.2

end WantedExt.Biology.SegregatedTravellingWaveWanted
