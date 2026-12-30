/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Generator
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Time change and conditional generator formula

Right continuity allows us to sample at countably many rounded times from above, giving
joint measurability. A change of variables and Fubini then give the conditional increment
formula on the accelerated clock.
-/

open MeasureTheory Filter Set Topology
open scoped NNReal
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {m n : ℕ+} {w σ ρ : ℝ}

/-- A scaled configuration process with a real clock, its past filtration, and the
conditional generator identity on every interval `0 ≤ s ≤ t`. -/
public structure Evolution (m n : ℕ+) (w σ ρ : ℝ) (P : Measure Ω) where
  /-- Filtration on the accelerated clock. -/
  past : Filtration ℝ mΩ
  /-- Configuration as a function of time and sample. -/
  X : ℝ → Ω → Configuration m n
  /-- Each configuration is measurable with respect to its current past. -/
  adapted : ∀ t, Measurable[past t] (X t)
  /-- Sample paths are right continuous. -/
  rc : ∀ ω, IsRightContinuous (fun t => X t ω)
  /-- The integral of an observable's increment on a past event equals the integral
  over time of its accelerated generator on that event. -/
  dynkin : ∀ F : Configuration m n → ℝ, ∀ {s t : ℝ}, 0 ≤ s → s ≤ t →
    ∀ {A : Set Ω}, MeasurableSet[past s] A →
      (∫ ω in A, F (X t ω) - F (X s ω) ∂P) =
        ∫ u in Ioc s t, ∫ ω in A, accelerated w σ ρ F (X u ω) ∂P

variable {X : ℝ → Ω → Configuration m n}

private lemma joint (hx : ∀ t, Measurable (X t))
    (hr : ∀ ω, IsRightContinuous (fun t => X t ω)) : Measurable (Function.uncurry X) := by
  let d := fun k : ℕ => (k : ℝ) + 1
  let Y := fun (k : ℕ) (p : ℝ × Ω) => X ((⌈p.1 * d k⌉ : ℝ) / d k) p.2
  refine measurable_of_tendsto_metrizable (f := Y) (fun k => ?_) (tendsto_pi_nhds.mpr ?_)
  · have hm := stronglyMeasurable_uncurry_of_countable
      (u := fun j : ℤ => X ((j : ℝ) / d k)) fun _ => (hx _).stronglyMeasurable
    exact hm.measurable.comp ((measurable_fst.mul_const (d k)).ceil.prodMk measurable_snd)
  rintro ⟨x, ω⟩
  have hd (k : ℕ) : 0 < d k := by unfold d; positivity
  have hlim : Tendsto (fun k => (d k)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun k => le_add_of_nonneg_right
      (by norm_num : (0 : ℝ) ≤ 1)) tendsto_natCast_atTop_atTop)
  have hle (k : ℕ) : x ≤ (⌈x * d k⌉ : ℝ) / d k := (le_div_iff₀ (hd k)).mpr (Int.le_ceil _)
  have hge (k : ℕ) : (⌈x * d k⌉ : ℝ) / d k ≤ x + (d k)⁻¹ := by
    rw [div_le_iff₀ (hd k), add_mul, inv_mul_cancel₀ (hd k).ne']
    exact (Int.ceil_lt_add_one _).le
  exact (continuousWithinAt_Ioi_iff_Ici.mp (hr ω x)).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hlim.const_add x) hle hge, Eventually.of_forall hle⟩)

/-- A measurable finite configuration gives an integrable real observation under every
finite measure, by `Integrable.of_bound` and finiteness of the range. -/
public lemma integrable_config [IsFiniteMeasure P] {Y : Ω → Configuration m n}
    (hY : Measurable Y) (F : Configuration m n → ℝ) : Integrable (fun ω => F (Y ω)) P := by
  obtain ⟨K, hK⟩ := (Set.finite_range (fun x => ‖F x‖)).bddAbove
  exact Integrable.of_bound ((measurable_of_countable F).comp hY).aestronglyMeasurable K
    (Eventually.of_forall fun ω => hK (mem_range_self (Y ω)))

/-- Joint measurability on the scaled clock. -/
public lemma Evolution.measurable (e : Evolution m n w σ ρ P) : Measurable (Function.uncurry e.X) :=
  joint (fun t => (e.adapted t).mono (e.past.le t) le_rfl) e.rc

private lemma before_after [IsFiniteMeasure P] {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t)
    (A : Set Ω) (F G : Configuration m n → ℝ) (hx : Measurable (Function.uncurry X))
    (he : (∫ ω in A, F (X s ω) - F (X 0 ω) - (∫ u in (0 : ℝ)..s, G (X u ω)) ∂P) =
      ∫ ω in A, F (X t ω) - F (X 0 ω) - (∫ u in (0 : ℝ)..t, G (X u ω)) ∂P) :
    (∫ ω in A, F (X t ω) - F (X s ω) ∂P) = ∫ u in Ioc s t, ∫ ω in A, G (X u ω) ∂P := by
  have hF (v : ℝ) : Integrable (fun ω => F (X v ω)) (P.restrict A) :=
    integrable_config (Y := X v) (hx.comp (measurable_const.prodMk measurable_id)) F
  have hG (a b : ℝ) : Integrable (fun p : ℝ × Ω => G (X p.1 p.2))
      ((volume.restrict (Ioc a b)).prod (P.restrict A)) := integrable_config hx G
  have hex (v : ℝ) (hv : 0 ≤ v) :
      (∫ ω in A, F (X v ω) - F (X 0 ω) - (∫ u in (0 : ℝ)..v, G (X u ω)) ∂P) =
      ((∫ ω in A, F (X v ω) ∂P) - ∫ ω in A, F (X 0 ω) ∂P) -
        ∫ u in (0 : ℝ)..v, ∫ ω in A, G (X u ω) ∂P := by
    simp only [intervalIntegral.integral_of_le hv]
    rw [integral_sub (f := fun ω => F (X v ω) - F (X 0 ω))
      (g := fun ω => ∫ u in Ioc (0 : ℝ) v, G (X u ω))
      ((hF v).sub (hF 0)) (hG 0 v).integral_prod_right,
      integral_sub (hF v) (hF 0), integral_integral_swap (f := fun u ω => G (X u ω)) (hG 0 v)]
  have hi (v : ℝ) (hv : 0 ≤ v) : IntervalIntegrable (fun u => ∫ ω in A, G (X u ω) ∂P)
      volume 0 v := (intervalIntegrable_iff_integrableOn_Ioc_of_le hv).mpr
        (hG 0 v).integral_prod_left
  rw [hex s hs, hex t (hs.trans hst)] at he
  rw [integral_sub (hF t) (hF s), ← intervalIntegral.integral_of_le hst,
    ← intervalIntegral.integral_interval_sub_left (hi t (hs.trans hst)) (hi s hs)]
  linarith

variable {Y : ℝ≥0 → Ω → Configuration m n} {ℱ : Filtration ℝ≥0 mΩ}

omit mΩ in
private lemma scaled_rc (hr : ∀ ω, IsCadlag (fun t => Y t ω)) (ω : Ω) :
    IsRightContinuous (fun t : ℝ => Y ((n : ℝ≥0) * t.toNNReal) ω) := by
  intro t
  have h := continuousWithinAt_Ioi_iff_Ici.mp ((hr ω).isRightContinuous ((n : ℝ≥0) * t.toNNReal))
  have hu : Continuous (fun v : ℝ => (n : ℝ≥0) * v.toNNReal) :=
    continuous_const.mul continuous_real_toNNReal
  have hsub : MapsTo (fun v : ℝ => (n : ℝ≥0) * v.toNNReal) (Ioi t)
      (Ici ((n : ℝ≥0) * t.toNNReal)) := fun _ hv =>
    mul_le_mul_of_nonneg_left (Real.toNNReal_mono (le_of_lt hv)) (show 0 ≤ (n : ℝ≥0) by positivity)
  exact h.comp (x := t) hu.continuousWithinAt hsub

omit mΩ in
private lemma scaled_integral (F : Configuration m n → ℝ) (ω : Ω) {t : ℝ} (ht : 0 ≤ t) :
    (∫ u in (0 : ℝ)..t, accelerated w σ ρ F (Y ((n : ℝ≥0) * u.toNNReal) ω)) =
      ∫ z in (0 : ℝ)..(((n : ℝ≥0) * t.toNNReal : ℝ≥0) : ℝ),
        particleGenerator m n w (σ / (n : ℝ)) (ρ / (m : ℝ)) F (Y z.toNNReal ω) := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast n.pos
  let G := fun z : ℝ => particleGenerator m n w (σ / (n : ℝ)) (ρ / (m : ℝ)) F (Y z.toNNReal ω)
  have h := intervalIntegral.integral_comp_mul_left (a := 0) (b := t) G hn.ne'
  simp only [G, Real.toNNReal_mul hn.le, Real.toNNReal_natCast, smul_eq_mul, mul_zero] at h
  unfold accelerated
  rw [intervalIntegral.integral_const_mul, h, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul,
    NNReal.coe_mul, NNReal.coe_natCast, Real.coe_toNNReal t ht]

/-- For a finite measure, an adapted càdlàg process satisfying the full configuration
martingale problem with parameters `w, σ/n, ρ/m` gives an evolution at time `n*t` for
nonnegative `t`, extended to negative times by its initial value. -/
public theorem exists_scaled [IsFiniteMeasure P] (ha : StronglyAdapted ℱ Y)
    (hr : ∀ ω, IsCadlag (fun t => Y t ω))
    (hd : ∀ F : Configuration m n → ℝ, Martingale (fun t ω => F (Y t ω) - F (Y 0 ω) -
      ∫ z in (0 : ℝ)..(t : ℝ), particleGenerator m n w (σ / (n : ℝ)) (ρ / (m : ℝ)) F
        (Y z.toNNReal ω)) ℱ P) : ∃ e : Evolution m n w σ ρ P,
      ∀ t ω, e.X t ω = Y ((n : ℝ≥0) * t.toNNReal) ω := by
  let past : Filtration ℝ mΩ := ⟨fun t => ℱ ((n : ℝ≥0) * t.toNNReal),
    fun _ _ h => ℱ.mono (mul_le_mul_of_nonneg_left (Real.toNNReal_mono h) (by positivity)),
    fun _ => ℱ.le _⟩
  refine ⟨⟨past, fun t ω => Y ((n : ℝ≥0) * t.toNNReal) ω, fun _ => (ha _).measurable,
    scaled_rc hr, ?_⟩, fun _ _ => rfl⟩
  intro F s t hs hst A hA
  have hm := (hd F).setIntegral_eq (mul_le_mul_of_nonneg_left (Real.toNNReal_mono hst)
    (by positivity : 0 ≤ (n : ℝ≥0))) hA
  refine before_after (X := fun t ω => Y ((n : ℝ≥0) * t.toNNReal) ω) hs hst A F
    (accelerated w σ ρ F) (joint (fun _ => ha.stronglyMeasurable.measurable) (scaled_rc hr)) ?_
  simp only [scaled_integral (Y := Y) F _ hs, scaled_integral (Y := Y) F _ (hs.trans hst),
    Real.toNNReal_zero, mul_zero]
  exact hm

end Domains.Biology.PopulationGenetics.TwoScaleSelection
