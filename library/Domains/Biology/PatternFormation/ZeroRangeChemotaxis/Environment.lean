/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PatternFormation.ZeroRangeChemotaxis.Quenched
public import MathlibExt.Dynamics.Ergodic.LatticeBoxAverage

import Mathlib.Tactic

/-!
# Averages over a stationary ergodic environment

For almost every realisation of a stationary ergodic field, a bounded function of the field at the
lattice site of the cell of `u` converges weakly, as a function of `u`, to its mean.
-/

@[expose] public section

namespace WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal

open MeasureTheory Set Filter Topology UnitAddTorus MathlibExt.Dynamics.Ergodic.LatticeBoxAverage
open MathlibExt.Dynamics.Ergodic.LatticeBoxAverage.Internal
open scoped ENNReal Real

variable {d : ℕ}

/-- The action of `ℤ ^ d` on real fields on `ℤ ^ d` by the shifts `envShift`. -/
private abbrev shiftAction (d : ℕ) : AddAction (Fin d → ℤ) (Env d) where
  vadd z q := envShift q z
  zero_vadd q := funext fun w => congrArg q (add_zero w)
  add_vadd z z' q := funext fun w => congrArg q (add_assoc w z z').symm

private theorem sum_box_eq_sum_site {N : ℕ} (F : (Fin d → ℤ) → ℝ) :
    ∑ x ∈ box 0 N, F x = ∑ x : Site d N, F (siteInt x) := by
  symm
  refine Finset.sum_bij (fun x _ => siteInt x) ?_ ?_ ?_ fun x _ => rfl
  · intro x _
    rw [mem_box]
    intro i
    have := (x i).isLt
    simp only [siteInt, Pi.zero_apply]
    omega
  · intro x _ y _ hxy
    funext i
    have := congrFun hxy i
    simp only [siteInt] at this
    exact Fin.ext (by omega)
  · intro z hz
    rw [mem_box] at hz
    refine ⟨fun i => ⟨(z i).toNat, ?_⟩, Finset.mem_univ _, ?_⟩
    · have := hz i
      simp only [Pi.zero_apply] at this
      omega
    · funext i
      have := hz i
      simp only [siteInt, Pi.zero_apply] at this ⊢
      omega

/-- Value of the real Fourier mode `mode k σ` at the point `x / N` of the torus, for an integer
vector `x`. -/
private noncomputable def modeWeight (k : Fin d → ℤ) (σ : Bool) (N : ℕ) (x : Fin d → ℤ) : ℝ :=
  mode k σ fun i => (((x i : ℝ) / N : ℝ) : AddCircle (1 : ℝ))

private theorem modeWeight_siteInt (k : Fin d → ℤ) (σ : Bool) {N : ℕ} (x : Site d N) :
    modeWeight k σ N (siteInt x) = mode k σ (siteEmbed x) := by
  simp only [modeWeight, siteInt, Int.cast_natCast]
  rfl

private theorem tendsto_integral_mode_cell (k : Fin d → ℤ) (σ : Bool) :
    Tendsto (fun n : ℕ => ∫ u, mode k σ (siteEmbed (cell (n + 1) u)) ∂torusVolume d) atTop
      (𝓝 (∫ u, mode k σ u ∂torusVolume d)) := by
  have h1 : Tendsto (fun n : ℕ => (∑ i, 2 * π * |(k i : ℝ)|) / ((n + 1 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h1
  have i1 : Integrable (fun u => mode k σ (siteEmbed (cell (n + 1) u))) (torusVolume d) :=
    integrable_comp_cell fun x => mode k σ (siteEmbed x)
  have i2 := integrable_of_continuous (mode k σ).continuous
  rw [← integral_sub i1 i2, Real.norm_eq_abs]
  refine abs_integral_le_integral_abs.trans ?_
  have h2 := integral_mono (i1.sub i2).abs (integrable_const
    ((∑ i, 2 * π * |(k i : ℝ)|) / ((n + 1 : ℕ) : ℝ))) fun u => by
      have := abs_mode_sub_mode_cell_le (N := n + 1) k σ u
      rw [abs_sub_comm] at this
      exact this
  simpa using h2

private theorem isSlowWeight_modeWeight (k : Fin d → ℤ) (σ : Bool) :
    IsSlowWeight (modeWeight k σ) (1 + ∑ i, 2 * π * |(k i : ℝ)|)
      (∫ u, mode k σ u ∂torusVolume d) where
  bound N x := (abs_mode_le k σ _).trans (le_add_of_nonneg_right (by positivity))
  slow N _ x i := by
    have h1 : (fun j => ((((x + Pi.single i 1 : Fin d → ℤ) j : ℝ) / N : ℝ) : AddCircle (1 : ℝ))) =
        (fun j => (((x j : ℝ) / N : ℝ) : AddCircle (1 : ℝ))) +
          Pi.single i (((1 : ℝ) / N : ℝ) : AddCircle (1 : ℝ)) := by
      funext j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply, Pi.single_eq_same]
        rw [← AddCircle.coe_add]
        push_cast
        rw [add_div]
      · simp [Pi.single_eq_of_ne hj]
    simp only [modeWeight]
    rw [h1]
    refine (abs_mode_add_sub_le k σ _ _).trans ?_
    rw [mFourier_single_var]
    refine (norm_fourier_coe_sub_one_le _ _).trans ?_
    rw [abs_of_nonneg (show (0 : ℝ) ≤ 1 / N by positivity), mul_one_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    have := Finset.single_le_sum (f := fun i => 2 * π * |(k i : ℝ)|)
      (fun j _ => by positivity) (Finset.mem_univ i)
    linarith
  mean := by
    rw [← tendsto_add_atTop_iff_nat 1]
    refine (tendsto_integral_mode_cell k σ).congr fun n => ?_
    rw [sum_box_eq_sum_site, integral_comp_cell fun x => mode k σ (siteEmbed x)]
    simp only [modeWeight_siteInt]

/-- For almost every field, averages of a bounded function of the field against a mode converge. -/
theorem ae_tendsto_mode_env {m : Measure (Env d)} [IsProbabilityMeasure m]
    (hm_stat : ∀ z : Fin d → ℤ, MeasurePreserving (fun q => envShift q z) m m)
    (hm_erg : IsErgodicField d m) (k : Fin d → ℤ) (σ : Bool) {F : ℝ → ℝ} (hF : Measurable F)
    {CF : ℝ} (hCF : ∀ r, |F r| ≤ CF) :
    ∀ᵐ q ∂m, Tendsto (fun n : ℕ => ∫ u, mode k σ u * F (q (siteInt (cell (n + 1) u)))
      ∂torusVolume d) atTop (𝓝 ((∫ u, mode k σ u ∂torusVolume d) * ∫ q, F (q 0) ∂m)) := by
  have hFm : Measurable fun q : Env d => F (q 0) := hF.comp (measurable_pi_apply 0)
  have hFi : Integrable (fun q : Env d => F (q 0)) m :=
    Integrable.of_bound hFm.aestronglyMeasurable CF (Eventually.of_forall fun q => hCF _)
  have hCF0 : 0 ≤ CF := (abs_nonneg _).trans (hCF 0)
  let _ := shiftAction d
  have : MeasurableConstVAdd (Fin d → ℤ) (Env d) := ⟨fun z => (hm_stat z).measurable⟩
  have : VAddInvariantMeasure (Fin d → ℤ) (Env d) m :=
    ⟨fun z s hs => (hm_stat z).measure_preimage hs.nullMeasurableSet⟩
  have : ErgodicVAdd (Fin d → ℤ) (Env d) m := ergodicVAdd_of_forall_preimage_eq hm_erg
  filter_upwards [ae_tendsto_boxAvg (isSlowWeight_modeWeight k σ) hFm hFi] with q hq
  have h0 : ∀ z : Fin d → ℤ, (z +ᵥ q) 0 = q z := fun z => congrArg q (zero_add z)
  rw [← tendsto_add_atTop_iff_nat 1] at hq
  have h1 : ∀ n : ℕ, boxAvg (modeWeight k σ)
      (fun q => F (q 0)) (n + 1) q = ∫ u, mode k σ (siteEmbed (cell (n + 1) u)) *
        F (q (siteInt (cell (n + 1) u))) ∂torusVolume d := by
    intro n
    rw [boxAvg, sum_box_eq_sum_site,
      integral_comp_cell fun x => mode k σ (siteEmbed x) * F (q (siteInt x))]
    simp only [modeWeight_siteInt, h0]
  simp only [h1] at hq
  have h2 : Tendsto (fun n : ℕ => (∑ i, 2 * π * |(k i : ℝ)|) * CF / ((n + 1 : ℕ) : ℝ)) atTop
      (𝓝 0) := (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
  have h3 : Tendsto (fun n : ℕ => (∫ u, mode k σ u * F (q (siteInt (cell (n + 1) u)))
      ∂torusVolume d) - ∫ u, mode k σ (siteEmbed (cell (n + 1) u)) *
        F (q (siteInt (cell (n + 1) u))) ∂torusVolume d) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) h2
    have i0 : Integrable (fun u => F (q (siteInt (cell (n + 1) u)))) (torusVolume d) :=
      integrable_comp_cell fun x => F (q (siteInt x))
    have i1 := integrable_mode_mul k σ i0
    have i2 : Integrable (fun u => mode k σ (siteEmbed (cell (n + 1) u)) *
        F (q (siteInt (cell (n + 1) u)))) (torusVolume d) :=
      integrable_comp_cell fun x => mode k σ (siteEmbed x) * F (q (siteInt x))
    rw [← integral_sub i1 i2, Real.norm_eq_abs]
    refine abs_integral_le_integral_abs.trans ?_
    have h4 := integral_mono (i1.sub i2).abs (integrable_const
      ((∑ i, 2 * π * |(k i : ℝ)|) * CF / ((n + 1 : ℕ) : ℝ))) fun u => by
        simp only [Pi.sub_apply]
        rw [← sub_mul, abs_mul, mul_div_right_comm]
        exact mul_le_mul (abs_mode_sub_mode_cell_le (N := n + 1) k σ u) (hCF _) (abs_nonneg _)
          (by positivity)
    simpa using h4
  simpa using h3.add hq

/-- For bounded functions, weak convergence to a constant follows from convergence on the modes. -/
theorem tendsto_of_modes {w : ℕ → Torus d → ℝ} {C E : ℝ} (hw : ∀ n, Measurable (w n))
    (hC : ∀ n u, |w n u| ≤ C) (hE : |E| ≤ C)
    (hmode : ∀ (k : Fin d → ℤ) (σ : Bool), Tendsto (fun n => ∫ u, mode k σ u * w n u
      ∂torusVolume d) atTop (𝓝 ((∫ u, mode k σ u ∂torusVolume d) * E)))
    {f : Torus d → ℝ} (hf : Integrable f (torusVolume d)) :
    Tendsto (fun n => ∫ u, f u * (w n u - E) ∂torusVolume d) atTop (𝓝 0) := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans hE
  have hwE : ∀ n u, |w n u - E| ≤ 2 * C := fun n u =>
    (abs_sub _ _).trans (by linarith [hC n u])
  have hint : ∀ {f : Torus d → ℝ}, Integrable f (torusVolume d) → ∀ n,
      Integrable (fun u => f u * (w n u - E)) (torusVolume d) := fun hf n =>
    hf.mul_bdd (c := 2 * C) ((hw n).sub measurable_const).aestronglyMeasurable
      (Eventually.of_forall (hwE n))
  -- stability under approximation in mean
  have hclose : ∀ {f f' : Torus d → ℝ}, Integrable f (torusVolume d) →
      Integrable f' (torusVolume d) → ∀ n, |∫ u, f u * (w n u - E) ∂torusVolume d| ≤
      |∫ u, f' u * (w n u - E) ∂torusVolume d| + 2 * C * ∫ u, |f u - f' u| ∂torusVolume d := by
    intro f f' hf hf' n
    have hd : Integrable (fun u => f u - f' u) (torusVolume d) := hf.sub hf'
    have h1 : ∫ u, f u * (w n u - E) ∂torusVolume d = (∫ u, f' u * (w n u - E) ∂torusVolume d) +
        ∫ u, (f u - f' u) * (w n u - E) ∂torusVolume d := by
      rw [← integral_add (hint hf' n) (hint hd n)]
      exact integral_congr_ae (Eventually.of_forall fun u => by ring)
    rw [h1]
    refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [← integral_const_mul]
    refine abs_integral_le_integral_abs.trans (integral_mono (hint hd n).abs
      (hd.abs.const_mul _) fun u => ?_)
    simp only
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (hwE n u) (abs_nonneg _)
  have happrox : ∀ {f : Torus d → ℝ}, Integrable f (torusVolume d) →
      (∀ e : ℝ, 0 < e → ∃ f', Integrable f' (torusVolume d) ∧
        ∫ u, |f u - f' u| ∂torusVolume d ≤ e ∧
        Tendsto (fun n => ∫ u, f' u * (w n u - E) ∂torusVolume d) atTop (𝓝 0)) →
      Tendsto (fun n => ∫ u, f u * (w n u - E) ∂torusVolume d) atTop (𝓝 0) := by
    intro f hf h
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨f', hf', hff', hlim⟩ := h (ε / (4 * (C + 1))) (by positivity)
    obtain ⟨n₀, hn₀⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (half_pos hε)
    refine ⟨n₀, fun n hn => ?_⟩
    have h1 := hn₀ n hn
    rw [Real.dist_eq, sub_zero] at h1 ⊢
    refine (hclose hf hf' n).trans_lt ?_
    have h2 := mul_le_mul_of_nonneg_left hff' (show 0 ≤ 2 * C by positivity)
    have h3 : 2 * C * (ε / (4 * (C + 1))) = ε / 2 * (C / (C + 1)) := by field_simp; ring
    have h4 : C / (C + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have h5 : ε / 2 * (C / (C + 1)) ≤ ε / 2 := mul_le_of_le_one_right (by positivity) h4
    linarith
  -- continuous functions
  have hcont : ∀ G : C(Torus d, ℝ),
      Tendsto (fun n => ∫ u, G u * (w n u - E) ∂torusVolume d) atTop (𝓝 0) := by
    refine mode_induction (fun k σ => ?_) (fun α β G G' h1 h2 => ?_) fun G h =>
      happrox (integrable_of_continuous G.continuous) fun e he => ?_
    · have h3 := (hmode k σ).sub_const ((∫ u, mode k σ u ∂torusVolume d) * E)
      rw [sub_self] at h3
      refine h3.congr fun n => ?_
      have i1 : Integrable (fun u => mode k σ u * w n u) (torusVolume d) :=
        integrable_mode_mul k σ (integrable_of_bdd (hw n) (hC n))
      have i2 : Integrable (fun u => mode k σ u * E) (torusVolume d) :=
        (integrable_of_continuous (mode k σ).continuous).mul_const E
      rw [← integral_mul_const, ← integral_sub i1 i2]
      exact integral_congr_ae (Eventually.of_forall fun u => by ring)
    · have h3 := (h1.const_mul α).add (h2.const_mul β)
      rw [mul_zero, mul_zero, add_zero] at h3
      refine h3.congr fun n => ?_
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add ((hint (integrable_of_continuous G.continuous) n).const_mul α)
          ((hint (integrable_of_continuous G'.continuous) n).const_mul β)]
      refine integral_congr_ae (Eventually.of_forall fun u => ?_)
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, smul_eq_mul]
      ring
    · obtain ⟨G', hG', hGG⟩ := h e he
      refine ⟨G', integrable_of_continuous G'.continuous, ?_, hG'⟩
      have h1 := integral_mono (μ := torusVolume d) (f := fun u => |G u - G' u|)
        (integrable_of_continuous (G.continuous.sub G'.continuous).abs) (integrable_const e) hGG
      simpa using h1
  refine happrox hf fun e he => ?_
  obtain ⟨G, hG, hGi⟩ := hf.exists_boundedContinuous_integral_sub_le he
  exact ⟨G, hGi, hG, hcont G.toContinuousMap⟩

end WantedExt.Biology.ZeroRangeChemotaxisWanted.Internal
