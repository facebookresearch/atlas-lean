/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrum
import Domains.Biology.PopulationGenetics.Diffusion.KimuraAsymptotics
import MathlibExt.MeasureTheory.Integral.IntervalIntegral.IntegralSwap
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real

/-!
# The non-equilibrium allele frequency spectrum

The mean pairing with the Poisson random field at a fixed time converges to the
stationary spectrum weighted by a conditioned fixation probability.
The proof uses duality for two independent diffusions to identify the finite-time
occupation density, then takes the small initial frequency limit by dominated convergence.

## Main result

`WantedExt.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrumWanted.tendsto_expectedField`

## Reference

I. Kaj and C. F. Mugal, *The non-equilibrium allele frequency spectrum in a Poisson
random field framework*, Theor. Popul. Biol. 111 (2016) 51–64, arXiv:1512.04925v1,
Section 3.1, Theorem 1, Eq. (8).
-/

open MeasureTheory Filter Topology Set ProbabilityTheory
open scoped NNReal ENNReal unitInterval

namespace WantedExt.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrumWanted

open Domains.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrum
open MathlibExt.Biology.PopulationGenetics.Diffusion

private def variance (x : ℝ) : ℝ := x * (1 - x)

private theorem continuous_variance : Continuous variance := by
  unfold variance
  fun_prop

private theorem dynkin_mean {γ x : ℝ} (ξ : WrightFisherStart γ x) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (t : ℝ≥0) :
    (∫ u in (0 : ℝ)..t, ∫ ω, generator γ f (ξ.X u.toNNReal ω) ∂ξ.μ) =
      (∫ ω, f (ξ.X t ω) ∂ξ.μ) - f x := by
  have hd := (contDiff_succ_iff_deriv (n := 1)).mp hf |>.2.2
  have hg : Continuous (generator γ f) := by
    have h₁ := hd.continuous_deriv le_rfl
    have h₂ := hd.continuous
    unfold generator
    fun_prop
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc 0 1))
  have hi : Integrable (fun p : ℝ × ξ.Ω => generator γ f (ξ.X p.1.toNNReal p.2))
      ((volume.restrict (Ioc 0 (t : ℝ))).prod ξ.μ) :=
    Integrable.of_bound (hg.measurable.comp ξ.measurable_uncurry).aestronglyMeasurable C
      (ae_of_all _ fun p => hC _ (ξ.mem_Icc _ _))
  have h₀ : (∫ ω, f (ξ.X 0 ω) ∂ξ.μ) = f x := by
    rw [integral_congr_ae (ξ.ae_initial.mono fun ω h => congrArg f h)]
    simp
  rw [← h₀, ← (ξ.isSolution.integral_generator hf t).2]
  simp only [intervalIntegral.integral_of_le t.coe_nonneg]
  exact integral_integral_swap hi

private noncomputable def primitive (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..x, f s

private theorem hasDerivAt_primitive {h : ℝ → ℝ} (hh : Continuous h) (s : ℝ) :
    HasDerivAt (primitive h) (h s) s :=
  intervalIntegral.integral_hasDerivAt_right (hh.intervalIntegrable _ _)
    hh.stronglyMeasurable.stronglyMeasurableAtFilter hh.continuousAt

private theorem contDiff_primitive {h : ℝ → ℝ} {n : ℕ} (hh : ContDiff ℝ n h) :
    ContDiff ℝ (n + 1) (primitive h) := by
  apply (contDiff_succ_iff_deriv (n := n)).mpr
  refine ⟨fun s => (hasDerivAt_primitive hh.continuous s).differentiableAt, by simp, ?_⟩
  convert hh using 1
  exact funext fun s => (hasDerivAt_primitive hh.continuous s).deriv

/-! ### Dynkin’s formula for the two independent processes -/

private noncomputable def pairMean {γ x z : ℝ} (ξ : WrightFisherStart γ x)
    (η : WrightFisherStart γ z) (g : ℝ × ℝ → ℝ) (r s : ℝ) : ℝ :=
  ∫ p, g (ξ.X r.toNNReal p.1, η.X s.toNNReal p.2) ∂ξ.μ.prod η.μ

private theorem pairMean_integrable {γ x z : ℝ} (ξ : WrightFisherStart γ x)
    (η : WrightFisherStart γ z) {g : ℝ × ℝ → ℝ} (hg : Continuous g) (r s : ℝ) :
    Integrable (fun p => g (ξ.X r.toNNReal p.1, η.X s.toNNReal p.2)) (ξ.μ.prod η.μ) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc 0 1))
  exact Integrable.of_bound (hg.measurable.comp
    (((ξ.measurable _).comp measurable_fst).prodMk
      ((η.measurable _).comp measurable_snd))).aestronglyMeasurable C
    (ae_of_all _ fun p => hC _ ⟨ξ.mem_Icc _ _, η.mem_Icc _ _⟩)

private theorem continuous_pairMean {γ x z : ℝ} (ξ : WrightFisherStart γ x)
    (η : WrightFisherStart γ z) {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    Continuous (Function.uncurry (pairMean ξ η g)) := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc 0 1))
  exact continuous_of_dominated
    (fun q => (pairMean_integrable ξ η hg q.1 q.2).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => hC _ ⟨ξ.mem_Icc _ _, η.mem_Icc _ _⟩)
    (integrable_const C)
    (ae_of_all _ fun p => hg.comp
      ((((ξ.continuous p.1).comp continuous_real_toNNReal).comp continuous_fst).prodMk
        (((η.continuous p.2).comp continuous_real_toNNReal).comp continuous_snd)))

private theorem bounded_pairMean {γ x z : ℝ} (ξ : WrightFisherStart γ x)
    (η : WrightFisherStart γ z) {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    ∃ C, ∀ r s, ‖pairMean ξ η g r s‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc (0 : ℝ) 1 ×ˢ Icc 0 1))
  exact ⟨C, fun r s => by
    simpa [pairMean] using (norm_integral_le_of_norm_le_const (μ := ξ.μ.prod η.μ)
      (f := fun p => g (ξ.X r.toNNReal p.1, η.X s.toNNReal p.2))
      (ae_of_all _ fun p => hC _ ⟨ξ.mem_Icc _ _, η.mem_Icc _ _⟩))⟩

private theorem pairMean_swap {γ x z : ℝ} (ξ : WrightFisherStart γ x)
    (η : WrightFisherStart γ z) (g : ℝ × ℝ → ℝ) (r s : ℝ) :
    pairMean ξ η g r s = pairMean η ξ (g ∘ Prod.swap) s r := by
  symm
  exact integral_prod_swap
    (fun p : ξ.Ω × η.Ω => g (ξ.X r.toNNReal p.1, η.X s.toNNReal p.2))

private noncomputable def shifted (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ := f (p.1 + p.2 - 1)

private theorem shifted_swap (f : ℝ → ℝ) : shifted f ∘ Prod.swap = shifted f := by
  funext p
  simp [shifted, add_comm]

private noncomputable def shiftedGenerator (γ : ℝ) (f : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  variance p.1 * (deriv (deriv f) (p.1 + p.2 - 1) / 2 + γ * deriv f (p.1 + p.2 - 1))

private theorem generator_shift {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (γ a b : ℝ) :
    generator γ (fun v => shifted f (v, b)) a = shiftedGenerator γ f (a, b) := by
  have h₁ := (contDiff_succ_iff_deriv (n := 1)).mp hf |>.2.2
  have hd : ∀ v, HasDerivAt (fun v => shifted f (v, b)) (deriv f (v + b - 1)) v := by
    intro v
    have h := ((hf.differentiable (by norm_num) (v + b - 1)).hasDerivAt).comp v
      (((hasDerivAt_id v).add_const b).sub_const 1)
    simpa [shifted, Function.comp_def] using h
  have hdd : HasDerivAt (fun v => deriv f (v + b - 1))
      (deriv (deriv f) (a + b - 1)) a := by
    have h := ((h₁.differentiable (by norm_num) (a + b - 1)).hasDerivAt).comp a
      (((hasDerivAt_id a).add_const b).sub_const 1)
    simpa [Function.comp_def] using h
  simp only [generator, shiftedGenerator, variance, funext (fun v => (hd v).deriv), hdd.deriv]
  ring

private theorem continuous_shiftedGenerator {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (γ : ℝ) :
    Continuous (shiftedGenerator γ f) := by
  have h₁ := (contDiff_succ_iff_deriv (n := 1)).mp hf |>.2.2
  have h₂ := h₁.continuous_deriv le_rfl
  have h₃ := h₁.continuous
  unfold shiftedGenerator variance
  fun_prop

private theorem continuous_param_mean {γ x : ℝ} (ξ : WrightFisherStart γ x)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    Continuous fun q : ℝ × ℝ => ∫ ω, g (ξ.X q.2.toNNReal ω, q.1) ∂ξ.μ := by
  apply continuous_iff_continuousAt.mpr
  intro q
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod (isCompact_Icc (a := q.1 - 1)
    (b := q.1 + 1))).exists_bound_of_continuousOn hg.continuousOn
  apply continuousAt_of_dominated (bound := fun _ => C)
  · exact Eventually.of_forall fun a => (hg.measurable.comp
      (((ξ.measurable a.2.toNNReal)).prodMk measurable_const)).aestronglyMeasurable
  · have h := continuous_fst.continuousAt.preimage_mem_nhds
      (Icc_mem_nhds (show q.1 - 1 < q.1 by linarith) (show q.1 < q.1 + 1 by linarith))
    filter_upwards [h] with a ha
    exact ae_of_all _ fun ω => hC _ ⟨ξ.mem_Icc _ ω, ha⟩
  · exact integrable_const C
  · exact ae_of_all _ fun ω => (hg.comp
      ((((ξ.continuous ω).comp continuous_real_toNNReal).comp continuous_snd).prodMk
        continuous_fst)).continuousAt

private theorem pairMean_increment {γ x z : ℝ} (ξ : WrightFisherStart γ x)
    (η : WrightFisherStart γ z) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    {r r' : ℝ} (hr : 0 ≤ r) (hr' : 0 ≤ r') (s : ℝ) :
    pairMean ξ η (shifted f) r' s - pairMean ξ η (shifted f) r s =
      ∫ u in r..r', pairMean ξ η (shiftedGenerator γ f) u s := by
  have hc : Continuous (shifted f) := by unfold shifted; fun_prop
  have hg := continuous_shiftedGenerator hf γ
  let ρ := η.μ.map (η.X s.toNNReal)
  have hρ : ρ (Icc (0 : ℝ) 1)ᶜ = 0 := by
    rw [Measure.map_apply (η.measurable _) measurableSet_Icc.compl]
    have : η.X s.toNNReal ⁻¹' (Icc (0 : ℝ) 1)ᶜ = ∅ :=
      Set.eq_empty_iff_forall_notMem.mpr fun w hw => hw (η.mem_Icc _ _)
    rw [this, measure_empty]
  let instFiniteρ : IsFiniteMeasure ρ := Measure.isFiniteMeasure_map _ _
  let G := fun b u : ℝ => ∫ ω, shiftedGenerator γ f (ξ.X u.toNNReal ω, b) ∂ξ.μ
  have hG : Continuous (Function.uncurry G) := continuous_param_mean ξ hg
  have hB (b : ℝ) : (∫ ω, shifted f (ξ.X r'.toNNReal ω, b) ∂ξ.μ) -
      (∫ ω, shifted f (ξ.X r.toNNReal ω, b) ∂ξ.μ) = ∫ u in r..r', G b u := by
    have hcs : ContDiff ℝ 2 (fun v => shifted f (v, b)) := by unfold shifted; fun_prop
    have h (v : ℝ) (hv : 0 ≤ v) :
        (∫ u in (0 : ℝ)..v, G b u) =
          (∫ ω, shifted f (ξ.X v.toNNReal ω, b) ∂ξ.μ) - shifted f (x, b) := by
      simpa only [Real.coe_toNNReal _ hv, generator_shift hf, G] using
        dynkin_mean ξ hcs v.toNNReal
    have hi : Continuous (G b) := hG.comp (continuous_const.prodMk continuous_id)
    have hAdd : (∫ u in (0 : ℝ)..r, G b u) + (∫ u in r..r', G b u) =
        ∫ u in (0 : ℝ)..r', G b u :=
      intervalIntegral.integral_add_adjacent_intervals
        (hi.intervalIntegrable _ _) (hi.intervalIntegrable _ _)
    linarith only [h r hr, h r' hr', hAdd]
  have hGat (u : ℝ) :
      (∫ b, G b u ∂ρ) = pairMean ξ η (shiftedGenerator γ f) u s := by
    have hi : Continuous (fun b : ℝ => G b u) :=
      hG.comp (continuous_id.prodMk (continuous_const (y := u)))
    rw [show ρ = η.μ.map (η.X s.toNNReal) from rfl,
      integral_map (η.measurable _).aemeasurable hi.aestronglyMeasurable, pairMean,
      integral_prod_symm _ (pairMean_integrable ξ η hg u s)]
  calc
    _ = ∫ w, (∫ ω, shifted f (ξ.X r'.toNNReal ω, η.X s.toNNReal w) ∂ξ.μ) -
          (∫ ω, shifted f (ξ.X r.toNNReal ω, η.X s.toNNReal w) ∂ξ.μ) ∂η.μ := by
      have h₁ : Integrable (fun w => ∫ ω,
          shifted f (ξ.X r'.toNNReal ω, η.X s.toNNReal w) ∂ξ.μ) η.μ :=
        (pairMean_integrable ξ η hc r' s).integral_prod_right
      have h₂ : Integrable (fun w => ∫ ω,
          shifted f (ξ.X r.toNNReal ω, η.X s.toNNReal w) ∂ξ.μ) η.μ :=
        (pairMean_integrable ξ η hc r s).integral_prod_right
      rw [pairMean, pairMean, integral_prod_symm _ (pairMean_integrable ξ η hc r' s),
        integral_prod_symm _ (pairMean_integrable ξ η hc r s), integral_sub h₁ h₂]
    _ = ∫ w, (∫ u in r..r', G (η.X s.toNNReal w) u) ∂η.μ :=
      integral_congr_ae (ae_of_all _ fun _ => hB _)
    _ = ∫ b, (∫ u in r..r', G b u) ∂ρ := by
      have hi : StronglyMeasurable (fun b => ∫ u in r..r', G b u) := by
        unfold intervalIntegral
        exact ((hG.stronglyMeasurable.integral_prod_right
          (ν := volume.restrict (Ioc r r'))).sub
            (hG.stronglyMeasurable.integral_prod_right
              (ν := volume.restrict (Ioc r' r))))
      exact (integral_map (η.measurable _).aemeasurable hi.aestronglyMeasurable).symm
    _ = _ := by
      rw [integral_intervalIntegral_swap_of_continuous isCompact_Icc hρ hG]
      exact intervalIntegral.integral_congr fun u _ => hGat u

private theorem continuous_average {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    {C : ℝ} (hC : ∀ p, ‖g p‖ ≤ C) {p : ℝ → ℝ → ℝ × ℝ}
    (hp : ∀ v, Continuous (p v)) (hm : ∀ r, Measurable (fun v => p v r)) :
    Continuous fun r => ∫ v in (0 : ℝ)..1, g (p v r) := by
  rw [show (fun r => ∫ v in (0 : ℝ)..1, g (p v r)) =
    fun r => ∫ v in Ioc (0 : ℝ) 1, g (p v r) from
      funext fun _ => intervalIntegral.integral_of_le zero_le_one]
  exact continuous_of_dominated
    (fun r => (hg.measurable.comp (hm r)).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => hC _) (integrable_const C)
    (ae_of_all _ fun v => hg.comp (hp v))

private theorem integral_rescale (g : ℝ → ℝ) (a b : ℝ) :
    (∫ u in a..b, g u) = (b - a) * ∫ v in (0 : ℝ)..1, g (a + v * (b - a)) := by
  rcases eq_or_ne b a with rfl | h
  · simp
  · have hs := intervalIntegral.integral_comp_mul_add g (sub_ne_zero.mpr h) a
      (a := (0 : ℝ)) (b := 1)
    simp only [mul_zero, zero_add, mul_one, sub_add_cancel, smul_eq_mul] at hs
    have he (v : ℝ) : (b - a) * v + a = a + v * (b - a) := by ring
    simp_rw [he] at hs
    rw [hs, mul_inv_cancel_left₀ (sub_ne_zero.mpr h)]


private theorem pairMean_diagonal {γ x z : ℝ} (ξ : WrightFisherStart γ x)
    (η : WrightFisherStart γ z) {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (t : ℝ≥0) :
    pairMean ξ η (shifted f) t 0 - pairMean ξ η (shifted f) 0 t =
      ∫ u in (0 : ℝ)..t, pairMean ξ η (shiftedGenerator γ f) u (t - u) -
        pairMean η ξ (shiftedGenerator γ f) (t - u) u := by
  have hc : Continuous (shifted f) := by unfold shifted; fun_prop
  have hg := continuous_shiftedGenerator hf γ
  let B := fun u : ℝ => pairMean ξ η (shifted f) u (t - u)
  let D := fun u : ℝ => pairMean ξ η (shiftedGenerator γ f) u (t - u) -
    pairMean η ξ (shiftedGenerator γ f) (t - u) u
  have hB : Continuous B := (continuous_pairMean ξ η hc).comp
    (continuous_id.prodMk (continuous_const.sub continuous_id))
  have hD : Continuous D := ((continuous_pairMean ξ η hg).comp
    (continuous_id.prodMk (continuous_const.sub continuous_id))).sub
    ((continuous_pairMean η ξ hg).comp
      ((continuous_const.sub continuous_id).prodMk continuous_id))
  have hd (a : ℝ) (ha : a ∈ Ioo (0 : ℝ) t) : HasDerivAt B (D a) a := by
    let A := fun b : ℝ => ∫ v in (0 : ℝ)..1,
      pairMean ξ η (shiftedGenerator γ f) (a + v * (b - a)) (t - b)
    let C := fun b : ℝ => ∫ v in (0 : ℝ)..1,
      pairMean η ξ (shiftedGenerator γ f) (t - a + v * ((t - b) - (t - a))) a
    obtain ⟨C₁, h₁⟩ := bounded_pairMean ξ η hg
    obtain ⟨C₂, h₂⟩ := bounded_pairMean η ξ hg
    have hA : Continuous A := continuous_average (continuous_pairMean ξ η hg)
      (fun p => h₁ p.1 p.2) (p := fun v b => (a + v * (b - a), t - b))
      (by intro v; fun_prop) (by intro r; fun_prop)
    have hC : Continuous C := continuous_average (continuous_pairMean η ξ hg)
      (fun p => h₂ p.1 p.2) (p := fun v b => (t - a + v * ((t - b) - (t - a)), a))
      (by intro v; fun_prop) (by intro r; fun_prop)
    apply hasDerivAt_iff_tendsto_slope.mpr
    have hlim := (hA.sub hC).continuousAt.tendsto (x := a)
    have hval : A a - C a = D a := by simp [A, C, D]
    change Tendsto (fun b => A b - C b) (𝓝 a) (𝓝 (A a - C a)) at hlim
    rw [hval] at hlim
    refine (hlim.mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_Ioo.mem_nhds ha), self_mem_nhdsWithin]
      with b hb hne
    have hfirst := pairMean_increment ξ η hf ha.1.le hb.1.le (t - b)
    have hsecond := pairMean_increment η ξ hf (sub_nonneg.mpr ha.2.le)
      (sub_nonneg.mpr hb.2.le) a
    have hsec : pairMean ξ η (shifted f) a (t - b) - pairMean ξ η (shifted f) a (t - a) =
        ∫ u in (t - a)..(t - b), pairMean η ξ (shiftedGenerator γ f) u a := by
      simpa only [pairMean_swap η ξ (shifted f), shifted_swap] using hsecond
    rw [integral_rescale _ a b] at hfirst
    rw [integral_rescale _ (t - a) (t - b)] at hsec
    have hne' : b - a ≠ 0 := sub_ne_zero.mpr hne
    rw [slope_def_module, smul_eq_mul]
    change A b - C b = (b - a)⁻¹ * (B b - B a)
    have hsum : B b - B a = (b - a) * (A b - C b) := by
      change _ = (b - a) * A b at hfirst
      change _ = ((t - b) - (t - a)) * C b at hsec
      calc
        B b - B a =
            (pairMean ξ η (shifted f) b (t - b) - pairMean ξ η (shifted f) a (t - b)) +
              (pairMean ξ η (shifted f) a (t - b) - pairMean ξ η (shifted f) a (t - a)) := by
          dsimp [B]
          ring
        _ = _ := by rw [hfirst, hsec]; ring
    rw [hsum, inv_mul_cancel_left₀ hne']
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le t.coe_nonneg
    hB.continuousOn hd (hD.intervalIntegrable _ _)
  simpa [B, D] using h.symm

/-! ### Duality from the generator identity across the diagonal -/

private noncomputable def hinge (γ s : ℝ) : ℝ :=
  kimuraFixation γ (max s 0)

private theorem continuous_hinge (γ : ℝ) : Continuous (hinge γ) :=
  (continuous_kimuraFixation γ).comp (continuous_id.max continuous_const)

private theorem kimura_deriv_add (γ s : ℝ) :
    kimuraSlope γ * Real.exp (-2 * γ * s) + 2 * γ * kimuraFixation γ s = kimuraSlope γ := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp
  · rw [kimuraSlope_eq_of_ne_zero γ h, kimuraFixation_eq_of_ne_zero γ s h]
    ring

private theorem hinge_add_primitive (γ s : ℝ) :
    hinge γ s + 2 * γ * primitive (hinge γ) s = kimuraSlope γ * max s 0 := by
  rcases le_total 0 s with hs | hs
  · have hp : primitive (hinge γ) s = primitive (kimuraFixation γ) s := by
      refine intervalIntegral.integral_congr fun v hv => ?_
      rw [uIcc_of_le hs] at hv
      simp [hinge, max_eq_left hv.1]
    rw [hp, hinge, max_eq_left hs]
    let F := fun v => kimuraFixation γ v + 2 * γ * primitive (kimuraFixation γ) v -
      kimuraSlope γ * v
    have hd (v : ℝ) : HasDerivAt F 0 v := by
      have hd := ((hasDerivAt_kimuraFixation γ v).add
        ((hasDerivAt_primitive (continuous_kimuraFixation γ) v).const_mul (2 * γ))).sub
        ((hasDerivAt_id v).const_mul (kimuraSlope γ))
      convert hd using 1
      · rfl
      · rw [mul_one, kimura_deriv_add, sub_self]
    have h := eq_left_of_hasDerivAt_zero
      (continuous_iff_continuousAt.mpr fun v => (hd v).continuousAt).continuousOn
      (fun v _ => hd v) s ⟨hs, le_rfl⟩
    simpa [F, primitive, sub_eq_zero] using h
  · have hp : primitive (hinge γ) s = 0 := by
      calc
        _ = ∫ v in (0 : ℝ)..s, (0 : ℝ) := by
          refine intervalIntegral.integral_congr fun v hv => ?_
          rw [uIcc_of_ge hs] at hv
          simp [hinge, max_eq_right hv.2]
        _ = 0 := intervalIntegral.integral_zero
    simp [hp, hinge, max_eq_right hs]

private noncomputable def secondDifference (e : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  (f s - 2 * f (s - e) + f (s - e - e)) / e ^ 2

private theorem hasDerivAt_secondDifference {f f' : ℝ → ℝ}
    (hf : ∀ s, HasDerivAt f (f' s) s) (e s : ℝ) :
    HasDerivAt (secondDifference e f) (secondDifference e f' s) s := by
  have h₁ := (hf (s - e)).comp s ((hasDerivAt_id s).sub_const e)
  have h₂ := (hf (s - e - e)).comp s (((hasDerivAt_id s).sub_const e).sub_const e)
  convert (((hf s).sub (h₁.const_mul 2)).add h₂).div_const (e ^ 2) using 1
  · funext v
    rfl
  · simp [secondDifference]

-- Taking two finite differences of the second primitive averages the hinge twice.
private noncomputable def smoothHinge (γ e : ℝ) : ℝ → ℝ :=
  secondDifference e (primitive (primitive (hinge γ)))

private theorem contDiff_smoothHinge (γ e : ℝ) : ContDiff ℝ 2 (smoothHinge γ e) := by
  let Q := primitive (primitive (hinge γ))
  have h : ContDiff ℝ 2 Q :=
    contDiff_primitive (contDiff_primitive (contDiff_zero.mpr (continuous_hinge γ)))
  change ContDiff ℝ 2 (fun s => (Q s - 2 * Q (s - e) + Q (s - e - e)) / e ^ 2)
  fun_prop

private theorem smoothHinge_operator (γ e s : ℝ) :
    deriv (deriv (smoothHinge γ e)) s / 2 + γ * deriv (smoothHinge γ e) s =
      kimuraSlope γ / 2 * secondDifference e (fun v => max v 0) s := by
  have h₁ := contDiff_primitive (contDiff_zero.mpr (continuous_hinge γ))
  have hd := funext fun v => (hasDerivAt_secondDifference
    (hasDerivAt_primitive h₁.continuous) e v).deriv
  rw [smoothHinge, hd, (hasDerivAt_secondDifference
    (hasDerivAt_primitive (continuous_hinge γ)) e s).deriv]
  have h := congrArg (fun f => secondDifference e f s) (funext (hinge_add_primitive γ))
  simp only [secondDifference] at h ⊢
  linear_combination h / 2

private theorem smoothHinge_eq_value (γ : ℝ) {e : ℝ} (he : 0 < e) (s : ℝ) :
    ∃ b ∈ Icc (s - e - e) s, smoothHinge γ e s = hinge γ b := by
  let P := primitive (hinge γ)
  let Q := primitive P
  have hP := hasDerivAt_primitive (continuous_hinge γ)
  have hQ := hasDerivAt_primitive (continuous_iff_continuousAt.mpr
    fun v => (hP v).continuousAt)
  have hd (v : ℝ) : HasDerivAt (fun v => Q v - Q (v - e)) (P v - P (v - e)) v := by
    convert (hQ v).sub ((hQ (v - e)).comp v ((hasDerivAt_id v).sub_const e)) using 1
    · rfl
    · simp [P]
  obtain ⟨a, ha, heq₁⟩ := exists_hasDerivAt_eq_slope (fun v => Q v - Q (v - e))
    (fun v => P v - P (v - e)) (sub_lt_self s he)
    (continuous_iff_continuousAt.mpr fun v => (hd v).continuousAt).continuousOn
    (fun v _ => hd v)
  obtain ⟨b, hb, heq₂⟩ := exists_hasDerivAt_eq_slope P (hinge γ) (sub_lt_self a he)
    (continuous_iff_continuousAt.mpr fun v => (hP v).continuousAt).continuousOn
    (fun v _ => hP v)
  refine ⟨b, ⟨by linarith [ha.1, hb.1], hb.2.le.trans ha.2.le⟩, ?_⟩
  have hsub (v : ℝ) : v - (v - e) = e := by ring
  rw [hsub] at heq₁ heq₂
  change (Q s - 2 * Q (s - e) + Q (s - e - e)) / e ^ 2 = hinge γ b
  rw [heq₂, heq₁]
  field_simp [he.ne']
  ring

private theorem secondDifference_posPart_of_nonpos (e s : ℝ) (he : 0 ≤ e) (hs : s ≤ 0) :
    secondDifference e (fun v => max v 0) s = 0 := by
  simp [secondDifference, max_eq_right hs, max_eq_right (show s - e ≤ 0 by linarith),
    max_eq_right (show s - e - e ≤ 0 by linarith)]

private theorem secondDifference_posPart_of_large {e s : ℝ} (he : 0 ≤ e) (hs : 2 * e ≤ s) :
    secondDifference e (fun v => max v 0) s = 0 := by
  simp [secondDifference, max_eq_left (show 0 ≤ s by linarith),
    max_eq_left (show 0 ≤ s - e by linarith), max_eq_left (show 0 ≤ s - e - e by linarith),
    show s - 2 * (s - e) + (s - e - e) = 0 by ring]

private theorem abs_mul_secondDifference_posPart {e : ℝ} (he : 0 < e) (s : ℝ) :
    |s * secondDifference e (fun v => max v 0) s| ≤ 2 := by
  by_cases h₀ : s ≤ 0
  · simp [secondDifference_posPart_of_nonpos e s he.le h₀]
  by_cases h₁ : 2 * e ≤ s
  · simp [secondDifference_posPart_of_large he.le h₁]
  have hn : 0 ≤ s := le_of_not_ge h₀
  have hs : s ≤ 2 * e := le_of_not_ge h₁
  have h₃ : max (s - e - e) 0 = 0 := max_eq_right (by linarith)
  have h₄ : |s - 2 * max (s - e) 0| ≤ e := by
    rcases le_total s e with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), mul_zero, sub_zero, abs_of_nonneg hn]
      exact h
    · rw [max_eq_left (sub_nonneg.mpr h), abs_le]
      constructor <;> linarith
  rw [secondDifference, max_eq_left hn, h₃, add_zero, abs_mul, abs_of_nonneg hn, abs_div,
    abs_of_nonneg (sq_nonneg e), ← mul_div_assoc]
  exact (div_le_iff₀ (sq_pos_of_pos he)).mpr
    (by nlinarith [mul_le_mul hs h₄ (abs_nonneg _) (by positivity : 0 ≤ 2 * e)])

private noncomputable def smoothingWidth (n : ℕ) : ℝ := 1 / (n + 1)

private theorem smoothingWidth_pos (n : ℕ) : 0 < smoothingWidth n := by
  unfold smoothingWidth
  positivity

private theorem tendsto_smoothingWidth : Tendsto smoothingWidth atTop (𝓝 0) :=
  tendsto_one_div_add_atTop_nhds_zero_nat

private theorem tendsto_smoothHinge (γ s : ℝ) :
    Tendsto (fun n => smoothHinge γ (smoothingWidth n) s) atTop (𝓝 (hinge γ s)) := by
  choose b hb he using fun n => smoothHinge_eq_value γ (smoothingWidth_pos n) s
  have hlower : Tendsto (fun n => s - smoothingWidth n - smoothingWidth n) atTop (𝓝 s) := by
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x := s)).sub tendsto_smoothingWidth).sub tendsto_smoothingWidth
  have ht : Tendsto b atTop (𝓝 s) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le hlower tendsto_const_nhds
      (fun n => (hb n).1) (fun n => (hb n).2)
  exact ((continuous_hinge γ).continuousAt.tendsto.comp ht).congr fun n => (he n).symm


private theorem pairMean_initial {γ x z : ℝ} (ξ : WrightFisherStart γ x)
    (η : WrightFisherStart γ z) {f : ℝ → ℝ} (hf : Continuous f) (r : ℝ) :
    pairMean ξ η (shifted f) r 0 = ∫ ω, f (ξ.X r.toNNReal ω + z - 1) ∂ξ.μ := by
  have hc : Continuous (shifted f) := by unfold shifted; fun_prop
  rw [pairMean, integral_prod _ (pairMean_integrable ξ η hc r 0)]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [Real.toNNReal_zero, shifted]
  rw [integral_congr_ae (η.ae_initial.mono fun w hw =>
    congrArg (fun v => f (ξ.X r.toNNReal ω + v - 1)) hw)]
  simp

private theorem hinge_duality {γ x z : ℝ} (ξ : WrightFisherStart γ x)
    (η : WrightFisherStart γ z) (t : ℝ≥0) :
    (∫ ω, hinge γ (ξ.X t ω + z - 1) ∂ξ.μ) =
      ∫ w, hinge γ (x + η.X t w - 1) ∂η.μ := by
  let f := fun n => smoothHinge γ (smoothingWidth n)
  let D := fun n => shiftedGenerator γ (f n) - shiftedGenerator γ (f n) ∘ Prod.swap
  have hf n : ContDiff ℝ 2 (f n) := contDiff_smoothHinge γ _
  have hD n : Continuous (D n) := (continuous_shiftedGenerator (hf n) γ).sub
    ((continuous_shiftedGenerator (hf n) γ).comp continuous_swap)
  -- The difference of the two variances supplies the factor that vanishes on the diagonal.
  have hform n (p : ℝ × ℝ) :
      D n p = (p.2 - p.1) * (p.1 + p.2 - 1) * (kimuraSlope γ / 2) *
        secondDifference (smoothingWidth n) (fun v => max v 0) (p.1 + p.2 - 1) := by
    simp only [D, Pi.sub_apply, Function.comp_apply, shiftedGenerator, Prod.swap, f,
      smoothHinge_operator]
    rw [add_comm p.2 p.1]
    unfold variance
    ring
  have hboundD n (p : ℝ × ℝ) (hp : p ∈ Icc 0 1 ×ˢ Icc 0 1) :
      ‖D n p‖ ≤ kimuraSlope γ := by
    have hp' : |p.2 - p.1| ≤ 1 := abs_le.mpr
      ⟨by linarith [hp.1.2, hp.2.1], by linarith [hp.1.1, hp.2.2]⟩
    have hh := abs_mul_secondDifference_posPart (smoothingWidth_pos n) (p.1 + p.2 - 1)
    have he : D n p = (kimuraSlope γ / 2) * (p.2 - p.1) *
        ((p.1 + p.2 - 1) * secondDifference (smoothingWidth n)
          (fun v => max v 0) (p.1 + p.2 - 1)) := by
      rw [hform]
      ring
    have hq : 0 ≤ kimuraSlope γ / 2 := div_nonneg (kimuraSlope_pos γ).le (by norm_num)
    rw [Real.norm_eq_abs, he, abs_mul, abs_mul, abs_of_nonneg hq]
    calc
      _ ≤ (kimuraSlope γ / 2) * 1 * 2 := by gcongr
      _ = _ := by ring
  have hlimD (p : ℝ × ℝ) : Tendsto (fun n => D n p) atTop (𝓝 0) := by
    apply tendsto_const_nhds.congr'
    rcases lt_trichotomy (p.1 + p.2 - 1) 0 with h | h | h
    · exact Eventually.of_forall fun n => by
        change 0 = D n p
        rw [hform, secondDifference_posPart_of_nonpos _ _ (smoothingWidth_pos n).le h.le,
          mul_zero]
    · exact Eventually.of_forall fun n => by
        change 0 = D n p
        simp [hform, h]
    · filter_upwards [tendsto_smoothingWidth.eventually_lt_const (half_pos h)] with n hn
      rw [hform, secondDifference_posPart_of_large (smoothingWidth_pos n).le (by linarith),
        mul_zero]
  let P := fun u (p : ξ.Ω × η.Ω) =>
    (ξ.X (Real.toNNReal u) p.1, η.X (Real.toNNReal ((t : ℝ) - u)) p.2)
  have hP : Measurable (Function.uncurry P) :=
    (ξ.measurable_uncurry.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).prodMk
      ((η.measurable_uncurry_sub t).comp
        (measurable_fst.prodMk (measurable_snd.comp measurable_snd)))
  have hmem u p : P u p ∈ Icc (0 : ℝ) 1 ×ˢ Icc 0 1 :=
    ⟨ξ.mem_Icc _ _, η.mem_Icc _ _⟩
  have hI n (u : ℝ) :
      (∫ p, D n (P u p) ∂ξ.μ.prod η.μ) =
        pairMean ξ η (shiftedGenerator γ (f n)) u (t - u) -
          pairMean η ξ (shiftedGenerator γ (f n)) (t - u) u := by
    rw [pairMean_swap η ξ, pairMean, pairMean]
    exact integral_sub (pairMean_integrable ξ η (continuous_shiftedGenerator (hf n) γ) _ _)
      (pairMean_integrable ξ η ((continuous_shiftedGenerator (hf n) γ).comp
        continuous_swap) _ _)
  have herror : Tendsto (fun n => ∫ u in (0 : ℝ)..t,
      ∫ p, D n (P u p) ∂ξ.μ.prod η.μ) atTop (𝓝 0) := by
    simp only [intervalIntegral.integral_of_le t.coe_nonneg]
    have hi n : Integrable (fun q => D n (Function.uncurry P q))
        ((volume.restrict (Ioc (0 : ℝ) t)).prod (ξ.μ.prod η.μ)) :=
      Integrable.of_bound ((hD n).measurable.comp hP).aestronglyMeasurable (kimuraSlope γ)
        (ae_of_all _ fun q => hboundD n _ (hmem q.1 q.2))
    have h := tendsto_integral_of_dominated_convergence (f := fun _ => 0)
      (fun _ => kimuraSlope γ) (fun n => (hi n).aestronglyMeasurable) (integrable_const _)
      (fun n => ae_of_all _ fun q => hboundD n _ (hmem q.1 q.2))
      (ae_of_all _ fun q => hlimD (P q.1 q.2))
    rw [integral_zero] at h
    refine h.congr fun n => ?_
    simpa only [Function.uncurry_apply_pair] using integral_prod _ (hi n)
  have hfun (p : ℝ × ℝ) (hp : p ∈ Icc 0 1 ×ˢ Icc 0 1) : p.1 + p.2 - 1 ∈ Icc (-1) 1 := by
    exact ⟨by linarith [hp.1.1, hp.2.1], by linarith [hp.1.2, hp.2.2]⟩
  have hconv r s : Tendsto (fun n => pairMean ξ η (shifted (f n)) r s) atTop
      (𝓝 (pairMean ξ η (shifted (hinge γ)) r s)) := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-3 : ℝ)) (b := 1)).exists_bound_of_continuousOn
      (continuous_hinge γ).continuousOn
    refine tendsto_integral_of_dominated_convergence (fun _ => C)
      (fun n => (pairMean_integrable ξ η (by unfold shifted; fun_prop) r s).aestronglyMeasurable)
      (integrable_const C) (fun n => ae_of_all _ fun p => ?_)
      (ae_of_all _ fun p => tendsto_smoothHinge γ _)
    have h := hfun (ξ.X r.toNNReal p.1, η.X s.toNNReal p.2)
      ⟨ξ.mem_Icc r.toNNReal p.1, η.mem_Icc s.toNNReal p.2⟩
    obtain ⟨b, hb, hb'⟩ := smoothHinge_eq_value γ (smoothingWidth_pos n)
      (ξ.X r.toNNReal p.1 + η.X s.toNNReal p.2 - 1)
    have he : smoothingWidth n ≤ 1 := by
      unfold smoothingWidth
      exact (div_le_iff₀ (by positivity)).mpr (by simp)
    change ‖smoothHinge γ (smoothingWidth n) (ξ.X r.toNNReal p.1 + η.X s.toNNReal p.2 - 1)‖ ≤ C
    rw [hb']
    exact hC b ⟨by linarith [h.1, hb.1], hb.2.trans h.2⟩
  have heq := tendsto_nhds_unique ((hconv t 0).sub (hconv 0 t))
    (herror.congr fun n => by
      rw [pairMean_diagonal ξ η (hf n) t]
      exact intervalIntegral.integral_congr fun u _ => hI n u)
  have h := sub_eq_zero.mp heq
  rw [pairMean_swap ξ η (shifted (hinge γ)) 0 t, shifted_swap,
    pairMean_initial ξ η (continuous_hinge γ), pairMean_initial η ξ (continuous_hinge γ),
    Real.toNNReal_coe] at h
  simpa [add_comm] using h

/-! ### The weighted occupation measure -/

private theorem kimura_add (γ a b : ℝ) :
    kimuraFixation γ (a + b) =
      kimuraFixation γ a + Real.exp (-2 * γ * a) * kimuraFixation γ b := by
  rcases eq_or_ne γ 0 with rfl | h
  · simp [kimuraFixation_neutral]
  · simp only [kimuraFixation_eq_of_ne_zero γ _ h]
    rw [show -2 * γ * (a + b) = -2 * γ * a + -2 * γ * b by ring, Real.exp_add]
    ring

private theorem hinge_eq_max (γ s : ℝ) : hinge γ s = max (kimuraFixation γ s) 0 := by
  rw [hinge, (strictMono_kimuraFixation γ).monotone.map_max, kimuraFixation_zero_right]

private theorem integrable_state {γ x : ℝ} (ξ : WrightFisherStart γ x) {g : ℝ → ℝ}
    (hg : Continuous g) (t : ℝ≥0) : Integrable (fun w => g (ξ.X t w)) ξ.μ := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn (s := Icc 0 1))
  exact Integrable.of_bound (hg.measurable.comp (ξ.measurable t)).aestronglyMeasurable C
    (ae_of_all _ fun w => hC _ (ξ.mem_Icc _ w))

private noncomputable def occupationDensity {γ x : ℝ} (ξ : WrightFisherStart γ x)
    (t : ℝ≥0) (y : ℝ) : ℝ :=
  (∫ w, hinge γ (ξ.X t w - y) ∂ξ.μ) - hinge γ (x - y)

private theorem continuous_hinge_mean {γ x : ℝ} (ξ : WrightFisherStart γ x) (t : ℝ≥0) :
    Continuous fun y => ∫ w, hinge γ (ξ.X t w - y) ∂ξ.μ := by
  have h : Continuous (fun p : ℝ × ℝ => hinge γ (p.1 - p.2)) :=
    (continuous_hinge γ).comp (continuous_fst.sub continuous_snd)
  have hm : Continuous (fun y : ℝ => ∫ w, hinge γ (ξ.X (t : ℝ).toNNReal w - y) ∂ξ.μ) :=
    (continuous_param_mean ξ h).comp
      (continuous_id.prodMk (continuous_const (y := (t : ℝ))))
  simpa only [Real.toNNReal_coe] using hm

private theorem continuous_occupationDensity {γ x : ℝ} (ξ : WrightFisherStart γ x) (t : ℝ≥0) :
    Continuous (occupationDensity ξ t) := by
  have hh : Continuous (fun y => hinge γ (x - y)) :=
    (continuous_hinge γ).comp (continuous_const.sub continuous_id)
  exact (continuous_hinge_mean ξ t).sub hh

private theorem occupationDensity_nonneg {γ x : ℝ} (ξ : WrightFisherStart γ x)
    (t : ℝ≥0) (y : ℝ) : 0 ≤ occupationDensity ξ t y := by
  have hh : Continuous fun z => hinge γ (z - y) :=
    (continuous_hinge γ).comp (continuous_id.sub continuous_const)
  have hq : Continuous fun z => kimuraFixation γ (z - y) :=
    (continuous_kimuraFixation γ).comp (continuous_id.sub continuous_const)
  have hd : (∫ w, kimuraFixation γ (ξ.X t w - y) ∂ξ.μ) = kimuraFixation γ (x - y) := by
    simp only [sub_eq_neg_add, kimura_add]
    rw [integral_add (integrable_const _) ((integrable_state ξ
      (continuous_kimuraFixation γ) t).const_mul _), integral_const, smul_eq_mul,
      probReal_univ, one_mul, integral_const_mul, ξ.integral_kimuraFixation t]
  rw [occupationDensity, sub_nonneg, hinge_eq_max]
  apply max_le
  · rw [← hd]
    exact integral_mono (integrable_state ξ hq t) (integrable_state ξ hh t)
      (fun w => (le_max_left _ _).trans_eq (hinge_eq_max γ _).symm)
  · exact integral_nonneg fun w => (le_max_right _ _).trans_eq (hinge_eq_max γ _).symm

private noncomputable def potential (γ : ℝ) (g : ℝ → ℝ) (s : ℝ) : ℝ :=
  kimuraFixation γ s * primitive g s + Real.exp (-2 * γ * s) *
    primitive (fun y => kimuraFixation γ (-y) * g y) s

private theorem potential_properties (γ : ℝ) {g : ℝ → ℝ} (hg : Continuous g) :
    ContDiff ℝ 2 (potential γ g) ∧
      ∀ s, generator γ (potential γ g) s = kimuraSlope γ / 2 * (variance s * g s) := by
  let E := fun s : ℝ => Real.exp (-2 * γ * s)
  let h := fun y => kimuraFixation γ (-y) * g y
  let A := primitive g
  let B := primitive h
  let D := fun s => E s * (kimuraSlope γ * A s - 2 * γ * B s)
  have hh : Continuous h :=
    ((continuous_kimuraFixation γ).comp continuous_neg).mul hg
  have hA := hasDerivAt_primitive hg
  have hB := hasDerivAt_primitive hh
  have hE (s : ℝ) : HasDerivAt E (E s * (-2 * γ)) s := hasDerivAt_exp_mul (-2 * γ) s
  have hD (s : ℝ) : HasDerivAt (potential γ g) (D s) s := by
    have hz : kimuraFixation γ s + E s * kimuraFixation γ (-s) = 0 := by
      rw [← kimura_add γ s (-s)]
      simp
    convert ((hasDerivAt_kimuraFixation γ s).mul (hA s)).add ((hE s).mul (hB s)) using 1
    · rfl
    simp only [D, h]
    dsimp [A, B, E] at hz ⊢
    linear_combination -g s * hz
  have hDD (s : ℝ) : HasDerivAt D (-2 * γ * D s + kimuraSlope γ * g s) s := by
    have he : E s * Real.exp (-2 * γ * (-s)) = 1 := by
      dsimp [E]
      rw [← Real.exp_add]
      rw [show -2 * γ * s + -2 * γ * -s = 0 by ring, Real.exp_zero]
    have hk := kimura_deriv_add γ (-s)
    convert (hE s).mul (((hA s).const_mul (kimuraSlope γ)).sub
      ((hB s).const_mul (2 * γ))) using 1
    simp only [D, h, Pi.sub_apply, A, B]
    linear_combination E s * g s * hk - kimuraSlope γ * g s * he
  have hd : deriv (potential γ g) = D := funext fun s => (hD s).deriv
  constructor
  · apply (contDiff_succ_iff_deriv (n := 1)).mpr
    refine ⟨fun s => (hD s).differentiableAt, by simp, ?_⟩
    rw [hd]
    apply (contDiff_succ_iff_deriv (n := 0)).mpr
    refine ⟨fun s => (hDD s).differentiableAt, by simp, contDiff_zero.mpr ?_⟩
    rw [funext fun s => (hDD s).deriv]
    have hDc := continuous_iff_continuousAt.mpr fun s => (hDD s).continuousAt
    fun_prop
  · intro s
    rw [generator, hd, (hDD s).deriv, variance]
    ring

private theorem potential_eq_integral (γ : ℝ) {g : ℝ → ℝ} (hg : Continuous g)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    potential γ g s = ∫ y in Icc (0 : ℝ) 1, hinge γ (s - y) * g y := by
  have hq : Continuous fun y => kimuraFixation γ (-y) * g y :=
    ((continuous_kimuraFixation γ).comp continuous_neg).mul hg
  have hh : Continuous fun y => hinge γ (s - y) * g y :=
    ((continuous_hinge γ).comp (continuous_const.sub continuous_id)).mul hg
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hh.intervalIntegrable (μ := volume) 0 s) (hh.intervalIntegrable (μ := volume) s 1)
  have hzero : (∫ y in s..(1 : ℝ), hinge γ (s - y) * g y) = 0 := by
    rw [← intervalIntegral.integral_zero]
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [uIcc_of_le hs.2] at hy
    simp [hinge, max_eq_right (sub_nonpos.mpr hy.1)]
  rw [hzero, add_zero] at hsplit
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← hsplit, potential, primitive, primitive]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_add ((hg.const_mul _).intervalIntegrable _ _)
      ((hq.const_mul _).intervalIntegrable _ _)]
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le hs.1] at hy
  rw [hinge, max_eq_left (sub_nonneg.mpr hy.2), sub_eq_add_neg, kimura_add]
  ring

private noncomputable def occupationMeasure {γ x : ℝ} (ξ : WrightFisherStart γ x)
    (t : ℝ≥0) : Measure ℝ :=
  ((volume.restrict (Ioc (0 : ℝ) (t : ℝ))).prod ξ.μ).map
    (fun p => ξ.X p.1.toNNReal p.2)

private theorem occupationMeasure_ae {γ x : ℝ} (ξ : WrightFisherStart γ x) (t : ℝ≥0) :
    ∀ᵐ y ∂occupationMeasure ξ t, y ∈ Icc (0 : ℝ) 1 := by
  exact (ae_map_iff ξ.measurable_uncurry.aemeasurable
    (measurableSet_Icc : MeasurableSet (Icc (0 : ℝ) 1))).mpr
      (ae_of_all _ fun p => ξ.mem_Icc p.1.toNNReal p.2)

private theorem integral_occupationMeasure {γ x : ℝ} (ξ : WrightFisherStart γ x)
    (t : ℝ≥0) {f : ℝ → ℝ} (hf : Measurable f) {C : ℝ}
    (hC : ∀ y ∈ Icc (0 : ℝ) 1, ‖f y‖ ≤ C) :
    (∫ y, f y ∂occupationMeasure ξ t) = ∫ u in (0 : ℝ)..t, ∫ w, f (ξ.X u.toNNReal w) ∂ξ.μ := by
  rw [occupationMeasure, integral_map ξ.measurable_uncurry.aemeasurable hf.aestronglyMeasurable,
    intervalIntegral.integral_of_le t.coe_nonneg]
  exact integral_prod _ (Integrable.of_bound (hf.comp ξ.measurable_uncurry).aestronglyMeasurable C
    (ae_of_all _ fun p => hC _ (ξ.mem_Icc _ _)))

private theorem integral_real_density {μ : Measure ℝ} {a : ℝ → ℝ} (ha : Measurable a)
    (ha₀ : ∀ᵐ y ∂μ, 0 ≤ a y) (f : ℝ → ℝ) :
    (∫ y, f y ∂μ.withDensity (fun y => ENNReal.ofReal (a y))) = ∫ y, a y * f y ∂μ := by
  have h : μ.withDensity (fun y => ENNReal.ofReal (a y)) =
      μ.withDensity (fun y => ((a y).toNNReal : ℝ≥0∞)) := by
    apply withDensity_congr_ae
    filter_upwards [ha₀] with y hy
    rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ hy]
  rw [h, integral_withDensity_eq_integral_smul ha.real_toNNReal]
  refine integral_congr_ae (ha₀.mono fun y hy => ?_)
  change (a y).toNNReal • f y = a y * f y
  rw [NNReal.smul_def, Real.coe_toNNReal _ hy, smul_eq_mul]

private theorem weighted_occupation {γ x : ℝ} (ξ : WrightFisherStart γ x) (t : ℝ≥0) :
    (occupationMeasure ξ t).withDensity (fun y => ENNReal.ofReal (variance y)) =
      (volume.restrict (Icc (0 : ℝ) 1)).withDensity
        (fun y => ENNReal.ofReal (2 / kimuraSlope γ * occupationDensity ξ t y)) := by
  have hfin : IsFiniteMeasure (occupationMeasure ξ t) := Measure.isFiniteMeasure_map _ _
  have hd := (continuous_occupationDensity ξ t).const_mul (2 / kimuraSlope γ)
  have hnon (y : ℝ) : 0 ≤ 2 / kimuraSlope γ * occupationDensity ξ t y :=
    mul_nonneg (div_nonneg (by norm_num) (kimuraSlope_pos γ).le)
      (occupationDensity_nonneg ξ t y)
  have hv (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ variance y :=
    mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
  have hvint : Integrable variance (occupationMeasure ξ t) := by
    obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (continuous_variance.continuousOn (s := Icc (0 : ℝ) 1))
    exact Integrable.of_bound continuous_variance.aestronglyMeasurable C
      ((occupationMeasure_ae ξ t).mono fun y hy => hC y hy)
  let instWeightedOccupation :
      IsFiniteMeasure ((occupationMeasure ξ t).withDensity
        (fun y => ENNReal.ofReal (variance y))) :=
    isFiniteMeasure_withDensity_ofReal hvint.hasFiniteIntegral
  let instWeightedVolume : IsFiniteMeasure ((volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun y => ENNReal.ofReal (2 / kimuraSlope γ * occupationDensity ξ t y))) :=
    isFiniteMeasure_withDensity_ofReal
      (hd.integrableOn_Icc (μ := volume)).hasFiniteIntegral
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro g
  have hleft : (∫ y, g y ∂(occupationMeasure ξ t).withDensity
      (fun y => ENNReal.ofReal (variance y))) =
      ∫ y, variance y * g y ∂occupationMeasure ξ t := by
    exact integral_real_density continuous_variance.measurable
      ((occupationMeasure_ae ξ t).mono hv) g
  have hright : (∫ y, g y ∂(volume.restrict (Icc (0 : ℝ) 1)).withDensity
      (fun y => ENNReal.ofReal (2 / kimuraSlope γ * occupationDensity ξ t y))) =
      2 / kimuraSlope γ * ∫ y in Icc (0 : ℝ) 1, occupationDensity ξ t y * g y := by
    rw [integral_real_density hd.measurable (ae_of_all _ hnon) g, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_assoc _ _ _)
  rw [hleft, hright]
  let v : ℝ → ℝ := g
  change (∫ y, variance y * v y ∂occupationMeasure ξ t) =
    2 / kimuraSlope γ * ∫ y in Icc (0 : ℝ) 1, occupationDensity ξ t y * v y
  have hg : Continuous v := g.continuous
  have hvg : Continuous (fun y => variance y * v y) := continuous_variance.mul hg
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hvg.continuousOn (s := Icc (0 : ℝ) 1))
  obtain ⟨hDiff, hgen⟩ := potential_properties γ hg
  have hmean := dynkin_mean ξ hDiff t
  simp_rw [hgen, integral_const_mul, intervalIntegral.integral_const_mul] at hmean
  have hfub : (∫ w, potential γ v (ξ.X t w) ∂ξ.μ) =
      ∫ y in Icc (0 : ℝ) 1, (∫ w, hinge γ (ξ.X t w - y) ∂ξ.μ) * v y := by
    obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn
      (f := fun p : ℝ × ℝ => hinge γ (p.1 - p.2) * v p.2)
      (((continuous_hinge γ).comp (continuous_fst.sub continuous_snd)).mul
        (hg.comp continuous_snd)).continuousOn
    have hi : Integrable (fun p : ξ.Ω × ℝ => hinge γ (ξ.X t p.1 - p.2) * v p.2)
        (ξ.μ.prod (volume.restrict (Icc (0 : ℝ) 1))) := by
      refine Integrable.of_bound (((continuous_hinge γ).measurable.comp
        (((ξ.measurable t).comp measurable_fst).sub measurable_snd)).mul
        (hg.measurable.comp measurable_snd)).aestronglyMeasurable B ?_
      have hmem : ∀ᵐ p ∂ξ.μ.prod (volume.restrict (Icc (0 : ℝ) 1)),
          p.2 ∈ Icc (0 : ℝ) 1 :=
        (Measure.ae_prod_iff_ae_ae (measurableSet_Icc.preimage measurable_snd)).mpr
          (ae_of_all _ fun _ => ae_restrict_mem measurableSet_Icc)
      filter_upwards [hmem] with p hp
      exact hB (ξ.X t p.1, p.2) ⟨ξ.mem_Icc _ _, hp⟩
    calc
      _ = ∫ w, (∫ y in Icc (0 : ℝ) 1, hinge γ (ξ.X t w - y) * v y) ∂ξ.μ :=
        integral_congr_ae (ae_of_all _ fun w => potential_eq_integral γ hg (ξ.mem_Icc t w))
      _ = _ := by
        rw [integral_integral_swap hi]
        exact integral_congr_ae (ae_of_all _ fun _ => integral_mul_const _ _)
  have hi₁ : IntegrableOn (fun y => (∫ w, hinge γ (ξ.X t w - y) ∂ξ.μ) * v y)
      (Icc (0 : ℝ) 1) := ((continuous_hinge_mean ξ t).mul hg).integrableOn_Icc
  have hh : Continuous (fun y : ℝ => hinge γ (x - y)) :=
    (continuous_hinge γ).comp (continuous_const.sub continuous_id)
  have hi₂ : IntegrableOn (fun y => hinge γ (x - y) * v y) (Icc (0 : ℝ) 1) :=
    (hh.mul hg).integrableOn_Icc
  have hp := potential_eq_integral γ hg ξ.start_mem_Icc
  rw [hfub, hp, ← integral_sub hi₁ hi₂] at hmean
  rw [integral_occupationMeasure ξ t hvg.measurable hC]
  calc
    _ = (2 / kimuraSlope γ) * ((kimuraSlope γ / 2) *
        ∫ u in (0 : ℝ)..t, ∫ w, variance (ξ.X u.toNNReal w) * v (ξ.X u.toNNReal w) ∂ξ.μ) := by
      rw [← mul_assoc, (by field_simp [(kimuraSlope_pos γ).ne'] :
        2 / kimuraSlope γ * (kimuraSlope γ / 2) = 1), one_mul]
    _ = _ := by
      rw [hmean]
      congr 1
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change _ = ((∫ w, hinge γ (ξ.X t w - y) ∂ξ.μ) - hinge γ (x - y)) * v y
      ring

private theorem occupation_formula {γ x : ℝ} (ξ : WrightFisherStart γ x)
    (t : ℝ≥0) {f : ℝ → ℝ} (hf : IsSpectrumTest f) (hf₁ : f 1 = 0) :
    (∫ u in (0 : ℝ)..t, ∫ w, f (ξ.X u.toNNReal w) ∂ξ.μ) =
      2 / kimuraSlope γ *
        ∫ y in Icc (0 : ℝ) 1, f y / variance y * occupationDensity ξ t y := by
  obtain ⟨C, hC⟩ := hf.bounded
  rw [← integral_occupationMeasure ξ t hf.measurable (C := C)
    (fun y hy => by simpa only [Real.norm_eq_abs] using hC y hy)]
  calc
    _ = ∫ y, f y / variance y ∂(occupationMeasure ξ t).withDensity
          (fun y => ENNReal.ofReal (variance y)) := by
      have hv : ∀ᵐ y ∂occupationMeasure ξ t, 0 ≤ variance y :=
        (occupationMeasure_ae ξ t).mono fun y hy => mul_nonneg hy.1 (sub_nonneg.mpr hy.2)
      rw [integral_real_density continuous_variance.measurable hv]
      refine integral_congr_ae ((occupationMeasure_ae ξ t).mono fun y hy => ?_)
      change f y = variance y * (f y / variance y)
      rw [mul_comm]
      rcases eq_or_lt_of_le hy.1 with (rfl | h₀')
      · simp [hf.map_zero]
      rcases eq_or_lt_of_le hy.2 with (rfl | h₁')
      · simp [hf₁]
      exact (div_mul_cancel₀ _ (mul_ne_zero h₀'.ne' (sub_pos.mpr h₁').ne')).symm
    _ = _ := by
      have hd := (continuous_occupationDensity ξ t).const_mul (2 / kimuraSlope γ)
      have hnon (y : ℝ) : 0 ≤ 2 / kimuraSlope γ * occupationDensity ξ t y :=
        mul_nonneg (div_nonneg (by norm_num) (kimuraSlope_pos γ).le)
          (occupationDensity_nonneg ξ t y)
      rw [weighted_occupation, integral_real_density hd.measurable (ae_of_all _ hnon),
        ← integral_const_mul]
      exact integral_congr_ae (ae_of_all _ fun _ => by ring)

/-! ### The limit at small initial frequency -/

private theorem measureReal_hitting_eq {γ x : ℝ} (η : WrightFisherStart γ x) (t : ℝ≥0) :
    η.μ.real {w | hittingAfter η.X {1} 0 w ≤ t} = η.μ.real {w | η.X t w = 1} := by
  apply measureReal_congr
  filter_upwards [η.isSolution.ae_stay_one] with w hw
  constructor
  · intro h
    by_cases hne : ∃ s, η.X s w = 1
    · let S := {s | η.X s w = 1}
      have hclosed : IsClosed S := isClosed_singleton.preimage (η.continuous w)
      have hex : ∃ s, 0 ≤ s ∧ η.X s w ∈ ({1} : Set ℝ) := by
        obtain ⟨s, hs⟩ := hne
        exact ⟨s, zero_le, mem_singleton_iff.mpr hs⟩
      have ht : hittingAfter η.X {1} (0 : ℝ≥0) w = (sInf S : ℝ≥0) := by
        rw [hittingAfter, ite_eq_left hex]
        simp only [S, zero_le, true_and, mem_singleton_iff]
      rw [ht, WithTop.coe_le_coe] at h
      exact hw (sInf S) t h (hclosed.csInf_mem hne (OrderBot.bddBelow S))
    · have ht : hittingAfter η.X {1} (0 : ℝ≥0) w = ⊤ := by
        apply hittingAfter_eq_top_iff.mpr
        intro s _
        exact fun hs => hne ⟨s, hs⟩
      rw [ht] at h
      exact (WithTop.not_top_le_coe t h).elim
  · intro h
    exact hittingAfter_le_of_mem (zero_le (a := t)) (mem_singleton_iff.mpr h)

private theorem hinge_nonneg (γ s : ℝ) : 0 ≤ hinge γ s :=
  kimuraFixation_nonneg γ (le_max_right _ _)

private theorem hinge_le_fixation (γ : ℝ) {x z : ℝ} (hx : 0 ≤ x) (hz : z ≤ 1) :
    hinge γ (x + z - 1) ≤ kimuraFixation γ x := by
  apply (strictMono_kimuraFixation γ).monotone
  exact max_le (by linarith) hx

private theorem tendsto_scaled_hinge_mean {γ z : ℝ} (η : WrightFisherStart γ z) (t : ℝ≥0) :
    Tendsto (fun M : ℕ => (M : ℝ) *
      ∫ w, hinge γ (1 / (M : ℝ) + η.X t w - 1) ∂η.μ) atTop
      (𝓝 (kimuraSlope γ * η.μ.real {w | hittingAfter η.X {1} 0 w ≤ t})) := by
  let S := {w | η.X t w = 1}
  have hS : MeasurableSet S := (η.measurable t) (measurableSet_singleton 1)
  have hQ := tendsto_natCast_mul_kimuraFixation_one_div γ
  rw [measureReal_hitting_eq]
  have hint : (∫ w, S.indicator (fun _ => kimuraSlope γ) w ∂η.μ) =
      kimuraSlope γ * η.μ.real {w | η.X t w = 1} := by
    rw [integral_indicator hS, setIntegral_const, smul_eq_mul, mul_comm]
  rw [← hint]
  simp_rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => kimuraSlope γ + 1)
    (Eventually.of_forall fun n => ?_) ?_ (integrable_const _) (ae_of_all _ fun w => ?_)
  · exact (measurable_const.mul ((continuous_hinge γ).measurable.comp
      ((measurable_const.add (η.measurable t)).sub measurable_const))).aestronglyMeasurable
  · filter_upwards [hQ.eventually_lt_const (lt_add_one (kimuraSlope γ))] with n hn
    refine ae_of_all _ fun w => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) (hinge_nonneg _ _))]
    exact (mul_le_mul_of_nonneg_left
      (hinge_le_fixation γ (by positivity) (η.mem_Icc t w).2) (Nat.cast_nonneg _)).trans hn.le
  · by_cases hw : η.X t w = 1
    · simpa [S, hw, hinge] using hQ
    · have hw' : 0 < 1 - η.X t w := sub_pos.mpr ((η.mem_Icc t w).2.lt_of_ne hw)
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hw']
        with n hn
      have h : 1 / (n : ℝ) + η.X t w - 1 ≤ 0 := by linarith
      change S.indicator (fun _ => kimuraSlope γ) w =
        (n : ℝ) * hinge γ (1 / (n : ℝ) + η.X t w - 1)
      rw [hinge, max_eq_right h, kimuraFixation_zero_right, mul_zero]
      simp [S, hw]

private theorem kimura_linear_bound (γ : ℝ) :
    ∃ C > (0 : ℝ), ∀ z ∈ Icc (0 : ℝ) 1, kimuraFixation γ z ≤ C * z := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id)) :
      Continuous fun z : ℝ => kimuraSlope γ * Real.exp (-2 * γ * z)).continuousOn
        (s := Icc 0 1))
  refine ⟨max C 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  intro z hz
  rcases eq_or_lt_of_le hz.1 with rfl | hz'
  · simp
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope (kimuraFixation γ)
    (fun v => kimuraSlope γ * Real.exp (-2 * γ * v)) hz'
    (continuous_kimuraFixation γ).continuousOn (fun v _ => hasDerivAt_kimuraFixation γ v)
  have hb : ‖kimuraSlope γ * Real.exp (-2 * γ * c)‖ ≤ C :=
    hC c ⟨hc.1.le, hc.2.le.trans hz.2⟩
  rw [Real.norm_eq_abs, abs_of_pos (mul_pos (kimuraSlope_pos γ) (Real.exp_pos _)), hd,
    kimuraFixation_zero_right, sub_zero, sub_zero] at hb
  exact (div_le_iff₀ hz').mp (hb.trans (le_max_left _ _))

private theorem scaled_density_bound {γ : ℝ}
    (ξ : ∀ M : ℕ, WrightFisherStart γ (1 / M)) (η : ∀ x : I, WrightFisherStart γ x)
    (t : ℝ≥0) :
    ∃ C > (0 : ℝ), ∀ᶠ M : ℕ in atTop, ∀ y : I,
      (M : ℝ) * occupationDensity (ξ M) t y ≤ C * (1 - y : ℝ) := by
  obtain ⟨B, hB, hlin⟩ := kimura_linear_bound γ
  have hq : 0 < kimuraFixation γ (1 / 2) := by
    have h := (strictMono_kimuraFixation γ) (by norm_num : (0 : ℝ) < 1 / 2)
    simpa using h
  have hpos : 0 < (kimuraSlope γ + 1) / kimuraFixation γ (1 / 2) :=
    div_pos (add_pos (kimuraSlope_pos γ) zero_lt_one) hq
  refine ⟨(kimuraSlope γ + 1) / kimuraFixation γ (1 / 2) * B, mul_pos hpos hB, ?_⟩
  have hsmall : ∀ᶠ n : ℕ in atTop, (1 : ℝ) / n < 1 / 2 :=
    tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const (by norm_num)
  have hbounded : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * kimuraFixation γ (1 / n) < kimuraSlope γ + 1 :=
    (tendsto_natCast_mul_kimuraFixation_one_div γ).eventually_lt_const
      (lt_add_one (kimuraSlope γ))
  filter_upwards [hsmall, hbounded] with n hn hQ y
  let x := 1 / (n : ℝ)
  let h := η (σ y)
  let A := fun w => hinge γ (x + h.X t w - 1)
  have hA : Continuous (fun v => hinge γ (x + v - 1)) :=
    (continuous_hinge γ).comp ((continuous_const.add continuous_id).sub continuous_const)
  have hx : 0 ≤ x := by dsimp [x]; positivity
  have heq : occupationDensity (ξ n) t y =
      (∫ w, A w ∂h.μ) - hinge γ (x - y) := by
    rw [occupationDensity]
    congr 1
    have hshift (v : ℝ) : v + ((σ y : I) : ℝ) - 1 = v - y := by
      rw [unitInterval.coe_symm_eq]
      ring
    simpa only [h, hshift, A, x] using hinge_duality (ξ n) h t
  have hb (w : h.Ω) : (n : ℝ) * A w ≤ (kimuraSlope γ + 1) /
      kimuraFixation γ (1 / 2) * kimuraFixation γ (h.X t w) := by
    have hnon := kimuraFixation_nonneg γ (h.mem_Icc t w).1
    rcases le_total (x + h.X t w - 1) 0 with hw | hw
    · simpa [A, hinge, max_eq_right hw] using mul_nonneg
        hpos.le hnon
    · have hhalf : (1 / 2 : ℝ) ≤ h.X t w := by dsimp [x] at hw; linarith
      have hle := (strictMono_kimuraFixation γ).monotone hhalf
      calc
        (n : ℝ) * A w ≤ (n : ℝ) * kimuraFixation γ x :=
          mul_le_mul_of_nonneg_left (hinge_le_fixation γ hx (h.mem_Icc t w).2) (Nat.cast_nonneg _)
        _ ≤ kimuraSlope γ + 1 := hQ.le
        _ = (kimuraSlope γ + 1) / kimuraFixation γ (1 / 2) *
            kimuraFixation γ (1 / 2) := (div_mul_cancel₀ _ hq.ne').symm
        _ ≤ _ := mul_le_mul_of_nonneg_left hle hpos.le
  have hm := integral_mono ((integrable_state h hA t).const_mul (n : ℝ))
    ((integrable_state h (continuous_kimuraFixation γ) t).const_mul
      ((kimuraSlope γ + 1) / kimuraFixation γ (1 / 2))) hb
  rw [integral_const_mul, integral_const_mul, h.integral_kimuraFixation t] at hm
  rw [heq, mul_sub]
  calc
    _ ≤ (n : ℝ) * ∫ w, A w ∂h.μ :=
      sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (hinge_nonneg _ _))
    _ ≤ _ := hm.trans (by
      rw [mul_assoc, ← unitInterval.coe_symm_eq y]
      exact mul_le_mul_of_nonneg_left (hlin _ (σ y).2) hpos.le)

private theorem density_limit {γ : ℝ}
    (ξ : ∀ M : ℕ, WrightFisherStart γ (1 / M)) (η : ∀ x : I, WrightFisherStart γ x)
    (t : ℝ≥0) (y : I) (hy : 0 < (y : ℝ)) :
    Tendsto (fun M : ℕ => (M : ℝ) * occupationDensity (ξ M) t y) atTop
      (𝓝 (kimuraSlope γ * (η (σ y)).μ.real
        {w | hittingAfter (η (σ y)).X {1} 0 w ≤ t})) := by
  refine (tendsto_scaled_hinge_mean (η (σ y)) t).congr' ?_
  filter_upwards [tendsto_one_div_atTop_nhds_zero_nat.eventually_lt_const hy] with n hn
  congr 1
  rw [occupationDensity, hinge, max_eq_right (sub_nonpos.mpr hn.le),
    kimuraFixation_zero_right, sub_zero]
  symm
  convert hinge_duality (ξ n) (η (σ y)) t using 2
  funext w
  rw [unitInterval.coe_symm_eq]
  congr 1
  ring

private theorem ae_interior : ∀ᵐ y : I ∂volume, (y : ℝ) ∈ Ioo 0 1 := by
  filter_upwards [Measure.ae_ne volume (0 : I), Measure.ae_ne volume (1 : I)] with y h0 h1
  exact ⟨lt_of_le_of_ne y.2.1 fun h => h0 (Subtype.ext h.symm),
    lt_of_le_of_ne y.2.2 fun h => h1 (Subtype.ext h)⟩

private theorem integrated_density_limit {γ : ℝ}
    (ξ : ∀ M : ℕ, WrightFisherStart γ (1 / M)) (η : ∀ x : I, WrightFisherStart γ x)
    (t : ℝ≥0) {f : ℝ → ℝ} (hf : IsSpectrumTest f) :
    Tendsto (fun M : ℕ => ∫ y : I, f y / variance y *
      ((M : ℝ) * occupationDensity (ξ M) t y)) atTop
      (𝓝 (∫ y : I, f y / variance y * (kimuraSlope γ * (η (σ y)).μ.real
        {w | hittingAfter (η (σ y)).X {1} 0 w ≤ t}))) := by
  obtain ⟨C, hC, hb⟩ := scaled_density_bound ξ η t
  have hsub : (volume : Measure I).map (fun y : I => (y : ℝ)) =
      volume.restrict (Icc (0 : ℝ) 1) := by
    rw [unitInterval.volume_def, map_comap_subtype_coe measurableSet_Icc]
  have hfi : Integrable (fun y : I => f y / (y : ℝ)) volume := by
    apply (integrable_map_measure (hf.measurable.div measurable_id).aestronglyMeasurable
      measurable_subtype_coe.aemeasurable).mp
    rw [hsub]
    change IntegrableOn (fun y : ℝ => f y / y) (Icc 0 1)
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact hf.integrableOn
  have hbound : ∀ᶠ n : ℕ in atTop, ∀ᵐ y : I ∂volume,
      ‖f y / variance y * ((n : ℝ) * occupationDensity (ξ n) t y)‖ ≤
        ‖f y / (y : ℝ)‖ * C := by
    filter_upwards [hb] with n hn
    filter_upwards [ae_interior] with y hy
    have h₁ := sub_pos.mpr hy.2
    have hnon := mul_nonneg (Nat.cast_nonneg n) (occupationDensity_nonneg (ξ n) t y)
    have hle := (div_le_iff₀ h₁).mpr (hn y)
    calc
      _ = ‖f y / (y : ℝ)‖ * (((n : ℝ) * occupationDensity (ξ n) t y) / (1 - y)) := by
        rw [variance, div_mul_eq_div_div, norm_mul, norm_div, Real.norm_eq_abs (1 - (y : ℝ)),
          abs_of_pos h₁, Real.norm_eq_abs ((n : ℝ) * _), abs_of_nonneg hnon]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
  refine tendsto_integral_filter_of_dominated_convergence (fun y : I => ‖f y / (y : ℝ)‖ * C)
    (Eventually.of_forall fun n => ?_) hbound (hfi.norm.mul_const C)
    (ae_interior.mono fun y hy => (density_limit ξ η t y hy.1).const_mul _)
  exact (((hf.measurable.div continuous_variance.measurable).comp
      measurable_subtype_coe).mul (measurable_const.mul
    ((continuous_occupationDensity (ξ n) t).measurable.comp
      measurable_subtype_coe))).aestronglyMeasurable

@[expose] public section

/-- **The non-equilibrium allele frequency spectrum** (Kaj and Mugal 2016, Theorem 1,
Eq. (8)).

Let `γ` be a real scaled selection coefficient, `ν ≥ 0` the expected number of new mutations
per generation in the whole population (Kaj and Mugal's `θ`) and `t ≥ 0` a time, in units of
`M` generations for a population of `M` gene copies. For every `M : ℕ` let `ξ M` be a
Wright–Fisher diffusion with selection `γ` started at `1 / M`, and for every `x ∈ [0, 1]` let
`η x` be one started at `x` (`WrightFisherStart`). In the Poisson random field model of a
population of `M` gene copies with no mutation before time `0`, in which mutations arrive at
rate `M ν` per unit time and each follows a path drawn from the law of `ξ M`, let
`𝔼⟨𝒳^M_t, f⟩ = expectedField M ν t (ξ M).μ (ξ M).X f` be the mean of the pairing of `f` with
the random field of derived-allele frequencies at time `t`. Then for every `f` in Kaj and
Mugal's class `𝓕₀` (`IsSpectrumTest f`: `f` measurable and bounded on `[0, 1]`, `f 0 = 0` and
`∫₀¹ y⁻¹ |f y| dy < ∞`; and `f 1 = 0`),

`𝔼⟨𝒳^M_t, f⟩ → ν ω_γ ∫₀¹ f(y) ℙ*_{1-y}(τ₁ ≤ t) π_γ(y) dy` as `M → ∞`,

where `ω_γ = kimuraSlope γ`, `π_γ = afsKernel γ`, the integral is over `y ∈ [0, 1]` with
Lebesgue measure, and `ℙ*_{1-y}(τ₁ ≤ t) = conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t`
(`σ y = 1 - y`) is the probability that the diffusion `η (σ y)`, started at `1 - y` and
conditioned on fixation, has fixed by time `t`.

Kaj and Mugal state the theorem for the diffusion `dξ = γ ξ (1 - ξ) dt + √(ξ (1 - ξ)) dW`;
here it is given by its martingale problem, and the conclusion is for every choice of the
solutions `ξ M` and `η x`. That problem is well posed (Ethier and Kurtz 1986, ch. 10), so both
sides depend only on `γ`, `ν`, `t` and `f`. -/
public theorem tendsto_expectedField {γ : ℝ} (ν t : ℝ≥0)
    (ξ : ∀ M : ℕ, WrightFisherStart γ (1 / M)) (η : ∀ x : I, WrightFisherStart γ x)
    {f : ℝ → ℝ} (hf : IsSpectrumTest f) (hf₁ : f 1 = 0) :
    Tendsto (fun M : ℕ => expectedField M ν t (ξ M).μ (ξ M).X f) atTop
      (𝓝 (ν * kimuraSlope γ *
        ∫ y : I, f y * conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t * afsKernel γ y))
    := by
  let P := fun y : I => (η (σ y)).μ.real {w | hittingAfter (η (σ y)).X {1} 0 w ≤ t}
  have heq : (ν : ℝ) * (2 / kimuraSlope γ) *
      (∫ y : I, f y / variance y * (kimuraSlope γ * P y)) =
      (ν : ℝ) * kimuraSlope γ *
        ∫ y : I, f y * conditionedFixationCDF (η (σ y)).μ (η (σ y)).X t * afsKernel γ y := by
    rw [integral_conditionedFixationCDF_eq, mul_assoc]
    apply congrArg (fun r : ℝ => (ν : ℝ) * r)
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_interior.mono fun y hy => ?_)
    change (2 / kimuraSlope γ) * (f y / variance y * (kimuraSlope γ * P y)) =
      f y * (P y / (1 - y)) * afsKernel 0 y
    rw [afsKernel_zero]
    unfold variance
    field_simp [(kimuraSlope_pos γ).ne', hy.1.ne', (sub_pos.mpr hy.2).ne']
  rw [← heq]
  refine ((integrated_density_limit ξ η t hf).const_mul
    ((ν : ℝ) * (2 / kimuraSlope γ))).congr fun n => ?_
  obtain ⟨C, hC⟩ := hf.bounded
  rw [(ξ n).expectedField_eq n ν t hf.measurable hC, occupation_formula (ξ n) t hf hf₁]
  change (ν : ℝ) * (2 / kimuraSlope γ) *
      (∫ y : I, (fun z : ℝ => f z / variance z * ((n : ℝ) * occupationDensity (ξ n) t z)) y) = _
  rw [unitInterval.volume_def, integral_subtype_comap (μ := volume)
    (s := Icc (0 : ℝ) 1) measurableSet_Icc
    (fun y => f y / variance y * ((n : ℝ) * occupationDensity (ξ n) t y))]
  have h :
      (∫ y in Icc (0 : ℝ) 1, f y / variance y * ((n : ℝ) * occupationDensity (ξ n) t y)) =
        (n : ℝ) * ∫ y in Icc (0 : ℝ) 1, f y / variance y * occupationDensity (ξ n) t y := by
    rw [← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun y => by ring)
  rw [h]
  ring

end

end WantedExt.Biology.PopulationGenetics.Diffusion.NonEquilibriumSpectrumWanted
