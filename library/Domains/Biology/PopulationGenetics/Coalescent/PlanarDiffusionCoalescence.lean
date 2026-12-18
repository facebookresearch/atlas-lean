/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Distributions.GaussianDifference
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.NonIntegrable

/-!
# Pairwise coalescence intensity under two-dimensional diffusion of ancestry

Two homologous loci are sampled at points `x₀` and `y₀` of the plane, at distance
`r = dist x₀ y₀`. Back in time, the ancestral lineage of each locus diffuses: its position `X t`
(respectively `Y t`) after `t > 0` generations has the planar Gaussian law
`N(x₀, σ² t I₂)` (respectively `N(y₀, σ² t I₂)`), so that its displacement is `N(0, σ² t)` along
each axis, where `σ > 0` is the dispersal rate, and the two lineages are independent. These are
the time-`t` marginals of two independent planar Brownian motions with variance `σ²` per unit
time and axis; nothing else about the paths is used.

Lineages close together coalesce at a local rate: two lineages at separation `z` coalesce at rate
`ν(z)`, where the kernel `ν ≥ 0` is concentrated near the origin and its total mass defines the
effective density `D_e(t)` by `∫ ν = 1 / (2 D_e(t))`. To first order (ignoring that coalesced
lineages stay together), the rate at which the two loci coalesce at time `t` is
`𝔼[ν(X t - Y t)] = ∫ p(z, t) ν(z) dz`, where `p(·, t)` is the density of `X t - Y t`. The source
replaces `p(z, t)` by `p(0, t)` on the support of `ν`; here this is the limit as the support of
`ν` shrinks to the origin, with the mass of `ν` fixed.

## Main definitions

* `planarCoalescenceIntensity σ r D_e t`: the formula
  `ψ(t) = (1 / (2 D_e(t))) · (1 / (4π σ² t)) · exp (-r² / (4 σ² t))`.

## Main results

* `pairwise_coalescence_planar_diffusion`: for every `t > 0`, `X t - Y t` has law
  `N(x₀ - y₀, 2 σ² t I₂)`, with Lebesgue density
  `p(z, t) = (1 / (4π σ² t)) exp (-‖z - (x₀ - y₀)‖² / (4 σ² t))`; for kernels `ν_ε ≥ 0`
  supported in the closed disc of radius `ε` with fixed mass `m`, `𝔼[ν_ε(X t - Y t)]` tends to
  `m · p(0, t)` as `ε → 0⁺`, so with `m = 1 / (2 D_e(t))` the first-order coalescence rates tend
  to `ψ(t)`. For constant `D_e ≡ D > 0`, `ψ(t) ∼ 1 / (8π D σ² t)` as `t → ∞`, and
  `∫₀^∞ ψ(t) dt = ∞`: `ψ` is a first-order intensity, not the density of a coalescence time.

## References

* H. Ringbauer, G. Coop and N. H. Barton, *Inferring recent demography from isolation by distance
  of long shared sequence blocks*, Genetics 205 (2017), 1335–1351,
  https://doi.org/10.1534/genetics.116.196220 (Equations 1 and 6; Appendix A, Equation A1).
-/

@[expose] public section

set_option autoImplicit false

namespace Domains.Biology.PopulationGenetics.Coalescent.PlanarDiffusionCoalescence

open MeasureTheory ProbabilityTheory Filter Topology Asymptotics Set
open MetaMathlibExt (multivariateGaussian_eq_withDensity multivariateGaussianPDFReal_smul_one)

/-- **First-order pairwise coalescence intensity under planar diffusion.** For a dispersal rate
$\sigma$, a sample distance $r$, an effective density $D_e(t)$ at each time $t$ and a time $t$
(in generations), this is the real number
$$\psi(t) = \frac{1}{2 D_e(t)} \cdot \frac{1}{4 \pi \sigma^2 t}
  \exp\left(-\frac{r^2}{4 \sigma^2 t}\right),$$
defined for all real arguments with Lean's convention $1/0 = 0$.

`pairwise_coalescence_planar_diffusion` reads it as a coalescence intensity under these
hypotheses: $\sigma > 0$, $t > 0$ and $D_e(t) > 0$; the positions of the two lineages at each
time $t > 0$ are independent, with the planar Gaussian laws $N(x_0, \sigma^2 t I_2)$ and
$N(y_0, \sigma^2 t I_2)$, where $\|x_0 - y_0\| = r$; and the coalescence kernels are nonnegative
Lebesgue-integrable functions of total mass $1/(2 D_e(t))$ that vanish outside a closed disc about
the origin whose radius tends to $0$. Then $\psi(t)$ is the limit of the first-order coalescence
rates, the expected kernel values at the separation of the two lineages. -/
noncomputable def planarCoalescenceIntensity (σ r : ℝ) (De : ℝ → ℝ) (t : ℝ) : ℝ :=
  (2 * De t)⁻¹ * ((4 * Real.pi * σ ^ 2 * t)⁻¹ * Real.exp (-r ^ 2 / (4 * σ ^ 2 * t)))

/- For constant density, the intensity is `1 / (8π D σ² t)` times `exp (-r² / (4 σ² t))`. -/
private theorem planarCoalescenceIntensity_const (σ r D t : ℝ) :
    planarCoalescenceIntensity σ r (fun _ => D) t =
      (8 * Real.pi * D * σ ^ 2)⁻¹ * t⁻¹ * Real.exp (-r ^ 2 / (4 * σ ^ 2 * t)) := by
  simp only [planarCoalescenceIntensity, mul_inv]
  ring

/- For constant density `D > 0`, `ψ(t) ∼ 1 / (8π D σ² t)` as `t → ∞`. -/
private theorem isEquivalent_planarCoalescenceIntensity_const {σ : ℝ} (hσ : 0 < σ) (r : ℝ)
    {D : ℝ} (hD : 0 < D) :
    (fun t => planarCoalescenceIntensity σ r (fun _ => D) t) ~[atTop]
      fun t => (8 * Real.pi * D * σ ^ 2)⁻¹ * t⁻¹ := by
  refine isEquivalent_of_tendsto_one ?_
  have h0 : Tendsto (fun t : ℝ => -r ^ 2 / (4 * σ ^ 2) * t⁻¹) atTop (𝓝 0) := by
    have h := tendsto_inv_atTop_zero.const_mul (-r ^ 2 / (4 * σ ^ 2))
    rwa [mul_zero] at h
  have hexp : Tendsto (fun t : ℝ => Real.exp (-r ^ 2 / (4 * σ ^ 2) * t⁻¹)) atTop (𝓝 1) := by
    have h := (Real.continuous_exp.tendsto 0).comp h0
    rw [Real.exp_zero] at h
    exact h
  refine hexp.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [Pi.div_apply, planarCoalescenceIntensity_const σ r D t,
    mul_div_cancel_left₀ _ (by positivity)]
  congr 1
  field_simp

/- For constant density `D > 0`, `ψ` has infinite integral over `(0, ∞)`. -/
private theorem lintegral_planarCoalescenceIntensity_const {σ : ℝ} (hσ : 0 < σ) (r : ℝ)
    {D : ℝ} (hD : 0 < D) :
    ∫⁻ t in Ioi 0, ENNReal.ofReal (planarCoalescenceIntensity σ r (fun _ => D) t) = ⊤ := by
  set K : ℝ := (8 * Real.pi * D * σ ^ 2)⁻¹ * Real.exp (-r ^ 2 / (4 * σ ^ 2)) with hK
  have hKpos : 0 < K := by positivity
  -- `ψ(t) ≥ K / t` for `t ≥ 1`.
  have hlow : ∀ t ∈ Ioi (1 : ℝ), ENNReal.ofReal (K * t⁻¹) ≤
      ENNReal.ofReal (planarCoalescenceIntensity σ r (fun _ => D) t) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht
    refine ENNReal.ofReal_le_ofReal ?_
    rw [planarCoalescenceIntensity_const σ r D t, hK]
    have hle : Real.exp (-r ^ 2 / (4 * σ ^ 2)) ≤ Real.exp (-r ^ 2 / (4 * σ ^ 2 * t)) := by
      refine Real.exp_le_exp.2 ?_
      have h4 : 0 < 4 * σ ^ 2 := by positivity
      rw [neg_div, neg_div, neg_le_neg_iff]
      exact div_le_div_of_nonneg_left (sq_nonneg r) h4 (le_mul_of_one_le_right h4.le ht.le)
    calc (8 * Real.pi * D * σ ^ 2)⁻¹ * Real.exp (-r ^ 2 / (4 * σ ^ 2)) * t⁻¹
        ≤ (8 * Real.pi * D * σ ^ 2)⁻¹ * Real.exp (-r ^ 2 / (4 * σ ^ 2 * t)) * t⁻¹ := by
          gcongr
      _ = _ := by ring
  -- `t ↦ K / t` is not integrable on `(1, ∞)`.
  have htop : ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (K * t⁻¹) = ⊤ := by
    by_contra hne
    refine not_integrableOn_Ioi_inv (a := (1 : ℝ)) ?_
    have hint : IntegrableOn (fun t : ℝ => K * t⁻¹) (Ioi 1) := by
      refine ⟨(continuousOn_const.mul (continuousOn_inv₀.mono fun t (ht : t ∈ Ioi 1) =>
        Set.mem_compl_singleton_iff.2 (zero_lt_one.trans ht).ne')).aestronglyMeasurable
          measurableSet_Ioi, ?_⟩
      rw [hasFiniteIntegral_iff_ofReal ((ae_restrict_iff' measurableSet_Ioi).2
        (ae_of_all _ fun t (ht : 1 < t) => by have := zero_lt_one.trans ht; positivity))]
      exact lt_top_iff_ne_top.2 hne
    have h := hint.const_mul K⁻¹
    simp only [← mul_assoc, inv_mul_cancel₀ hKpos.ne', one_mul] at h
    exact h
  refine eq_top_iff.2 (htop.symm.le.trans ?_)
  calc ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (K * t⁻¹)
      ≤ ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (planarCoalescenceIntensity σ r (fun _ => D) t) :=
        setLIntegral_mono' measurableSet_Ioi hlow
    _ ≤ ∫⁻ t in Ioi 0, ENNReal.ofReal (planarCoalescenceIntensity σ r (fun _ => D) t) :=
        lintegral_mono_set (Ioi_subset_Ioi zero_le_one)

/-- **Pairwise coalescence intensity under two-dimensional diffusion of ancestry** (Ringbauer,
Coop and Barton 2017, Equations 1 and 6 and Appendix A). Let $\sigma > 0$ and
$x_0, y_0 \in \mathbb{R}^2$, at distance $r = \|x_0 - y_0\|$. On a probability space, let
$X_t, Y_t$ ($t \in \mathbb{R}$) be random points of the Euclidean plane such that for every
$t > 0$ the position $X_t$ has the planar Gaussian law $N(x_0, \sigma^2 t I_2)$, the position
$Y_t$ has law $N(y_0, \sigma^2 t I_2)$, and $X_t$ and $Y_t$ are independent. Then for every
$t > 0$:

1. $X_t - Y_t$ has the planar Gaussian law $N(x_0 - y_0, 2 \sigma^2 t I_2)$;
2. this law has the Lebesgue density
   $$p(z, t) = \frac{1}{4 \pi \sigma^2 t}
     \exp\left(-\frac{\|z - (x_0 - y_0)\|^2}{4 \sigma^2 t}\right),
     \quad\text{so}\quad
     p(0, t) = \frac{1}{4 \pi \sigma^2 t} \exp\left(-\frac{r^2}{4 \sigma^2 t}\right);$$
3. for every real $m$ and every family $(\nu_\varepsilon)_{\varepsilon > 0}$ of Lebesgue-integrable
   functions $\nu_\varepsilon \ge 0$ on $\mathbb{R}^2$ that vanish outside the closed disc of
   radius $\varepsilon$ about the origin and have $\int \nu_\varepsilon = m$,
   $\mathbb{E}[\nu_\varepsilon(X_t - Y_t)] \to m \, p(0, t)$ as $\varepsilon \to 0^+$;
4. for every effective density $D_e$ with $D_e(t) > 0$ and every such family with
   $\int \nu_\varepsilon = 1/(2 D_e(t))$, the first-order coalescence rates
   $\mathbb{E}[\nu_\varepsilon(X_t - Y_t)]$ tend to
   $\psi(t) = \frac{1}{2 D_e(t)} \cdot \frac{1}{4 \pi \sigma^2 t} \exp(-r^2/(4 \sigma^2 t))$
   (`planarCoalescenceIntensity`).

Moreover, for every constant effective density $D_e \equiv D > 0$,
$\psi(t) \sim 1/(8 \pi D \sigma^2 t)$ as $t \to \infty$ and $\int_0^\infty \psi(t) \, dt = \infty$
(as a Lebesgue integral of the nonnegative function $\psi$), so $\psi$ is not a probability
density on $(0, \infty)$. -/
theorem pairwise_coalescence_planar_diffusion
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {σ : ℝ} (hσ : 0 < σ) {x₀ y₀ : EuclideanSpace ℝ (Fin 2)}
    {X Y : ℝ → Ω → EuclideanSpace ℝ (Fin 2)}
    (hX : ∀ t, 0 < t → HasLaw (X t) (multivariateGaussian x₀ ((σ ^ 2 * t) • 1)) P)
    (hY : ∀ t, 0 < t → HasLaw (Y t) (multivariateGaussian y₀ ((σ ^ 2 * t) • 1)) P)
    (hXY : ∀ t, 0 < t → IndepFun (X t) (Y t) P) :
    (∀ t, 0 < t →
      HasLaw (fun ω => X t ω - Y t ω)
        (multivariateGaussian (x₀ - y₀) ((2 * σ ^ 2 * t) • 1)) P ∧
      multivariateGaussian (x₀ - y₀) ((2 * σ ^ 2 * t) • 1) =
        volume.withDensity (fun z => ENNReal.ofReal ((4 * Real.pi * σ ^ 2 * t)⁻¹ *
          Real.exp (-‖z - (x₀ - y₀)‖ ^ 2 / (4 * σ ^ 2 * t)))) ∧
      (∀ (m : ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
        (∀ ε, 0 < ε → Integrable (ν ε)) → (∀ ε, 0 < ε → ∀ z, 0 ≤ ν ε z) →
        (∀ ε, 0 < ε → ∀ z, ε < ‖z‖ → ν ε z = 0) → (∀ ε, 0 < ε → ∫ z, ν ε z = m) →
        Tendsto (fun ε => ∫ ω, ν ε (X t ω - Y t ω) ∂P) (𝓝[>] 0)
          (𝓝 (m * ((4 * Real.pi * σ ^ 2 * t)⁻¹ *
            Real.exp (-dist x₀ y₀ ^ 2 / (4 * σ ^ 2 * t)))))) ∧
      (∀ (De : ℝ → ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ), 0 < De t →
        (∀ ε, 0 < ε → Integrable (ν ε)) → (∀ ε, 0 < ε → ∀ z, 0 ≤ ν ε z) →
        (∀ ε, 0 < ε → ∀ z, ε < ‖z‖ → ν ε z = 0) → (∀ ε, 0 < ε → ∫ z, ν ε z = (2 * De t)⁻¹) →
        Tendsto (fun ε => ∫ ω, ν ε (X t ω - Y t ω) ∂P) (𝓝[>] 0)
          (𝓝 (planarCoalescenceIntensity σ (dist x₀ y₀) De t)))) ∧
    (∀ D : ℝ, 0 < D →
      ((fun t => planarCoalescenceIntensity σ (dist x₀ y₀) (fun _ => D) t) ~[atTop]
        fun t => (8 * Real.pi * D * σ ^ 2)⁻¹ * t⁻¹) ∧
      ∫⁻ t in Ioi 0, ENNReal.ofReal (planarCoalescenceIntensity σ (dist x₀ y₀) (fun _ => D) t) =
        ⊤) := by
  refine ⟨fun t ht => ?_, fun D hD => ⟨isEquivalent_planarCoalescenceIntensity_const hσ _ hD,
    lintegral_planarCoalescenceIntensity_const hσ _ hD⟩⟩
  have hc : 0 < σ ^ 2 * t := by positivity
  have hS : ((σ ^ 2 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul hc.le
  -- The separation of the two lineages.
  have hlaw : HasLaw (fun ω => X t ω - Y t ω)
      (multivariateGaussian (x₀ - y₀) ((2 * σ ^ 2 * t) • 1)) P := by
    have h := (hXY t ht).hasLaw_sub_multivariateGaussian hS hS (hX t ht) (hY t ht)
    rwa [← add_smul, show σ ^ 2 * t + σ ^ 2 * t = 2 * σ ^ 2 * t by ring] at h
  -- Its density.
  set p : EuclideanSpace ℝ (Fin 2) → ℝ := fun z => (4 * Real.pi * σ ^ 2 * t)⁻¹ *
    Real.exp (-‖z - (x₀ - y₀)‖ ^ 2 / (4 * σ ^ 2 * t)) with hp
  have hdens : multivariateGaussian (x₀ - y₀) ((2 * σ ^ 2 * t) • 1) =
      volume.withDensity (fun z => ENNReal.ofReal (p z)) := by
    rw [multivariateGaussian_eq_withDensity _ (Matrix.PosDef.one.smul (by positivity))]
    congr 1
    funext z
    rw [multivariateGaussianPDFReal_smul_one (by positivity), Fintype.card_fin,
      Real.sq_sqrt (by positivity)]
    congr 2
    · ring
    · congr 1
      ring
  have hp_nonneg : ∀ z, 0 ≤ p z := fun z => by positivity
  have hp_cont : Continuous p := by fun_prop
  have hp_bdd : ∀ z, ‖p z‖ ≤ (4 * Real.pi * σ ^ 2 * t)⁻¹ := by
    intro z
    rw [Real.norm_of_nonneg (hp_nonneg z), hp]
    exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by
      have : 0 < 4 * σ ^ 2 * t := by positivity
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (sq_nonneg _)) this.le))
  have hp0 : p 0 = (4 * Real.pi * σ ^ 2 * t)⁻¹ * Real.exp (-dist x₀ y₀ ^ 2 / (4 * σ ^ 2 * t)) := by
    simp only [hp, zero_sub, norm_neg, dist_eq_norm]
  -- The expected kernel is an integral against the density.
  have hexp : ∀ ν : EuclideanSpace ℝ (Fin 2) → ℝ, Integrable ν →
      ∫ ω, ν (X t ω - Y t ω) ∂P = ∫ z, p z * ν z := by
    intro ν hν
    have hmap := hlaw.map_eq
    rw [hdens] at hmap
    rw [← integral_map hlaw.aemeasurable
      (by rw [hmap]; exact hν.aestronglyMeasurable.mono_ac (withDensity_absolutelyContinuous _ _)),
      hmap]
    change ∫ z, ν z ∂(volume.withDensity fun z => (((p z).toNNReal : NNReal) : ENNReal)) = _
    rw [integral_withDensity_eq_integral_smul (hp_cont.measurable.real_toNNReal)]
    congr 1
    funext z
    rw [NNReal.smul_def, Real.coe_toNNReal _ (hp_nonneg z), smul_eq_mul]
  -- Kernels of fixed mass concentrating at the origin.
  have hkernel : ∀ (m : ℝ) (ν : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ),
      (∀ ε, 0 < ε → Integrable (ν ε)) → (∀ ε, 0 < ε → ∀ z, 0 ≤ ν ε z) →
      (∀ ε, 0 < ε → ∀ z, ε < ‖z‖ → ν ε z = 0) → (∀ ε, 0 < ε → ∫ z, ν ε z = m) →
      Tendsto (fun ε => ∫ ω, ν ε (X t ω - Y t ω) ∂P) (𝓝[>] 0) (𝓝 (m * p 0)) := by
    intro m ν hint hnn hsupp hmass
    have hm : 0 ≤ m := by
      rw [← hmass 1 one_pos]
      exact integral_nonneg (hnn 1 one_pos)
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro η hη
    have hη' : 0 < η / (m + 1) := div_pos hη (by linarith)
    obtain ⟨δ, hδ, hcont⟩ := Metric.continuousAt_iff.1 hp_cont.continuousAt (η / (m + 1)) hη'
    refine ⟨δ, hδ, fun {ε} (hε : 0 < ε) hεδ => ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hε] at hεδ
    have hpi : Integrable (fun z => p z * ν ε z) :=
      (hint ε hε).bdd_mul hp_cont.aestronglyMeasurable (ae_of_all _ hp_bdd)
    have hdiff : ∫ ω, ν ε (X t ω - Y t ω) ∂P - m * p 0 = ∫ z, (p z - p 0) * ν ε z := by
      rw [hexp _ (hint ε hε), ← hmass ε hε, ← integral_mul_const,
        ← integral_sub hpi ((hint ε hε).mul_const _)]
      congr 1
      funext z
      ring
    rw [Real.dist_eq, hdiff, ← Real.norm_eq_abs]
    calc ‖∫ z, (p z - p 0) * ν ε z‖
        ≤ ∫ z, η / (m + 1) * ν ε z := by
          refine norm_integral_le_of_norm_le ((hint ε hε).const_mul _) (ae_of_all _ fun z => ?_)
          rw [norm_mul, Real.norm_of_nonneg (hnn ε hε z)]
          by_cases hz : ‖z‖ ≤ ε
          · refine mul_le_mul_of_nonneg_right ?_ (hnn ε hε z)
            have := hcont (show dist z 0 < δ by rw [dist_zero_right]; linarith)
            rw [Real.dist_eq] at this
            exact this.le
          · rw [hsupp ε hε z (not_le.1 hz), mul_zero, mul_zero]
      _ = η / (m + 1) * m := by rw [integral_const_mul, hmass ε hε]
      _ < η := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
          nlinarith
  refine ⟨hlaw, hdens, fun m ν h1 h2 h3 h4 => ?_, fun De ν _ h1 h2 h3 h4 => ?_⟩
  · rw [← hp0]
    exact hkernel m ν h1 h2 h3 h4
  · have h := hkernel _ ν h1 h2 h3 h4
    rwa [hp0] at h

end Domains.Biology.PopulationGenetics.Coalescent.PlanarDiffusionCoalescence
