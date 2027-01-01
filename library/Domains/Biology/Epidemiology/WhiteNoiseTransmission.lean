/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ItoIntegral
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Process.Stopping
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import MathlibExt.Probability.ItoDensity
import MathlibExt.Probability.ItoIntegralContinuous
import MathlibExt.Probability.ItoIntegralProperties
import MathlibExt.Probability.SDE.TimeIntegrals
import Mathlib.MeasureTheory.Function.Floor

/-!
# Local solution of a white-noise transmission model

The coordinates are susceptible, infected, recovered, and environmental virus quantities,
in that order. Both noisy transmission rates are driven by the same real Brownian motion.

## Main definitions

* `WantedExt.Biology.WhiteNoiseTransmissionWanted.State`: the state space `ℝ⁴`.
* `WantedExt.Biology.WhiteNoiseTransmissionWanted.drift`: the drift of the system.
* `WantedExt.Biology.WhiteNoiseTransmissionWanted.diffusion`: its diffusion vector.
* `WantedExt.Biology.WhiteNoiseTransmissionWanted.stoppedDiffusion`: a diffusion coordinate switched
  off after a finite stopping time.
* `WantedExt.Biology.WhiteNoiseTransmissionWanted.IsLocalSolution`: continuous strong solutions on
  `[0, τ)`, specified by stopped Itô equations.
* `WantedExt.Biology.WhiteNoiseTransmissionWanted.IsExplosionTime`: at a finite lifetime the norm
  tends to infinity.

## Main results

* `WantedExt.Biology.WhiteNoiseTransmissionWanted.whiteNoiseTransmission_existsUnique`: the
  coefficients are locally Lipschitz, and every coordinatewise nonnegative initial state has a local
  solution up to an explosion time, which extends every other local solution.

## Proof

The coefficients are polynomials, hence locally Lipschitz, and the rest of the argument uses only
this. The coefficients clamped to the cube of half-width `ρ n = ‖x₀‖ + 1 + n` are bounded and
globally Lipschitz, so Picard iteration gives a global solution `X n`; let `σ n` be its exit time
from the ball of radius `ρ n`. A mean-square Volterra estimate shows that `X m` and `X n` agree up
to `σ m` for `m ≤ n`, so they glue to a process with lifetime `⨆ n, σ n`. The filtration is not
assumed complete: Itô integrals get progressive versions whose paths are continuous almost surely,
and exit times are read off from a countable dense set of times.

While the glued process stays in a fixed ball, its increments are those of a bounded drift integral
and of a continuous version of an Itô integral defined for all times. They are therefore small near
a finite lifetime, so the process cannot return to a ball infinitely often, and its norm tends to
infinity. The same mean-square estimate compares any other local solution with the processes `X n`.

Source: proof derived here for the local existence and uniqueness statement in
`WantedExt.Biology.WhiteNoiseTransmissionWanted` (T. Khan, G. Zaman and Y. El-Khatib, "Modeling
the dynamics of novel coronavirus (COVID-19) via stochastic epidemic model",
Results in Physics 24 (2021), 104004 (not read; unverified)).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped NNReal ENNReal

namespace WantedExt.Biology.WhiteNoiseTransmissionWanted

/-- The state `(s, i, r, w)` in `ℝ⁴`. -/
abbrev State := Fin 4 → ℝ

/-- The drift of the SIR model with an environmental reservoir: at `x = (s, i, r, w)`,
with `q = (β₁ i + β₂ w) s`, it is
`(recruitment - q - d s, q - (d + d₁ + σ) i, σ i - d r, α i - η w)`. -/
def drift (recruitment β₁ β₂ d d₁ σ α η : ℝ) (x : State) : State :=
  let q := (β₁ * x 1 + β₂ * x 3) * x 0
  ![recruitment - q - d * x 0, q - (d + d₁ + σ) * x 1,
    σ * x 1 - d * x 2, α * x 1 - η * x 3]

/-- The diffusion vector for one shared real Brownian motion: at `x = (s, i, r, w)`,
with `h = η₁ s i + η₂ s w`, it is `(-h, h, 0, 0)`. -/
def diffusion (η₁ η₂ : ℝ) (x : State) : State :=
  let h := η₁ * x 0 * x 1 + η₂ * x 0 * x 3
  ![-h, h, 0, 0]

open Classical in
/-- A diffusion coordinate switched off after the finite stopping time `θ`. -/
noncomputable def stoppedDiffusion {Ω : Type*} (g : State → State)
    (X : ℝ≥0 → Ω → State) (θ : Ω → ℝ≥0) (j : Fin 4) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if t ≤ θ ω then g (X t ω) j else 0

/-- `X` is a continuous strong local solution on `[0, τ)` of `dX = b(X) dt + g(X) dB`
with `X 0 = x₀`, specified by stopped Itô equations. `τ` is a stopping time and, almost surely,
`0 < τ`, `X 0 = x₀` and `X` is continuous on `[0, τ)`. There are finite stopping times `θ n`
that almost surely increase to `τ` and stay below it, such that each stopped process
`X^{θ n}` is progressive and almost surely continuous and, for every coordinate `j` and every
`t`, the stopped diffusion (`g (X u) j` for `u ≤ θ n`, `0` after) is square integrable and
Itô-approximable on `[0, t]`, `u ↦ b (X u) j` is almost surely interval integrable on
`[0, t ∧ θ n]`, and almost surely
`X (t ∧ θ n) j = x₀ j + ∫_0^{t ∧ θ n} b (X u) j du + ∫_0^t (stopped diffusion) dB`, the last
integral being the repository's `L²` Itô integral `itoIntegral`. Values of `X` at and after
`τ` have no role. -/
def IsLocalSolution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : ℝ≥0 → Ω → ℝ)
    (b g : State → State) (x₀ : State) (X : ℝ≥0 → Ω → State)
    (τ : Ω → WithTop ℝ≥0) : Prop :=
  IsStoppingTime F τ ∧
  (∀ᵐ ω ∂P, 0 < τ ω ∧ X 0 ω = x₀ ∧
    ContinuousOn (fun t ↦ X t ω) {t | (t : WithTop ℝ≥0) < τ ω}) ∧
  ∃ θ : ℕ → Ω → ℝ≥0,
    (∀ n, IsStoppingTime F (fun ω ↦ (θ n ω : WithTop ℝ≥0))) ∧
    (∀ᵐ ω ∂P, Monotone (fun n ↦ θ n ω) ∧
      (∀ n, (θ n ω : WithTop ℝ≥0) < τ ω) ∧
      Tendsto (fun n ↦ (θ n ω : WithTop ℝ≥0)) atTop (𝓝 (τ ω))) ∧
    ∀ n,
      IsProgressive F (stoppedProcess X (fun ω ↦ (θ n ω : WithTop ℝ≥0))) ∧
      (∀ᵐ ω ∂P, Continuous fun t ↦
        stoppedProcess X (fun ω ↦ (θ n ω : WithTop ℝ≥0)) t ω) ∧
      ∀ (j : Fin 4) (t : ℝ≥0),
        IsItoApproximable P F (stoppedDiffusion g X (θ n) j) t ∧
        (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t,
          ‖stoppedDiffusion g X (θ n) j u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞) ∧
        ∀ᵐ ω ∂P,
          IntervalIntegrable (fun u ↦ b (X u.toNNReal ω) j) volume
            0 (min t (θ n ω) : ℝ) ∧
          X (min t (θ n ω)) ω j = x₀ j +
            (∫ u in (0 : ℝ)..(min t (θ n ω) : ℝ), b (X u.toNNReal ω) j) +
            itoIntegral P F B (stoppedDiffusion g X (θ n) j) t ω

/-- A finite lifetime ends in explosion: the norm tends to infinity as time approaches it
from below. An infinite lifetime imposes no explosion condition. -/
def IsExplosionTime {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℝ≥0 → Ω → State) (τ : Ω → WithTop ℝ≥0) : Prop :=
  ∀ᵐ ω ∂P, ∀ T : ℝ≥0, τ ω = (T : WithTop ℝ≥0) →
    Tendsto (fun t ↦ ‖X t ω‖) (𝓝[<] T) atTop

/-! ### The Itô integral depends on the sample path of its integrand -/

section Ito

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

/-- `B` is a Brownian motion adapted to `F` whose increments are independent of the past. -/
private structure IsDriver (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ) :
    Prop where
  brownian : IsBrownianReal B P
  adapted : Adapted F B
  indep : ∀ s t : ℝ≥0, s ≤ t →
    Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P

/-- `H` is progressive and square integrable on every `(0, t] × Ω`. -/
private structure IsIntegrand (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (H : ℝ≥0 → Ω → ℝ) :
    Prop where
  prog : IsProgressive F H
  energy : ∀ t : ℝ≥0, ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖H u.toNNReal ω‖ₑ ^ 2) ∂P ≠ ∞

private theorem progressive_ofTime {f : ℝ≥0 → ℝ} (hf : Measurable f) :
    IsProgressive F (fun t _ ↦ f t) :=
  fun _ ↦ hf.comp (measurable_subtype_coe.comp measurable_fst)

private theorem progressive_comp {β γ : Type*} [MeasurableSpace β] [MeasurableSpace γ]
    {X : ℝ≥0 → Ω → β} (hX : IsProgressive F X) {f : β → γ} (hf : Measurable f) :
    IsProgressive F (fun t ω ↦ f (X t ω)) :=
  fun i ↦ hf.comp (hX i)

private theorem IsIntegrand.of_le {H K : ℝ≥0 → Ω → ℝ} (hK : IsIntegrand P F K)
    (hH : IsProgressive F H) (h : ∀ᵐ ω ∂P, ∀ u, |H u ω| ≤ |K u ω|) : IsIntegrand P F H := by
  refine ⟨hH, fun t ↦ ne_top_of_le_ne_top (hK.energy t) (lintegral_mono_ae ?_)⟩
  filter_upwards [h] with ω hω
  refine lintegral_mono fun u ↦ ?_
  gcongr
  exact eNorm_le_iff_norm_le.2 (hω _)

private theorem IsIntegrand.of_bounded [IsFiniteMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : IsProgressive F H) {C : ℝ}
    (h : ∀ᵐ ω ∂P, ∀ u, |H u ω| ≤ C) : IsIntegrand P F H := by
  refine IsIntegrand.of_le (K := fun _ _ ↦ C) ⟨isProgressive_const F C, fun t ↦ ?_⟩ hH ?_
  · simp [ENNReal.mul_eq_top]
  · filter_upwards [h] with ω hω u using (hω u).trans (le_abs_self C)

private theorem IsIntegrand.sub {H K : ℝ≥0 → Ω → ℝ} (hH : IsIntegrand P F H)
    (hK : IsIntegrand P F K) : IsIntegrand P F (fun u ω ↦ H u ω - K u ω) := by
  refine ⟨hH.prog.sub hK.prog, fun t ↦ ?_⟩
  have h := integrandDist_le (P := P) (IsProgressive.measurable_toNNReal hH.prog)
    (IsProgressive.measurable_toNNReal hK.prog) (Z := fun _ _ ↦ 0) measurable_const t
  refine ne_top_of_le_ne_top ?_ h
  have h1 := hH.energy t
  have h2 := hK.energy t
  simp only [integrandDist, sub_zero]
  exact ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top (by simp) h1, ENNReal.mul_ne_top (by simp) h2⟩

private theorem IsIntegrand.approximable [IsFiniteMeasure P] {H : ℝ≥0 → Ω → ℝ}
    (hH : IsIntegrand P F H) (t : ℝ≥0) : IsItoApproximable P F H t :=
  isItoApproximable_of_isProgressive hH.prog t (hH.energy t)

private theorem ito_sub [IsFiniteMeasure P] (hd : IsDriver P F B) {H K : ℝ≥0 → Ω → ℝ}
    (hH : IsIntegrand P F H) (hK : IsIntegrand P F K) (t : ℝ≥0) :
    itoIntegral P F B (fun u ω ↦ H u ω - K u ω) t =ᵐ[P]
      fun ω ↦ itoIntegral P F B H t ω - itoIntegral P F B K t ω := by
  have hneg : IsIntegrand P F ((-1 : ℝ) • K) :=
    hK.of_le (progressive_comp hK.prog (measurable_const_mul (-1 : ℝ)))
      (ae_of_all _ fun ω u ↦ by simp)
  have h1 := itoIntegral_add hd.brownian hd.adapted hd.indep hH.prog hneg.prog t (hH.energy t)
    (hneg.energy t)
  have h2 := itoIntegral_smul hd.brownian hd.adapted hd.indep hK.prog (-1) t (hK.energy t)
  have e : (fun u ω ↦ H u ω - K u ω) = H + (-1 : ℝ) • K := by
    ext u ω
    simp [sub_eq_add_neg]
  rw [e]
  filter_upwards [h1, h2] with ω a b
  rw [a, b]
  ring

/-- An event on which the integrals of approximating integrands vanish is, up to a null set, one
on which the integral of the limit vanishes. -/
private theorem ae_zero_of_tendsto (hd : IsDriver P F B) {H : ℝ≥0 → Ω → ℝ} {t : ℝ≥0}
    (hH : IsItoApproximable P F H t) {K : ℕ → ℝ≥0 → Ω → ℝ}
    (hK : ∀ n, IsItoApproximable P F (K n) t)
    (hlim : Tendsto (fun n ↦ integrandDist P (K n) H t) atTop (𝓝 0)) {p : Ω → Prop}
    (hp : ∀ n, ∀ᵐ ω ∂P, p ω → itoIntegral P F B (K n) t ω = 0) :
    ∀ᵐ ω ∂P, p ω → itoIntegral P F B H t ω = 0 := by
  have h1 : Tendsto (fun n ↦ itoIntegralL2 P F B (K n) t) atTop
      (𝓝 (itoIntegralL2 P F B H t)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h2 : ∀ n, dist (itoIntegralL2 P F B (K n) t) (itoIntegralL2 P F B H t) =
        √(integrandDist P (K n) H t).toReal := fun n ↦ by
      rw [integrandDist_eq_dist_sq_itoIntegralL2 hd.brownian.toIsPreBrownianReal hd.adapted
        hd.indep (hK n) hH, ENNReal.toReal_ofReal (sq_nonneg _), Real.sqrt_sq dist_nonneg]
    simpa [h2] using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim).sqrt
  obtain ⟨ns, -, hns⟩ := (tendstoInMeasure_of_tendsto_Lp h1).exists_seq_tendsto_ae
  filter_upwards [hns, ae_all_iff.2 hp, ae_all_iff.2 fun n ↦ itoIntegral_ae_eq P F B (K n) t,
    itoIntegral_ae_eq P F B H t] with ω a b c d hω
  have h0 : ∀ i, (itoIntegralL2 P F B (K (ns i)) t : Ω → ℝ) ω = 0 := fun i ↦ by
    rw [← c, b _ hω]
  rw [d]
  exact tendsto_nhds_unique a (by simp [h0])

private theorem delayedAverage_coeff_zero {H : ℝ≥0 → Ω → ℝ} (hH : IsProgressive F H) (M : ℝ)
    (t : ℝ≥0) (n : ℕ) {ω : Ω} (hω : ∀ u ∈ Set.Ioc 0 t, H u ω = 0) (i : Fin (n + 1)) :
    (delayedAverage hH M t n).coeff i ω = 0 := by
  change (if (i : ℕ) = 0 then 0 else _) = (0 : ℝ)
  split_ifs with hi
  · rfl
  have hn : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hi1 : (1 : ℝ) ≤ ((i : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi
  have hi2 : ((i : ℕ) : ℝ) ≤ (n : ℝ) + 1 := by exact_mod_cast i.2.le
  rw [setAverage_eq, integral_Icc_eq_integral_Ioc, setIntegral_eq_zero_of_forall_eq_zero,
    smul_zero]
  intro s hs
  have h0 : 0 < s := lt_of_le_of_lt
    (div_nonneg (mul_nonneg t.2 (sub_nonneg.2 hi1)) hn.le) hs.1
  have h1 : s ≤ t := hs.2.trans (by
    rw [div_le_iff₀ hn]
    exact mul_le_mul_of_nonneg_left hi2 t.2)
  have h2 : H s.toNNReal ω = 0 := hω _ ⟨Real.toNNReal_pos.2 h0, Real.toNNReal_le_iff_le_coe.2 h1⟩
  have h3 := abs_truncation_le_abs_self (H s.toNNReal) M ω
  rw [h2, abs_zero] at h3
  exact abs_nonpos_iff.1 h3

variable [IsProbabilityMeasure P]

/-- **Local property.** The Itô integral vanishes almost surely where the integrand does. -/
private theorem ito_local_zero (hd : IsDriver P F B) {H : ℝ≥0 → Ω → ℝ} (hH : IsIntegrand P F H)
    (t : ℝ≥0) :
    ∀ᵐ ω ∂P, (∀ u ∈ Set.Ioc 0 t, H u ω = 0) → itoIntegral P F B H t ω = 0 := by
  have hT : ∀ M : ℝ, IsIntegrand P F (fun u ↦ truncation (H u) M) := fun M ↦
    hH.of_le (IsProgressive.truncation hH.prog M)
      (ae_of_all _ fun ω u ↦ abs_truncation_le_abs_self _ _ _)
  refine ae_zero_of_tendsto hd (hH.approximable t)
    (K := fun M : ℕ ↦ fun u ↦ truncation (H u) M) (fun M ↦ (hT M).approximable t)
    (tendsto_integrandDist_truncation (IsProgressive.measurable_toNNReal hH.prog) t
      (hH.energy t)) fun M ↦ ?_
  refine ae_zero_of_tendsto hd ((hT M).approximable t)
    (K := fun n ↦ (delayedAverage hH.prog M t n).toProcess)
    (fun n ↦ isItoApproximable_toProcess P _ t)
    (tendsto_integrandDist_delayedAverage hH.prog M t) fun n ↦ ?_
  filter_upwards [itoIntegral_toProcess_ae_eq hd.brownian.toIsPreBrownianReal hd.adapted hd.indep
    (delayedAverage hH.prog M t n) t] with ω h hω
  rw [h, ElementaryIntegrand.itoIntegral]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [delayedAverage_coeff_zero hH.prog M t n hω i, zero_mul]

/-- The integrand `H` switched off after the deterministic time `s`. -/
private noncomputable def cutAfter (s : ℝ≥0) (H : ℝ≥0 → Ω → ℝ) (u : ℝ≥0) (ω : Ω) : ℝ :=
  (Set.Iic s).indicator (fun _ ↦ (1 : ℝ)) u * H u ω

omit [IsProbabilityMeasure P] in
private theorem IsIntegrand.cutAfter {H : ℝ≥0 → Ω → ℝ} (hH : IsIntegrand P F H) (s : ℝ≥0) :
    IsIntegrand P F (cutAfter s H) := by
  refine hH.of_le ((progressive_ofTime (measurable_const.indicator measurableSet_Iic)).mul
    hH.prog) (ae_of_all _ fun ω u ↦ ?_)
  by_cases h : u ≤ s <;> simp [WhiteNoiseTransmissionWanted.cutAfter, h]

/-- Switching an integrand off at time `s` freezes its Itô integral from `s` on. -/
private theorem ito_cutAfter (hd : IsDriver P F B) {H : ℝ≥0 → Ω → ℝ} (hH : IsIntegrand P F H)
    {s t : ℝ≥0} (hst : s ≤ t) :
    itoIntegral P F B (cutAfter s H) t =ᵐ[P] itoIntegral P F B H s := by
  have hB := hd.brownian.toIsPreBrownianReal
  have hG := hH.cutAfter s
  set M := itoIntegral P F B (cutAfter s H) with hMdef
  have hM : Martingale M F P :=
    martingale_itoIntegral_of_isProgressive hB hd.adapted hd.indep hG.prog hG.energy
  have hL : ∀ r, MemLp (M r) 2 P := fun r ↦ memLp_itoIntegral P F B _ r
  have hs : M s =ᵐ[P] itoIntegral P F B H s := by
    have h := itoIntegralL2_congr (P := P) hB hd.adapted hd.indep
      (H := cutAfter s H) (K := H) (t := s) fun u hu ω ↦ by simp [cutAfter, hu.2]
    filter_upwards [itoIntegral_ae_eq P F B (cutAfter s H) s, itoIntegral_ae_eq P F B H s]
      with ω a b
    rw [hMdef, a, b, h]
  refine EventuallyEq.trans ?_ hs
  have hsq : ∫ ω, M t ω ^ 2 ∂P = ∫ ω, M s ω ^ 2 ∂P := by
    have key : ∫⁻ ω, ‖M t ω‖ₑ ^ 2 ∂P = ∫⁻ ω, ‖M s ω‖ₑ ^ 2 ∂P := by
      rw [lintegral_itoIntegral_sq_of_isProgressive hB hd.adapted hd.indep hG.prog t (hG.energy t),
        lintegral_itoIntegral_sq_of_isProgressive hB hd.adapted hd.indep hG.prog s (hG.energy s)]
      refine lintegral_congr fun ω ↦ ?_
      have hz : ∫⁻ u in Set.Ioc (s : ℝ) t, ‖cutAfter s H u.toNNReal ω‖ₑ ^ 2 = 0 := by
        refine (setLIntegral_congr_fun (g := fun _ ↦ 0) measurableSet_Ioc fun u hu ↦ ?_).trans
          (by simp)
        have : ¬ u.toNNReal ≤ s := by
          rw [Real.toNNReal_le_iff_le_coe]
          exact not_le.2 hu.1
        simp [cutAfter, this]
      rw [← Set.Ioc_union_Ioc_eq_Ioc s.coe_nonneg (NNReal.coe_le_coe.2 hst),
        lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl), hz, add_zero]
    have conv : ∀ r, ∫ ω, M r ω ^ 2 ∂P = (∫⁻ ω, ‖M r ω‖ₑ ^ 2 ∂P).toReal := fun r ↦ by
      rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        ((hL r).aestronglyMeasurable.aemeasurable.pow_const 2).aestronglyMeasurable]
      congr 1
      refine lintegral_congr fun ω ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    rw [conv, conv, key]
  have hcross : ∫ ω, M s ω * M t ω ∂P = ∫ ω, M s ω ^ 2 ∂P := by
    have hint : Integrable (M s * M t) P := (hL s).integrable_mul (hL t)
    have h := condExp_mul_of_stronglyMeasurable_left (hM.1 s) hint (hM.integrable t)
    calc ∫ ω, M s ω * M t ω ∂P = ∫ ω, (P[M s * M t | F s]) ω ∂P := (integral_condExp (F.le s)).symm
      _ = ∫ ω, M s ω ^ 2 ∂P := by
        refine integral_congr_ae ?_
        filter_upwards [h, hM.2 s t hst] with ω a b
        rw [a, Pi.mul_apply, b, sq]
  have hzero : ∫ ω, (M t ω - M s ω) ^ 2 ∂P = 0 := by
    have e : ∀ ω, (M t ω - M s ω) ^ 2 = M t ω ^ 2 - 2 * (M s ω * M t ω) + M s ω ^ 2 :=
      fun ω ↦ by ring
    simp_rw [e]
    have i1 := (hL t).integrable_sq
    have i2 := (hL s).integrable_sq
    have i3 : Integrable (fun ω ↦ M s ω * M t ω) P := (hL s).integrable_mul (hL t)
    have i4 : Integrable (fun ω ↦ M t ω ^ 2 - 2 * (M s ω * M t ω)) P :=
      i1.sub (i3.const_mul 2)
    rw [integral_add i4 i2, integral_sub i1 (i3.const_mul 2), integral_const_mul, hsq, hcross]
    ring
  have hae := (integral_eq_zero_iff_of_nonneg (f := fun ω ↦ (M t ω - M s ω) ^ 2)
    (fun _ ↦ sq_nonneg _) ((hL t).sub (hL s)).integrable_sq).1 hzero
  filter_upwards [hae] with ω h
  exact sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h)

/-- Integrands that agree on `(s, t]` along a path have integrals with the same increment. -/
private theorem ito_increment_congr (hd : IsDriver P F B) {H K : ℝ≥0 → Ω → ℝ}
    (hH : IsIntegrand P F H) (hK : IsIntegrand P F K) {s t : ℝ≥0} (hst : s ≤ t) :
    ∀ᵐ ω ∂P, (∀ u ∈ Set.Ioc s t, H u ω = K u ω) →
      itoIntegral P F B H t ω - itoIntegral P F B H s ω =
        itoIntegral P F B K t ω - itoIntegral P F B K s ω := by
  have hD := hH.sub hK
  have hC := hD.cutAfter s
  filter_upwards [ito_local_zero hd (hD.sub hC) t, ito_sub hd hD hC t, ito_cutAfter hd hD hst,
    ito_sub hd hH hK t, ito_sub hd hH hK s] with ω h0 h1 h2 h3 h4 hω
  have h5 := h0 fun u hu ↦ by
    by_cases h : u ≤ s
    · simp [cutAfter, h]
    · simp [cutAfter, h, hω u ⟨not_le.1 h, hu.2⟩]
  rw [h1, h2, h3, h4] at h5
  linarith

/-- `M` is a progressive version of the Itô integral of `H` with almost surely continuous
paths. -/
private structure IsVersion (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B H M : ℝ≥0 → Ω → ℝ) :
    Prop where
  prog : IsProgressive F M
  cont : ∀ᵐ ω ∂P, Continuous fun t ↦ M t ω
  eq : ∀ t, M t =ᵐ[P] itoIntegral P F B H t

private theorem progressive_floor {Y : ℝ≥0 → Ω → ℝ} (hY : Adapted F Y) (n : ℕ) :
    IsProgressive F (fun t ω ↦ Y ((⌊((n : ℝ≥0) + 1) * t⌋₊ : ℝ≥0) / (n + 1)) ω) := by
  intro T
  have hg : Measurable[(⊤ : MeasurableSpace ℕ).prod (F T)]
      fun p : ℕ × Ω ↦ Y (min ((p.1 : ℝ≥0) / (n + 1)) T) p.2 :=
    @measurable_from_prod_countable_right ℕ Ω ℝ ⊤ (F T) _ _ _ _ fun k ↦
      (hY (min ((k : ℝ≥0) / (n + 1)) T)).mono (F.mono (min_le_right _ _)) le_rfl
  have hf : Measurable[Subtype.instMeasurableSpace.prod (F T),
      (⊤ : MeasurableSpace ℕ).prod (F T)]
      fun p : Set.Iic T × Ω ↦ (⌊((n : ℝ≥0) + 1) * (p.1 : ℝ≥0)⌋₊, p.2) :=
    Measurable.prodMk (Nat.measurable_floor.comp
      (measurable_const.mul (measurable_subtype_coe.comp measurable_fst))) measurable_snd
  convert hg.comp hf using 1
  ext p
  have h : (⌊((n : ℝ≥0) + 1) * (p.1 : ℝ≥0)⌋₊ : ℝ≥0) / (n + 1) ≤ T := by
    refine le_trans ?_ p.1.2
    rw [div_le_iff₀ (by positivity), mul_comm (p.1 : ℝ≥0)]
    exact Nat.floor_le zero_le
  simp [min_eq_left h]

private theorem natFloor_coe (x : ℝ≥0) : ⌊(x : ℝ)⌋₊ = ⌊x⌋₊ :=
  eq_of_forall_le_iff fun k ↦ by
    rw [Nat.le_floor_iff x.coe_nonneg, Nat.le_floor_iff zero_le, ← NNReal.coe_le_coe,
      NNReal.coe_natCast]

private theorem tendsto_floor (t : ℝ≥0) :
    Tendsto (fun n : ℕ ↦ (⌊((n : ℝ≥0) + 1) * t⌋₊ : ℝ≥0) / (n + 1)) atTop (𝓝 t) := by
  have h := (tendsto_nat_floor_mul_div_atTop (R := ℝ) t.coe_nonneg).comp
    (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop)
  rw [← NNReal.tendsto_coe]
  refine h.congr fun n ↦ ?_
  have e : (((n : ℝ≥0) + 1) * t : ℝ≥0) = ((t : ℝ) * ((n : ℝ) + 1)) := by push_cast; ring
  simp only [Function.comp_apply, NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_add,
    NNReal.coe_one]
  rw [← natFloor_coe, e]

omit [IsProbabilityMeasure P] in
/-- Every integrand has a progressive version of its Itô integral with almost surely continuous
paths, for the given filtration and without completing it. -/
private theorem exists_version (hd : IsDriver P F B) {H : ℝ≥0 → Ω → ℝ} (hH : IsIntegrand P F H) :
    ∃ M, IsVersion P F B H M := by
  obtain ⟨J, hJc, hJ⟩ := itoIntegral_continuous_modification hd.brownian hd.adapted hd.indep
    hH.prog hH.energy
  set I := itoIntegral P F B H
  have hI : Adapted F I := fun t ↦ ((martingale_itoIntegral_of_isProgressive
    hd.brownian.toIsPreBrownianReal hd.adapted hd.indep hH.prog hH.energy).1 t).measurable
  let M : ℝ≥0 → Ω → ℝ := fun t ω ↦
    limsup (fun n : ℕ ↦ I ((⌊((n : ℝ≥0) + 1) * t⌋₊ : ℝ≥0) / (n + 1)) ω) atTop
  have hMJ : ∀ᵐ ω ∂P, ∀ t, M t ω = J t ω := by
    filter_upwards [ae_all_iff.2 fun n : ℕ ↦ ae_all_iff.2 fun k : ℕ ↦
      hJ ((k : ℝ≥0) / (n + 1))] with ω hω t
    refine Tendsto.limsup_eq ?_
    simp_rw [← hω]
    exact ((hJc ω).tendsto t).comp (tendsto_floor t)
  refine ⟨M, fun T ↦ ?_, ?_, fun t ↦ ?_⟩
  · exact Measurable.limsup fun n ↦ progressive_floor hI n T
  · filter_upwards [hMJ] with ω hω
    simpa only [hω] using hJc ω
  · filter_upwards [hMJ, hJ t] with ω h1 h2
    rw [h1, h2]

private theorem Icc_subset_of_dense {D : Set ℝ≥0} (hD : Dense D) {C : Set ℝ≥0} (hC : IsClosed C)
    {u v : ℝ≥0} (huv : u < v) (h : ∀ p ∈ D, u < p → p < v → p ∈ C) : Set.Icc u v ⊆ C := by
  rw [← closure_Ioo huv.ne]
  refine closure_minimal ((hD.open_subset_closure_inter isOpen_Ioo).trans ?_) hC
  exact closure_minimal (fun p hp ↦ h p hp.2 hp.1.1 hp.1.2) hC

/-- Outside one null set, two integrands that agree along a path on an interval `(u, v)` have
continuous versions with the same increment over it, for all `u ≤ v` at once. -/
private theorem version_increment_congr (hd : IsDriver P F B) {H K M N : ℝ≥0 → Ω → ℝ}
    (hH : IsIntegrand P F H) (hK : IsIntegrand P F K) (hM : IsVersion P F B H M)
    (hN : IsVersion P F B K N) :
    ∀ᵐ ω ∂P, ∀ u v, u ≤ v → (∀ s, u < s → s < v → H s ω = K s ω) →
      M v ω - M u ω = N v ω - N u ω := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hcount : ∀ᵐ ω ∂P, ∀ p ∈ D, ∀ q ∈ D, p ≤ q → (∀ u ∈ Set.Ioc p q, H u ω = K u ω) →
      M q ω - M p ω = N q ω - N p ω := by
    refine (ae_ball_iff hDc).2 fun p _ ↦ (ae_ball_iff hDc).2 fun q _ ↦ ?_
    by_cases hpq : p ≤ q
    · filter_upwards [ito_increment_congr hd hH hK hpq, hM.eq p, hM.eq q, hN.eq p, hN.eq q]
        with ω h h1 h2 h3 h4 _ hω
      rw [h1, h2, h3, h4]
      exact h hω
    · exact ae_of_all _ fun ω h ↦ absurd h hpq
  filter_upwards [hcount, hM.cont, hN.cont] with ω hω hMc hNc u v huv heq
  rcases huv.eq_or_lt with rfl | huv
  · simp
  obtain ⟨m, hmD, hum, hmv⟩ := hDd.exists_between huv
  have hsub := Icc_subset_of_dense hDd (C := {x | M x ω - N x ω = M m ω - N m ω})
    (isClosed_eq (hMc.sub hNc) continuous_const) huv fun p hp hup hpv ↦ by
      rcases le_total p m with h | h
      · have := hω p hp m hmD h fun s hs ↦ heq s (hup.trans hs.1) (hs.2.trans_lt hmv)
        change M p ω - N p ω = M m ω - N m ω
        linarith
      · have := hω m hmD p hp h fun s hs ↦ heq s (hum.trans hs.1) (hs.2.trans_lt hpv)
        change M p ω - N p ω = M m ω - N m ω
        linarith
  have h1 : M u ω - N u ω = M m ω - N m ω := hsub ⟨le_rfl, huv.le⟩
  have h2 : M v ω - N v ω = M m ω - N m ω := hsub ⟨huv.le, le_rfl⟩
  linarith

private theorem IsVersion.zero (hd : IsDriver P F B) {H M : ℝ≥0 → Ω → ℝ}
    (hH : IsIntegrand P F H) (hM : IsVersion P F B H M) : ∀ᵐ ω ∂P, M 0 ω = 0 := by
  filter_upwards [hM.eq 0, ito_local_zero hd hH 0] with ω h1 h2
  rw [h1, h2 (by simp)]

end Ito

/-! ### Exit times of almost surely continuous processes -/

section Exit

/-- The restriction of `f` to `D ∩ [0, t]` is uniformly continuous. -/
private def Regular (D : Set ℝ≥0) (f : ℝ≥0 → ℝ) (t : ℝ≥0) : Prop :=
  ∀ k : ℕ, ∃ m : ℕ, ∀ p ∈ D, ∀ q ∈ D, p ≤ t → q ≤ t → dist p q < 1 / ((m : ℝ) + 1) →
    |f p - f q| ≤ 1 / ((k : ℝ) + 1)

/-- Up to time `t`, the values of `f` on `D` seen before any irregularity stay away from `R`. -/
private def Safe (D : Set ℝ≥0) (f : ℝ≥0 → ℝ) (R : ℝ) (t : ℝ≥0) : Prop :=
  ∃ k : ℕ, ∀ q ∈ D, q ≤ t → Regular D f q → f q ≤ R - 1 / ((k : ℝ) + 1)

private theorem Regular.anti {D : Set ℝ≥0} {f : ℝ≥0 → ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (h : Regular D f t) : Regular D f s := fun k ↦ by
  obtain ⟨m, hm⟩ := h k
  exact ⟨m, fun p hp q hq hps hqs ↦ hm p hp q hq (hps.trans hst) (hqs.trans hst)⟩

private theorem Safe.anti {D : Set ℝ≥0} {f : ℝ≥0 → ℝ} {R : ℝ} {s t : ℝ≥0} (hst : s ≤ t)
    (h : Safe D f R t) : Safe D f R s := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k, fun q hq hqs ↦ hk q hq (hqs.trans hst)⟩

private theorem regular_of_continuous {D : Set ℝ≥0} {f : ℝ≥0 → ℝ} (hf : Continuous f)
    (t : ℝ≥0) : Regular D f t := fun k ↦ by
  have h := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).uniformContinuousOn_of_continuous
    hf.continuousOn
  obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.1 h (1 / ((k : ℝ) + 1)) (by positivity)
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hδ
  refine ⟨m, fun p _ q _ hp hq hpq ↦ ?_⟩
  rw [← Real.dist_eq]
  exact (h p ⟨zero_le, hp⟩ q ⟨zero_le, hq⟩ (hpq.trans hm)).le

/-- `D` contains points at or just before every time. -/
private def LeftDense (D : Set ℝ≥0) : Prop :=
  ∀ t : ℝ≥0, ∀ ε : ℝ, 0 < ε → ∃ q ∈ D, q ≤ t ∧ dist t q < ε

private theorem leftDense_insert_zero {D : Set ℝ≥0} (hD : Dense D) : LeftDense (insert 0 D) := by
  intro t ε hε
  rcases eq_or_ne t 0 with rfl | ht
  · exact ⟨0, Set.mem_insert _ _, le_rfl, by simpa using hε⟩
  have hlt : t - ε.toNNReal < t :=
    tsub_lt_self (pos_iff_ne_zero.2 ht) (Real.toNNReal_pos.2 hε)
  obtain ⟨q, hq, h1, h2⟩ := hD.exists_between hlt
  refine ⟨q, Set.mem_insert_of_mem _ hq, h2.le, ?_⟩
  have h3 : t < q + ε.toNNReal := lt_add_of_tsub_lt_right h1
  have h4 : (t : ℝ) < q + ε := by
    have := NNReal.coe_lt_coe.2 h3
    rwa [NNReal.coe_add, Real.coe_toNNReal _ hε.le] at this
  rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h2.le))]
  linarith

private theorem LeftDense.mem_of_isClosed {D : Set ℝ≥0} (hD : LeftDense D) {C : Set ℝ≥0}
    (hC : IsClosed C) {t : ℝ≥0} (h : ∀ q ∈ D, q ≤ t → q ∈ C) {s : ℝ≥0} (hs : s ≤ t) : s ∈ C := by
  have hmem : s ∈ closure {q | q ∈ D ∧ q ≤ s} := Metric.mem_closure_iff.2 fun ε hε ↦ by
    obtain ⟨q, hq, h1, h2⟩ := hD s ε hε
    exact ⟨q, ⟨hq, h1⟩, h2⟩
  have hsub : {q | q ∈ D ∧ q ≤ s} ⊆ C := fun q hq ↦ h q hq.1 (hq.2.trans hs)
  exact closure_minimal hsub hC hmem

private theorem Safe.exists_gt {D : Set ℝ≥0} (hD : LeftDense D) {f : ℝ≥0 → ℝ} {R : ℝ} {t : ℝ≥0}
    (h : Safe D f R t) : ∃ t' > t, Safe D f R t' := by
  obtain ⟨k, hk⟩ := h
  by_cases hr : ∃ t₁, t < t₁ ∧ Regular D f t₁
  · obtain ⟨t₁, ht₁, hreg⟩ := hr
    obtain ⟨m, hm⟩ := hreg (2 * k + 1)
    have hδ : (0 : ℝ≥0) < 1 / (2 * ((m : ℝ≥0) + 1)) := by positivity
    obtain ⟨p, hpD, hpt, hd⟩ := hD t (1 / (2 * ((m : ℝ) + 1))) (by positivity)
    have e : (1 : ℝ) / (((2 * k + 1 : ℕ) : ℝ) + 1) = 1 / ((k : ℝ) + 1) / 2 := by
      push_cast
      field_simp
      ring
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    refine ⟨min t₁ (t + 1 / (2 * ((m : ℝ≥0) + 1))), lt_min ht₁ (lt_add_of_pos_right t hδ),
      2 * k + 1, fun q hq hqt hqr ↦ ?_⟩
    rw [e]
    rcases le_or_gt q t with h | h
    · linarith [hk q hq h hqr]
    · have h1 : dist q p < 1 / ((m : ℝ) + 1) := by
        have hq' : (q : ℝ) ≤ t + 1 / (2 * ((m : ℝ) + 1)) := by
          exact_mod_cast hqt.trans (min_le_right _ _)
        have h2 : dist q t ≤ 1 / (2 * ((m : ℝ) + 1)) := by
          rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 h.le))]
          linarith
        have h3 : (1 : ℝ) / ((m : ℝ) + 1) =
            1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) := by
          field_simp
          ring
        linarith [dist_triangle q t p]
      have h2 := hm q hq p hpD (hqt.trans (min_le_left _ _)) (hpt.trans ht₁.le) h1
      rw [e] at h2
      linarith [(abs_le.1 h2).2, hk p hpD hpt (hreg.anti (hpt.trans ht₁.le))]
  · push Not at hr
    exact ⟨t + 1, lt_add_of_pos_right t one_pos, k, fun q hq _ hqr ↦
      hk q hq (not_lt.1 fun h ↦ hr q h hqr) hqr⟩

private theorem safe_iff {D : Set ℝ≥0} (hD : LeftDense D) {f : ℝ≥0 → ℝ} (hf : Continuous f)
    {R : ℝ} {t : ℝ≥0} : Safe D f R t ↔ ∀ s ≤ t, f s < R := by
  constructor
  · rintro ⟨k, hk⟩ s hs
    have hk0 : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
    have := hD.mem_of_isClosed (C := {x | f x ≤ R - 1 / ((k : ℝ) + 1)})
      (isClosed_le hf continuous_const) (fun q hq hqt ↦ hk q hq hqt (regular_of_continuous hf q)) hs
    change f s ≤ _ at this
    linarith
  · intro h
    obtain ⟨x, hx, hmax⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_isMaxOn
      ⟨0, le_rfl, zero_le⟩ hf.continuousOn
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (h x hx.2))
    refine ⟨k, fun q _ hq _ ↦ ?_⟩
    have : f q ≤ f x := hmax ⟨zero_le, hq⟩
    linarith

private theorem measurableSet_regular {Ω : Type*} {m : MeasurableSpace Ω} {z : ℝ≥0 → Ω → ℝ}
    {D : Set ℝ≥0} (hD : D.Countable) {t : ℝ≥0} (hz : ∀ p ≤ t, Measurable (z p)) :
    MeasurableSet {ω | Regular D (z · ω) t} := by
  simp only [Regular, Set.ofPred_forall, Set.ofPred_exists]
  refine .iInter fun k ↦ .iUnion fun m ↦ .biInter hD fun p _ ↦ .biInter hD fun q _ ↦
    .iInter fun hp ↦ .iInter fun hq ↦ .iInter fun _ ↦ ?_
  exact measurableSet_le (continuous_abs.measurable.comp ((hz p hp).sub (hz q hq)))
    measurable_const

private theorem measurableSet_safe {Ω : Type*} {m : MeasurableSpace Ω} {z : ℝ≥0 → Ω → ℝ}
    {D : Set ℝ≥0} (hD : D.Countable) {t : ℝ≥0} (hz : ∀ p ≤ t, Measurable (z p)) (R : ℝ) :
    MeasurableSet {ω | Safe D (z · ω) R t} := by
  simp only [Safe, Set.ofPred_forall, Set.ofPred_exists]
  refine .iUnion fun k ↦ .biInter hD fun q _ ↦ .iInter fun hq ↦ ?_
  have h1 := measurableSet_regular hD fun p hp ↦ hz p (hp.trans hq)
  have h2 : MeasurableSet {ω | z q ω ≤ R - 1 / ((k : ℝ) + 1)} :=
    measurableSet_le (hz q hq) measurable_const
  convert h1.compl.union h2 using 1
  ext ω
  simp only [Set.mem_union, Set.mem_compl_iff, Set.mem_ofPred_eq, imp_iff_not_or]

/-- The infimum of the times at which a predicate `p` fails. -/
private noncomputable def firstFailure (p : ℝ≥0 → Prop) : WithTop ℝ≥0 :=
  sInf ((fun t : ℝ≥0 ↦ (t : WithTop ℝ≥0)) '' {t | ¬ p t})

private theorem firstFailure_le_iff {p : ℝ≥0 → Prop} (hanti : ∀ s t, s ≤ t → p t → p s)
    (hopen : ∀ t, p t → ∃ t' > t, p t') (t : ℝ≥0) :
    firstFailure p ≤ (t : WithTop ℝ≥0) ↔ ¬ p t := by
  refine ⟨fun h hp ↦ ?_, fun h ↦ sInf_le ⟨t, h, rfl⟩⟩
  obtain ⟨t', ht', hp'⟩ := hopen t hp
  have h1 : (t' : WithTop ℝ≥0) ≤ firstFailure p := le_sInf (by
    rintro _ ⟨s, hs, rfl⟩
    exact WithTop.coe_le_coe.2 (not_lt.1 fun hlt ↦ hs (hanti s t' hlt.le hp')))
  exact absurd (WithTop.coe_le_coe.1 (h1.trans h)) (not_le.2 ht')

/-- An adapted process with almost surely continuous paths has, for the given filtration, a
stopping time that is almost surely the first time at which the process reaches the level `R`. -/
private theorem exists_exit_time {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {F : Filtration ℝ≥0 mΩ} {z : ℝ≥0 → Ω → ℝ} (hz : Adapted F z)
    (hc : ∀ᵐ ω ∂P, Continuous fun t ↦ z t ω) (R : ℝ) :
    ∃ σ : Ω → WithTop ℝ≥0, IsStoppingTime F σ ∧ ∀ᵐ ω ∂P,
      (∀ t : ℝ≥0, (t : WithTop ℝ≥0) < σ ω → z t ω < R) ∧
      ∀ T : ℝ≥0, σ ω = (T : WithTop ℝ≥0) → R ≤ z T ω := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hD := leftDense_insert_zero hDd
  have hDc' := hDc.insert 0
  have hiff : ∀ ω (t : ℝ≥0), firstFailure (Safe (insert 0 D) (z · ω) R) ≤ (t : WithTop ℝ≥0) ↔
      ¬ Safe (insert 0 D) (z · ω) R t := fun ω ↦
    firstFailure_le_iff (fun _ _ h ↦ Safe.anti h) fun _ h ↦ h.exists_gt hD
  refine ⟨fun ω ↦ firstFailure (Safe (insert 0 D) (z · ω) R), fun t ↦ ?_, ?_⟩
  · simp_rw [hiff]
    exact (measurableSet_safe hDc' (fun p hp ↦ (hz p).mono (F.mono hp) le_rfl) R).compl
  · filter_upwards [hc] with ω hω
    have hsafe : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < firstFailure (Safe (insert 0 D) (z · ω) R) →
        z t ω < R := fun t ht ↦
      (safe_iff hD hω).1 (not_not.1 fun h ↦ (not_le.2 ht) ((hiff ω t).2 h)) t le_rfl
    refine ⟨hsafe, fun T hT ↦ not_lt.1 fun hlt ↦ (hiff ω T).1 hT.le ((safe_iff hD hω).2 ?_)⟩
    intro s hs
    rcases hs.eq_or_lt with rfl | hs
    · exact hlt
    · exact hsafe s (hT ▸ WithTop.coe_lt_coe.2 hs)

end Exit

/-! ### Estimates for the Picard iteration -/

section Estimates

/-- Iterating a Volterra inequality gains a factor `4` at each step. -/
private theorem iterate_bound {φ : ℕ → ℝ≥0 → ℝ≥0∞} {C M T : ℝ≥0} (h0 : ∀ t ≤ T, φ 0 t ≤ M)
    (hs : ∀ k, ∀ t ≤ T, φ (k + 1) t ≤ C * ∫⁻ u in Set.Ioc (0 : ℝ) t, φ k u.toNNReal) (k : ℕ) :
    ∀ t ≤ T, φ k t ≤ ENNReal.ofReal (M * Real.exp (4 * C * t) / 4 ^ k) := by
  induction k with
  | zero =>
    intro t ht
    refine (h0 t ht).trans ?_
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have : 1 ≤ Real.exp (4 * C * t) := Real.one_le_exp (by positivity)
    have hM : (0 : ℝ) ≤ M := M.2
    simp only [pow_zero, div_one]
    nlinarith
  | succ k ih =>
    intro t ht
    have hcont : Continuous fun u : ℝ ↦ (M : ℝ) * Real.exp (4 * C * u) / 4 ^ k := by fun_prop
    have hint : ∫ u in (0 : ℝ)..t, 4 * (C : ℝ) * Real.exp (4 * C * u) =
        Real.exp (4 * C * t) - 1 := by
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun u ↦ Real.exp (4 * C * u))]
      · simp
      · intro u _
        have := ((hasDerivAt_id u).const_mul (4 * (C : ℝ))).exp
        simpa [mul_comm] using this
      · exact (by fun_prop : Continuous fun u : ℝ ↦
          4 * (C : ℝ) * Real.exp (4 * C * u)).intervalIntegrable _ _
    calc φ (k + 1) t ≤ C * ∫⁻ u in Set.Ioc (0 : ℝ) t, φ k u.toNNReal := hs k t ht
      _ ≤ C * ∫⁻ u in Set.Ioc (0 : ℝ) t, ENNReal.ofReal (M * Real.exp (4 * C * u) / 4 ^ k) := by
        refine mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc fun u hu ↦ ?_)
        have h := ih u.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans ht)
        rwa [Real.coe_toNNReal _ hu.1.le] at h
      _ = ENNReal.ofReal (C * ∫ u in (0 : ℝ)..t, (M : ℝ) * Real.exp (4 * C * u) / 4 ^ k) := by
        rw [ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_coe_nnreal,
          intervalIntegral.integral_of_le t.coe_nonneg, ofReal_integral_eq_lintegral_ofReal
          (hcont.integrableOn_Ioc) (ae_of_all _ fun u ↦ by positivity)]
      _ ≤ ENNReal.ofReal (M * Real.exp (4 * C * t) / 4 ^ (k + 1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have e : (C : ℝ) * ∫ u in (0 : ℝ)..t, (M : ℝ) * Real.exp (4 * C * u) / 4 ^ k =
            (M : ℝ) / 4 ^ (k + 1) * (Real.exp (4 * C * t) - 1) := by
          rw [← hint, ← intervalIntegral.integral_const_mul,
            ← intervalIntegral.integral_const_mul]
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          field_simp
          ring
        rw [e, mul_sub, mul_one, div_mul_eq_mul_div]
        exact sub_le_self _ (by positivity)

private theorem sq_lintegral_le {α : Type*} [MeasurableSpace α] (μ : Measure α) {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) : (∫⁻ x, f x ∂μ) ^ 2 ≤ μ Set.univ * ∫⁻ x, f x ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf
    (aemeasurable_const (b := (1 : ℝ≥0∞)))
  have h' : ∫⁻ x, f x ∂μ ≤
      (∫⁻ x, f x ^ 2 ∂μ) ^ (2⁻¹ : ℝ) * (μ Set.univ) ^ (2⁻¹ : ℝ) := by
    simpa using h
  have e : ∀ x : ℝ≥0∞, (x ^ (2⁻¹ : ℝ)) ^ 2 = x := fun x ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc (∫⁻ x, f x ∂μ) ^ 2
      ≤ ((∫⁻ x, f x ^ 2 ∂μ) ^ (2⁻¹ : ℝ) * (μ Set.univ) ^ (2⁻¹ : ℝ)) ^ 2 := by gcongr
    _ = μ Set.univ * ∫⁻ x, f x ^ 2 ∂μ := by rw [mul_pow, e, e, mul_comm]

private theorem enorm_integral_sq_le {f : ℝ → ℝ} (hf : Measurable f) (t : ℝ≥0) :
    ‖∫ u in (0 : ℝ)..t, f u‖ₑ ^ 2 ≤ t * ∫⁻ u in Set.Ioc (0 : ℝ) t, ‖f u‖ₑ ^ 2 := by
  rw [intervalIntegral.integral_of_le t.coe_nonneg]
  calc ‖∫ u in Set.Ioc (0 : ℝ) t, f u‖ₑ ^ 2
      ≤ (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖f u‖ₑ) ^ 2 := by
        gcongr
        exact eNorm_integral_le_lintegral_eNorm _
    _ ≤ _ := by
        simpa using sq_lintegral_le (volume.restrict (Set.Ioc (0 : ℝ) t)) hf.eNorm.aemeasurable

private theorem eLpNorm_two_sq {Ω E : Type*} [NormedAddCommGroup E] {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {f : Ω → E} (hf : AEStronglyMeasurable f P) :
    eLpNorm f 2 P ^ 2 = ∫⁻ ω, ‖f ω‖ₑ ^ 2 ∂P := by
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := P) (f := f) (p := 2) two_ne_zero
  simpa [hf] using h

/-- Square integrable functions whose successive distances decay geometrically converge almost
surely, and in mean square at the same rate. -/
private theorem geometric_limit {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {f : ℕ → Ω → State} (hf : ∀ k, MemLp (f k) 2 P) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k, ∫⁻ ω, ‖f (k + 1) ω - f k ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal (c ^ 2 / 4 ^ k)) :
    (∀ᵐ ω ∂P, ∃ l, Tendsto (fun k ↦ f k ω) atTop (𝓝 l)) ∧
      ∀ g : Ω → State, (∀ᵐ ω ∂P, Tendsto (fun k ↦ f k ω) atTop (𝓝 (g ω))) →
        ∀ k, ∫⁻ ω, ‖f k ω - g ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((2 * c) ^ 2 / 4 ^ k) := by
  have hpow : ∀ k : ℕ, ((2 : ℝ) ^ k) ^ 2 = 4 ^ k := fun k ↦ by
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  let G : ℕ → Lp State 2 P := fun k ↦ (hf k).toLp (f k)
  have hedist : ∀ k l, edist (G k) (G l) = eLpNorm (f k - f l) 2 P := fun k l ↦
    Lp.edist_toLp_toLp _ _ _ _
  have hstep : ∀ k, dist (G k) (G (k + 1)) ≤ 2 * c / 2 / 2 ^ k := fun k ↦ by
    rw [mul_div_cancel_left₀ _ (two_ne_zero' ℝ), dist_comm]
    refine (edist_le_ofReal (by positivity)).1 ?_
    rw [hedist, ← ENNReal.pow_le_pow_left_iff two_ne_zero,
      eLpNorm_two_sq ((hf (k + 1)).aestronglyMeasurable.sub (hf k).aestronglyMeasurable),
      ← ENNReal.ofReal_pow (by positivity), div_pow, hpow]
    exact h k
  obtain ⟨g₀, hg₀⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric_two hstep)
  have hdist : ∀ k, dist (G k) g₀ ≤ 2 * c / 2 ^ k :=
    dist_le_of_le_geometric_two_of_tendsto hstep hg₀
  refine ⟨?_, fun g hg k ↦ ?_⟩
  · refine Lp.ae_tendsto_of_cauchy_eLpNorm (p := 2) (fun k ↦ (hf k).aestronglyMeasurable)
      (by norm_num)
      (B := fun N ↦ ENNReal.ofReal ((4 * c + 1) * (1 / 2) ^ N))
      (Summable.tsum_ofReal_ne_top (summable_geometric_two.mul_left _)) fun N n m hn hm ↦ ?_
    rw [← hedist, edist_dist]
    refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
    have h1 : ∀ j, N ≤ j → dist (G j) g₀ ≤ 2 * c * (1 / 2) ^ N := fun j hj ↦ by
      refine (hdist j).trans ?_
      rw [div_eq_mul_one_div, ← one_div_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hj) (by positivity)
    have h2 : (0 : ℝ) < (1 / 2) ^ N := by positivity
    nlinarith [dist_triangle_right (G n) (G m) g₀, h1 n hn, h1 m hm]
  · obtain ⟨ns, hns, hlim⟩ := (tendstoInMeasure_of_tendsto_Lp hg₀).exists_seq_tendsto_ae
    have hgg : g₀ =ᵐ[P] g := by
      filter_upwards [hlim, hg, ae_all_iff.2 fun k ↦ (hf k).coeFn_toLp] with ω h1 h2 h3
      refine tendsto_nhds_unique h1 ?_
      simp only [G, h3]
      exact h2.comp hns.tendsto_atTop
    have e : ∫⁻ ω, ‖f k ω - g ω‖ₑ ^ 2 ∂P = edist (G k) g₀ ^ 2 := by
      rw [Lp.edist_def,
        eLpNorm_two_sq ((Lp.aestronglyMeasurable _).sub (Lp.aestronglyMeasurable _))]
      refine lintegral_congr_ae ?_
      filter_upwards [hgg, (hf k).coeFn_toLp] with ω h1 h2
      simp only [Pi.sub_apply, G, h1, h2]
    rw [e, edist_dist, ← ENNReal.ofReal_pow dist_nonneg, ← hpow, ← div_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ dist_nonneg (hdist k) 2)

/-- The coordinatewise truncation of a state to `[-R, R]⁴`. -/
private def clamp (R : ℝ) (x : State) : State := fun j ↦ max (-R) (min R (x j))

private theorem clamp_eq {R : ℝ} {x : State} (h : ‖x‖ ≤ R) : clamp R x = x := by
  ext j
  have := abs_le.1 ((norm_le_pi_norm x j).trans h)
  simp [clamp, this.1, this.2]

private theorem norm_clamp_le {R : ℝ} (hR : 0 ≤ R) (x : State) : ‖clamp R x‖ ≤ R :=
  (pi_norm_le_iff_of_nonneg hR).2 fun j ↦ abs_le.2
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩

private theorem lipschitz_clamp (R : ℝ) : LipschitzWith 1 (clamp R) :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    intro j
    have h := ((LipschitzWith.id (α := ℝ)).const_min R).const_max (-R)
    refine (h.dist_le_mul (x j) (y j)).trans ?_
    simpa using dist_le_pi_dist x y j

/-- `f` is bounded by `C` and Lipschitz with constant `L`. -/
private structure IsTame (f : State → State) (L : ℝ≥0) (C : ℝ) : Prop where
  lip : LipschitzWith L f
  bdd : ∀ x, ‖f x‖ ≤ C

private theorem exists_isTame_clamp {f : State → State} (hf : LocallyLipschitz f) {R : ℝ}
    (hR : 0 ≤ R) : ∃ L C, IsTame (fun x ↦ f (clamp R x)) L C := by
  have hK : IsCompact (Metric.closedBall (0 : State) R) := isCompact_closedBall 0 R
  have hmem : ∀ x, clamp R x ∈ Metric.closedBall (0 : State) R := fun x ↦
    mem_closedBall_zero_iff.2 (norm_clamp_le hR x)
  obtain ⟨L, hL⟩ := (hf.locallyLipschitzOn
    (s := Metric.closedBall 0 R)).exists_lipschitzOnWith_of_compact hK
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuous.continuousOn
  refine ⟨L, C, fun x y ↦ (hL (hmem x) (hmem y)).trans ?_, fun x ↦ hC _ (hmem x)⟩
  gcongr
  simpa using lipschitz_clamp R x y

end Estimates

/-! ### Global solutions for bounded Lipschitz coefficients -/

section Global

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
  {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ}

private theorem add_sq_le_two (x y : ℝ≥0∞) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  have h := ENNReal.rpow_add_le_mul_rpow_add_rpow x y (p := 2) one_le_two
  norm_num at h
  exact h

private theorem eNorm_sq_le_sum (z : State) : ‖z‖ₑ ^ 2 ≤ ∑ j, ‖z j‖ₑ ^ 2 := by
  obtain ⟨j, hj⟩ := Finite.exists_max fun j ↦ ‖z j‖
  have h : ‖z‖ₑ ≤ ‖z j‖ₑ := eNorm_le_iff_norm_le.2
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 hj)
  calc ‖z‖ₑ ^ 2 ≤ ‖z j‖ₑ ^ 2 := by gcongr
    _ ≤ _ := Finset.single_le_sum (f := fun j ↦ ‖z j‖ₑ ^ 2) (fun _ _ ↦ zero_le)
      (Finset.mem_univ j)

private theorem eNorm_apply_le (z : State) (j : Fin 4) : ‖z j‖ₑ ≤ ‖z‖ₑ :=
  eNorm_le_iff_norm_le.2 (norm_le_pi_norm z j)

private theorem IsTame.mono {f : State → State} {L L' : ℝ≥0} {C C' : ℝ} (h : IsTame f L C)
    (hL : L ≤ L') (hC : C ≤ C') : IsTame f L' C' :=
  ⟨h.lip.weaken hL, fun x ↦ (h.bdd x).trans hC⟩

private theorem IsTame.measurable {f : State → State} {L : ℝ≥0} {C : ℝ} (h : IsTame f L C)
    (j : Fin 4) : Measurable fun x ↦ f x j :=
  (measurable_pi_apply j).comp h.lip.continuous.measurable

private theorem IsTame.abs_le {f : State → State} {L : ℝ≥0} {C : ℝ} (h : IsTame f L C)
    (x : State) (j : Fin 4) : |f x j| ≤ C :=
  (norm_le_pi_norm (f x) j).trans (h.bdd x)

private theorem IsTame.eNorm_sub_le {f : State → State} {L : ℝ≥0} {C : ℝ} (h : IsTame f L C)
    (x y : State) (j : Fin 4) : ‖f x j - f y j‖ₑ ≤ L * ‖x - y‖ₑ := by
  have h1 := h.lip x y
  rw [eDist_eq_eNorm_sub, eDist_eq_eNorm_sub] at h1
  exact (eNorm_apply_le (f x - f y) j).trans h1

private theorem IsTame.isIntegrand {f : State → State} {L : ℝ≥0} {C : ℝ} (h : IsTame f L C)
    {H : ℝ≥0 → Ω → State} (hH : IsProgressive F H) (j : Fin 4) :
    IsIntegrand P F (fun u ω ↦ f (H u ω) j) :=
  .of_bounded (progressive_comp hH (h.measurable j)) (ae_of_all _ fun _ _ ↦ h.abs_le _ j)

/-- The basic mean-square estimate behind existence and uniqueness: a drift integral plus an Itô
integral whose integrands are dominated by `L * W`. -/
private theorem volterra_estimate (hd : IsDriver P F B) {α β : Fin 4 → ℝ≥0 → Ω → ℝ}
    {W : ℝ≥0 → Ω → ℝ≥0∞} {L : ℝ≥0} (hα : ∀ j, IsProgressive F (α j))
    (hβ : ∀ j, IsIntegrand P F (β j)) (hW : Measurable fun p : ℝ × Ω ↦ W p.1.toNNReal p.2)
    (hαW : ∀ᵐ ω ∂P, ∀ j u, ‖α j u ω‖ₑ ≤ L * W u ω)
    (hβW : ∀ᵐ ω ∂P, ∀ j u, ‖β j u ω‖ₑ ≤ L * W u ω) {t : ℝ≥0} {Z : Ω → State}
    (hZm : Measurable Z) (hZ : ∀ j, ∀ᵐ ω ∂P, ‖Z ω j‖ₑ ≤
      ‖(∫ u in (0 : ℝ)..t, α j u.toNNReal ω) + itoIntegral P F B (β j) t ω‖ₑ) :
    ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P ≤ (8 * (t + 1) * L ^ 2 : ℝ≥0) *
      ∫⁻ u in Set.Ioc (0 : ℝ) t, ∫⁻ ω, W u.toNNReal ω ^ 2 ∂P := by
  set I := ∫⁻ u in Set.Ioc (0 : ℝ) t, ∫⁻ ω, W u.toNNReal ω ^ 2 ∂P with hI
  have hswap : ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, W u.toNNReal ω ^ 2) ∂P = I :=
    lintegral_lintegral_swap (hW.comp measurable_swap |>.pow_const 2).aemeasurable
  have hdom : ∀ {γ : ℝ≥0 → Ω → ℝ}, (∀ᵐ ω ∂P, ∀ u, ‖γ u ω‖ₑ ≤ L * W u ω) →
      ∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖γ u.toNNReal ω‖ₑ ^ 2) ∂P ≤ L ^ 2 * I := fun {γ} h ↦ by
    rw [← hswap, ← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono_ae ?_
    filter_upwards [h] with ω hω
    rw [← lintegral_const_mul' _ _ (by simp)]
    refine lintegral_mono fun u ↦ ?_
    rw [← mul_pow]
    gcongr
    exact hω _
  have hj : ∀ j, ∫⁻ ω, ‖Z ω j‖ₑ ^ 2 ∂P ≤ 2 * (t * (L ^ 2 * I) + L ^ 2 * I) := fun j ↦ by
    have hαm := IsProgressive.measurable_toNNReal (hα j)
    calc ∫⁻ ω, ‖Z ω j‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, 2 * (t * (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖α j u.toNNReal ω‖ₑ ^ 2) +
            ‖itoIntegral P F B (β j) t ω‖ₑ ^ 2) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hZ j] with ω h
          calc ‖Z ω j‖ₑ ^ 2 ≤ (‖∫ u in (0 : ℝ)..t, α j u.toNNReal ω‖ₑ +
                ‖itoIntegral P F B (β j) t ω‖ₑ) ^ 2 := by
                gcongr
                exact h.trans (eNorm_add_le _ _)
            _ ≤ _ := (add_sq_le_two _ _).trans (by
                gcongr
                exact enorm_integral_sq_le (hαm.comp measurable_prodMk_right) t)
      _ = 2 * (t * (∫⁻ ω, (∫⁻ u in Set.Ioc (0 : ℝ) t, ‖α j u.toNNReal ω‖ₑ ^ 2) ∂P) +
            ∫⁻ ω, ‖itoIntegral P F B (β j) t ω‖ₑ ^ 2 ∂P) := by
          have hm : Measurable fun ω ↦ ∫⁻ u in Set.Ioc (0 : ℝ) t, ‖α j u.toNNReal ω‖ₑ ^ 2 :=
            Measurable.lintegral_prod_right' (f := fun p : Ω × ℝ ↦ ‖α j p.2.toNNReal p.1‖ₑ ^ 2)
              ((hαm.comp measurable_swap).eNorm.pow_const 2)
          rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left (hm.const_mul _),
            lintegral_const_mul' _ _ (by simp)]
      _ ≤ _ := by
          rw [lintegral_itoIntegral_sq_of_isProgressive hd.brownian.toIsPreBrownianReal
            hd.adapted hd.indep (hβ j).prog t ((hβ j).energy t)]
          gcongr
          · exact hdom (hαW.mono fun ω h ↦ h j)
          · exact hdom (hβW.mono fun ω h ↦ h j)
  calc ∫⁻ ω, ‖Z ω‖ₑ ^ 2 ∂P ≤ ∫⁻ ω, ∑ j, ‖Z ω j‖ₑ ^ 2 ∂P :=
        lintegral_mono fun ω ↦ eNorm_sq_le_sum (Z ω)
    _ = ∑ j, ∫⁻ ω, ‖Z ω j‖ₑ ^ 2 ∂P := lintegral_finsetSum _ fun j _ ↦
        ((measurable_pi_apply j).comp hZm).eNorm.pow_const 2
    _ ≤ ∑ _j : Fin 4, 2 * (t * (L ^ 2 * I) + L ^ 2 * I) := Finset.sum_le_sum fun j _ ↦ hj j
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring


private theorem IsTame.intervalIntegrable {f : State → State} {L : ℝ≥0} {C : ℝ}
    (h : IsTame f L C) {H : ℝ≥0 → Ω → State} (hH : IsProgressive F H) (j : Fin 4) (ω : Ω)
    (a b : ℝ) : IntervalIntegrable (fun u ↦ f (H u.toNNReal ω) j) volume a b := by
  have hp : IsProgressive F (fun u ω ↦ f (H u ω) j) := progressive_comp hH (h.measurable j)
  have hm : Measurable fun u : ℝ ↦ f (H u.toNNReal ω) j :=
    (IsProgressive.measurable_toNNReal hp).comp (measurable_prodMk_right (y := ω))
  refine (intervalIntegrable_const (c := C)).mono_fun hm.aestronglyMeasurable
    (ae_of_all _ fun u ↦ ?_)
  exact (h.abs_le _ j).trans (le_abs_self C)

/-- `X` is obtained from `H` by one Picard step: `X` is progressive with almost surely continuous
paths, and `X t = x₀ + ∫_0^t b (H u) du + ∫_0^t g (H u) dB u` almost surely for every `t`. -/
private structure IsStep (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (b g : State → State) (x₀ : State) (H X : ℝ≥0 → Ω → State) : Prop where
  prog : IsProgressive F X
  cont : ∀ᵐ ω ∂P, Continuous fun t ↦ X t ω
  eq : ∀ (j : Fin 4) (t : ℝ≥0), ∀ᵐ ω ∂P, X t ω j = x₀ j +
    (∫ u in (0 : ℝ)..t, b (H u.toNNReal ω) j) + itoIntegral P F B (fun u ω ↦ g (H u ω) j) t ω

omit [IsProbabilityMeasure P] in
private theorem IsStep.measurable {b g : State → State} {x₀ : State} {H X : ℝ≥0 → Ω → State}
    (h : IsStep P F B b g x₀ H X) (t : ℝ≥0) : Measurable (X t) :=
  (IsProgressive.adapted h.prog t).mono (F.le t) le_rfl

private theorem step_moment (hd : IsDriver P F B) {b g : State → State} {L : ℝ≥0} {C : ℝ}
    (hb : IsTame b L C) (hg : IsTame g L C) {x₀ : State} {H X : ℝ≥0 → Ω → State}
    (hH : IsProgressive F H) (hX : IsStep P F B b g x₀ H X) (t : ℝ≥0) :
    ∫⁻ ω, ‖X t ω - x₀‖ₑ ^ 2 ∂P ≤ (8 * (t + 1) * C.toNNReal ^ 2 * t : ℝ≥0) := by
  have hbd : ∀ {f : State → State}, IsTame f L C → ∀ x j, ‖f x j‖ₑ ≤ C.toNNReal * 1 :=
    fun {f} hf x j ↦ by
      rw [mul_one, Real.eNorm_eq_ofReal_abs]
      exact ENNReal.ofReal_le_ofReal (hf.abs_le x j)
  have h := volterra_estimate hd (α := fun j u ω ↦ b (H u ω) j) (β := fun j u ω ↦ g (H u ω) j)
    (W := fun _ _ ↦ 1) (L := C.toNNReal) (fun j ↦ (hb.isIntegrand (P := P) hH j).prog)
    (fun j ↦ hg.isIntegrand hH j) measurable_const (ae_of_all _ fun ω j u ↦ hbd hb _ j)
    (ae_of_all _ fun ω j u ↦ hbd hg _ j) (t := t) (Z := fun ω ↦ X t ω - x₀)
    ((hX.measurable t).sub_const x₀) fun j ↦ by
      filter_upwards [hX.eq j t] with ω hω
      rw [Pi.sub_apply, hω, add_assoc, add_sub_cancel_left]
  refine h.trans_eq ?_
  simp [ENNReal.ofReal_coe_nnreal]

private theorem eq_zero_of_geometric {x : ℝ≥0∞} {K : ℝ}
    (h : ∀ n : ℕ, x ≤ ENNReal.ofReal (K / 4 ^ n)) : x = 0 := by
  have hlim : Tendsto (fun n : ℕ ↦ ENNReal.ofReal (K / 4 ^ n)) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    simpa [div_eq_mul_inv, ← inv_pow] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num)
        (by norm_num)).const_mul K
  exact le_antisymm (ge_of_tendsto' hlim h) zero_le

private theorem progressive_pi {X : ℝ≥0 → Ω → State}
    (h : ∀ j, IsProgressive F (fun t ω ↦ X t ω j)) : IsProgressive F X := fun i ↦ by
  let instLocalAuto1 : MeasurableSpace (Set.Iic i × Ω) := Subtype.instMeasurableSpace.prod (F i)
  exact measurable_pi_iff.2 fun j ↦ h j i

private theorem exists_step (hd : IsDriver P F B) {b g : State → State} {L : ℝ≥0} {C : ℝ}
    (hb : IsTame b L C) (hg : IsTame g L C) (x₀ : State) {H : ℝ≥0 → Ω → State}
    (hH : IsProgressive F H) : ∃ X, IsStep P F B b g x₀ H X := by
  choose M hM using fun j ↦ exists_version hd (hg.isIntegrand (P := P) hH j)
  have hc : ∀ j ω, Continuous fun t : ℝ≥0 ↦ ∫ u in (0 : ℝ)..t, b (H u.toNNReal ω) j :=
    fun j ω ↦ (intervalIntegral.continuous_primitive (hb.intervalIntegrable hH j ω) 0).comp
      NNReal.continuous_coe
  have hA : ∀ j, IsProgressive F fun t ω ↦ ∫ u in (0 : ℝ)..t, b (H u.toNNReal ω) j := fun j ↦
    (StronglyAdapted.isStronglyProgressive_of_continuous (fun t ↦
      (IsProgressive.adapted_timeIntegral
        (hb.isIntegrand (P := P) hH j).prog t).stronglyMeasurable) (hc j)).isProgressive
  refine ⟨fun t ω j ↦ x₀ j + (∫ u in (0 : ℝ)..t, b (H u.toNNReal ω) j) + M j t ω,
    progressive_pi fun j ↦ ((isProgressive_const F (x₀ j)).add (hA j)).add (hM j).prog, ?_,
    fun j t ↦ ?_⟩
  · filter_upwards [ae_all_iff.2 fun j ↦ (hM j).cont] with ω hω
    exact continuous_pi fun j ↦ (continuous_const.add (hc j ω)).add (hω j)
  · filter_upwards [(hM j).eq t] with ω hω
    simp only [hω]

private theorem step_sub (hd : IsDriver P F B) {b g : State → State} {L : ℝ≥0} {C : ℝ}
    (hb : IsTame b L C) (hg : IsTame g L C) {x₀ : State} {H K X Y : ℝ≥0 → Ω → State}
    (hH : IsProgressive F H) (hK : IsProgressive F K) (hX : IsStep P F B b g x₀ H X)
    (hY : IsStep P F B b g x₀ K Y) (t : ℝ≥0) :
    ∫⁻ ω, ‖X t ω - Y t ω‖ₑ ^ 2 ∂P ≤ (8 * (t + 1) * L ^ 2 : ℝ≥0) *
      ∫⁻ u in Set.Ioc (0 : ℝ) t, ∫⁻ ω, ‖H u.toNNReal ω - K u.toNNReal ω‖ₑ ^ 2 ∂P := by
  have hHm : Measurable fun p : ℝ × Ω ↦ H p.1.toNNReal p.2 := measurable_pi_iff.2 fun j ↦
    IsProgressive.measurable_toNNReal (progressive_comp hH (measurable_pi_apply j))
  have hKm : Measurable fun p : ℝ × Ω ↦ K p.1.toNNReal p.2 := measurable_pi_iff.2 fun j ↦
    IsProgressive.measurable_toNNReal (progressive_comp hK (measurable_pi_apply j))
  refine volterra_estimate hd (α := fun j u ω ↦ b (H u ω) j - b (K u ω) j)
    (β := fun j u ω ↦ g (H u ω) j - g (K u ω) j) (W := fun u ω ↦ ‖H u ω - K u ω‖ₑ)
    (fun j ↦ ((hb.isIntegrand (P := P) hH j).sub (hb.isIntegrand hK j)).prog)
    (fun j ↦ (hg.isIntegrand hH j).sub (hg.isIntegrand hK j)) (hHm.sub hKm).eNorm
    (ae_of_all _ fun ω j u ↦ hb.eNorm_sub_le _ _ j)
    (ae_of_all _ fun ω j u ↦ hg.eNorm_sub_le _ _ j)
    ((hX.measurable t).sub (hY.measurable t)) fun j ↦ ?_
  filter_upwards [hX.eq j t, hY.eq j t,
    ito_sub hd (hg.isIntegrand hH j) (hg.isIntegrand hK j) t] with ω h1 h2 h3
  rw [Pi.sub_apply, h1, h2, h3, intervalIntegral.integral_sub (hb.intervalIntegrable hH j ω _ _)
    (hb.intervalIntegrable hK j ω _ _)]
  exact le_of_eq (congrArg _ (by ring))

private theorem step_memLp {b g : State → State} {L : ℝ≥0} {C : ℝ}
    (hb : IsTame b L C) {x₀ : State} {H X : ℝ≥0 → Ω → State}
    (hH : IsProgressive F H) (hX : IsStep P F B b g x₀ H X) (t : ℝ≥0) : MemLp (X t) 2 P := by
  refine memLp_pi_iff.2 fun j ↦ ?_
  have hm : Measurable fun ω ↦ ∫ u in (0 : ℝ)..t, b (H u.toNNReal ω) j :=
    (IsProgressive.adapted_timeIntegral (hb.isIntegrand (P := P) hH j).prog t).mono
      (F.le t) le_rfl
  have h1 : MemLp (fun ω ↦ ∫ u in (0 : ℝ)..t, b (H u.toNNReal ω) j) 2 P :=
    .of_bound hm.aestronglyMeasurable (C * |(t : ℝ) - 0|) (ae_of_all _ fun ω ↦
      intervalIntegral.norm_integral_le_of_norm_le_const fun u _ ↦ hb.abs_le _ j)
  refine (((memLp_const (x₀ j)).add h1).add (memLp_itoIntegral P F B
    (fun u ω ↦ g (H u ω) j) t)).ae_eq ?_
  filter_upwards [hX.eq j t] with ω hω
  simp only [Pi.add_apply, hω]

/-- **Global solution.** Bounded Lipschitz coefficients have a progressive solution on `[0, ∞)`,
constructed by Picard iteration. -/
private theorem exists_global (hd : IsDriver P F B) {b g : State → State} {L : ℝ≥0} {C : ℝ}
    (hb : IsTame b L C) (hg : IsTame g L C) (x₀ : State) : ∃ X, IsStep P F B b g x₀ X X := by
  choose Φ hΦ using fun H : {H : ℝ≥0 → Ω → State // IsProgressive F H} ↦
    exists_step hd hb hg x₀ H.2
  let S : ℕ → {H : ℝ≥0 → Ω → State // IsProgressive F H} := fun n ↦
    (fun H ↦ ⟨Φ H, (hΦ H).prog⟩)^[n] ⟨fun _ _ ↦ x₀, isProgressive_const F x₀⟩
  let X : ℕ → ℝ≥0 → Ω → State := fun n ↦ (S (n + 1)).1
  have hS : ∀ n, IsStep P F B b g x₀ (S n).1 (S (n + 1)).1 := fun n ↦ by
    have : S (n + 1) = ⟨Φ (S n), (hΦ (S n)).prog⟩ := Function.iterate_succ_apply' _ _ _
    rw [this]
    exact hΦ (S n)
  have hXp : ∀ n, IsProgressive F (X n) := fun n ↦ (S (n + 1)).2
  have hX : ∀ n, IsStep P F B b g x₀ (X n) (X (n + 1)) := fun n ↦ hS (n + 1)
  have hL2 : ∀ n t, MemLp (X n t) 2 P := fun n t ↦ step_memLp hb (S n).2 (hS n) t
  -- the constant in the geometric decay up to time `t`
  let c : ℝ≥0 → ℝ := fun t ↦ √((4 * (8 * (t + 1) * C.toNNReal ^ 2 * t : ℝ≥0) : ℝ≥0) *
    Real.exp (4 * (8 * (t + 1) * L ^ 2 : ℝ≥0) * t))
  have hdecay : ∀ T, ∀ t ≤ T, ∀ n, ∫⁻ ω, ‖X (n + 1) t ω - X n t ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal (c T ^ 2 / 4 ^ n) := by
    intro T t ht n
    have h := iterate_bound (φ := fun n t ↦ ∫⁻ ω, ‖X (n + 1) t ω - X n t ω‖ₑ ^ 2 ∂P)
      (C := 8 * (T + 1) * L ^ 2) (M := 4 * (8 * (T + 1) * C.toNNReal ^ 2 * T)) (T := T) ?_ ?_ n t ht
    · refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      rw [Real.sq_sqrt (by positivity)]
      gcongr
    · intro s hs
      have hm : Measurable fun ω ↦ ‖X 1 s ω - x₀‖ₑ ^ 2 :=
        (((hS 1).measurable s).sub_const x₀).eNorm.pow_const 2
      calc ∫⁻ ω, ‖X (0 + 1) s ω - X 0 s ω‖ₑ ^ 2 ∂P
          ≤ ∫⁻ ω, 2 * (‖X 1 s ω - x₀‖ₑ ^ 2 + ‖X 0 s ω - x₀‖ₑ ^ 2) ∂P := by
            refine lintegral_mono fun ω ↦ le_trans ?_ (add_sq_le_two _ _)
            gcongr
            calc ‖X (0 + 1) s ω - X 0 s ω‖ₑ = ‖(X 1 s ω - x₀) - (X 0 s ω - x₀)‖ₑ := by
                  rw [sub_sub_sub_cancel_right]
              _ ≤ _ := eNorm_sub_le
        _ = 2 * (∫⁻ ω, ‖X 1 s ω - x₀‖ₑ ^ 2 ∂P + ∫⁻ ω, ‖X 0 s ω - x₀‖ₑ ^ 2 ∂P) := by
            rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left hm]
        _ ≤ 2 * ((8 * (T + 1) * C.toNNReal ^ 2 * T : ℝ≥0) +
              (8 * (T + 1) * C.toNNReal ^ 2 * T : ℝ≥0)) := by
            gcongr
            · refine (step_moment hd hb hg (S 1).2 (hS 1) s).trans (ENNReal.coe_le_coe.2 ?_)
              gcongr
            · refine (step_moment hd hb hg (S 0).2 (hS 0) s).trans (ENNReal.coe_le_coe.2 ?_)
              gcongr
        _ = _ := by
            push_cast
            ring
    · intro k s hs
      refine (step_sub hd hb hg (hXp (k + 1)) (hXp k) (hX (k + 1)) (hX k) s).trans ?_
      gcongr
  let Y : ℝ≥0 → Ω → State := fun t ω j ↦ limsup (fun n ↦ X n t ω j) atTop
  have hYp : IsProgressive F Y := progressive_pi fun j i ↦
    Measurable.limsup fun n ↦ progressive_comp (hXp n) (measurable_pi_apply j) i
  have hlim : ∀ t, ∀ᵐ ω ∂P, Tendsto (fun n ↦ X n t ω) atTop (𝓝 (Y t ω)) := fun t ↦ by
    filter_upwards [(geometric_limit (fun n ↦ hL2 n t) (Real.sqrt_nonneg _)
      (hdecay t t le_rfl)).1] with ω ⟨l, hl⟩
    refine tendsto_pi_nhds.2 fun j ↦ ?_
    have hj := tendsto_pi_nhds.1 hl j
    simpa only [Y, hj.limsup_eq] using hj
  have hrate : ∀ T, ∀ t ≤ T, ∀ n, ∫⁻ ω, ‖X n t ω - Y t ω‖ₑ ^ 2 ∂P ≤
      ENNReal.ofReal ((2 * c T) ^ 2 / 4 ^ n) := fun T t ht ↦
    (geometric_limit (fun n ↦ hL2 n t) (Real.sqrt_nonneg _) (hdecay T t ht)).2 (Y t) (hlim t)
  obtain ⟨Z, hZ⟩ := exists_step hd hb hg x₀ hYp
  have hZY : ∀ t, ∫⁻ ω, ‖Z t ω - Y t ω‖ₑ ^ 2 ∂P = 0 := fun t ↦ by
    set D : ℝ≥0 := 8 * (t + 1) * L ^ 2 with hD
    refine eq_zero_of_geometric (K := 2 * ((D * t + 1) * (2 * c t) ^ 2)) fun n ↦ ?_
    have h1 : ∫⁻ ω, ‖X (n + 1) t ω - Z t ω‖ₑ ^ 2 ∂P ≤
        ENNReal.ofReal (D * t * ((2 * c t) ^ 2 / 4 ^ n)) := by
      calc ∫⁻ ω, ‖X (n + 1) t ω - Z t ω‖ₑ ^ 2 ∂P
          ≤ D * ∫⁻ u in Set.Ioc (0 : ℝ) t, ∫⁻ ω, ‖X n u.toNNReal ω - Y u.toNNReal ω‖ₑ ^ 2 ∂P :=
            step_sub hd hb hg (hXp n) hYp (hX n) hZ t
        _ ≤ D * ∫⁻ _u in Set.Ioc (0 : ℝ) t, ENNReal.ofReal ((2 * c t) ^ 2 / 4 ^ n) :=
            mul_le_mul' le_rfl (setLIntegral_mono' measurableSet_Ioc fun u hu ↦
              hrate t _ (Real.toNNReal_le_iff_le_coe.2 hu.2) n)
        _ = _ := by
            rw [setLIntegral_const, Real.volume_Ioc, sub_zero, ENNReal.ofReal_mul (by positivity),
              ENNReal.ofReal_mul D.coe_nonneg]
            simp only [ENNReal.ofReal_coe_nnreal]
            ring
    have h2 : ∫⁻ ω, ‖X (n + 1) t ω - Y t ω‖ₑ ^ 2 ∂P ≤ ENNReal.ofReal ((2 * c t) ^ 2 / 4 ^ n) :=
      (hrate t t le_rfl (n + 1)).trans (ENNReal.ofReal_le_ofReal (by
        gcongr
        · norm_num
        · exact Nat.le_succ n))
    have hm : Measurable fun ω ↦ ‖X (n + 1) t ω - Z t ω‖ₑ ^ 2 :=
      (((hS (n + 1)).measurable t).sub (hZ.measurable t)).eNorm.pow_const 2
    calc ∫⁻ ω, ‖Z t ω - Y t ω‖ₑ ^ 2 ∂P
        ≤ ∫⁻ ω, 2 * (‖X (n + 1) t ω - Z t ω‖ₑ ^ 2 + ‖X (n + 1) t ω - Y t ω‖ₑ ^ 2) ∂P := by
          refine lintegral_mono fun ω ↦ le_trans ?_ (add_sq_le_two _ _)
          gcongr
          calc ‖Z t ω - Y t ω‖ₑ = ‖(X (n + 1) t ω - Y t ω) - (X (n + 1) t ω - Z t ω)‖ₑ := by
                rw [sub_sub_sub_cancel_left]
            _ ≤ _ := eNorm_sub_le.trans_eq (add_comm _ _)
      _ = 2 * (∫⁻ ω, ‖X (n + 1) t ω - Z t ω‖ₑ ^ 2 ∂P +
            ∫⁻ ω, ‖X (n + 1) t ω - Y t ω‖ₑ ^ 2 ∂P) := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left hm]
      _ ≤ 2 * (ENNReal.ofReal (D * t * ((2 * c t) ^ 2 / 4 ^ n)) +
            ENNReal.ofReal ((2 * c t) ^ 2 / 4 ^ n)) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_ofNat 2,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1
          ring
  obtain ⟨V, hV⟩ := exists_step hd hb hg x₀ hZ.prog
  have hVZ : ∀ t, V t =ᵐ[P] Z t := fun t ↦ by
    have h := step_sub hd hb hg hZ.prog hYp hV hZ t
    simp only [hZY, lintegral_zero, mul_zero] at h
    have h0 := (lintegral_eq_zero_iff (((hV.measurable t).sub
      (hZ.measurable t)).eNorm.pow_const 2)).1 (le_antisymm h zero_le)
    filter_upwards [h0] with ω hω
    simpa [sub_eq_zero] using hω
  refine ⟨Z, hZ.prog, hZ.cont, fun j t ↦ ?_⟩
  filter_upwards [hVZ t, hV.eq j t] with ω h1 h2
  rw [← h1, h2]

/-! ### Pathwise comparison with the global solution -/

/-- Up to and including `θ ω`, while `‖Z q ω‖ ≤ R` at all sampled times `q ∈ D` with `q ≤ t`
(implying `‖Z s ω‖ ≤ R` for all `s ≤ t` when `D` is left-dense and `Z · ω` is continuous). -/
private def Alive (D : Set ℝ≥0) (θ : Ω → WithTop ℝ≥0) (Z : ℝ≥0 → Ω → State) (R : ℝ) (t : ℝ≥0)
    (ω : Ω) : Prop :=
  (t : WithTop ℝ≥0) ≤ θ ω ∧ ∀ q ∈ D, q ≤ t → ‖Z q ω‖ ≤ R

private theorem Alive.anti {D : Set ℝ≥0} {θ : Ω → WithTop ℝ≥0} {Z : ℝ≥0 → Ω → State} {R : ℝ}
    {s t : ℝ≥0} {ω : Ω} (hst : s ≤ t) (h : Alive D θ Z R t ω) : Alive D θ Z R s ω :=
  ⟨(WithTop.coe_le_coe.2 hst).trans h.1, fun q hq hqs ↦ h.2 q hq (hqs.trans hst)⟩

private theorem Alive.norm_le {D : Set ℝ≥0} (hD : LeftDense D) {θ : Ω → WithTop ℝ≥0}
    {Z : ℝ≥0 → Ω → State} {R : ℝ} {t : ℝ≥0} {ω : Ω} (h : Alive D θ Z R t ω)
    (hc : Continuous fun t ↦ Z t ω) {s : ℝ≥0} (hs : s ≤ t) : ‖Z s ω‖ ≤ R :=
  hD.mem_of_isClosed (C := {x | ‖Z x ω‖ ≤ R}) (isClosed_le hc.norm continuous_const) h.2 hs

private theorem measurableSet_bounded {Ω' : Type*} {m : MeasurableSpace Ω'} {D : Set ℝ≥0}
    (hD : D.Countable) {Z : ℝ≥0 → Ω' → State} {T : ℝ≥0} (hZ : ∀ q ≤ T, Measurable (Z q))
    (R : ℝ) :
    MeasurableSet {p : Set.Iic T × Ω' | ∀ q ∈ D, q ≤ (p.1 : ℝ≥0) → ‖Z q p.2‖ ≤ R} := by
  simp only [Set.ofPred_forall]
  refine .biInter hD fun q _ ↦ ?_
  by_cases hq : q ≤ T
  · have h1 : MeasurableSet {p : Set.Iic T × Ω' | (p.1 : ℝ≥0) < q} :=
      measurableSet_lt (measurable_subtype_coe.comp measurable_fst) measurable_const
    have h2 : MeasurableSet {p : Set.Iic T × Ω' | ‖Z q p.2‖ ≤ R} :=
      measurableSet_le ((hZ q hq).comp measurable_snd).norm measurable_const
    convert h1.union h2 using 1
    ext p
    simp only [Set.mem_union, Set.mem_ofPred_eq, imp_iff_not_or, not_le]
  · convert MeasurableSet.univ using 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact fun h ↦ absurd (h.trans p.1.2) hq

open Classical in
/-- The indicator of `Alive`. -/
private noncomputable def aliveInd (D : Set ℝ≥0) (θ : Ω → WithTop ℝ≥0) (Z : ℝ≥0 → Ω → State)
    (R : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  if Alive D θ Z R t ω then 1 else 0

private theorem le_untopA_min_iff (a : ℝ≥0) (c : WithTop ℝ≥0) :
    a ≤ (min (a : WithTop ℝ≥0) c).untopA ↔ (a : WithTop ℝ≥0) ≤ c := by
  rcases le_total (a : WithTop ℝ≥0) c with h | h
  · rw [min_eq_left h]
    exact ⟨fun _ ↦ h, fun _ ↦ le_rfl⟩
  · obtain ⟨d, rfl⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top h)
    rw [min_eq_right h]
    exact WithTop.coe_le_coe.symm

/-- Not exceeding a stopping time is a progressive event. -/
private theorem measurableSet_le_stopping {θ : Ω → WithTop ℝ≥0} (hθ : IsStoppingTime F θ)
    (T : ℝ≥0) : MeasurableSet[Subtype.instMeasurableSpace.prod (F T)]
      {p : Set.Iic T × Ω | ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ θ p.2} := by
  have h := measurableSet_le (mδ := Subtype.instMeasurableSpace.prod (F T))
    (measurable_subtype_coe.comp measurable_fst)
    ((isStronglyProgressive_min_stopping_time hθ).isProgressive T)
  convert h using 1
  ext p
  exact (le_untopA_min_iff _ _).symm

private theorem progressive_aliveInd {D : Set ℝ≥0} (hD : D.Countable) {θ : Ω → WithTop ℝ≥0}
    (hθ : IsStoppingTime F θ) {Z : ℝ≥0 → Ω → State} (hZ : IsProgressive F Z) (R : ℝ) :
    IsProgressive F (aliveInd D θ Z R) := fun T ↦
  Measurable.ite ((measurableSet_le_stopping hθ T).inter (measurableSet_bounded (m := F T) (T := T)
    hD (fun q hq ↦ (IsProgressive.adapted hZ q).mono (F.mono hq) le_rfl) R))
    measurable_const measurable_const

private theorem compare_at (hd : IsDriver P F B) {b g : State → State} {L : ℝ≥0} {C : ℝ}
    (hb : IsTame b L C) (hg : IsTame g L C) {x₀ : State} {X : ℝ≥0 → Ω → State}
    (hX : IsStep P F B b g x₀ X X) {Z : ℝ≥0 → Ω → State} (hZp : IsProgressive F Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {θ : Ω → WithTop ℝ≥0} (hθ : IsStoppingTime F θ)
    {R : ℝ} {H : Fin 4 → ℝ≥0 → Ω → ℝ} (hH : ∀ j, IsIntegrand P F (H j))
    (hHg : ∀ᵐ ω ∂P, ∀ (j : Fin 4) (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ θ ω → ‖Z t ω‖ ≤ R →
      H j t ω = g (Z t ω) j)
    (hZ : ∀ (j : Fin 4) (t : ℝ≥0), ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ θ ω →
      (∀ s ≤ t, ‖Z s ω‖ ≤ R) → Z t ω j = x₀ j +
        (∫ u in (0 : ℝ)..t, b (Z u.toNNReal ω) j) + itoIntegral P F B (H j) t ω)
    {D : Set ℝ≥0} (hDc : D.Countable) (hD : LeftDense D) (T : ℝ≥0) :
    ∀ᵐ ω ∂P, Alive D θ Z R T ω → X T ω = Z T ω := by
  set χ := aliveInd D θ Z R with hχdef
  have hχp : IsProgressive F χ := progressive_aliveInd hDc hθ hZp R
  have hχ1 : ∀ {t ω}, Alive D θ Z R t ω → χ t ω = 1 := fun {t ω} h ↦ by
    simp [hχdef, aliveInd, h]
  have hχ0 : ∀ {t ω}, ¬ Alive D θ Z R t ω → χ t ω = 0 := fun {t ω} h ↦ by
    simp [hχdef, aliveInd, h]
  have hχle : ∀ t ω (x : ℝ), |χ t ω * x| ≤ |x| := fun t ω x ↦ by
    by_cases h : Alive D θ Z R t ω
    · simp [hχ1 h]
    · simp [hχ0 h]
  have hbX := fun j ↦ hb.isIntegrand (P := P) hX.prog j
  have hbZ := fun j ↦ hb.isIntegrand (P := P) hZp j
  have hgX := fun j ↦ hg.isIntegrand (P := P) hX.prog j
  have hgZ := fun j ↦ hg.isIntegrand (P := P) hZp j
  let α : Fin 4 → ℝ≥0 → Ω → ℝ := fun j u ω ↦ χ u ω * (b (X u ω) j - b (Z u ω) j)
  let β : Fin 4 → ℝ≥0 → Ω → ℝ := fun j u ω ↦ χ u ω * (g (X u ω) j - g (Z u ω) j)
  let W : ℝ≥0 → Ω → ℝ≥0∞ := fun u ω ↦ ‖χ u ω‖ₑ * ‖X u ω - Z u ω‖ₑ
  have hβ : ∀ j, IsIntegrand P F (β j) := fun j ↦ ((hgX j).sub (hgZ j)).of_le
    (hχp.mul ((hgX j).sub (hgZ j)).prog) (ae_of_all _ fun ω u ↦ hχle u ω _)
  have hWm : Measurable fun p : ℝ × Ω ↦ W p.1.toNNReal p.2 := by
    have h1 : Measurable fun p : ℝ × Ω ↦ X p.1.toNNReal p.2 := measurable_pi_iff.2 fun j ↦
      IsProgressive.measurable_toNNReal (progressive_comp hX.prog (measurable_pi_apply j))
    have h2 : Measurable fun p : ℝ × Ω ↦ Z p.1.toNNReal p.2 := measurable_pi_iff.2 fun j ↦
      IsProgressive.measurable_toNNReal (progressive_comp hZp (measurable_pi_apply j))
    exact (IsProgressive.measurable_toNNReal hχp).eNorm.mul (h1.sub h2).eNorm
  have hdom : ∀ {f : State → State}, IsTame f L C → ∀ (j : Fin 4) u ω,
      ‖χ u ω * (f (X u ω) j - f (Z u ω) j)‖ₑ ≤ L * W u ω := fun {f} hf j u ω ↦ by
    rw [eNorm_mul, ← mul_assoc, mul_comm (L : ℝ≥0∞), mul_assoc]
    gcongr
    exact hf.eNorm_sub_le _ _ j
  let φ : ℝ≥0 → ℝ≥0∞ := fun t ↦ ∫⁻ ω, W t ω ^ 2 ∂P
  have hvolt : ∀ t, φ t ≤ (8 * (t + 1) * L ^ 2 : ℝ≥0) *
      ∫⁻ u in Set.Ioc (0 : ℝ) t, φ u.toNNReal := by
    intro t
    have h := volterra_estimate hd (α := α) (β := β) (W := W) (L := L)
      (fun j ↦ hχp.mul ((hbX j).sub (hbZ j)).prog) hβ hWm
      (ae_of_all _ fun ω j u ↦ hdom hb j u ω) (ae_of_all _ fun ω j u ↦ hdom hg j u ω) (t := t)
      (Z := fun ω ↦ χ t ω • (X t ω - Z t ω)) ?_ fun j ↦ ?_
    · refine (le_of_eq (lintegral_congr fun ω ↦ ?_)).trans h
      rw [eNorm_smul]
    · exact (((IsProgressive.adapted hχp t).mono (F.le t) le_rfl).smul ((hX.measurable t).sub
        ((IsProgressive.adapted hZp t).mono (F.le t) le_rfl)))
    · filter_upwards [hX.eq j t, hZ j t, hHg, hZc, ito_sub hd (hgX j) (hH j) t,
        ito_sub hd (hgX j) (hH j) 0,
        ito_increment_congr hd ((hgX j).sub (hH j)) (hβ j) (zero_le (a := t)),
        ito_local_zero hd ((hgX j).sub (hH j)) 0, ito_local_zero hd (hβ j) 0]
        with ω h1 h2 h3 h4 h5 h6 h7 h8 h9
      by_cases ha : Alive D θ Z R t ω
      swap
      · simp [hχ0 ha]
      have hle : ∀ s ≤ t, ‖Z s ω‖ ≤ R := fun s hs ↦ ha.norm_le hD h4 hs
      have e1 := h7 fun u hu ↦ by
        have hu' := ha.anti hu.2
        simp only [β, hχ1 hu', one_mul]
        rw [h3 j u hu'.1 (hle u hu.2)]
      rw [h8 (by simp), h9 (by simp), sub_zero, sub_zero, h5] at e1
      have e2 : ∫ u in (0 : ℝ)..t, α j u.toNNReal ω = (∫ u in (0 : ℝ)..t,
          b (X u.toNNReal ω) j) - ∫ u in (0 : ℝ)..t, b (Z u.toNNReal ω) j := by
        rw [← intervalIntegral.integral_sub (hb.intervalIntegrable hX.prog j ω _ _)
          (hb.intervalIntegrable hZp j ω _ _)]
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le t.coe_nonneg] at hu
        have hu' := ha.anti (Real.toNNReal_le_iff_le_coe.2 hu.2)
        simp only [α, hχ1 hu', one_mul]
      rw [← e1, e2, Pi.smul_apply, hχ1 ha, one_smul, Pi.sub_apply, h1, h2 ha.1 hle]
      exact le_of_eq (congrArg _ (by ring))
  have hbound : ∀ t ≤ T, φ t ≤ (2 * (8 * (T + 1) * C.toNNReal ^ 2 * T +
      (R + ‖x₀‖).toNNReal ^ 2) : ℝ≥0) := by
    intro t ht
    have hm : Measurable fun ω ↦ ‖X t ω - x₀‖ₑ ^ 2 :=
      ((hX.measurable t).sub_const x₀).eNorm.pow_const 2
    calc φ t ≤ ∫⁻ ω, 2 * (‖X t ω - x₀‖ₑ ^ 2 + ((R + ‖x₀‖).toNNReal : ℝ≥0∞) ^ 2) ∂P := by
          refine lintegral_mono_ae ?_
          filter_upwards [hZc] with ω hω
          by_cases ha : Alive D θ Z R t ω
          swap
          · simp [W, hχ0 ha]
          refine le_trans ?_ (add_sq_le_two _ _)
          simp only [W, hχ1 ha, eNorm_one, one_mul]
          gcongr
          calc ‖X t ω - Z t ω‖ₑ = ‖(X t ω - x₀) - (Z t ω - x₀)‖ₑ := by
                rw [sub_sub_sub_cancel_right]
            _ ≤ ‖X t ω - x₀‖ₑ + ‖Z t ω - x₀‖ₑ := eNorm_sub_le
            _ ≤ _ := by
                gcongr
                rw [← ofReal_norm]
                exact ENNReal.ofReal_le_ofReal ((norm_sub_le _ _).trans
                  (add_le_add_left (ha.norm_le hD hω le_rfl) _))
      _ = 2 * (∫⁻ ω, ‖X t ω - x₀‖ₑ ^ 2 ∂P + ((R + ‖x₀‖).toNNReal : ℝ≥0∞) ^ 2) := by
          rw [lintegral_const_mul' _ _ (by simp), lintegral_add_left hm]
          simp
      _ ≤ _ := by
          push_cast
          gcongr
          refine (step_moment hd hb hg hX.prog hX t).trans ?_
          push_cast
          gcongr
  have hzero : φ T = 0 := by
    refine eq_zero_of_geometric fun n ↦ iterate_bound (φ := fun _ ↦ φ) hbound
      (C := 8 * (T + 1) * L ^ 2) (fun _ t ht ↦ (hvolt t).trans ?_) n T le_rfl
    gcongr
  have hWT : Measurable fun ω ↦ W T ω ^ 2 :=
    ((((IsProgressive.adapted hχp T).mono (F.le T) le_rfl).eNorm.mul ((hX.measurable T).sub
      ((IsProgressive.adapted hZp T).mono (F.le T) le_rfl)).eNorm)).pow_const 2
  filter_upwards [(lintegral_eq_zero_iff hWT).1 hzero] with ω hω ha
  simpa [W, hχ1 ha, sub_eq_zero] using hω

/-- **Pathwise uniqueness.** A progressive process `Z` that solves the equation up to a stopping
time `θ`, while staying in the ball of radius `R`, agrees there with the global solution. -/
private theorem compare (hd : IsDriver P F B) {b g : State → State} {L : ℝ≥0} {C : ℝ}
    (hb : IsTame b L C) (hg : IsTame g L C) {x₀ : State} {X : ℝ≥0 → Ω → State}
    (hX : IsStep P F B b g x₀ X X) {Z : ℝ≥0 → Ω → State} (hZp : IsProgressive F Z)
    (hZc : ∀ᵐ ω ∂P, Continuous fun t ↦ Z t ω) {θ : Ω → WithTop ℝ≥0} (hθ : IsStoppingTime F θ)
    {R : ℝ} {H : Fin 4 → ℝ≥0 → Ω → ℝ} (hH : ∀ j, IsIntegrand P F (H j))
    (hHg : ∀ᵐ ω ∂P, ∀ (j : Fin 4) (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ θ ω → ‖Z t ω‖ ≤ R →
      H j t ω = g (Z t ω) j)
    (hZ : ∀ (j : Fin 4) (t : ℝ≥0), ∀ᵐ ω ∂P, (t : WithTop ℝ≥0) ≤ θ ω →
      (∀ s ≤ t, ‖Z s ω‖ ≤ R) → Z t ω j = x₀ j +
        (∫ u in (0 : ℝ)..t, b (Z u.toNNReal ω) j) + itoIntegral P F B (H j) t ω) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ θ ω → (∀ s ≤ t, ‖Z s ω‖ ≤ R) →
      X t ω = Z t ω := by
  obtain ⟨D₀, hD₀c, hD₀d⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  have hD := leftDense_insert_zero hD₀d
  have hDc := hD₀c.insert 0
  filter_upwards [(ae_ball_iff hDc).2 fun q _ ↦
    compare_at hd hb hg hX hZp hZc hθ hH hHg hZ hDc hD q, hX.cont, hZc] with ω h h1 h2 t ht hle
  have ha : Alive (insert 0 D₀) θ Z R t ω := ⟨ht, fun q _ hq ↦ hle q hq⟩
  exact hD.mem_of_isClosed (C := {s | X s ω = Z s ω}) (isClosed_eq h1 h2)
    (fun q hq hqt ↦ h q hq (ha.anti hqt)) le_rfl

end Global

/-! ### Gluing the localized paths -/

section Gluing

/-- A path that is unbounded near `T`, but moves by less than `1` near `T` while it stays in any
given ball, tends to infinity in norm at `T`. -/
private theorem tendsto_norm_of_unbounded {f : ℝ≥0 → State} {T : ℝ≥0}
    (hc : ContinuousOn f (Set.Iio T))
    (hosc : ∀ r : ℕ, ∃ t₀ < T, ∀ u v, t₀ ≤ u → u ≤ v → v < T →
      (∀ s, u < s → s < v → ‖f s‖ ≤ r) → ‖f v - f u‖ < 1)
    (hub : ∀ r : ℕ, ∀ t₀ < T, ∃ t, t₀ ≤ t ∧ t < T ∧ (r : ℝ) ≤ ‖f t‖) :
    Tendsto (fun t ↦ ‖f t‖) (𝓝[<] T) atTop := by
  refine tendsto_atTop.2 fun M ↦ ?_
  obtain ⟨m, hm⟩ := exists_nat_ge M
  obtain ⟨t₀, ht₀, h⟩ := hosc (m + 1)
  filter_upwards [Ioo_mem_nhdsLT ht₀] with t ht
  refine hm.trans (le_of_not_gt fun hlt ↦ ?_)
  obtain ⟨t₂, h1, h2, h3⟩ := hub (m + 1) t ht.2
  have hsub : Set.Icc t t₂ ⊆ Set.Iio T := fun s hs ↦ hs.2.trans_lt h2
  have hcont : ContinuousOn (fun s ↦ ‖f s‖) (Set.Icc t t₂) := (hc.mono hsub).norm
  let S := Set.Icc t t₂ ∩ (fun s ↦ ‖f s‖) ⁻¹' Set.Ici ((m + 1 : ℕ) : ℝ)
  have hS : IsClosed S := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hv : sInf S ∈ S := hS.csInf_mem ⟨t₂, ⟨h1, le_rfl⟩, h3⟩ (OrderBot.bddBelow S)
  have hv2 : ((m + 1 : ℕ) : ℝ) ≤ ‖f (sInf S)‖ := hv.2
  have h4 := h t (sInf S) ht.1.le hv.1.1 (hv.1.2.trans_lt h2) fun s hs1 hs2 ↦ by
    by_contra hcon
    exact (not_le.2 hs2) (csInf_le (OrderBot.bddBelow S)
      ⟨⟨hs1.le, hs2.le.trans hv.1.2⟩, (not_le.1 hcon).le⟩)
  push_cast at hv2
  linarith [norm_sub_norm_le (f (sInf S)) (f t)]

/-- Increments bounded by those of continuous functions are small close to `T`. -/
private theorem exists_small_increments {f : ℝ≥0 → State} {T : ℝ≥0} (hT : 0 < T)
    {N : Fin 4 → ℝ≥0 → ℝ} (hN : ∀ j, Continuous (N j)) {C : ℝ} {p : ℝ≥0 → ℝ≥0 → Prop}
    (h : ∀ u v, u ≤ v → v < T → p u v → ∀ j,
      |f v j - f u j| ≤ C * ((v : ℝ) - u) + |N j v - N j u|) :
    ∃ t₀ < T, ∀ u v, t₀ ≤ u → u ≤ v → v < T → p u v → ‖f v - f u‖ < 1 := by
  have hev : ∀ᶠ q : ℝ≥0 × ℝ≥0 in 𝓝 (T, T), ∀ j,
      C * ((q.2 : ℝ) - q.1) + |N j q.2 - N j q.1| < 1 := by
    refine eventually_all.2 fun j ↦ ?_
    have hc : Continuous fun q : ℝ≥0 × ℝ≥0 ↦
        C * ((q.2 : ℝ) - q.1) + |N j q.2 - N j q.1| := by
      have := hN j
      fun_prop
    exact (hc.tendsto (T, T)).eventually_lt_const (by simp)
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 hev
  obtain ⟨l, hl, hlT⟩ := exists_Ioc_subset_of_mem_nhds (inter_mem hU hV) ⟨0, hT⟩
  obtain ⟨t₀, h1, h2⟩ := exists_between hl
  refine ⟨t₀, h2, fun u v hu huv hv hp ↦ (pi_norm_lt_iff one_pos).2 fun j ↦ ?_⟩
  have h3 := hUV (Set.mk_mem_prod (hlT ⟨h1.trans_le hu, (huv.trans_lt hv).le⟩).1
    (hlT ⟨h1.trans_le (hu.trans huv), hv.le⟩).2)
  exact (h u v huv hv hp j).trans_lt (h3 j)

private theorem norm_le_of_forall_lt {f : ℝ≥0 → State} (hf : Continuous f) {s : WithTop ℝ≥0}
    (hs : 0 < s) {R : ℝ} (h : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < s → ‖f t‖ < R) {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ s) : ‖f t‖ ≤ R := by
  rcases ht.lt_or_eq with ht | rfl
  · exact (h t ht).le
  have h0 : (Set.Iio t).Nonempty := ⟨0, (WithTop.coe_pos (a := t)).1 hs⟩
  have hcl : closure (Set.Iio t) ⊆ {u | ‖f u‖ ≤ R} :=
    closure_minimal (fun u hu ↦ (h u (WithTop.coe_lt_coe.2 hu)).le)
      (isClosed_le hf.norm continuous_const)
  rw [closure_Iio' h0] at hcl
  exact hcl (le_refl t)

/-- Continuous paths `x n` and positive times `s n` with `‖x n t‖ ≤ ρ n` for all `t ≤ s n`,
reaching `ρ n ≤ ‖x n T‖` whenever `s n = T` is finite, and agreeing for `m ≤ n` up to `s m`. -/
private structure IsExhaustion (x : ℕ → ℝ≥0 → State) (s : ℕ → WithTop ℝ≥0) (ρ : ℕ → ℝ) :
    Prop where
  cont : ∀ n, Continuous (x n)
  pos : ∀ n, 0 < s n
  norm_le : ∀ n (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ s n → ‖x n t‖ ≤ ρ n
  reach : ∀ n (T : ℝ≥0), s n = (T : WithTop ℝ≥0) → ρ n ≤ ‖x n T‖
  agree : ∀ m n, m ≤ n → ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ s m → x n t = x m t

/-- The common continuation of a sequence of paths. -/
private noncomputable def glue (x : ℕ → ℝ≥0 → State) (t : ℝ≥0) : State :=
  fun j ↦ limsup (fun n ↦ x n t j) atTop

variable {x : ℕ → ℝ≥0 → State} {s : ℕ → WithTop ℝ≥0} {ρ : ℕ → ℝ}

private theorem IsExhaustion.glue_eq (h : IsExhaustion x s ρ) {n : ℕ} {t : ℝ≥0}
    (ht : (t : WithTop ℝ≥0) ≤ s n) : glue x t = x n t := by
  ext j
  refine Tendsto.limsup_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [eventually_ge_atTop n] with m hm
  rw [h.agree n m hm t ht]

private theorem IsExhaustion.lt_of_ne_top (h : IsExhaustion x s ρ) (hρ : StrictMono ρ) {m n : ℕ}
    (hmn : m < n) (hn : s n ≠ ⊤) : s m < s n := by
  obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hn
  refine lt_of_not_ge fun hle ↦ ?_
  have h1 : (T : WithTop ℝ≥0) ≤ s m := hT.le.trans hle
  have h2 := h.reach n T hT.symm
  rw [h.agree m n hmn.le T h1] at h2
  exact absurd (h2.trans (h.norm_le m T h1)) (not_le.2 (hρ hmn))

private theorem IsExhaustion.monotone (h : IsExhaustion x s ρ) (hρ : StrictMono ρ) :
    Monotone s := by
  refine monotone_nat_of_le_succ fun n ↦ ?_
  by_cases hn : s (n + 1) = ⊤
  · exact hn ▸ le_top
  · exact (h.lt_of_ne_top hρ n.lt_succ_self hn).le

private theorem IsExhaustion.lt_iSup (h : IsExhaustion x s ρ) (hρ : StrictMono ρ) {n : ℕ}
    (hn : s n ≠ ⊤) : s n < ⨆ k, s k := by
  by_cases h1 : s (n + 1) = ⊤
  · exact (lt_top_iff_ne_top.2 hn).trans_le (h1 ▸ le_iSup s (n + 1))
  · exact (h.lt_of_ne_top hρ n.lt_succ_self h1).trans_le (le_iSup s (n + 1))

private theorem IsExhaustion.continuousOn (h : IsExhaustion x s ρ) :
    ContinuousOn (glue x) {t | (t : WithTop ℝ≥0) < ⨆ k, s k} := by
  intro t ht
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 (show (t : WithTop ℝ≥0) < ⨆ k, s k from ht)
  have ho : IsOpen {u : ℝ≥0 | (u : WithTop ℝ≥0) < s n} :=
    isOpen_Iio.preimage WithTop.continuous_coe
  refine ((h.cont n).continuousAt.congr ?_).continuousWithinAt
  filter_upwards [ho.mem_nhds hn] with u hu using (h.glue_eq (le_of_lt hu)).symm

/-- Close to a finite `T = ⨆ k, s k` the glued path takes arbitrarily large values. -/
private theorem IsExhaustion.unbounded (h : IsExhaustion x s ρ) (hρ : StrictMono ρ)
    (hρt : Tendsto ρ atTop atTop) {T : ℝ≥0} (hT : ⨆ k, s k = (T : WithTop ℝ≥0)) (r : ℕ)
    {t₀ : ℝ≥0} (ht₀ : t₀ < T) : ∃ t, t₀ ≤ t ∧ t < T ∧ (r : ℝ) ≤ ‖glue x t‖ := by
  obtain ⟨m, hm⟩ := lt_iSup_iff.1 (hT ▸ WithTop.coe_lt_coe.2 ht₀ : (t₀ : WithTop ℝ≥0) < ⨆ k, s k)
  obtain ⟨n, hn, hmn⟩ := ((hρt.eventually_ge_atTop (r : ℝ)).and (eventually_ge_atTop m)).exists
  have hne : s n ≠ ⊤ := ne_top_of_le_ne_top (hT ▸ WithTop.coe_ne_top) (le_iSup s n)
  have hlt := h.lt_iSup hρ hne
  obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 hne
  refine ⟨v, ?_, ?_, ?_⟩
  · exact WithTop.coe_le_coe.1 (hm.le.trans ((h.monotone hρ hmn).trans hv.ge))
  · rw [hT, ← hv] at hlt
    exact WithTop.coe_lt_coe.1 hlt
  · rw [h.glue_eq hv.le]
    exact hn.trans (h.reach n v hv.symm)

/-- A path that agrees with every `x n` until it leaves the ball of radius `ρ n` lives no longer
than the glued path and agrees with it. -/
private theorem IsExhaustion.maximal (h : IsExhaustion x s ρ) (hρ : StrictMono ρ)
    (hρt : Tendsto ρ atTop atTop) {y : ℝ≥0 → State} {υ : WithTop ℝ≥0} {θ : ℕ → ℝ≥0}
    (hθ : Tendsto (fun k ↦ (θ k : WithTop ℝ≥0)) atTop (𝓝 υ))
    (hy : ∀ k, Continuous fun t ↦ y (min t (θ k)))
    (hxy : ∀ n k (t : ℝ≥0), t ≤ θ k → (∀ u ≤ t, ‖y u‖ ≤ ρ n) → x n t = y t) :
    υ ≤ ⨆ k, s k ∧ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < min (⨆ k, s k) υ → glue x t = y t := by
  have key : ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < υ →
      ∃ m, (∀ u ≤ t, ‖y u‖ ≤ ρ m) ∧ ∀ n, m ≤ n → ∀ u ≤ t, x n u = y u := by
    intro t ht
    obtain ⟨k, hk⟩ := (hθ.eventually_const_lt ht).exists
    have hk' : t ≤ θ k := (WithTop.coe_lt_coe.1 hk).le
    obtain ⟨M, hM⟩ := (isCompact_Icc (a := (0 : ℝ≥0)) (b := t)).exists_bound_of_continuousOn
      (hy k).continuousOn
    obtain ⟨m, hm⟩ := (hρt.eventually_ge_atTop M).exists
    have hb : ∀ u ≤ t, ‖y u‖ ≤ ρ m := fun u hu ↦ by
      have := hM u ⟨zero_le, hu⟩
      rw [min_eq_left (hu.trans hk')] at this
      exact this.trans hm
    exact ⟨m, hb, fun n hn u hu ↦ hxy n k u (hu.trans hk') fun v hv ↦
      (hb v (hv.trans hu)).trans (hρ.monotone hn)⟩
  constructor
  · refine le_of_not_gt fun hlt ↦ ?_
    obtain ⟨T, hT⟩ := WithTop.ne_top_iff_exists.1 hlt.ne_top
    obtain ⟨m, hm, hx⟩ := key T (hT ▸ hlt)
    have hle : s (m + 1) ≤ (T : WithTop ℝ≥0) := hT ▸ le_iSup s (m + 1)
    obtain ⟨v, hv⟩ := WithTop.ne_top_iff_exists.1 (ne_top_of_le_ne_top WithTop.coe_ne_top hle)
    have hvT : v ≤ T := WithTop.coe_le_coe.1 (hv.le.trans hle)
    have h1 := h.reach (m + 1) v hv.symm
    rw [hx (m + 1) m.le_succ v hvT] at h1
    exact absurd (h1.trans (hm v hvT)) (not_le.2 (hρ m.lt_succ_self))
  · intro t ht
    obtain ⟨m, -, hx⟩ := key t (ht.trans_le (min_le_right _ _))
    obtain ⟨n, hn⟩ := lt_iSup_iff.1 (ht.trans_le (min_le_left _ _))
    rw [h.glue_eq (hn.le.trans (h.monotone hρ (le_max_right m n))),
      hx _ (le_max_left m n) t le_rfl]

end Gluing

/-! ### The maximal solution for locally Lipschitz coefficients -/

section Assembly

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
  {F : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {b g : State → State} {x₀ : State}

private theorem stoppedProcess_coe (Y : ℝ≥0 → Ω → State) (θ : Ω → ℝ≥0) (t : ℝ≥0) (ω : Ω) :
    stoppedProcess Y (fun ω ↦ (θ ω : WithTop ℝ≥0)) t ω = Y (min t (θ ω)) ω := by
  change Y (min (t : WithTop ℝ≥0) (θ ω)).untopA ω = _
  rw [← WithTop.coe_min]
  rfl

private theorem progressive_stoppedDiffusion (hg : Continuous g) {Y : ℝ≥0 → Ω → State}
    {θ : Ω → ℝ≥0} (hθ : IsStoppingTime F fun ω ↦ (θ ω : WithTop ℝ≥0))
    (hY : IsProgressive F (stoppedProcess Y fun ω ↦ (θ ω : WithTop ℝ≥0))) (j : Fin 4) :
    IsProgressive F (stoppedDiffusion g Y θ j) := by
  intro T
  have h := progressive_comp hY ((measurable_pi_apply j).comp hg.measurable) T
  convert h.indicator (measurableSet_le_stopping hθ T) using 1
  ext p
  by_cases hp : (p.1 : ℝ≥0) ≤ θ p.2
  · have hp' : ((p.1 : ℝ≥0) : WithTop ℝ≥0) ≤ θ p.2 := WithTop.coe_le_coe.2 hp
    rw [Set.indicator_of_mem (by exact hp'), stoppedDiffusion, ite_eq_left hp]
    exact congrArg (fun x ↦ g x j) (stoppedProcess_eq_of_le (u := Y)
      (τ := fun ω ↦ (θ ω : WithTop ℝ≥0)) (ω := p.2) hp').symm
  · rw [Set.indicator_of_notMem (by exact fun h ↦ hp (WithTop.coe_le_coe.1 h)),
      stoppedDiffusion, ite_eq_right hp]

private theorem isStoppingTime_iSup {σ : ℕ → Ω → WithTop ℝ≥0}
    (h : ∀ n, IsStoppingTime F (σ n)) : IsStoppingTime F fun ω ↦ ⨆ n, σ n ω := fun i ↦ by
  simp only [iSup_le_iff, Set.ofPred_forall]
  exact MeasurableSet.iInter fun n ↦ h n i

private theorem exists_isTame_pair (hb : LocallyLipschitz b) (hg : LocallyLipschitz g) {R : ℝ}
    (hR : 0 ≤ R) : ∃ L C, IsTame (fun x ↦ b (clamp R x)) L C ∧
      IsTame (fun x ↦ g (clamp R x)) L C := by
  obtain ⟨L, C, h⟩ := exists_isTame_clamp hb hR
  obtain ⟨L', C', h'⟩ := exists_isTame_clamp hg hR
  exact ⟨max L L', max C C', h.mono (le_max_left _ _) (le_max_left _ _),
    h'.mono (le_max_right _ _) (le_max_right _ _)⟩

private theorem integral_clamp_congr {R R' : ℝ} {y : ℝ≥0 → State} {t : ℝ≥0}
    (h : ∀ u ≤ t, ‖y u‖ ≤ R) (hR : R ≤ R') (j : Fin 4) :
    ∫ u in (0 : ℝ)..t, b (clamp R (y u.toNNReal)) j =
      ∫ u in (0 : ℝ)..t, b (clamp R' (y u.toNNReal)) j := by
  refine intervalIntegral.integral_congr fun u hu ↦ ?_
  rw [Set.uIcc_of_le t.coe_nonneg] at hu
  have := h u.toNNReal (Real.toNNReal_le_iff_le_coe.2 hu.2)
  simp only [clamp_eq this, clamp_eq (this.trans hR)]

variable [IsProbabilityMeasure P]

private theorem IsStep.zero (hd : IsDriver P F B) {L : ℝ≥0} {C : ℝ} (hg : IsTame g L C)
    {H X : ℝ≥0 → Ω → State} (hH : IsProgressive F H) (hX : IsStep P F B b g x₀ H X) :
    ∀ᵐ ω ∂P, X 0 ω = x₀ := by
  filter_upwards [ae_all_iff.2 fun j ↦ hX.eq j 0,
    ae_all_iff.2 fun j ↦ ito_local_zero hd (hg.isIntegrand hH j) 0] with ω h1 h2
  ext j
  rw [h1 j, h2 j (by simp)]
  simp

omit [IsProbabilityMeasure P] in
/-- With a continuous version of the Itô integral, the equation holds at all times at once. -/
private theorem IsStep.path_eq {L : ℝ≥0} {C : ℝ} (hb : IsTame b L C)
    {H X : ℝ≥0 → Ω → State} (hH : IsProgressive F H) (hX : IsStep P F B b g x₀ H X) (j : Fin 4)
    {M : ℝ≥0 → Ω → ℝ} (hM : IsVersion P F B (fun u ω ↦ g (H u ω) j) M) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      X t ω j = x₀ j + (∫ u in (0 : ℝ)..t, b (H u.toNNReal ω) j) + M t ω := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense ℝ≥0
  filter_upwards [(ae_ball_iff hDc).2 fun q _ ↦ hX.eq j q, (ae_ball_iff hDc).2 fun q _ ↦ hM.eq q,
    hX.cont, hM.cont] with ω h1 h2 h3 h4 t
  have hc : Continuous fun t : ℝ≥0 ↦ ∫ u in (0 : ℝ)..t, b (H u.toNNReal ω) j :=
    (intervalIntegral.continuous_primitive (hb.intervalIntegrable hH j ω) 0).comp
      NNReal.continuous_coe
  exact congrFun (Continuous.ext_on hDd ((continuous_apply j).comp h3)
    ((continuous_const.add hc).add h4) fun q hq ↦ by
      change X q ω j = x₀ j + (∫ u in (0 : ℝ)..q, b (H u.toNNReal ω) j) + M q ω
      rw [h1 q hq, h2 q hq]) t

/-- Global solutions `X n` for the coefficients clamped at the levels `ρ n`, with their exit
times `σ n` from the balls of radius `ρ n`. -/
private structure IsApprox (P : Measure Ω) (F : Filtration ℝ≥0 mΩ) (B : ℝ≥0 → Ω → ℝ)
    (b g : State → State) (x₀ : State) (ρ : ℕ → ℝ) (X : ℕ → ℝ≥0 → Ω → State)
    (σ : ℕ → Ω → WithTop ℝ≥0) : Prop where
  step : ∀ n, IsStep P F B (fun x ↦ b (clamp (ρ n) x)) (fun x ↦ g (clamp (ρ n) x)) x₀ (X n) (X n)
  stop : ∀ n, IsStoppingTime F (σ n)
  exh : ∀ᵐ ω ∂P, IsExhaustion (fun n t ↦ X n t ω) (fun n ↦ σ n ω) ρ

private theorem exists_approx (hd : IsDriver P F B) (hb : LocallyLipschitz b)
    (hg : LocallyLipschitz g) {ρ : ℕ → ℝ} (hρ : StrictMono ρ) (hx : ‖x₀‖ < ρ 0) :
    ∃ X σ, IsApprox P F B b g x₀ ρ X σ := by
  have hρx : ∀ n, ‖x₀‖ < ρ n := fun n ↦ hx.trans_le (hρ.monotone n.zero_le)
  choose L C hbt hgt using fun n ↦
    exists_isTame_pair hb hg ((norm_nonneg x₀).trans (hρx n).le)
  choose X hX using fun n ↦ exists_global hd (hbt n) (hgt n) x₀
  choose σ hσ hσX using fun n ↦ exists_exit_time (P := P) (F := F) (z := fun t ω ↦ ‖X n t ω‖)
    (IsProgressive.adapted (progressive_comp (hX n).prog measurable_norm))
    ((hX n).cont.mono fun ω h ↦ h.norm) (ρ n)
  refine ⟨X, σ, hX, hσ, ?_⟩
  have hagree : ∀ m n, m ≤ n → ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ σ m ω →
      (∀ s ≤ t, ‖X m s ω‖ ≤ ρ m) → X n t ω = X m t ω := fun m n hmn ↦ by
    refine compare hd (hbt n) (hgt n) (hX n) (hX m).prog (hX m).cont (hσ m)
      (fun j ↦ (hgt m).isIntegrand (hX m).prog j) (ae_of_all _ fun ω j t _ hle ↦ ?_) fun j t ↦ ?_
    · rw [clamp_eq hle, clamp_eq (hle.trans (hρ.monotone hmn))]
    · filter_upwards [(hX m).eq j t] with ω h _ hle
      rw [h, integral_clamp_congr hle (hρ.monotone hmn) j]
  filter_upwards [ae_all_iff.2 fun n ↦ (hX n).cont, ae_all_iff.2 hσX,
    ae_all_iff.2 fun n ↦ (hX n).zero hd (hgt n) (hX n).prog,
    ae_all_iff.2 fun m ↦ ae_all_iff.2 fun n ↦ ae_all_iff.2 fun h ↦ hagree m n h]
    with ω h1 h2 h3 h4
  have hpos : ∀ n, 0 < σ n ω := fun n ↦ pos_iff_ne_zero.2 fun h ↦ by
    have := (h2 n).2 0 h
    rw [h3 n] at this
    exact absurd this (not_le.2 (hρx n))
  have hle : ∀ n (t : ℝ≥0), (t : WithTop ℝ≥0) ≤ σ n ω → ‖X n t ω‖ ≤ ρ n := fun n t ht ↦
    norm_le_of_forall_lt (h1 n) (hpos n) (h2 n).1 ht
  exact ⟨h1, hpos, hle, fun n ↦ (h2 n).2, fun m n hmn t ht ↦
    h4 m n hmn t ht fun s hs ↦ hle m s ((WithTop.coe_le_coe.2 hs).trans ht)⟩

variable {ρ : ℕ → ℝ} {X : ℕ → ℝ≥0 → Ω → State} {σ : ℕ → Ω → WithTop ℝ≥0}

omit [IsProbabilityMeasure P] in
private theorem IsApprox.progressive (h : IsApprox P F B b g x₀ ρ X σ) :
    IsProgressive F fun t ω ↦ glue (fun n t ↦ X n t ω) t :=
  progressive_pi fun j i ↦
    Measurable.limsup fun n ↦ progressive_comp (h.step n).prog (measurable_pi_apply j) i

/-- The finite localizing times `min (σ n) n`. -/
private noncomputable def cutTime (σ : ℕ → Ω → WithTop ℝ≥0) (n : ℕ) (ω : Ω) : ℝ≥0 :=
  (min (σ n ω) ((n : ℝ≥0) : WithTop ℝ≥0)).untopD 0

private theorem coe_cutTime (σ : ℕ → Ω → WithTop ℝ≥0) (n : ℕ) (ω : Ω) :
    (cutTime σ n ω : WithTop ℝ≥0) = min (σ n ω) ((n : ℝ≥0) : WithTop ℝ≥0) := by
  obtain ⟨d, hd⟩ := WithTop.ne_top_iff_exists.1
    (ne_top_of_le_ne_top WithTop.coe_ne_top (min_le_right (σ n ω) ((n : ℝ≥0) : WithTop ℝ≥0)))
  rw [cutTime, ← hd, WithTop.untopD_coe]

private theorem tendsto_cutTime {ω : Ω} (hσ : Monotone fun n ↦ σ n ω) :
    Tendsto (fun n ↦ (cutTime σ n ω : WithTop ℝ≥0)) atTop (𝓝 (⨆ n, σ n ω)) := by
  have hm : Monotone fun n ↦ (cutTime σ n ω : WithTop ℝ≥0) := fun m n hmn ↦ by
    simp only [coe_cutTime]
    exact min_le_min (hσ hmn) (WithTop.coe_le_coe.2 (Nat.cast_le.2 hmn))
  have he : ⨆ n, (cutTime σ n ω : WithTop ℝ≥0) = ⨆ n, σ n ω := by
    refine le_antisymm (iSup_mono fun n ↦ (coe_cutTime σ n ω).trans_le (min_le_left _ _))
      (le_of_forall_lt fun c hc ↦ ?_)
    obtain ⟨m, hm'⟩ := lt_iSup_iff.1 hc
    obtain ⟨d, rfl⟩ := WithTop.ne_top_iff_exists.1 hc.ne_top
    obtain ⟨k, hk⟩ := exists_nat_gt d
    refine lt_iSup_iff.2 ⟨max m k, ?_⟩
    rw [coe_cutTime]
    exact lt_min (hm'.trans_le (hσ (le_max_left m k)))
      (WithTop.coe_lt_coe.2 (hk.trans_le (Nat.cast_le.2 (le_max_right m k))))
  exact he ▸ tendsto_atTop_iSup hm

/-- The stopped equation satisfied by the glued process. -/
private theorem IsApprox.equation (hd : IsDriver P F B) (hb : LocallyLipschitz b)
    (hg : LocallyLipschitz g) (hρ : StrictMono ρ) (hx : ‖x₀‖ < ρ 0)
    (h : IsApprox P F B b g x₀ ρ X σ) (n : ℕ) (j : Fin 4) :
    IsIntegrand P F
        (stoppedDiffusion g (fun t ω ↦ glue (fun n t ↦ X n t ω) t) (cutTime σ n) j) ∧
      ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
        IntervalIntegrable (fun u ↦ b (glue (fun n t ↦ X n t ω) u.toNNReal) j) volume
          0 (min t (cutTime σ n ω) : ℝ) ∧
        glue (fun n t ↦ X n t ω) (min t (cutTime σ n ω)) j = x₀ j +
          (∫ u in (0 : ℝ)..(min t (cutTime σ n ω) : ℝ),
            b (glue (fun n t ↦ X n t ω) u.toNNReal) j) +
          itoIntegral P F B
            (stoppedDiffusion g (fun t ω ↦ glue (fun n t ↦ X n t ω) t) (cutTime σ n) j) t ω := by
  set Z : ℝ≥0 → Ω → State := fun t ω ↦ glue (fun n t ↦ X n t ω) t with hZdef
  set θ : Ω → ℝ≥0 := cutTime σ n with hθdef
  have hθ : IsStoppingTime F fun ω ↦ (θ ω : WithTop ℝ≥0) := by
    simp only [hθdef, coe_cutTime]
    exact (h.stop n).min_const _
  have hρ0 : 0 ≤ ρ n := (norm_nonneg x₀).trans (hx.le.trans (hρ.monotone n.zero_le))
  obtain ⟨L, C, hbt, hgt⟩ := exists_isTame_pair hb hg hρ0
  have hZp : IsProgressive F (stoppedProcess Z fun ω ↦ (θ ω : WithTop ℝ≥0)) :=
    (h.progressive.isStronglyProgressive.stoppedProcess hθ).isProgressive
  have hS := progressive_stoppedDiffusion hg.continuous hθ hZp j
  have hG := hgt.isIntegrand (P := P) (h.step n).prog j
  -- up to the localizing time the glued process is the `n`-th approximation
  have hle : ∀ ω (u : ℝ≥0), u ≤ θ ω → (u : WithTop ℝ≥0) ≤ σ n ω := fun ω u hu ↦
    (WithTop.coe_le_coe.2 hu).trans ((coe_cutTime σ n ω).trans_le (min_le_left _ _))
  have hbefore : ∀ᵐ ω ∂P, ∀ u ≤ θ ω, Z u ω = X n u ω ∧ ‖X n u ω‖ ≤ ρ n := by
    filter_upwards [h.exh] with ω hω u hu
    exact ⟨hω.glue_eq (hle ω u hu), hω.norm_le n u (hle ω u hu)⟩
  have hSG : ∀ᵐ ω ∂P, ∀ u ≤ θ ω, stoppedDiffusion g Z θ j u ω = g (clamp (ρ n) (X n u ω)) j := by
    filter_upwards [hbefore] with ω hω u hu
    rw [stoppedDiffusion, ite_eq_left hu, (hω u hu).1, clamp_eq (hω u hu).2]
  have hSi : IsIntegrand P F (stoppedDiffusion g Z θ j) := by
    refine .of_bounded (C := C) hS ?_
    filter_upwards [hSG] with ω hω u
    by_cases hu : u ≤ θ ω
    · rw [hω u hu]
      exact hgt.abs_le _ j
    · rw [stoppedDiffusion, ite_eq_right hu, abs_zero]
      exact (abs_nonneg _).trans (hgt.abs_le 0 j)
  refine ⟨hSi, fun t ↦ ?_⟩
  obtain ⟨M, hM⟩ := exists_version hd hG
  obtain ⟨N, hN⟩ := exists_version hd hSi
  have h0 : IsIntegrand P F (fun _ _ ↦ (0 : ℝ)) :=
    .of_bounded (C := 0) (isProgressive_const F 0) (by simp)
  have hO : IsVersion P F B (fun _ _ ↦ 0) fun _ _ ↦ 0 :=
    ⟨isProgressive_const F 0, ae_of_all _ fun _ ↦ continuous_const, fun t ↦ by
      filter_upwards [ito_local_zero hd h0 t] with ω h using (h fun _ _ ↦ rfl).symm⟩
  filter_upwards [hbefore, hSG, (h.step n).path_eq hbt (h.step n).prog j hM,
    version_increment_congr hd hG hSi hM hN, version_increment_congr hd hSi h0 hN hO,
    hM.zero hd hG, hN.zero hd hSi, hN.eq t] with ω h1 h2 h3 h4 h5 h6 h7 h8
  set T : ℝ≥0 := min t (θ ω) with hT
  have hTθ : T ≤ θ ω := min_le_right _ _
  have hcoe : (min (t : ℝ) (θ ω : ℝ)) = (T : ℝ) := (NNReal.coe_min _ _).symm
  have hbeq : Set.EqOn (fun u : ℝ ↦ b (clamp (ρ n) (X n u.toNNReal ω)) j)
      (fun u ↦ b (Z u.toNNReal ω) j) (Set.uIcc 0 T) := fun u hu ↦ by
    rw [Set.uIcc_of_le T.coe_nonneg] at hu
    have := h1 u.toNNReal ((Real.toNNReal_le_iff_le_coe.2 hu.2).trans hTθ)
    simp only [this.1, clamp_eq this.2]
  have e1 := h4 0 T zero_le fun s _ hs ↦ (h2 s (hs.le.trans hTθ)).symm
  have e2 := h5 T t (min_le_left _ _) fun s hs1 hs2 ↦ by
    have : ¬ s ≤ θ ω := fun hs ↦ absurd hs1 (not_lt.2 (le_min hs2.le hs))
    rw [stoppedDiffusion, ite_eq_right this]
  rw [hcoe]
  refine ⟨(hbt.intervalIntegrable (h.step n).prog j ω 0 T).congr
    (hbeq.mono Set.uIoc_subset_uIcc), ?_⟩
  rw [← intervalIntegral.integral_congr hbeq, ← h8]
  change Z T ω j = _
  rw [(h1 T hTθ).1, h3 T]
  rw [h6, h7] at e1
  linarith

/-- The glued process is a local solution up to the supremum of the exit times. -/
private theorem IsApprox.isLocalSolution (hd : IsDriver P F B) (hb : LocallyLipschitz b)
    (hg : LocallyLipschitz g) (hρ : StrictMono ρ) (hx : ‖x₀‖ < ρ 0)
    (h : IsApprox P F B b g x₀ ρ X σ) :
    IsLocalSolution P F B b g x₀ (fun t ω ↦ glue (fun n t ↦ X n t ω) t)
      fun ω ↦ ⨆ n, σ n ω := by
  have hθ : ∀ n, IsStoppingTime F fun ω ↦ (cutTime σ n ω : WithTop ℝ≥0) := fun n ↦ by
    simp only [coe_cutTime]
    exact (h.stop n).min_const _
  have hρ0 : 0 ≤ ρ 0 := (norm_nonneg x₀).trans hx.le
  obtain ⟨L, C, -, hgt⟩ := exists_isTame_pair hb hg hρ0
  refine ⟨isStoppingTime_iSup h.stop, ?_, cutTime σ, hθ, ?_, fun n ↦ ⟨?_, ?_, fun j t ↦ ?_⟩⟩
  · filter_upwards [h.exh, (h.step 0).zero hd hgt (h.step 0).prog] with ω hω h0
    exact ⟨(hω.pos 0).trans_le (le_iSup (fun n ↦ σ n ω) 0),
      (hω.glue_eq (hω.pos 0).le).trans h0, hω.continuousOn⟩
  · filter_upwards [h.exh] with ω hω
    refine ⟨fun m n hmn ↦ ?_, fun n ↦ ?_, tendsto_cutTime (hω.monotone hρ)⟩
    · refine WithTop.coe_le_coe.1 ?_
      simp only [coe_cutTime]
      exact min_le_min (hω.monotone hρ hmn) (WithTop.coe_le_coe.2 (Nat.cast_le.2 hmn))
    · rw [coe_cutTime]
      by_cases hn : σ n ω = ⊤
      · exact (min_le_right _ _).trans_lt
          ((WithTop.coe_lt_top _).trans_le (hn ▸ le_iSup (fun n ↦ σ n ω) n))
      · exact (min_le_left _ _).trans_lt (hω.lt_iSup hρ hn)
  · exact (h.progressive.isStronglyProgressive.stoppedProcess (hθ n)).isProgressive
  · filter_upwards [h.exh] with ω hω
    simp only [stoppedProcess_coe]
    refine Continuous.congr (f := fun t ↦ X n (min t (cutTime σ n ω)) ω)
      ((hω.cont n).comp (continuous_id.min continuous_const)) fun t ↦ ?_
    exact (hω.glue_eq ((WithTop.coe_le_coe.2 (min_le_right _ _)).trans
      ((coe_cutTime σ n ω).trans_le (min_le_left _ _)))).symm
  · obtain ⟨h1, h2⟩ := h.equation hd hb hg hρ hx n j
    exact ⟨h1.approximable t, h1.energy t, h2 t⟩

/-- At a finite lifetime the norm of the glued process tends to infinity: while the process
stays in a ball its increments are those of a drift integral and of a continuous version of an
Itô integral defined for all times, hence small near the lifetime. -/
private theorem IsApprox.isExplosionTime (hd : IsDriver P F B) (hb : LocallyLipschitz b)
    (hg : LocallyLipschitz g) (hρ : StrictMono ρ) (hρt : Tendsto ρ atTop atTop)
    (hx : ‖x₀‖ < ρ 0) (h : IsApprox P F B b g x₀ ρ X σ) :
    IsExplosionTime P (fun t ω ↦ glue (fun n t ↦ X n t ω) t) fun ω ↦ ⨆ n, σ n ω := by
  have hρ0 : ∀ n, 0 ≤ ρ n := fun n ↦
    (norm_nonneg x₀).trans (hx.le.trans (hρ.monotone n.zero_le))
  choose L C hbt hgt using fun n ↦ exists_isTame_pair hb hg (hρ0 n)
  choose L' C' hbt' hgt' using fun r : ℕ ↦ exists_isTame_pair hb hg (Nat.cast_nonneg (α := ℝ) r)
  have hG := fun n j ↦ (hgt n).isIntegrand (P := P) (h.step n).prog j
  have hK := fun r j ↦ (hgt' r).isIntegrand (P := P) h.progressive j
  choose M hM using fun n j ↦ exists_version hd (hG n j)
  choose N hN using fun r j ↦ exists_version hd (hK r j)
  filter_upwards [h.exh,
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun j ↦
      (h.step n).path_eq (hbt n) (h.step n).prog j (hM n j),
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun r ↦ ae_all_iff.2 fun j ↦
      version_increment_congr hd (hG n j) (hK r j) (hM n j) (hN r j),
    ae_all_iff.2 fun r ↦ ae_all_iff.2 fun j ↦ (hN r j).cont] with ω hω h1 h2 h3 T hT
  have hpos : 0 < T := (WithTop.coe_pos (a := T)).1
    (hT ▸ (hω.pos 0).trans_le (le_iSup (fun n ↦ σ n ω) 0))
  have hc : ContinuousOn (glue fun n t ↦ X n t ω) (Set.Iio T) :=
    hω.continuousOn.mono fun t ht ↦ by
      change (t : WithTop ℝ≥0) < ⨆ n, σ n ω
      rw [hT]
      exact WithTop.coe_lt_coe.2 ht
  refine tendsto_norm_of_unbounded hc (fun r ↦ ?_) fun r t₀ ht₀ ↦ hω.unbounded hρ hρt hT r ht₀
  refine exists_small_increments hpos (h3 r) (C := C' r) fun u v huv hv hle j ↦ ?_
  obtain ⟨n, hn⟩ := lt_iSup_iff.1 (hT ▸ WithTop.coe_lt_coe.2 hv :
    (v : WithTop ℝ≥0) < ⨆ n, σ n ω)
  have hglue : ∀ s ≤ v, glue (fun n t ↦ X n t ω) s = X n s ω ∧ ‖X n s ω‖ ≤ ρ n := fun s hs ↦
    have := (WithTop.coe_le_coe.2 hs).trans hn.le
    ⟨hω.glue_eq this, hω.norm_le n s this⟩
  have e := h2 n r j u v huv fun s hs1 hs2 ↦ by
    have h4 := hglue s hs2.le
    have h5 := hle s hs1 hs2
    rw [h4.1] at h5
    rw [h4.1, clamp_eq h4.2, clamp_eq h5]
  have hI := fun a c ↦ (hbt n).intervalIntegrable (h.step n).prog j ω a c
  have hbd : |∫ s in (u : ℝ)..v, b (clamp (ρ n) (X n s.toNNReal ω)) j| ≤ C' r * |(v : ℝ) - u| := by
    refine (Real.norm_eq_abs _).symm.trans_le
      (intervalIntegral.norm_integral_le_of_norm_le_const_ae ?_)
    filter_upwards [Measure.ae_ne volume (v : ℝ)] with s hs hsI
    rw [Set.uIoc_of_le (NNReal.coe_le_coe.2 huv)] at hsI
    have hs0 : 0 ≤ s := u.coe_nonneg.trans hsI.1.le
    have hs1 : u < s.toNNReal := Real.lt_toNNReal_iff_coe_lt.2 hsI.1
    have hs2 : s.toNNReal < v := (Real.toNNReal_lt_iff_lt_coe hs0).2 (lt_of_le_of_ne hsI.2 hs)
    have h4 := hglue _ hs2.le
    have h5 := hle _ hs1 hs2
    rw [h4.1] at h5
    rw [clamp_eq h4.2, ← clamp_eq h5]
    exact (hbt' r).abs_le _ j
  rw [abs_of_nonneg (sub_nonneg.2 (NNReal.coe_le_coe.2 huv)),
    ← intervalIntegral.integral_interval_sub_left (hI 0 v) (hI 0 u)] at hbd
  rw [(hglue v le_rfl).1, (hglue u huv).1, h1 n j v, h1 n j u, ← e]
  refine le_trans (le_of_eq (congrArg _ ?_)) ((abs_add_le _ _).trans (add_le_add_left hbd _))
  ring

/-- Every other local solution lives no longer than the glued process and agrees with it. -/
private theorem IsApprox.maximal (hd : IsDriver P F B) (hb : LocallyLipschitz b)
    (hg : LocallyLipschitz g) (hρ : StrictMono ρ) (hρt : Tendsto ρ atTop atTop)
    (hx : ‖x₀‖ < ρ 0) (h : IsApprox P F B b g x₀ ρ X σ) {Y : ℝ≥0 → Ω → State}
    {υ : Ω → WithTop ℝ≥0} (hY : IsLocalSolution P F B b g x₀ Y υ) :
    ∀ᵐ ω ∂P, υ ω ≤ ⨆ n, σ n ω ∧ ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < min (⨆ n, σ n ω) (υ ω) →
      glue (fun n t ↦ X n t ω) t = Y t ω := by
  obtain ⟨-, -, θ, hθ, hlim, hsol⟩ := hY
  have hρ0 : ∀ n, 0 ≤ ρ n := fun n ↦
    (norm_nonneg x₀).trans (hx.le.trans (hρ.monotone n.zero_le))
  have hstop : ∀ k ω (s : ℝ≥0), s ≤ θ k ω →
      stoppedProcess Y (fun ω ↦ (θ k ω : WithTop ℝ≥0)) s ω = Y s ω := fun k ω s hs ↦ by
    rw [stoppedProcess_coe, min_eq_left hs]
  have hcomp : ∀ n k, ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ θ k ω → (∀ s ≤ t, ‖Y s ω‖ ≤ ρ n) →
      X n t ω = Y t ω := fun n k ↦ by
    obtain ⟨L, C, hbt, hgt⟩ := exists_isTame_pair hb hg (hρ0 n)
    obtain ⟨hp, hc, he⟩ := hsol k
    have hH : ∀ j, IsIntegrand P F (stoppedDiffusion g Y (θ k) j) := fun j ↦
      ⟨progressive_stoppedDiffusion hg.continuous (hθ k) hp j, fun t ↦ (he j t).2.1⟩
    have key := compare hd hbt hgt (h.step n) hp hc (hθ k) (R := ρ n) hH ?_ ?_
    · filter_upwards [key] with ω hω t ht hle
      rw [hω t (WithTop.coe_le_coe.2 ht) fun s hs ↦ ?_, hstop k ω t ht]
      rw [hstop k ω s (hs.trans ht)]
      exact hle s hs
    · refine ae_of_all _ fun ω j t ht hle ↦ ?_
      have ht' := WithTop.coe_le_coe.1 ht
      rw [clamp_eq hle, hstop k ω t ht', stoppedDiffusion, ite_eq_left ht']
    · intro j t
      filter_upwards [(he j t).2.2] with ω hω ht hle
      have ht' := WithTop.coe_le_coe.1 ht
      have h1 := hω.2
      rw [min_eq_left ht', min_eq_left (NNReal.coe_le_coe.2 ht')] at h1
      have h2 : ∫ u in (0 : ℝ)..t, b (clamp (ρ n)
          (stoppedProcess Y (fun ω ↦ (θ k ω : WithTop ℝ≥0)) u.toNNReal ω)) j =
          ∫ u in (0 : ℝ)..t, b (Y u.toNNReal ω) j := by
        refine intervalIntegral.integral_congr fun u hu ↦ ?_
        rw [Set.uIcc_of_le t.coe_nonneg] at hu
        have hu' := Real.toNNReal_le_iff_le_coe.2 hu.2
        have h3 := hle _ hu'
        rw [clamp_eq h3, hstop k ω _ (hu'.trans ht')]
      rw [hstop k ω t ht', h1, h2]
  filter_upwards [h.exh, hlim, ae_all_iff.2 fun k ↦ (hsol k).2.1,
    ae_all_iff.2 fun n ↦ ae_all_iff.2 fun k ↦ hcomp n k] with ω hω h1 h2 h3
  refine hω.maximal hρ hρt h1.2.2 (fun k ↦ ?_) h3
  simpa only [stoppedProcess_coe] using h2 k

/-- **Maximal solutions.** Locally Lipschitz coefficients have a local solution whose lifetime is
an explosion time and which extends every other local solution. -/
private theorem exists_maximal (hd : IsDriver P F B) (hb : LocallyLipschitz b)
    (hg : LocallyLipschitz g) (x₀ : State) :
    ∃ (X : ℝ≥0 → Ω → State) (τ : Ω → WithTop ℝ≥0), IsLocalSolution P F B b g x₀ X τ ∧
      IsExplosionTime P X τ ∧ ∀ (Y : ℝ≥0 → Ω → State) (υ : Ω → WithTop ℝ≥0),
        IsLocalSolution P F B b g x₀ Y υ → ∀ᵐ ω ∂P, υ ω ≤ τ ω ∧
          ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < min (τ ω) (υ ω) → X t ω = Y t ω := by
  let ρ : ℕ → ℝ := fun n ↦ ‖x₀‖ + 1 + n
  have hρ : StrictMono ρ := fun m n hmn ↦ by
    have : (m : ℝ) < n := Nat.cast_lt.2 hmn
    simpa [ρ] using this
  have hρt : Tendsto ρ atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_natCast_atTop_atTop
  have hx : ‖x₀‖ < ρ 0 := by simp [ρ]
  obtain ⟨X, σ, h⟩ := exists_approx hd hb hg hρ hx
  exact ⟨_, _, h.isLocalSolution hd hb hg hρ hx, h.isExplosionTime hd hb hg hρ hρt hx,
    fun _ _ hY ↦ h.maximal hd hb hg hρ hρt hx hY⟩

end Assembly

private theorem contDiff_drift (recruitment β₁ β₂ d d₁ σ α η : ℝ) :
    ContDiff ℝ 1 (drift recruitment β₁ β₂ d d₁ σ α η) := by
  refine contDiff_pi.2 fun j ↦ ?_
  fin_cases j
  · change ContDiff ℝ 1 fun x : State ↦ recruitment - (β₁ * x 1 + β₂ * x 3) * x 0 - d * x 0
    fun_prop
  · change ContDiff ℝ 1 fun x : State ↦ (β₁ * x 1 + β₂ * x 3) * x 0 - (d + d₁ + σ) * x 1
    fun_prop
  · change ContDiff ℝ 1 fun x : State ↦ σ * x 1 - d * x 2
    fun_prop
  · change ContDiff ℝ 1 fun x : State ↦ α * x 1 - η * x 3
    fun_prop

private theorem contDiff_diffusion (η₁ η₂ : ℝ) : ContDiff ℝ 1 (diffusion η₁ η₂) := by
  refine contDiff_pi.2 fun j ↦ ?_
  fin_cases j
  · change ContDiff ℝ 1 fun x : State ↦ -(η₁ * x 0 * x 1 + η₂ * x 0 * x 3)
    fun_prop
  · change ContDiff ℝ 1 fun x : State ↦ η₁ * x 0 * x 1 + η₂ * x 0 * x 3
    fun_prop
  · exact contDiff_const
  · exact contDiff_const

set_option linter.unusedVariables false in
/-- **Local solution of the white-noise transmission model.** The drift and diffusion are
locally Lipschitz. For every nonnegative initial state there is a continuous strong solution
on `[0, τₑ)`, where `τₑ > 0` is its maximal lifetime and a stopping time, possibly infinite.
At a finite `τₑ` its norm diverges. Every other local solution driven by the same Brownian
motion with the same initial state has lifetime at most `τₑ` and agrees almost surely at all
times in the common pre-explosion interval.

The parameters are finite real numbers and the noise intensities `η₁, η₂` are positive.
Local existence does not require sign restrictions on the other parameters. Here `ℝ⁴₊`
means coordinatewise nonnegative states, so strictly positive states are included.
Brownian adaptation and independence of increments from the filtration's past are explicit.
Square integrability is required only after localization, through `IsLocalSolution`.

Source: T. Khan, G. Zaman and Y. El-Khatib, "Modeling the dynamics of novel coronavirus
(COVID-19) via stochastic epidemic model", Results in Physics 24 (2021), 104004,
https://doi.org/10.1016/j.rinp.2021.104004, model (1) and the local-existence step at the start
of the proof of Theorem 2. The source assumes all parameters nonnegative and does not prove
the statement for parameters of other signs. -/
public theorem whiteNoiseTransmission_existsUnique {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 ‹MeasurableSpace Ω›) (B : ℝ≥0 → Ω → ℝ)
    (hB : IsBrownianReal B P) (hBF : Adapted F B)
    (hBindep : ∀ s t : ℝ≥0, s ≤ t →
      Indep (MeasurableSpace.comap (fun ω ↦ B t ω - B s ω) inferInstance) (F s) P)
    (recruitment β₁ β₂ d d₁ σ α η η₁ η₂ : ℝ) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂) :
    LocallyLipschitz (drift recruitment β₁ β₂ d d₁ σ α η) ∧
    LocallyLipschitz (diffusion η₁ η₂) ∧
    ∀ x₀ : State, (∀ j : Fin 4, 0 ≤ x₀ j) →
      ∃ (X : ℝ≥0 → Ω → State) (τₑ : Ω → WithTop ℝ≥0),
        IsLocalSolution P F B (drift recruitment β₁ β₂ d d₁ σ α η)
          (diffusion η₁ η₂) x₀ X τₑ ∧
        IsExplosionTime P X τₑ ∧
        ∀ (Y : ℝ≥0 → Ω → State) (υ : Ω → WithTop ℝ≥0),
          IsLocalSolution P F B (drift recruitment β₁ β₂ d d₁ σ α η)
            (diffusion η₁ η₂) x₀ Y υ →
          ∀ᵐ ω ∂P, υ ω ≤ τₑ ω ∧
            ∀ t : ℝ≥0, (t : WithTop ℝ≥0) < min (τₑ ω) (υ ω) → X t ω = Y t ω := by
  have hb := (contDiff_drift recruitment β₁ β₂ d d₁ σ α η).locallyLipschitz
  have hg := (contDiff_diffusion η₁ η₂).locallyLipschitz
  exact ⟨hb, hg, fun x₀ _ ↦ exists_maximal ⟨hB, hBF, hBindep⟩ hb hg x₀⟩

end WantedExt.Biology.WhiteNoiseTransmissionWanted
