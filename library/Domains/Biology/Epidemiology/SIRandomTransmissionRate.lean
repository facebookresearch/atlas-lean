/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Notation
import Domains.Biology.Dynamics.Logistic
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The SI epidemic with a random transmission rate

`IsSIPath β s₀ S` says that `S` solves the SI equation `S' = -β S (1 - S)`, `S 0 = s₀`, on
`[0, ∞)`, for one path `β` of a random transmission rate `φ(t) P_t`, where `φ` is a deterministic
intervention profile and `P` a positive process. The equation is logistic in the integrated
transmission intensity `H t = ∫₀ᵗ β`, so its long-run behaviour is decided by whether `H` has a
finite limit.

Below, the initial fraction `s₀` lies in `(0, 1)`. `pathwise_solution` takes a rate continuous on
`[0, ∞)`, positive there for its limit statement; `successful_intervention` takes an intervention
profile `φ` that is continuous and positive on `[0, ∞)` and integrable on `(0, ∞)`, and a process
`P` with almost surely continuous positive paths and bounded means.

## Main results

* `pathwise_solution`: for a continuous rate, the unique solution is
  `S t = 1 / (1 + (1 / s₀ - 1) e^{H t})`, and for a positive rate its limit is determined by the
  limit of `H` in `(0, ∞]`.
* `successful_intervention`: an integrable intervention profile and a process with continuous
  positive paths and bounded means give, almost surely, a finite limit of `H` and a limit of the
  susceptible fraction in `(0, s₀)`.
-/

public section

namespace Domains.Biology.Epidemiology.SIRandomTransmissionRate

open Set Filter Topology Real MeasureTheory
open scoped NNReal ENNReal

-- Main's `MathlibExt.Analysis.ODE.Contraction.IsSolutionFrom` asks for derivatives within
-- `[t₀, ∞)`, two-sided after `t₀`; `IsSIPath` asks only for right derivatives at every time.
/-- **Solutions of the SI equation with a time-varying transmission rate.** In a closed
population, the susceptible fraction $S_t$ of an SI epidemic with transmission rate $\beta_t$
solves $dS_t/dt = -\beta_t S_t(1 - S_t)$, $S_0 = s_0$. Reading the equation pathwise, for one path
$t \mapsto \beta_t = \varphi(t) P_t$ of the random rate, on $[0, \infty)$, with $S$ continuous
there and with right derivatives at every time, is introduced here. The definition does not
require $s_0 \in (0, 1)$ or a positive rate.

Source: as defined on the repository page
[Asymptotic susceptible fraction under CIR and Jacobi transmission rates](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-differential-equation-models/stochastic-differential-epidemic-models/si-epidemics-with-stochastic-transmission-rate/asymptotic-susceptible-fraction-under-cir-and-jacobi-transmission-rates.md),
which credits L. A. Valencia, R. A. Morán-Vásquez and D. H. Cataño Salazar, [*Modeling
transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and
preliminary intervention strategies*, Mathematical Biosciences and Engineering 23 (2026),
1995–2017][valencia2026modeling], with locators from its preprint version, arXiv:2604.02224 (2026)
(Proposition 2.1, Theorems 2.2–2.3, Lemmas 2.4–2.5, Propositions 2.6–2.7, Corollary 2.8,
Proposition 2.9) (not read; unverified). -/
def IsSIPath (β : ℝ → ℝ) (s₀ : ℝ) (S : ℝ → ℝ) : Prop :=
  S 0 = s₀ ∧ ContinuousOn S (Ici 0) ∧
    ∀ t, 0 ≤ t → HasDerivWithinAt S (-(β t * S t * (1 - S t))) (Ici t) t

/-- **Continuity of a primitive on $[0, \infty)$.** If $f$ is integrable on every interval
$[0, t]$ with $t \ge 0$, then its primitive $u \mapsto \int_0^u f(s)\,ds$ is continuous on
$[0, \infty)$.

Source: derived here. -/
theorem continuousOn_primitive_Ici {f : ℝ → ℝ}
    (hint : ∀ t, 0 ≤ t → IntervalIntegrable f volume 0 t) :
    ContinuousOn (fun u => ∫ s in (0 : ℝ)..u, f s) (Ici 0) := by
  intro t ht
  have hT : IntegrableOn f (uIcc 0 (t + 1)) := by
    rw [← intervalIntegrable_iff']
    exact hint (t + 1) (by linarith [mem_Ici.1 ht])
  have hc := intervalIntegral.continuousOn_primitive_interval hT
  have hmem : t ∈ uIcc 0 (t + 1) := by
    rw [uIcc_of_le (by linarith [mem_Ici.1 ht])]; exact ⟨ht, by linarith⟩
  refine (hc t hmem).mono_of_mem_nhdsWithin ?_
  rw [uIcc_of_le (by linarith [mem_Ici.1 ht])]
  exact mem_nhdsWithin.2 ⟨Iio (t + 1), isOpen_Iio, by simp,
    fun x hx => ⟨hx.2, (mem_Iio.1 hx.1).le⟩⟩

-- The page's formula is one minus main's logistic curve of unit rate and capacity, run on the
-- clock `H`, from the initial infected fraction `1 - s₀`.
private theorem formula_eq_one_sub_logistic {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 1) (h : ℝ) :
    1 / (1 + (1 / s₀ - 1) * exp h) =
      1 - MathlibExt.Biology.Dynamics.Logistic.logistic 1 1 (1 - s₀) h := by
  obtain ⟨h0, h1⟩ := hs₀
  have he := exp_pos h
  have hd : 0 < 1 + (1 - s₀) * (exp h - 1) := by nlinarith [add_one_le_exp h]
  have hd' : 0 < 1 + (1 / s₀ - 1) * exp h := by
    have : 0 < 1 / s₀ - 1 := by rw [one_div, sub_pos]; exact one_lt_inv₀ h0 |>.2 h1
    positivity
  simp only [MathlibExt.Biology.Dynamics.Logistic.logistic, one_mul]
  rw [eq_sub_iff_add_eq, div_add_div _ _ hd'.ne' hd.ne', div_eq_one_iff_eq (by positivity)]
  field_simp
  ring

-- The SI field `x ↦ -β s x (1 - x)` is Lipschitz on the ball of radius `R` when `|β s| ≤ B`.
private theorem lipschitzOnWith_field {β : ℝ → ℝ} {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R) {s : ℝ}
    (hs : |β s| ≤ B) :
    LipschitzOnWith (Real.toNNReal (B * (1 + 2 * R))) (fun x => -(β s * x * (1 - x)))
      (Metric.closedBall 0 R) := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hx hy
  rw [Real.coe_toNNReal _ (by positivity), Real.dist_eq, Real.dist_eq]
  have hxy : -(β s * x * (1 - x)) - -(β s * y * (1 - y)) = -(β s * (x - y) * (1 - x - y)) := by
    ring
  rw [hxy, abs_neg, abs_mul, abs_mul]
  have h1 : |1 - x - y| ≤ 1 + 2 * R := by
    have := abs_sub (1 - x) y
    have := abs_sub 1 x
    rw [abs_one] at *
    linarith
  calc |β s| * |x - y| * |1 - x - y| ≤ B * |x - y| * (1 + 2 * R) := by
        gcongr
    _ = B * (1 + 2 * R) * |x - y| := by ring

/-- **Pathwise solution of the SI equation in the integrated intensity.** If $\beta$ has continuous
paths, the equation has the unique global solution
$S_t = [1 + (1/s_0 - 1)e^{H_t}]^{-1}$, so $S_\infty = [1 + (1/s_0 - 1)e^{H_\infty}]^{-1}$ is
determined by $H_\infty \in (0, \infty]$.

The following readings are introduced here. The statement is made for one path $\beta$,
continuous on $[0, \infty)$, and an initial fraction $s_0 \in (0, 1)$, with solutions as in the
definition above; uniqueness holds among these solutions at every time $t \ge 0$. The statement
on the limit assumes the path positive on $[0, \infty)$, as the paths of $\varphi(t) P_t$ are,
and says that either $H_t$ has a positive finite limit $H_\infty$ and $S_t$ tends to
$[1 + (1/s_0 - 1)e^{H_\infty}]^{-1}$, or $H_t$ tends to infinity and $S_t$ tends to $0$, the
value of the formula at $H_\infty = \infty$.

Source: as stated on the repository page
[Asymptotic susceptible fraction under CIR and Jacobi transmission rates](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-differential-equation-models/stochastic-differential-epidemic-models/si-epidemics-with-stochastic-transmission-rate/asymptotic-susceptible-fraction-under-cir-and-jacobi-transmission-rates.md),
which credits L. A. Valencia, R. A. Morán-Vásquez and D. H. Cataño Salazar, [*Modeling
transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and
preliminary intervention strategies*, Mathematical Biosciences and Engineering 23 (2026),
1995–2017][valencia2026modeling], with locators from its preprint version, arXiv:2604.02224 (2026)
(Proposition 2.1, Theorems 2.2–2.3, Lemmas 2.4–2.5, Propositions 2.6–2.7, Corollary 2.8,
Proposition 2.9) (not read; unverified). -/
theorem pathwise_solution {β : ℝ → ℝ} (hβ : ContinuousOn β (Ici 0)) {s₀ : ℝ}
    (hs₀ : s₀ ∈ Ioo 0 1) :
    IsSIPath β s₀ (fun t => 1 / (1 + (1 / s₀ - 1) * exp (∫ s in (0 : ℝ)..t, β s))) ∧
    (∀ S, IsSIPath β s₀ S → ∀ t, 0 ≤ t →
      S t = 1 / (1 + (1 / s₀ - 1) * exp (∫ s in (0 : ℝ)..t, β s))) ∧
    ((∀ t, 0 ≤ t → 0 < β t) →
      (∃ h, 0 < h ∧ Tendsto (fun t => ∫ s in (0 : ℝ)..t, β s) atTop (𝓝 h) ∧
        Tendsto (fun t => 1 / (1 + (1 / s₀ - 1) * exp (∫ s in (0 : ℝ)..t, β s))) atTop
          (𝓝 (1 / (1 + (1 / s₀ - 1) * exp h)))) ∨
      (Tendsto (fun t => ∫ s in (0 : ℝ)..t, β s) atTop atTop ∧
        Tendsto (fun t => 1 / (1 + (1 / s₀ - 1) * exp (∫ s in (0 : ℝ)..t, β s))) atTop
          (𝓝 0))) := by
  set H := fun t => ∫ s in (0 : ℝ)..t, β s with hHdef
  set F := fun t => 1 / (1 + (1 / s₀ - 1) * exp (H t)) with hFdef
  obtain ⟨h0, h1⟩ := hs₀
  have hc : 0 < 1 / s₀ - 1 := by rw [one_div, sub_pos]; exact (one_lt_inv₀ h0).2 h1
  have hFL : ∀ t, F t = 1 - MathlibExt.Biology.Dynamics.Logistic.logistic 1 1 (1 - s₀) (H t) :=
    fun t => formula_eq_one_sub_logistic ⟨h0, h1⟩ (H t)
  -- existence
  have hsol : IsSIPath β s₀ F := by
    refine ⟨?_, ?_, fun t ht => ?_⟩
    · change 1 / (1 + (1 / s₀ - 1) * exp (∫ s in (0 : ℝ)..0, β s)) = s₀
      rw [intervalIntegral.integral_same, exp_zero, mul_one]
      field_simp
      ring
    · have hHc := continuousOn_primitive_Ici fun u hu =>
        (hβ.mono fun x hx => by rw [uIcc_of_le hu] at hx; exact hx.1).intervalIntegrable
      exact (continuousOn_const.div (continuousOn_const.add (continuousOn_const.mul
        (continuous_exp.comp_continuousOn hHc))) fun t _ => by positivity)
    · have hden : (1 : ℝ) + (1 - s₀) * (exp (1 * H t) - 1) ≠ 0 := by
        rw [one_mul]; nlinarith [exp_pos (H t), add_one_le_exp (H t)]
      have hH : HasDerivWithinAt H (β t) (Ici t) t :=
        intervalIntegral.integral_hasDerivWithinAt_right (t := Ioi t)
          ((hβ.mono fun x hx => by rw [uIcc_of_le ht] at hx; exact hx.1).intervalIntegrable)
          ((hβ.mono fun x hx => ht.trans (le_of_lt hx)).stronglyMeasurableAtFilter_nhdsWithin
            measurableSet_Ioi t)
          ((hβ t ht).mono fun x hx => ht.trans (le_of_lt hx))
      have hL := (MathlibExt.Biology.Dynamics.Logistic.hasDerivAt_logistic (r := 1)
        (x₀ := 1 - s₀) one_ne_zero hden).comp_hasDerivWithinAt t hH
      have hF : F = fun u => 1 - MathlibExt.Biology.Dynamics.Logistic.logistic 1 1 (1 - s₀) (H u) :=
        funext hFL
      rw [hF]
      refine ((hasDerivWithinAt_const t (Ici t) (1 : ℝ)).sub hL).congr_deriv ?_
      simp only [div_one]
      ring
  refine ⟨hsol, fun S hS t ht => ?_, fun hpos => ?_⟩
  · -- uniqueness on `[0, t]`
    have hcS : ContinuousOn S (Icc 0 t) := hS.2.1.mono Icc_subset_Ici_self
    have hcF : ContinuousOn F (Icc 0 t) := hsol.2.1.mono Icc_subset_Ici_self
    obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcS
    obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcF
    obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn (hβ.mono Icc_subset_Ici_self)
    set R := max (max R₁ R₂) 0
    have hR : 0 ≤ R := le_max_right _ _
    have hB0 : 0 ≤ max B 0 := le_max_right _ _
    have heq := ODE_solution_unique_of_mem_Icc_right (v := fun s x => -(β s * x * (1 - x)))
      (s := fun _ => Metric.closedBall 0 R)
      (fun s hs => lipschitzOnWith_field hB0 hR
        (((Real.norm_eq_abs _).symm.le.trans (hB s (Ico_subset_Icc_self hs))).trans
          (le_max_left _ _)))
      hcS (fun s hs => hS.2.2 s hs.1)
      (fun s hs => mem_closedBall_zero_iff.2
        ((hR₁ s (Ico_subset_Icc_self hs)).trans ((le_max_left _ _).trans (le_max_left _ _))))
      hcF (fun s hs => hsol.2.2 s hs.1)
      (fun s hs => mem_closedBall_zero_iff.2
        ((hR₂ s (Ico_subset_Icc_self hs)).trans ((le_max_right _ _).trans (le_max_left _ _))))
      (hS.1.trans hsol.1.symm) ⟨ht, le_rfl⟩
    exact heq
  · -- the limit of the clock and of the susceptible fraction
    have hmono : ∀ a b, 0 ≤ a → a ≤ b → H a ≤ H b := by
      intro a b ha hab
      have hint : ∀ u v, 0 ≤ u → u ≤ v → IntervalIntegrable β volume u v := fun u v hu huv =>
        (hβ.mono fun x hx => by rw [uIcc_of_le huv] at hx; exact hu.trans hx.1).intervalIntegrable
      have hsplit := intervalIntegral.integral_add_adjacent_intervals (hint 0 a le_rfl ha)
        (hint a b ha hab)
      have hnn : 0 ≤ ∫ s in a..b, β s :=
        intervalIntegral.integral_nonneg hab fun x hx => (hpos x (ha.trans hx.1)).le
      simp only [hHdef]
      linarith
    set g : ℝ → ℝ := fun t => H (max t 0)
    have hg : Monotone g := fun a b hab =>
      hmono _ _ (le_max_right _ _) (max_le_max hab le_rfl)
    have hgH : g =ᶠ[atTop] H := by
      filter_upwards [eventually_ge_atTop 0] with t ht
      simp only [g, max_eq_left ht]
    have hH1 : 0 < H 1 := by
      simp only [hHdef]
      exact intervalIntegral.intervalIntegral_pos_of_pos_on
        ((hβ.mono fun x hx => by rw [uIcc_of_le zero_le_one] at hx; exact hx.1).intervalIntegrable)
        (fun x hx => hpos x hx.1.le) zero_lt_one
    have hFc : Continuous fun h : ℝ => 1 / (1 + (1 / s₀ - 1) * exp h) := by
      refine continuous_const.div (continuous_const.add (continuous_const.mul continuous_exp))
        fun h => by positivity
    by_cases hbdd : BddAbove (range g)
    · left
      have hlim := tendsto_atTop_ciSup hg hbdd
      refine ⟨⨆ t, g t, lt_of_lt_of_le hH1 ?_, hlim.congr' hgH, ?_⟩
      · have := le_ciSup hbdd 1
        simpa [g] using this
      · exact (hFc.tendsto _).comp (hlim.congr' hgH)
    · right
      have htop : Tendsto g atTop atTop := by
        refine tendsto_atTop_atTop_of_monotone hg fun b => ?_
        rw [not_bddAbove_iff] at hbdd
        obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hbdd b
        exact ⟨a, ha.le⟩
      have hH : Tendsto H atTop atTop := htop.congr' hgH
      refine ⟨hH, ?_⟩
      have h2 : Tendsto (fun t => 1 + (1 / s₀ - 1) * exp (H t)) atTop atTop :=
        tendsto_atTop_add_const_left _ 1 ((tendsto_exp_atTop.comp hH).const_mul_atTop hc)
      have h3 := h2.inv_tendsto_atTop
      refine h3.congr fun t => ?_
      simp only [hFdef, Pi.inv_apply, one_div]

/-- **Escape of a positive fraction under an integrable intervention.** If
$\int_0^\infty \varphi(s)\,ds < \infty$ and $P$ has almost surely continuous positive paths with
$\sup_t \mathbb E[P_t] < \infty$, then $H_\infty < \infty$ almost surely and
$S_\infty \in (0, s_0)$ almost surely: a positive fraction escapes infection.

The following readings are introduced here. The profile $\varphi$ is continuous and positive on
$[0, \infty)$ and integrable on $(0, \infty)$, and the process $P$ is indexed by times $t \ge 0$,
jointly measurable in time and outcome, with every $P_t$ integrable and with means bounded by one
constant. The finiteness of $H_\infty$ is the convergence of $H_t = \int_0^t \varphi(s) P_s\,ds$
to a finite limit, and $S_\infty \in (0, s_0)$ is the convergence, to a limit in $(0, s_0)$, of
every solution driven by the path, for an initial fraction $s_0 \in (0, 1)$.

Source: as stated on the repository page
[Asymptotic susceptible fraction under CIR and Jacobi transmission rates](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/stochastic-epidemic-models/stochastic-differential-equation-models/stochastic-differential-epidemic-models/si-epidemics-with-stochastic-transmission-rate/asymptotic-susceptible-fraction-under-cir-and-jacobi-transmission-rates.md),
which credits L. A. Valencia, R. A. Morán-Vásquez and D. H. Cataño Salazar, [*Modeling
transmission intensity in SI epidemics via CIR and Jacobi processes: Asymptotic results and
preliminary intervention strategies*, Mathematical Biosciences and Engineering 23 (2026),
1995–2017][valencia2026modeling], with locators from its preprint version, arXiv:2604.02224 (2026)
(Proposition 2.1, Theorems 2.2–2.3, Lemmas 2.4–2.5, Propositions 2.6–2.7, Corollary 2.8,
Proposition 2.9) (not read; unverified). -/
theorem successful_intervention {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {φ : ℝ → ℝ} (hφc : ContinuousOn φ (Ici 0))
    (hφpos : ∀ t, 0 ≤ t → 0 < φ t) (hφi : IntegrableOn φ (Ioi 0)) {P : ℝ≥0 → Ω → ℝ}
    (hPm : Measurable fun p : ℝ≥0 × Ω => P p.1 p.2)
    (hPc : ∀ᵐ ω ∂μ, Continuous (fun t => P t ω) ∧ ∀ t, 0 < P t ω)
    (hPb : ∃ C, ∀ t, Integrable (P t) μ ∧ ∫ ω, P t ω ∂μ ≤ C) {s₀ : ℝ} (hs₀ : s₀ ∈ Ioo 0 1) :
    ∀ᵐ ω ∂μ, (∃ h, Tendsto (fun t => ∫ s in (0 : ℝ)..t, φ s * P s.toNNReal ω) atTop (𝓝 h)) ∧
      ∀ S, IsSIPath (fun t => φ t * P t.toNNReal ω) s₀ S →
        ∃ s, Tendsto S atTop (𝓝 s) ∧ 0 < s ∧ s < s₀ := by
  obtain ⟨C, hC⟩ := hPb
  set ν := volume.restrict (Ioi (0 : ℝ))
  set f : Ω → ℝ → ℝ≥0∞ := fun ω t => ENNReal.ofReal (φ t * P t.toNNReal ω)
  have hφm : AEMeasurable φ ν := (hφc.mono Ioi_subset_Ici_self).aemeasurable measurableSet_Ioi
  have hPm' : Measurable fun p : Ω × ℝ => P p.2.toNNReal p.1 :=
    hPm.comp (measurable_real_toNNReal.comp measurable_snd |>.prodMk measurable_fst)
  have hfm : AEMeasurable (Function.uncurry f) (μ.prod ν) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((hφm.comp_snd).mul hPm'.aemeasurable)
  -- the expected integrated intensity is finite (Tonelli)
  have hinner : ∀ t ∈ Ioi (0 : ℝ), ∫⁻ ω, f ω t ∂μ ≤ ENNReal.ofReal (φ t) * ENNReal.ofReal C := by
    intro t ht
    have hφt : 0 ≤ φ t := (hφpos t (le_of_lt ht)).le
    have hnn : 0 ≤ᵐ[μ] P t.toNNReal := hPc.mono fun ω h => (h.2 _).le
    calc ∫⁻ ω, f ω t ∂μ = ENNReal.ofReal (φ t) * ∫⁻ ω, ENNReal.ofReal (P t.toNNReal ω) ∂μ := by
          rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
          exact lintegral_congr fun ω => ENNReal.ofReal_mul hφt
      _ = ENNReal.ofReal (φ t) * ENNReal.ofReal (∫ ω, P t.toNNReal ω ∂μ) := by
          rw [ofReal_integral_eq_lintegral_ofReal (hC _).1 hnn]
      _ ≤ ENNReal.ofReal (φ t) * ENNReal.ofReal C :=
          by gcongr; exact (hC _).2
  have hfin : ∫⁻ ω, ∫⁻ t, f ω t ∂ν ∂μ < ∞ := by
    rw [lintegral_lintegral_swap hfm]
    calc ∫⁻ t, ∫⁻ ω, f ω t ∂μ ∂ν ≤ ∫⁻ t, ENNReal.ofReal (φ t) * ENNReal.ofReal C ∂ν :=
          setLIntegral_mono' measurableSet_Ioi hinner
      _ = (∫⁻ t, ENNReal.ofReal (φ t) ∂ν) * ENNReal.ofReal C := lintegral_mul_const' _ _
          ENNReal.ofReal_ne_top
      _ < ∞ := ENNReal.mul_lt_top hφi.lintegral_lt_top ENNReal.ofReal_lt_top
  have hae := ae_lt_top' hfm.lintegral_prod_right' hfin.ne
  filter_upwards [hae, hPc] with ω hω hcont
  set β : ℝ → ℝ := fun t => φ t * P t.toNNReal ω
  have hβc : ContinuousOn β (Ici 0) :=
    hφc.mul ((hcont.1.comp continuous_real_toNNReal).continuousOn)
  have hβpos : ∀ t, 0 ≤ t → 0 < β t := fun t ht => mul_pos (hφpos t ht) (hcont.2 _)
  have hint : IntegrableOn β (Ioi 0) := by
    refine ⟨(hβc.mono Ioi_subset_Ici_self).aestronglyMeasurable measurableSet_Ioi, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal]
    · exact hω
    · exact (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht =>
        (hβpos t (le_of_lt ht)).le)
  have hlim := intervalIntegral_tendsto_integral_Ioi 0 hint tendsto_id
  obtain ⟨-, huniq, hdich⟩ := pathwise_solution hβc hs₀
  rcases hdich hβpos with ⟨h, hh, hH, hF⟩ | ⟨hH, -⟩
  · obtain ⟨h0, h1⟩ := hs₀
    have hc : 0 < 1 / s₀ - 1 := by rw [one_div, sub_pos]; exact (one_lt_inv₀ h0).2 h1
    refine ⟨⟨h, hH⟩, fun S hS => ⟨_, hF.congr' ?_, by positivity, ?_⟩⟩
    · filter_upwards [eventually_ge_atTop 0] with t ht
      exact (huniq S hS t ht).symm
    · have he : 1 < exp h := one_lt_exp_iff.2 hh
      rw [div_lt_iff₀ (by positivity)]
      have : s₀ * (1 + (1 / s₀ - 1) * exp h) = s₀ + (1 - s₀) * exp h := by
        field_simp
      rw [this]
      nlinarith
  · exact absurd hH (not_tendsto_atTop_of_tendsto_nhds hlim)

end Domains.Biology.Epidemiology.SIRandomTransmissionRate
