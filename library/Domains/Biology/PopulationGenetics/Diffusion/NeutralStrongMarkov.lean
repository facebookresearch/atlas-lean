/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Probability.Process.Stopping
public import Domains.Biology.PopulationGenetics.Diffusion.NeutralMartingaleProblem.Markov
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecificLimits.Basic
import MathlibExt.Probability.Process.DyadicStoppingTime

/-!
# Strong Markov property of the neutral Wright–Fisher diffusion

Let `X` be a continuous `[0, 1]`-valued process, adapted to a filtration `ℱ` indexed by `ℝ≥0`,
that is Markov with respect to `ℱ` with the neutral Wright–Fisher transition semigroup
`wfSemigroup`, in the conditional-expectation form taken by
`NeutralMartingaleProblem.isWrightFisherSolution_zero_of_markov`:
for `s ≤ t` and every continuous `g` on `[0, 1]`,
`μ[g (X t) | ℱ s] = (wfSemigroup (t - s) g) (X s)` almost surely (states are read in `[0, 1]`
through `Set.projIcc`). This file proves that `X` is then **strongly** Markov: for every
`ℱ`-stopping time `τ : Ω → WithTop ℝ≥0`, every `t ≥ 0` and every continuous `g`,
`μ[1_{τ < ∞} g (X (τ + t)) | ℱ_τ] = 1_{τ < ∞} (wfSemigroup t g) (X τ)` almost surely.

The Markov property is a hypothesis of the general result. For the selected realization
`modifiedProcess x` with its natural filtration it is proved, in exactly the form assumed here,
by `NeutralMartingaleProblem.condExp_modifiedProcess_eq_wfSemigroup`;
`condExp_modifiedProcess_stoppedValue_add` specializes the general result to that realization
and `condExp_modifiedState_stoppedValue_add` discharges the hypothesis.

## Main results

* `setIntegral_stoppedValue_add_eq`: the strong Markov property integrated over an event
  `A ∈ ℱ_τ` intersected with `{τ < ∞}`.
* `condExp_stoppedValue_add_ae_eq`: the strong Markov property in conditional-expectation form.
* `condExp_stoppedValue_add_ae_eq_of_ne_top`: the same for an everywhere-finite stopping time,
  without indicators.
* `condExp_modifiedProcess_stoppedValue_add`: the specialization to the neutral Wright–Fisher
  realization `modifiedProcess x` under `rawMeasure x` with `naturalFiltration x`.
* `condExp_modifiedState_stoppedValue_add`: the same with the Markov hypothesis discharged.

## Method

The classical argument for Feller processes. For the dyadic upper approximations
`τₙ = ⌈2ⁿ τ⌉ / 2ⁿ` the event `A ∩ {τₙ = k / 2ⁿ}` lies in `ℱ (k / 2ⁿ)` when `A ∈ ℱ_τ`, so the
simple Markov property at the deterministic times `k / 2ⁿ ≤ k / 2ⁿ + t`, summed over the countable
partition `{τₙ = k / 2ⁿ}` of `{τ < ∞}`, gives the integrated identity at `τₙ`. As `n → ∞`,
`τₙ ↓ τ`, and both integrands converge pointwise by path continuity of `X` and continuity of `g`
and `wfSemigroup t g`; they are bounded, so dominated convergence passes the identity to `τ`.
The right-hand side is `ℱ_τ`-measurable because a continuous adapted process is progressively
measurable.

## Scope

Proved for one-time functionals `g (X (τ + t))` with `g` continuous on `[0, 1]`, the class used
by the Markov hypothesis. Bounded measurable `g` and multi-time and path functionals of the
post-`τ` process are the monotone-class extensions in `Diffusion.NeutralMonotoneClass`.

## References

* S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley
  (1986), ch. 4, §1 (Markov processes) and ch. 4, Thm. 2.7 (Feller processes are
  strong Markov, via dyadic approximation of stopping times).
* D. Revuz and M. Yor, *Continuous Martingales and Brownian Motion*, 3rd ed., Springer (1999),
  ch. III, §3 (strong Markov property of Feller processes).
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal unitInterval

namespace MathlibExt.Biology.PopulationGenetics.Diffusion.NeutralStrongMarkov

open MathlibExt.Biology.PopulationGenetics.Diffusion.WrightFisherSemigroup
open MathlibExt.Probability.DyadicStoppingTime

noncomputable section

/-- States are read in `[0, 1]` through `Set.projIcc`, as in the Markov hypothesis. -/
local notation "toI" => projIcc (0 : ℝ) 1 zero_le_one

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℝ≥0 mΩ} {μ : Measure Ω}
  {X : ℝ≥0 → Ω → ℝ} {τ : Ω → WithTop ℝ≥0}

-- The operator formulation and the common convergence argument come from SelectionMonotoneClass.
/-- The integrated identity at a dyadic approximation of `τ`, for an arbitrary family of
operators `P` on continuous functions for which `X` is Markov. -/
private theorem setIntegral_dyadic [IsFiniteMeasure μ] {P : ℝ≥0 → C(I, ℝ) → C(I, ℝ)}
    (hcont : ∀ ω, Continuous fun t => X t ω) (hadapt : StronglyAdapted ℱ X)
    (hmarkov : ∀ s t : ℝ≥0, s ≤ t → ∀ g : C(I, ℝ),
      μ[fun ω => g (toI (X t ω)) | ℱ s] =ᵐ[μ] fun ω => P (t - s) g (toI (X s ω)))
    (hτ : IsStoppingTime ℱ τ) {A : Set Ω} (hA : MeasurableSet[hτ.measurableSpace] A)
    (t : ℝ≥0) (g : C(I, ℝ)) (n : ℕ) :
    ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, g (toI (X (dyadicUp n (τ ω).untopA + t) ω)) ∂μ =
      ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, P t g (toI (X (dyadicUp n (τ ω).untopA) ω)) ∂μ := by
  have hX := measurable_uncurry_of_continuous_of_stronglyAdapted hcont hadapt
  have hρ : Measurable fun ω => dyadicUp n (τ ω).untopA :=
    (measurable_dyadicUp n).comp hτ.measurable'.untopA
  have hS : ∀ k, MeasurableSet (A ∩ dyadicSet τ n k) := fun k =>
    ℱ.le _ _ (measurableSet_inter_dyadicSet hτ hA n k)
  have hU : A ∩ {ω | τ ω ≠ ⊤} = ⋃ k, A ∩ dyadicSet τ n k := by
    ext ω
    simp [dyadicSet]
  have hD : Pairwise (Function.onFun Disjoint fun k => A ∩ dyadicSet τ n k) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    rintro ω ⟨-, -, hi⟩ ⟨-, -, hj⟩
    exact hij (hi.symm.trans hj)
  rw [hU, integral_iUnion hS hD (integrable_comp_projIcc_time hX (hρ.add_const t) g).integrableOn,
    integral_iUnion hS hD (integrable_comp_projIcc_time hX hρ (P t g)).integrableOn]
  refine tsum_congr fun k => ?_
  have hm := hmarkov (grid n k) (grid n k + t) le_self_add g
  have hgap : grid n k + t - grid n k = t := add_tsub_cancel_left _ _
  calc ∫ ω in A ∩ dyadicSet τ n k, g (toI (X (dyadicUp n (τ ω).untopA + t) ω)) ∂μ
      = ∫ ω in A ∩ dyadicSet τ n k, g (toI (X (grid n k + t) ω)) ∂μ :=
        setIntegral_congr_fun (hS k) fun ω hω => by
          simp only [dyadicUp_of_mem_dyadicSet hω.2]
    _ = ∫ ω in A ∩ dyadicSet τ n k,
          (μ[fun ω => g (toI (X (grid n k + t) ω)) | ℱ (grid n k)]) ω ∂μ :=
        (setIntegral_condExp (ℱ.le _)
          (integrable_comp_projIcc ((hadapt _).mono (ℱ.le _)).measurable g)
          (measurableSet_inter_dyadicSet hτ hA n k)).symm
    _ = ∫ ω in A ∩ dyadicSet τ n k, P t g (toI (X (grid n k) ω)) ∂μ :=
        setIntegral_congr_ae (hS k) (hm.mono fun ω hω _ => by rw [hω, hgap])
    _ = ∫ ω in A ∩ dyadicSet τ n k, P t g (toI (X (dyadicUp n (τ ω).untopA) ω)) ∂μ :=
        (setIntegral_congr_fun (hS k) fun ω hω => by
          simp only [dyadicUp_of_mem_dyadicSet hω.2]).symm

/-- Convergence of the shifted dyadic integrals, also used with zero shift. -/
private theorem tendsto_setIntegral_dyadicUp [hμ : IsFiniteMeasure μ]
    (hcont : ∀ ω, Continuous fun t => X t ω) (hadapt : StronglyAdapted ℱ X)
    (hτ : IsStoppingTime ℱ τ) (B : Set Ω) (c : ℝ≥0) (h : C(I, ℝ)) :
    Tendsto (fun n => ∫ ω in B, h (toI (X (dyadicUp n (τ ω).untopA + c) ω)) ∂μ) atTop
      (𝓝 (∫ ω in B, h (toI (X ((τ ω).untopA + c) ω)) ∂μ)) :=
  tendsto_integral_of_dominated_convergence (fun _ => ‖h‖)
    (fun n => (measurable_comp_projIcc_time
      (measurable_uncurry_of_continuous_of_stronglyAdapted hcont hadapt)
      (((measurable_dyadicUp n).comp hτ.measurable'.untopA).add_const c) h).aestronglyMeasurable)
    (integrable_const _) (fun _ => Eventually.of_forall fun _ => h.norm_coe_le_norm _)
    (Eventually.of_forall fun ω => ((h.continuous.comp continuous_projIcc).tendsto _).comp
      (((hcont ω).tendsto _).comp ((tendsto_dyadicUp _).add_const c)))

/-! ### The strong Markov property -/

/-- **Integrated strong Markov identity.** On a finite measure space $(\Omega,\mu)$ with
filtration $(\mathcal F_s)_{s\ge 0}$, let $X$ be a strongly adapted real process with continuous
paths. Write $I=[0,1]$ and $Z_s=\min(1,\max(0,X_s))$. Let $P_r:C(I,\mathbb R)\to C(I,\mathbb R)$
for $r\ge 0$. Suppose that for $0\le s\le u$ and every $f\in C(I,\mathbb R)$,
$\mathbb E_\mu[f(Z_u)\mid\mathcal F_s]=(P_{u-s}f)(Z_s)$ almost everywhere.
For any stopping time $\tau:\Omega\to[0,\infty]$, event $A\in\mathcal F_\tau$, $t\ge 0$ and
$g\in C(I,\mathbb R)$, put $B=A\cap\{\tau<\infty\}$. Then
$\int_B g(Z_{\tau+t})\,d\mu=\int_B (P_tg)(Z_\tau)\,d\mu$. -/
theorem setIntegral_stoppedValue_add_eq_op [hμ : IsFiniteMeasure μ]
    {P : ℝ≥0 → C(I, ℝ) → C(I, ℝ)}
    (hcont : ∀ ω, Continuous fun t => X t ω) (hadapt : StronglyAdapted ℱ X)
    (hmarkov : ∀ s t : ℝ≥0, s ≤ t → ∀ g : C(I, ℝ),
      μ[fun ω => g (toI (X t ω)) | ℱ s] =ᵐ[μ] fun ω => P (t - s) g (toI (X s ω)))
    (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) (g : C(I, ℝ)) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, g (toI (stoppedValue X (fun ω => τ ω + t) ω)) ∂μ =
      ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, P t g (toI (stoppedValue X τ ω)) ∂μ := by
  have hB : MeasurableSet (A ∩ {ω | τ ω ≠ ⊤}) :=
    (hτ.measurableSpace_le _ hA).inter hτ.measurableSet_eq_top.compl
  have hcongr : ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, g (toI (stoppedValue X (fun ω => τ ω + t) ω)) ∂μ =
      ∫ ω in A ∩ {ω | τ ω ≠ ⊤}, g (toI (X ((τ ω).untopA + t) ω)) ∂μ :=
    setIntegral_congr_fun hB fun ω hω => by simp only [stoppedValue_add_of_ne_top hω.2]
  rw [hcongr]
  simp only [stoppedValue]
  have hL := tendsto_setIntegral_dyadicUp (μ := μ) hcont hadapt hτ (A ∩ {ω | τ ω ≠ ⊤}) t g
  have hR := tendsto_setIntegral_dyadicUp (μ := μ) hcont hadapt hτ (A ∩ {ω | τ ω ≠ ⊤}) 0 (P t g)
  simp only [add_zero] at hR
  exact tendsto_nhds_unique
    (hL.congr fun n => setIntegral_dyadic hcont hadapt hmarkov hτ hA t g n) hR

/-- **Strong Markov property, integrated form.** Let `μ` be a finite measure and `X` a real process
with continuous paths, adapted to `ℱ`, whose states are read in `[0, 1]` through the clamp
`π = projIcc 0 1`, Markov for the neutral semigroup:
`μ[g (π (X t)) | ℱ s] = (wfSemigroup (t - s) g) (π (X s))` almost surely for `s ≤ t` and every
continuous `g`. Then for every `ℱ`-stopping time `τ`, every `A ∈ ℱ_τ`, every `t ≥ 0` and every
continuous `g` on `[0, 1]`,
`∫_{A ∩ {τ < ∞}} g (π (X (τ + t))) dμ = ∫_{A ∩ {τ < ∞}} (wfSemigroup t g) (π (X τ)) dμ`.

Source: Ethier & Kurtz (1986), ch. 4, Thm. 2.7; Revuz & Yor (1999), ch. III, §3
(dyadic approximation of `τ` from above and right continuity of the paths). -/
theorem setIntegral_stoppedValue_add_eq [IsFiniteMeasure μ]
    (hcont : ∀ ω, Continuous fun t => X t ω) (hadapt : StronglyAdapted ℱ X)
    (hmarkov : ∀ s t : ℝ≥0, s ≤ t → ∀ g : C(I, ℝ),
      μ[fun ω => g (projIcc (0 : ℝ) 1 zero_le_one (X t ω)) | ℱ s] =ᵐ[μ]
        fun ω => wfSemigroup ((t : ℝ) - s) g (projIcc (0 : ℝ) 1 zero_le_one (X s ω)))
    (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) (g : C(I, ℝ)) {A : Set Ω}
    (hA : MeasurableSet[hτ.measurableSpace] A) :
    ∫ ω in A ∩ {ω | τ ω ≠ ⊤},
        g (projIcc (0 : ℝ) 1 zero_le_one (stoppedValue X (fun ω => τ ω + t) ω)) ∂μ =
      ∫ ω in A ∩ {ω | τ ω ≠ ⊤},
        wfSemigroup t g (projIcc (0 : ℝ) 1 zero_le_one (stoppedValue X τ ω)) ∂μ := by
  refine setIntegral_stoppedValue_add_eq_op (P := fun r f => wfSemigroup (r : ℝ) f)
    hcont hadapt ?_ hτ t g hA
  intro s u hsu f
  simpa only [NNReal.coe_sub hsu] using hmarkov s u hsu f

/-- **Strong Markov property of the neutral Wright–Fisher diffusion.** Let `μ` be a finite measure
and `X` a real process with continuous paths, adapted to `ℱ`, whose states are read in `[0, 1]`
through the clamp `π = projIcc 0 1`, Markov for the neutral semigroup:
`μ[g (π (X t)) | ℱ s] = (wfSemigroup (t - s) g) (π (X s))` almost surely for `s ≤ t` and every
continuous `g`. Then for every `ℱ`-stopping time `τ`, every `t ≥ 0` and every continuous `g` on
`[0, 1]`, `μ[1_{τ < ∞} g (π (X (τ + t))) | ℱ_τ] = 1_{τ < ∞} (wfSemigroup t g) (π (X τ))` almost
surely.

Source: Ethier & Kurtz (1986), ch. 4, Thm. 2.7; Revuz & Yor (1999), ch. III, §3. -/
theorem condExp_stoppedValue_add_ae_eq [IsFiniteMeasure μ]
    (hcont : ∀ ω, Continuous fun t => X t ω) (hadapt : StronglyAdapted ℱ X)
    (hmarkov : ∀ s t : ℝ≥0, s ≤ t → ∀ g : C(I, ℝ),
      μ[fun ω => g (projIcc (0 : ℝ) 1 zero_le_one (X t ω)) | ℱ s] =ᵐ[μ]
        fun ω => wfSemigroup ((t : ℝ) - s) g (projIcc (0 : ℝ) 1 zero_le_one (X s ω)))
    (hτ : IsStoppingTime ℱ τ) (t : ℝ≥0) (g : C(I, ℝ)) :
    μ[{ω | τ ω ≠ ⊤}.indicator
        (fun ω => g (projIcc (0 : ℝ) 1 zero_le_one (stoppedValue X (fun ω => τ ω + t) ω))) |
        hτ.measurableSpace] =ᵐ[μ]
      {ω | τ ω ≠ ⊤}.indicator
        (fun ω => wfSemigroup t g (projIcc (0 : ℝ) 1 zero_le_one (stoppedValue X τ ω))) := by
  have hX := measurable_uncurry_of_continuous_of_stronglyAdapted hcont hadapt
  have hτm : Measurable fun ω => (τ ω).untopA := hτ.measurable'.untopA
  have hfin : MeasurableSet[hτ.measurableSpace] {ω | τ ω ≠ ⊤} :=
    hτ.measurable (measurableSet_singleton ⊤).compl
  have hfin' : MeasurableSet {ω | τ ω ≠ ⊤} := hτ.measurableSpace_le _ hfin
  have hG : StronglyMeasurable[hτ.measurableSpace]
      ({ω | τ ω ≠ ⊤}.indicator fun ω => wfSemigroup t g (toI (stoppedValue X τ ω))) :=
    ((((wfSemigroup t g).continuous.comp continuous_projIcc).measurable.comp
      (measurable_stoppedValue (hadapt.isStronglyProgressive_of_continuous hcont)
        hτ)).stronglyMeasurable).indicator hfin
  have hFeq : {ω | τ ω ≠ ⊤}.indicator
        (fun ω => g (toI (stoppedValue X (fun ω => τ ω + t) ω))) =
      {ω | τ ω ≠ ⊤}.indicator (fun ω => g (toI (X ((τ ω).untopA + t) ω))) :=
    indicator_congr fun ω hω => by simp only [stoppedValue_add_of_ne_top hω]
  have hFint : Integrable ({ω | τ ω ≠ ⊤}.indicator
      (fun ω => g (toI (stoppedValue X (fun ω => τ ω + t) ω)))) μ := by
    rw [hFeq]
    exact (integrable_comp_projIcc_time hX (hτm.add_const t) g).indicator hfin'
  have hGint : Integrable ({ω | τ ω ≠ ⊤}.indicator
      fun ω => wfSemigroup t g (toI (stoppedValue X τ ω))) μ :=
    (integrable_comp_projIcc_time hX hτm (wfSemigroup t g)).indicator hfin'
  refine (ae_eq_condExp_of_forall_setIntegral_eq hτ.measurableSpace_le hFint
    (fun s _ _ => hGint.integrableOn) (fun s hs _ => ?_) hG.aestronglyMeasurable).symm
  rw [setIntegral_indicator hfin', setIntegral_indicator hfin']
  exact (setIntegral_stoppedValue_add_eq hcont hadapt hmarkov hτ t g hs).symm

/-- **Strong Markov property at an everywhere-finite stopping time.** Let `μ` be a finite measure
and `X` a real process with continuous paths, adapted to `ℱ`, whose states are read in `[0, 1]`
through the clamp `π = projIcc 0 1`, Markov for the neutral semigroup:
`μ[g (π (X t)) | ℱ s] = (wfSemigroup (t - s) g) (π (X s))` almost surely for `s ≤ t` and every
continuous `g`. If the `ℱ`-stopping time `τ` never takes the value `∞`, then for every `t ≥ 0` and
every continuous `g` on `[0, 1]`, `μ[g (π (X (τ + t))) | ℱ_τ] = (wfSemigroup t g) (π (X τ))` almost
surely. -/
theorem condExp_stoppedValue_add_ae_eq_of_ne_top [IsFiniteMeasure μ]
    (hcont : ∀ ω, Continuous fun t => X t ω) (hadapt : StronglyAdapted ℱ X)
    (hmarkov : ∀ s t : ℝ≥0, s ≤ t → ∀ g : C(I, ℝ),
      μ[fun ω => g (projIcc (0 : ℝ) 1 zero_le_one (X t ω)) | ℱ s] =ᵐ[μ]
        fun ω => wfSemigroup ((t : ℝ) - s) g (projIcc (0 : ℝ) 1 zero_le_one (X s ω)))
    (hτ : IsStoppingTime ℱ τ) (hτ_fin : ∀ ω, τ ω ≠ ⊤) (t : ℝ≥0) (g : C(I, ℝ)) :
    μ[fun ω => g (projIcc (0 : ℝ) 1 zero_le_one (stoppedValue X (fun ω => τ ω + t) ω)) |
        hτ.measurableSpace] =ᵐ[μ]
      fun ω => wfSemigroup t g (projIcc (0 : ℝ) 1 zero_le_one (stoppedValue X τ ω)) := by
  have hs : {ω | τ ω ≠ ⊤} = univ := eq_univ_of_forall hτ_fin
  simpa only [hs, indicator_univ] using
    condExp_stoppedValue_add_ae_eq hcont hadapt hmarkov hτ t g

/-! ### The neutral Wright–Fisher realization -/

open MathlibExt.Biology.PopulationGenetics.Diffusion.NeutralWrightFisherRaw
open MathlibExt.Biology.PopulationGenetics.Diffusion.NeutralMartingaleProblem

/-- **Strong Markov property of the neutral Wright–Fisher realization.** Suppose the selected
continuous realization `modifiedProcess x` under `rawMeasure x` is Markov for its natural
filtration with the neutral semigroup, in the form of
`NeutralMartingaleProblem.isWrightFisherSolution_zero_of_markov`. Then for every stopping time
`τ` of `naturalFiltration x`, every `t ≥ 0` and every continuous `g` on `[0, 1]`,
`E_x[1_{τ < ∞} g (X (τ + t)) | ℱ_τ] = 1_{τ < ∞} (wfSemigroup t g) (X τ)` almost surely, where
`X = modifiedState x` is the realization read in the state space `[0, 1]`.

Source: Ethier & Kurtz (1986), ch. 4, Thm. 2.7 and ch. 10 (Wright–Fisher diffusion). -/
theorem condExp_modifiedProcess_stoppedValue_add (x : I)
    (hmarkov : ∀ s t : ℝ≥0, s ≤ t → ∀ g : C(I, ℝ),
      (rawMeasure x)[fun ω => g (projIcc (0 : ℝ) 1 zero_le_one (modifiedProcess x t ω)) |
          naturalFiltration x s] =ᵐ[rawMeasure x]
        fun ω =>
          wfSemigroup ((t : ℝ) - s) g (projIcc (0 : ℝ) 1 zero_le_one (modifiedProcess x s ω)))
    {τ : SamplePath → WithTop ℝ≥0} (hτ : IsStoppingTime (naturalFiltration x) τ) (t : ℝ≥0)
    (g : C(I, ℝ)) :
    (rawMeasure x)[{ω | τ ω ≠ ⊤}.indicator
        (fun ω => g (stoppedValue (modifiedState x) (fun ω => τ ω + t) ω)) |
        hτ.measurableSpace] =ᵐ[rawMeasure x]
      {ω | τ ω ≠ ⊤}.indicator
        (fun ω => wfSemigroup t g (stoppedValue (modifiedState x) τ ω)) := by
  have hproj : ∀ (ρ : SamplePath → WithTop ℝ≥0) ω,
      projIcc (0 : ℝ) 1 zero_le_one (stoppedValue (modifiedProcess x) ρ ω) =
        stoppedValue (modifiedState x) ρ ω :=
    fun ρ ω => projIcc_of_mem _ (modifiedProcess_mem_Icc x _ ω)
  have hadapt : StronglyAdapted (naturalFiltration x) (modifiedProcess x) :=
    Filtration.stronglyAdapted_natural _
  simpa only [hproj] using condExp_stoppedValue_add_ae_eq (continuous_modifiedProcess x)
    hadapt hmarkov hτ t g

/-- **Strong Markov property of the neutral Wright–Fisher realization, unconditional.**
`condExp_modifiedProcess_stoppedValue_add` with its Markov hypothesis discharged by
`condExp_modifiedProcess_eq_wfSemigroup`. -/
theorem condExp_modifiedState_stoppedValue_add (x : I) {τ : SamplePath → WithTop ℝ≥0}
    (hτ : IsStoppingTime (naturalFiltration x) τ) (t : ℝ≥0) (g : C(I, ℝ)) :
    (rawMeasure x)[{ω | τ ω ≠ ⊤}.indicator
        (fun ω => g (stoppedValue (modifiedState x) (fun ω => τ ω + t) ω)) |
        hτ.measurableSpace] =ᵐ[rawMeasure x]
      {ω | τ ω ≠ ⊤}.indicator
        (fun ω => wfSemigroup t g (stoppedValue (modifiedState x) τ ω)) :=
  condExp_modifiedProcess_stoppedValue_add x (fun _ _ hst g =>
    condExp_modifiedProcess_eq_wfSemigroup x hst g) hτ t g

end

end MathlibExt.Biology.PopulationGenetics.Diffusion.NeutralStrongMarkov
