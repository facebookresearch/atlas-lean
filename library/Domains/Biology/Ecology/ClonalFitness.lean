/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Ecology.EvolutionaryFitnessRanking
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Order.Fin.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Density rankings and quadratic fitness under clonal inheritance

`DensityBetter` compares pointwise abundances on neighbourhoods, not their masses. It is a
strict partial order. Under local conditions on the reference measure it implies
`StrategyBetter`. For positive trajectories, uniformly convergent mean per-capita rates
order strategies when initial densities and limiting rates are continuous at the two strategies.

`strictAnti_quadraticFitness_iff` characterises exact fits of a ranking by strict linear
inequalities on coefficients. The result does not assume that a quadratic approximation
preserves rankings or that every ranking admits such a fit.

## References

* [S. K. Sandhu, A. Morozov and O. Kuzenkov, *Revealing evolutionarily optimal strategies in
  self-reproducing systems via a new computational approach* (§§2.1–2.2, Definition 1,
  Assumptions 1–3 and equations (1)–(7))][sandhu2019strategies] (not read; unverified).
  The model follows the ATLAS page on ranking and reconstruction.
-/

@[expose] public section

noncomputable section

namespace Domains.Biology.Ecology.EvolutionaryFitnessRanking

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

variable {V : Type*} {n N : ℕ}

/-- **Clonal population trajectory.** On a measured strategy space, at each nonnegative time
$t$ the density $ρ(t,·)$ is measurable and nonnegative. Its integral has a common finite bound.
For each strategy $v$ with trait vector $M(v)$, its time derivative on the nonnegative half-line
is $F_v(ρ(t,·),t,M(v))$. Once a density vanishes, it stays zero at all later times.
The strategy space can in particular be a compact metric subspace with its Borel measure.

Source: [Sandhu, Morozov and Kuzenkov (§§2.1–2.2, equations (1)–(7))][sandhu2019strategies]
(not read; unverified). -/
structure IsClonalTrajectory [MeasurableSpace V] (μ : Measure V) (M : V → Fin n → ℝ)
    (F : V → (V → ℝ) → ℝ → (Fin n → ℝ) → ℝ) (ρ : ℝ → V → ℝ) : Prop where
  measurable : ∀ t ≥ 0, Measurable (ρ t)
  nonneg : ∀ t ≥ 0, ∀ v, 0 ≤ ρ t v
  bounded : ∃ c : ℝ≥0, ∀ t ≥ 0, (∫⁻ v, ENNReal.ofReal (ρ t v) ∂μ) ≤ c
  evolution : ∀ t ≥ 0, ∀ v, HasDerivWithinAt (fun s ↦ ρ s v) (F v (ρ t) t (M v)) (Ici 0) t
  clonal : ∀ t₀ ≥ 0, ∀ v, ρ t₀ v = 0 → ∀ t > t₀, ρ t v = 0

/-- **Uniform long-run per-capita rates.** At nonnegative times all densities are positive.
For every strategy $v$ the per-capita rate $g(t,v)/ρ(t,v)$, with $g$ the supplied change in
abundance, is integrable on each $[0,T]$. Its integral divided by $T$ converges uniformly in
$v$ to $R(v)$ as $T$ tends to infinity. Only positive horizons enter the limit.

Source: [Sandhu, Morozov and Kuzenkov (§§2.1–2.2, equations (1)–(7))][sandhu2019strategies]
(not read; unverified). -/
def HasUniformGrowthRates (ρ g : ℝ → V → ℝ) (R : V → ℝ) : Prop :=
  (∀ t ≥ 0, ∀ v, 0 < ρ t v) ∧
  (∀ T ≥ 0, ∀ v, IntervalIntegrable (fun t ↦ g t v / ρ t v) volume 0 T) ∧
  TendstoUniformly (fun T v ↦ (∫ t in (0 : ℝ)..T, g t v / ρ t v) / T) R atTop

variable [TopologicalSpace V] {ρ : ℝ → V → ℝ} {v w : V}

/-- **Uniform density ranking.** Strategy $v$ outranks $w$ if there are fixed neighbourhoods
of $v$ and $w$ on which the ratios $ρ(t,y)/ρ(t,x)$ tend uniformly to zero as time tends to
infinity. Here $x$ ranges over the first neighbourhood and $y$ over the second. The numerator
must eventually be nonnegative and the denominator eventually positive, uniformly in the pair.
Equivalently, for every $ε>0$ eventually $0 ≤ ρ(t,y) < ερ(t,x)$ for all such pairs.

Source: [Sandhu, Morozov and Kuzenkov (§2.1, Definition 1)][sandhu2019strategies]
(not read; unverified). -/
def DensityBetter (ρ : ℝ → V → ℝ) (v w : V) : Prop :=
  ∃ U ∈ 𝓝 v, ∃ W ∈ 𝓝 w, ∀ ε : ℝ, 0 < ε → ∀ᶠ t in atTop,
    ∀ x ∈ U, ∀ y ∈ W, 0 ≤ ρ t y ∧ ρ t y < ε * ρ t x

/-- **Strict order of density rankings.** For real densities indexed by real time on a
space of strategies, uniform density ranking is irreflexive and transitive. -/
theorem isStrictOrder_densityBetter (ρ : ℝ → V → ℝ) : IsStrictOrder V (DensityBetter ρ) where
  irrefl v h := by
    obtain ⟨U, hU, W, hW, h⟩ := h
    obtain ⟨t, ht⟩ := (h 1 one_pos).exists
    simpa using (ht v (mem_of_mem_nhds hU) v (mem_of_mem_nhds hW)).2
  trans v w u hvw hwu := by
    obtain ⟨U, hU, W, hW, h⟩ := hvw
    obtain ⟨W', hW', D, hD, h'⟩ := hwu
    refine ⟨U, hU, D, hD, fun ε hε ↦ ?_⟩
    filter_upwards [h ε hε, h' 1 one_pos] with t ht ht' x hx y hy
    obtain ⟨hy₀, hyw⟩ := ht' w (mem_of_mem_nhds hW') y hy
    rw [one_mul] at hyw
    exact ⟨hy₀, hyw.trans (ht x hx w (mem_of_mem_nhds hW)).2⟩

/-- **From densities to masses.** Suppose open sets are measurable, every neighbourhood of
$v$ has nonzero reference measure and some neighbourhood of $w$ has finite reference measure.
If $v$ outranks $w$ by uniform density ratios, it also outranks it by the measure ranking for
population measures with these densities (negative values truncated to zero). -/
theorem DensityBetter.strategyBetter [MeasurableSpace V] [OpensMeasurableSpace V]
    {μ : Measure V} (h : DensityBetter ρ v w) (hv : ∀ U ∈ 𝓝 v, μ U ≠ 0)
    (hw : μ.FiniteAtFilter (𝓝 w)) :
    StrategyBetter (fun t ↦ μ.withDensity (fun x ↦ ENNReal.ofReal (ρ t x))) v w := by
  obtain ⟨U, hU, W, hW, h⟩ := h
  have hi := interior_mem_nhds.mpr hU
  refine strategyBetter_of_density_ratio (μstar := μ) (η := fun t x ↦ ENNReal.ofReal (ρ t x))
    (fun _ ↦ rfl) hi isOpen_interior.measurableSet hW (hv _ hi) hw fun ε hε ↦ ?_
  obtain ⟨r, hr, hrε⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hε
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  filter_upwards [h r hr'] with t ht x hx y hy
  obtain ⟨hy₀, hyx⟩ := ht x (interior_subset hx) y hy
  have hx₀ := pos_of_mul_pos_right (hy₀.trans_lt hyx) hr'.le
  rw [← ENNReal.ofReal_div_of_pos hx₀]
  exact lt_trans ((ENNReal.ofReal_lt_coe_iff (div_nonneg hy₀ hx₀.le)).mpr
    ((div_lt_iff₀ hx₀).mpr hyx)) hrε

variable [MeasurableSpace V] {μ : Measure V} {M : V → Fin n → ℝ}
  {F : V → (V → ℝ) → ℝ → (Fin n → ℝ) → ℝ} {R : V → ℝ}

/-- **Persistence of the higher-ranked strategy.** In a clonal trajectory, if $v$ outranks
$w$ by density ratios, the density at $v$ is positive at every nonnegative time. -/
theorem IsClonalTrajectory.pos_of_densityBetter (h : IsClonalTrajectory μ M F ρ)
    (hvw : DensityBetter ρ v w) {s : ℝ} (hs : 0 ≤ s) : 0 < ρ s v := by
  obtain ⟨U, hU, W, hW, hratio⟩ := hvw
  obtain ⟨t, ht, hst⟩ := ((hratio 1 one_pos).and (eventually_gt_atTop s)).exists
  obtain ⟨hw, hv⟩ := ht v (mem_of_mem_nhds hU) w (mem_of_mem_nhds hW)
  refine (h.nonneg s hs v).lt_of_ne fun he ↦ ?_
  rw [h.clonal s hs v he.symm t hst, mul_zero] at hv
  exact hv.not_ge hw

/-- **Ranking by mean growth rates.** For a clonal trajectory with positive densities and
uniform limiting mean per-capita rates, suppose the initial density and the limiting rate are
continuous at both $v$ and $w$. If $R(w) < R(v)$ then $v$ outranks $w$ by density ratios.
Continuity at the two strategies is an additional hypothesis of this result. -/
theorem IsClonalTrajectory.densityBetter_of_rate_lt (h : IsClonalTrajectory μ M F ρ)
    (hr : HasUniformGrowthRates ρ (fun t x ↦ F x (ρ t) t (M x)) R)
    (hv : ContinuousAt R v) (hw : ContinuousAt R w)
    (hv₀ : ContinuousAt (ρ 0) v) (hw₀ : ContinuousAt (ρ 0) w) (hlt : R w < R v) :
    DensityBetter ρ v w := by
  obtain ⟨hp, hint, hlim⟩ := hr
  let L (t : ℝ) (x : V) := Real.log (ρ t x)
  let A (T : ℝ) (x : V) := (∫ t in (0 : ℝ)..T, F x (ρ t) t (M x) / ρ t x) / T
  have log_eq (T : ℝ) (hT : 0 < T) (x : V) : L T x - L 0 x = A T x * T := by
    have hd (t : ℝ) (ht : 0 ≤ t) := (h.evolution t ht x).log (hp t ht x).ne'
    unfold A
    rw [div_mul_cancel₀ _ hT.ne']
    exact (intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hT.le
      (f := fun t ↦ L t x) (fun t ht ↦ (hd t ht.1).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun t ht ↦ (hd t ht.1.le).mono fun _ hu ↦ ht.1.le.trans hu.le) (hint T hT.le x)).symm
  let δ := (R v - R w) / 5
  have hδ : 0 < δ := by unfold δ; linarith
  have hU : {x | R v - δ < R x ∧ L 0 v - 1 < L 0 x} ∈ 𝓝 v :=
    (hv.eventually (lt_mem_nhds (sub_lt_self _ hδ))).and
      ((hv₀.log (hp 0 le_rfl v).ne').eventually (lt_mem_nhds (sub_lt_self _ one_pos)))
  have hW : {y | R y < R w + δ ∧ L 0 y < L 0 w + 1} ∈ 𝓝 w :=
    (hw.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ))).and
      ((hw₀.log (hp 0 le_rfl w).ne').eventually (gt_mem_nhds (lt_add_of_pos_right _ one_pos)))
  refine ⟨_, hU, _, hW, fun ε hε ↦ ?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp hlim δ hδ, eventually_gt_atTop (0 : ℝ),
    eventually_gt_atTop ((L 0 w - L 0 v + 2 - Real.log ε) / δ)] with T hA hT htime x hx y hy
  have herr (z : V) : |R z - A T z| < δ := by simpa [Real.dist_eq, A] using hA z
  have hgap : δ < A T x - A T y := by
    linarith [hx.1, hy.1, (abs_lt.mp (herr x)).2, (abs_lt.mp (herr y)).1,
      show 5 * δ = R v - R w by unfold δ; ring]
  refine ⟨(hp T hT.le y).le, (Real.log_lt_log_iff (hp T hT.le y)
    (mul_pos hε (hp T hT.le x))).mp ?_⟩
  rw [Real.log_mul hε.ne' (hp T hT.le x).ne']
  change L T y < Real.log ε + L T x
  linarith only [hx.2, hy.2, log_eq T hT x, log_eq T hT y,
    (div_lt_iff₀ hδ).mp htime, mul_lt_mul_of_pos_right hgap hT]

/-- **Quadratic fitness score.** At a real vector $m$ of $n$ traits, the fitted score is
$\sum_i B_i m_i + \sum_{i≤j} C_{ij}m_i m_j$. Only the upper triangle of $C$ is used.
The constant term is omitted. With no traits the score is zero.

Source: [Sandhu, Morozov and Kuzenkov (§§2.1–2.2, equations (1)–(7))][sandhu2019strategies]
(not read; unverified). -/
def quadraticFitness (B : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (m : Fin n → ℝ) : ℝ :=
  (∑ i, B i * m i) + ∑ i, ∑ j ∈ Finset.Ici i, C i j * (m i * m j)

/-- **Coefficient constraints for a ranked sample.** Given $N+1$ trait vectors in order from
best to worst, each successive difference of linear features and upper triangular quadratic
features has strictly negative scalar product with their coefficients $B,C$. There are $N$
strict linear inequalities and no normalisation is imposed. A singleton gives no constraints.

Source: [Sandhu, Morozov and Kuzenkov (§§2.1–2.2, equations (1)–(7))][sandhu2019strategies]
(not read; unverified). -/
def FitsRanking (B : Fin n → ℝ) (C : Fin n → Fin n → ℝ) (m : Fin (N + 1) → Fin n → ℝ) : Prop :=
  ∀ k : Fin N, (∑ i, B i * (m k.succ i - m k.castSucc i)) +
    (∑ i, ∑ j ∈ Finset.Ici i, C i j *
      (m k.succ i * m k.succ j - m k.castSucc i * m k.castSucc j)) < 0

/-- **Exact reconstruction of a strict sample order.** For any $N+1$ real trait vectors and
coefficients $B,C$, quadratic fitness is strictly decreasing along the sample if and only if
all $N$ adjacent coefficient inequalities hold. This includes a singleton sample. -/
theorem strictAnti_quadraticFitness_iff (B : Fin n → ℝ) (C : Fin n → Fin n → ℝ)
    (m : Fin (N + 1) → Fin n → ℝ) :
    StrictAnti (fun k ↦ quadraticFitness B C (m k)) ↔ FitsRanking B C m := by
  rw [Fin.strictAnti_iff_succ_lt, FitsRanking]
  refine forall_congr' fun k ↦ ?_
  simp only [quadraticFitness, mul_sub, Finset.sum_sub_distrib]
  constructor <;> intro h <;> linarith

/-- **Constraints from growth-rate rankings.** Suppose a positive clonal trajectory has
uniform limiting mean per-capita rates and both these rates and initial densities are
continuous. If quadratic fitness scores strictly respect the density order, any sample of
$N+1$ strategies in strictly decreasing rate order satisfies the $N$ coefficient inequalities. -/
theorem IsClonalTrajectory.fitsRanking_of_rates (h : IsClonalTrajectory μ M F ρ)
    (hr : HasUniformGrowthRates ρ (fun t x ↦ F x (ρ t) t (M x)) R)
    (hR : Continuous R) (h₀ : Continuous (ρ 0)) {B : Fin n → ℝ} {C : Fin n → Fin n → ℝ}
    (hfit : ∀ x y, DensityBetter ρ x y → quadraticFitness B C (M y) < quadraticFitness B C (M x))
    {s : Fin (N + 1) → V} (hs : StrictAnti (R ∘ s)) : FitsRanking B C (M ∘ s) := by
  apply (strictAnti_quadraticFitness_iff _ _ _).mp
  intro i j hij
  exact hfit _ _ (h.densityBetter_of_rate_lt hr hR.continuousAt hR.continuousAt
    h₀.continuousAt h₀.continuousAt (hs hij))

omit [MeasurableSpace V] in
/-- **Attainment of fitted fitness.** On a nonempty compact feasible set of strategies with
continuous real traits, some feasible strategy maximises the quadratic score for any $B,C$.
No boundary condition is imposed on the maximiser. -/
theorem exists_max_quadraticFitness {S : Set V} (hc : IsCompact S) (hne : S.Nonempty)
    (hM : ContinuousOn M S) (B : Fin n → ℝ) (C : Fin n → Fin n → ℝ) :
    ∃ v ∈ S, IsMaxOn (fun x ↦ quadraticFitness B C (M x)) S v := by
  have hq : Continuous (quadraticFitness B C) := by
    unfold quadraticFitness
    fun_prop
  exact hc.exists_isMaxOn hne (hq.comp_continuousOn hM)

end Domains.Biology.Ecology.EvolutionaryFitnessRanking
