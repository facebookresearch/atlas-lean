/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.FoodChainInvasion.Stationary
public import Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain
public import MathlibExt.Probability.TotalVariationDistance
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.GiryMonad
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Topology.Defs.Filter
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Invasion-rate classification of stochastic Lotka–Volterra food chains

The classification of persistence and extinction for the stochastic Lotka–Volterra food chain
of `Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain` by its invasion rates, with the
two notions it uses: weak solutions in integrated-log form and persistence in probability.

Sources: A. Hening and D. H. Nguyen, "Persistence in Stochastic Lotka–Volterra
Food Chains with Intraspecific Competition", Bull. Math. Biol. 80 (2018),
2527–2560, doi:10.1007/s11538-018-0468-5; arXiv:1704.07501,
doi:10.48550/arXiv.1704.07501.
-/

@[expose] public section

namespace WantedExt.Biology.StochasticLotkaVolterraFoodChainWanted

open MathlibExt.Analysis.InnerProductSpace.ShiftFredholmIndex renaming extZeroFun → densityAt
open MeasureTheory ProbabilityTheory
open Domains.Biology.Ecology.StochasticLotkaVolterraFoodChain
open MathlibExt.Probability.TotalVariationDistance
open scoped Topology BigOperators ENNReal NNReal

/-- **Persistence in probability** of the subchain `X₁, …, X_m` (Definition 1.4, uniform
form): for every `ε > 0` there is one compact set `K` in the open orthant `(0, ∞)^m` such that,
for every strictly positive initial condition `x`, the projected transition probabilities
satisfy `liminf_{t → ∞} P(t, x, K) ≥ 1 - ε`. Only the projected subchain is tested; the higher
coordinates are unconstrained. The uniformity over initial conditions is the form of display
(A.7) in the source's proofs of Theorem 1.1(i)–(ii). -/
def persistentInProb (p : FoodChainParams) {Ω : Type*} [MeasurableSpace Ω]
    (X : State p → Ω → ℝ≥0 → State p) (P : Measure Ω)
    (m : ℕ) (hm : m ≤ p.n) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ K : Set (Fin m → ℝ), IsCompact K ∧
    K ⊆ {y | ∀ i : Fin m, 0 < y i} ∧
    ∀ x : State p, (∀ i : Fin p.n, 0 < x i) →
      ENNReal.ofReal (1 - ε) ≤
        Filter.liminf (fun t : ℝ≥0 => p.projTransProb X P m hm t x K)
          Filter.atTop

/-- **Weak solution of the food-chain SDE (1.2)** from `x`, in integrated-log form: `Y` is
jointly measurable, and almost surely `Y(0) = x`, every coordinate of `Y(t)` is strictly
positive, the path is continuous, and for every time `t` and species `i` the integrand
`fᵢ(Y(s)) - σᵢᵢ/2` is interval integrable on `[0, t]` with
`log Yᵢ(t) = log xᵢ + ∫₀ᵗ (fᵢ(Y(s)) - σᵢᵢ/2) ds + Eᵢ(t)`, where `Eᵢ(t) = ∑ₖ Γₖᵢ(Bₖ(t) - Bₖ(0))`. -/
def IsFoodChainSolution (p : FoodChainParams) {Ω : Type*} [MeasurableSpace Ω]
    (B : Fin p.n → ℝ≥0 → Ω → ℝ) (P : Measure Ω)
    (Y : Ω → ℝ≥0 → State p) (x : State p) : Prop :=
  Measurable (Function.uncurry Y) ∧
  ∀ᵐ ω ∂P, Y ω 0 = x ∧
    (∀ t : ℝ≥0, ∀ i : Fin p.n, 0 < Y ω t i) ∧
    Continuous (Y ω) ∧
    ∀ (t : ℝ≥0) (i : ℕ) (hi : i < p.n),
      IntervalIntegrable
        (fun s : ℝ => p.drift i hi (Y ω s.toNNReal) - p.noiseDiag i hi / 2)
        volume 0 (t : ℝ) ∧
      Real.log (Y ω t ⟨i, hi⟩) = Real.log (x ⟨i, hi⟩)
        + ∫ s in (0 : ℝ)..(t : ℝ),
          (p.drift i hi (Y ω s.toNNReal) - p.noiseDiag i hi / 2) ∂volume
        + ∑ k : Fin p.n, p.Gamma k ⟨i, hi⟩ * (B k t ω - B k 0 ω)

section

variable {p : FoodChainParams} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {B : Fin p.n → ℝ≥0 → Ω → ℝ} {X : State p → Ω → ℝ≥0 → State p} {D : p.Driver P}

private noncomputable def logs (x : State p) : State p := fun i => Real.log (x i)

private noncomputable def densities (z : State p) : State p := fun i => Real.exp (z i)

private lemma dens_cont : Continuous (densities (p := p)) := by unfold densities; fun_prop

private lemma logs_meas : Measurable (logs (p := p)) := by unfold logs; fun_prop

private lemma drift_eq (x : State p) (i : Fin p.n) :
    p.drift i i.isLt x - p.noiseDiag i i.isLt / 2 = p.logStep 1 x i := by
  rw [FoodChainParams.logStep, FoodChainParams.chainMatrix_row]
  by_cases h0 : i.val = 0
  · have hn : 0 < p.n := by have := p.hn; omega
    have hi : i = ⟨0, hn⟩ := Fin.ext h0
    subst i
    simp [FoodChainParams.drift, FoodChainParams.chainRHS, FoodChainParams.rateGrowth,
      densityAt, show 1 < p.n from p.hn]
    ring
  have hp := Nat.pos_of_ne_zero h0
  have hl : i.val - 1 < p.n := by omega
  simp [FoodChainParams.drift, FoodChainParams.chainRHS, FoodChainParams.rateDeath,
    densityAt, hp, h0, hl]
  split <;> ring

private lemma integrated (y : ℝ → State p) (hy : Continuous y) (t : ℝ) (i : Fin p.n) :
    (∫ s in (0 : ℝ)..t, p.drift i i.isLt (y s) - p.noiseDiag i i.isLt / 2) =
      p.logStep t (fun l => ∫ s in (0 : ℝ)..t, y s l) i := by
  have hc (l : Fin p.n) : Continuous (fun s => p.chainMatrix p.n i l * y s l) := by fun_prop
  have hi : Continuous (fun s => ∑ l, p.chainMatrix p.n i l * y s l) := by fun_prop
  simp_rw [drift_eq (p := p)]
  simp only [FoodChainParams.logStep, Matrix.mulVec, dotProduct, mul_one]
  rw [intervalIntegral.integral_sub (hi.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_finsetSum (fun l _ => (hc l).intervalIntegrable _ _),
    intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm t]
  simp only [intervalIntegral.integral_const_mul]

private def Represents (D : p.Driver P) (X : State p → Ω → ℝ≥0 → State p) : Prop :=
  ∀ x, (∀ i, 0 < x i) → ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
    X x ω t = densities (p.drive t (logs x) (D.paths ω)) ∧
    ∀ i, p.timeAvg (X x) ω i t = p.cumulative t (logs x) (D.paths ω) t i / t

private lemma represent (he : ∀ᵐ ω ∂P, ∀ k t, B k t ω = D.paths ω k t)
    (hsol : ∀ x, (∀ i, 0 < x i) → IsFoodChainSolution p B P (X x) x) : Represents D X := by
  intro x hx
  filter_upwards [he, (hsol x hx).2] with ω hω hs
  obtain ⟨_, hpos, hcont, heq⟩ := hs
  let y (s : ℝ) := X x ω s.toNNReal
  let q (t : ℝ) : State p := fun i => ∫ s in (0 : ℝ)..t, y s i
  let u := p.input (logs x) (D.paths ω)
  have hy : Continuous y := hcont.comp continuous_real_toNNReal
  have hlog (t : ℝ) (ht : 0 ≤ t) (i : Fin p.n) : Real.log (y t i) = p.levels u q t i := by
    have hi := (heq t.toNNReal i i.isLt).2
    rw [Real.coe_toNNReal _ ht, integrated y hy t i] at hi
    simp_rw [hω] at hi
    change Real.log (y t i) = Real.log (x i) + p.logStep t (q t) i + _ at hi
    rw [hi]
    simp only [FoodChainParams.levels, u, FoodChainParams.input, logs, Pi.add_apply,
      Matrix.mulVec, dotProduct, Matrix.transpose_apply]
    ring
  have hseg (t : ℝ≥0) : p.Segment u q t := by
    refine ⟨by funext i; simp [q], ?_⟩
    intro s hs i
    rw [← hlog s hs.1, Real.exp_log (hpos _ _)]
    have hc : Continuous (fun r => y r i) := by fun_prop
    exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
      hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt
  intro t
  have ht := (hseg t).unique (p.cumulative_segment t (logs x) (D.paths ω))
    (p.input_path _ _) (Set.right_mem_Icc.mpr t.coe_nonneg)
  constructor
  · funext i
    have hl := hlog t t.coe_nonneg i
    simp only [y, Real.toNNReal_coe, FoodChainParams.levels, ht] at hl
    exact (Real.exp_log (hpos t i)).symm.trans (congrArg Real.exp hl)
  intro i
  rw [← ht]
  change (t : ℝ)⁻¹ * q t i = q t i / t
  rw [div_eq_mul_inv, mul_comm]

private lemma transition (hh : Represents D X) (t : ℝ≥0) {x : State p} (hx : ∀ i, 0 < x i) :
    p.transProb X P t x = (D.law t (logs x)).map densities := by
  have hm : Measurable (fun ω => p.drive t (logs x) (D.paths ω)) :=
    (p.drive_continuous t).measurable.comp (measurable_const.prodMk D.measurable)
  rw [FoodChainParams.Driver.law, Measure.map_map dens_cont.measurable hm]
  exact Measure.map_congr ((hh x hx).mono fun ω hω => (hω t).1)

private lemma log_map (μ : Measure (State p)) : (μ.map densities).map logs = μ := by
  rw [Measure.map_map logs_meas dens_cont.measurable]
  have he : logs ∘ (densities (p := p)) = id := by
    funext x i
    exact Real.log_exp _
  rw [he, Measure.map_id]

private lemma dens_map (μ : Measure (State p)) (hm : ∀ᵐ x ∂μ, ∀ i, 0 < x i) :
    (μ.map logs).map densities = μ := by
  rw [Measure.map_map dens_cont.measurable logs_meas]
  refine (Measure.map_congr (g := id) ?_).trans Measure.map_id
  filter_upwards [hm] with x hx
  funext i
  exact Real.exp_log (hx i)

variable [IsProbabilityMeasure P]

private lemma bind_transition (hh : Represents D X) (t : ℝ≥0) (μ : Measure (State p))
    (hm : ∀ᵐ x ∂μ, ∀ i, 0 < x i) :
    μ.bind (p.transProb X P t) = ((μ.map logs).bind (D.law t)).map densities := by
  rw [Measure.map_bind (D.law_measurable t).aemeasurable dens_cont.measurable.aemeasurable,
    Measure.bind_map logs_meas.aemeasurable
      (show Measurable (fun y => (D.law t y).map densities) from
        (Measure.measurable_map densities dens_cont.measurable).comp
          (D.law_measurable t)).aemeasurable]
  apply Measure.bind_congr_right
  filter_upwards [hm] with x hx using transition hh t hx

private lemma persistence (hh : Represents D X) {j : ℕ} (hj : j ≤ p.n)
    (hc : p.InvasionCut j) : persistentInProb p X P j hj := by
  intro ε hε
  obtain ⟨V, K, η, h⟩ := hc.block_control hj
  obtain ⟨R, hr, htight⟩ := D.tight h ε hε
  let f (y : Fin j → ℝ) (i : Fin j) := Real.exp (y i)
  let S := f '' Metric.closedBall 0 R
  have hS : IsCompact S :=
    (isCompact_closedBall _ _).image (show Continuous f by unfold f; fun_prop)
  refine ⟨S, hS, ?_, ?_⟩
  · rintro _ ⟨y, _, rfl⟩ i
    exact Real.exp_pos _
  intro x hx
  refine Filter.le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [htight (logs x)] with t ht
  apply ht.trans
  let proj (v : State p) (i : Fin j) := v ⟨i, i.isLt.trans_le hj⟩
  have hm : Measurable (fun ω => p.drive t (logs x) (D.paths ω)) :=
    (p.drive_continuous t).measurable.comp (measurable_const.prodMk D.measurable)
  have hf : Measurable (fun v => f (proj v)) := by unfold f proj; fun_prop
  have he : p.projTransProb X P j hj t x = (D.law t (logs x)).map (fun v => f (proj v)) := by
    rw [FoodChainParams.Driver.law, Measure.map_map hf hm]
    apply Measure.map_congr
    filter_upwards [hh x hx] with ω hω
    change proj (X x ω t) = _
    rw [(hω t).1]
    rfl
  rw [he, Measure.map_apply hf hS.isClosed.measurableSet]
  apply measure_mono
  intro v hv
  refine ⟨proj v, mem_closedBall_zero_iff.mpr ?_, rfl⟩
  exact (pi_norm_le_iff_of_nonneg hr).mpr fun i => hv ⟨i, i.isLt.trans_le hj⟩ i.isLt

omit [IsProbabilityMeasure P] in
private lemma path_limits (hh : Represents D X) {j : ℕ} (hj : j ≤ p.n)
    (hc : p.InvasionCut j) {x : State p} (hx : ∀ i, 0 < x i) :
    ∀ᵐ ω ∂P, ∀ i, Filter.Tendsto (fun t => p.timeAvg (X x) ω i t) Filter.atTop
      (𝓝 (p.equilibrium j hj i)) ∧
      Filter.Tendsto (fun t : ℝ≥0 => Real.log (X x ω t i) / t) Filter.atTop
        (𝓝 (p.logSlope j i)) := by
  filter_upwards [hh x hx, D.rates hj hc (logs x)] with ω hω hlim i
  have hi := hlim i
  rw [nhds_prod_eq] at hi
  refine ⟨hi.fst.congr' (Filter.Eventually.of_forall fun t => (hω t).2 i |>.symm),
    hi.snd.congr' (Filter.Eventually.of_forall fun t => ?_)⟩
  simp [densities, (hω t).1]

private lemma extinction {y : ℝ≥0 → ℝ} {r : ℝ} (hr : r < 0)
    (hl : Filter.Tendsto (fun t : ℝ≥0 => Real.log (y t) / t) Filter.atTop (𝓝 r))
    (hy : ∀ t, 0 < y t) : Filter.Tendsto y Filter.atTop (𝓝 0) := by
  have ht : Filter.Tendsto (fun t : ℝ≥0 => (t : ℝ)) Filter.atTop Filter.atTop :=
    NNReal.tendsto_coe_atTop.mpr Filter.tendsto_id
  apply (Real.tendsto_exp_atBot.comp (ht.atTop_mul_neg hr hl)).congr'
  filter_upwards [ht.eventually (Filter.eventually_gt_atTop 0)] with t ht'
  simp [mul_div_cancel₀ _ ht'.ne', Real.exp_log (hy t)]

private lemma stationary_transfer (hh : Represents D X) (hc : p.InvasionCut p.n)
    (hp : p.cov.PosDef) :
    ∃ π : Measure (State p), IsProbabilityMeasure π ∧ (∀ᵐ y ∂π, ∀ i, 0 < y i) ∧
      (∀ t, π.bind (p.transProb X P t) = π) ∧
      (∀ μ : Measure (State p), IsProbabilityMeasure μ → (∀ᵐ y ∂μ, ∀ i, 0 < y i) →
        (∀ t, μ.bind (p.transProb X P t) = μ) → μ = π) ∧
      ∃ γ : ℝ, 0 < γ ∧ ∀ x : State p, (∀ i, 0 < x i) → ∃ C : ℝ, 0 < C ∧
        ∀ t : ℝ≥0, ∀ S, MeasurableSet S →
          |(p.transProb X P t x).real S - π.real S| ≤ C * Real.exp (-γ * t) := by
  obtain ⟨π, hπ, hi, hu, γ, hγ, hb⟩ := D.log_stationary hc hp
  have hd : IsProbabilityMeasure (π.map densities) :=
    ⟨by rw [Measure.map_apply dens_cont.measurable MeasurableSet.univ,
      Set.preimage_univ, measure_univ]⟩
  have hpos : ∀ᵐ x ∂π.map densities, ∀ i, 0 < x i := by
    apply (ae_map_iff dens_cont.measurable.aemeasurable ?_).mpr
    · exact Filter.Eventually.of_forall fun _ _ => Real.exp_pos _
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_lt measurable_const (measurable_pi_apply i)
  refine ⟨_, hd, hpos, ?_, ?_, γ, hγ, ?_⟩
  · intro t
    rw [bind_transition hh t _ hpos, log_map, hi]
  · intro μ hμ hp' hstat
    have hm : IsProbabilityMeasure (μ.map logs) :=
      ⟨by rw [Measure.map_apply logs_meas MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hμ' : μ.map logs = π := by
      apply hu _ hm
      intro t
      have he := hstat t
      rw [bind_transition hh t _ hp'] at he
      exact (log_map _).symm.trans (congrArg (fun m : Measure (State p) => m.map logs) he)
    exact (dens_map μ hp').symm.trans (congrArg (fun m : Measure (State p) => m.map densities) hμ')
  intro x hx
  obtain ⟨C, hC, hbound⟩ := hb (logs x)
  refine ⟨C, hC, fun t S hS => ?_⟩
  rw [transition hh t hx, measureReal_def, measureReal_def,
    Measure.map_apply dens_cont.measurable hS, Measure.map_apply dens_cont.measurable hS]
  exact hbound t _ (dens_cont.measurable hS)

end

/-- **Invasion-rate classification of stochastic food chains.** Let the
interaction coefficients be positive (`FoodChainParams`), let `B` be a vector
of independent Brownian motions (`hB`, `hindep`), and let `Xˣ` weakly solve the
food-chain SDE (1.2) from each strictly positive `x` (`hsol`). Then each
tridiagonal system (1.3) has a unique solution; the last component satisfies
`x⁽ᵏ⁺¹⁾_{k+1} = I_{k+1}/(a_{k+1,k+1} + a_{k+1,k}c'_k)` (Proposition 3.1), where `c'_k > 0`,
hence it is positive exactly when `I_{k+1} > 0`; and from every
strictly positive initial condition: (1) if `Iₙ > 0` the chain is persistent
in probability with time averages converging almost surely to the positive
vector `x⁽ⁿ⁾`, and if moreover `Σ` is positive definite there is a unique
invariant probability measure on `(0, ∞)ⁿ` to which the transition
probabilities converge weakly (strong stochastic persistence) and
exponentially fast in total variation; (2) if `I_{j*} > 0 > I_{j*+1}` (with
`I₀ > 0` by convention) then `X_{j*+1}, …, Xₙ` go extinct almost surely with
exponential rates `I_{j*+1}, -ã_{j*+2,0}, …, -ã_{n0}` (as logarithmic limits),
the subchain `X₁, …, X_{j*}` is persistent in probability, and the time
averages converge to `x⁽ʲ*⁾` on the subchain and to `0` above it.

The solution is specified in integrated-log form (`IsFoodChainSolution`), and persistence in
probability in the uniform form of `persistentInProb`. The weak-convergence clause is stated
beside the total-variation clause. Positivity of `c'_k` is derived here from the positive
coefficients; the source's proof of Proposition 3.1 gives `c'_k ≥ 0`.

Sources: A. Hening and D. H. Nguyen, "Persistence in Stochastic Lotka–Volterra
Food Chains with Intraspecific Competition", Bull. Math. Biol. 80 (2018),
2527–2560, doi:10.1007/s11538-018-0468-5, Theorem 1.1(i)–(ii);
arXiv:1704.07501, doi:10.48550/arXiv.1704.07501, Theorem 1.1 and
Proposition 3.1. -/
public theorem invasion_rate_classification
    (p : FoodChainParams)
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : Fin p.n → ℝ≥0 → Ω → ℝ)
    (X : State p → Ω → ℝ≥0 → State p)
    (hB : ∀ k : Fin p.n, IsBrownianReal (B k) P)
    (hindep : iIndepFun
      (fun k : Fin p.n => fun ω : Ω => fun t : ℝ≥0 => B k t ω) P)
    (hsol : ∀ x : State p, (∀ i : Fin p.n, 0 < x i) →
      IsFoodChainSolution p B P (X x) x) :
    (∀ j : ℕ, ∀ hj1 : 1 ≤ j, ∀ hj : j ≤ p.n,
      IsUnit (p.chainMatrix j).det ∧
      Matrix.mulVec (p.chainMatrix j) (p.chainSol j hj) = p.chainRHS j hj ∧
      (∀ y : Fin j → ℝ, Matrix.mulVec (p.chainMatrix j) y = p.chainRHS j hj →
        y = p.chainSol j hj)) ∧
    (∀ k : ℕ, ∀ hk : k + 1 ≤ p.n, ∀ hk1 : 1 ≤ k,
      0 < p.sweepC (k - 1) ∧
      p.chainSol (k + 1) hk ⟨k, Nat.lt_succ_self k⟩ =
        p.invasionRate k (Nat.lt_of_succ_le hk) /
          (p.comp k + p.conv k * p.sweepC (k - 1)) ∧
      (0 < p.chainSol (k + 1) hk ⟨k, Nat.lt_succ_self k⟩ ↔
        0 < p.invasionRate k (Nat.lt_of_succ_le hk))) ∧
    ∀ x : State p, ∀ hx : ∀ i : Fin p.n, 0 < x i,
      (0 < p.invasionRate (p.n - 1)
        (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_two p.hn) Nat.zero_lt_one) →
        persistentInProb p X P p.n (le_refl p.n) ∧
        (∀ᵐ ω ∂P, ∀ i : Fin p.n,
          Filter.Tendsto (fun t : ℝ≥0 => p.timeAvg (X x) ω i t) Filter.atTop
            (𝓝 (p.chainSol p.n (le_refl p.n) ⟨i.val, i.2⟩))) ∧
        (∀ i : Fin p.n, 0 < p.chainSol p.n (le_refl p.n) ⟨i.val, i.2⟩) ∧
        (Matrix.PosDef p.cov →
          ∃ π : Measure (State p),
            ∃ _ : IsProbabilityMeasure π,
            (∀ᵐ y ∂π, ∀ i : Fin p.n, 0 < y i) ∧
            (∀ t : ℝ≥0, Measure.bind π (p.transProb X P t) = π) ∧
            (∀ π' : Measure (State p), IsProbabilityMeasure π' →
              (∀ᵐ y ∂π', ∀ i : Fin p.n, 0 < y i) →
              (∀ t : ℝ≥0, Measure.bind π' (p.transProb X P t) = π') →
              π' = π) ∧
            (∃ rate : ℝ, 0 < rate ∧ ∀ z : State p, (∀ i, 0 < z i) →
              ∃ C : ℝ, ∀ t : ℝ≥0,
                totalVariationDist (p.transProb X P t z) π ≤
                  C * Real.exp (-rate * (t : ℝ))) ∧
            (∀ z : State p, (∀ i, 0 < z i) → ∀ f : State p → ℝ,
              Continuous f → (∀ y, |f y| ≤ 1) →
              Filter.Tendsto
                (fun t : ℝ≥0 => ∫ y, f y ∂(p.transProb X P t z))
                Filter.atTop (𝓝 (∫ y, f y ∂π))))) ∧
      ∀ jstar : ℕ, ∀ hj : jstar < p.n,
        (jstar = 0 ∨ 0 < p.invasionRate (jstar - 1)
          (Nat.lt_of_le_of_lt (Nat.sub_le jstar 1) hj)) →
        p.invasionRate jstar hj < 0 →
        (∀ i : Fin p.n, jstar ≤ i.val →
          ∀ᵐ ω ∂P, Filter.Tendsto (fun t : ℝ≥0 => (X x) ω t i) Filter.atTop (𝓝 0) ∧
            Filter.Tendsto
              (fun t : ℝ≥0 => Real.log ((X x) ω t i) / (t : ℝ)) Filter.atTop
              (𝓝 (if i.val = jstar then p.invasionRate jstar hj
                else -(p.rateDeath i.val i.2)))) ∧
        (1 ≤ jstar → persistentInProb p X P jstar (le_of_lt hj)) ∧
        (∀ᵐ ω ∂P, ∀ i : Fin p.n,
          Filter.Tendsto (fun t : ℝ≥0 => p.timeAvg (X x) ω i t) Filter.atTop
            (𝓝 (if h : i.val < jstar then
              p.chainSol jstar (le_of_lt hj) ⟨i.val, h⟩ else 0))) := by
  obtain ⟨D, he⟩ := FoodChainParams.driver_exists (p := p) B hB hindep
  have hh := represent he hsol
  refine ⟨fun j hj1 hj => ⟨p.prefixAlgebra.unit j hj1 hj, p.chain_unique j hj⟩, ?_, ?_⟩
  · intro k hk hk1
    exact ⟨p.sweepC_pos _ (by omega), p.last_eq_rate _ hk hk1, p.last_pos_iff _ hk⟩
  intro x hx
  constructor
  · intro hn
    have hc := p.full_cut hn
    refine ⟨persistence hh le_rfl hc, ?_, p.full_positive hn, ?_⟩
    · filter_upwards [path_limits hh le_rfl hc hx] with ω hω i
      simpa [FoodChainParams.equilibrium, densityAt] using (hω i).1
    intro hp
    obtain ⟨π, hπ, hpos, hi, hu, γ, hγ, hb⟩ := stationary_transfer hh hc hp
    refine ⟨π, hπ, hpos, hi, hu, ⟨γ, hγ, ?_⟩, ?_⟩
    · intro z hz
      obtain ⟨C, _, hC⟩ := hb z hz
      refine ⟨C, fun t => ?_⟩
      unfold totalVariationDist
      exact ciSup_le fun S => hC t S.val S.property
    intro z hz f hf hf'
    obtain ⟨C, _, hC⟩ := hb z hz
    have ht (t : ℝ≥0) : IsProbabilityMeasure (p.transProb X P t z) := by
      rw [transition hh t hz]
      exact ⟨by rw [Measure.map_apply dens_cont.measurable MeasurableSet.univ,
        Set.preimage_univ, measure_univ]⟩
    have htime : Filter.Tendsto (fun t : ℝ≥0 => (t : ℝ)) Filter.atTop Filter.atTop :=
      NNReal.tendsto_coe_atTop.mpr Filter.tendsto_id
    have hlim := Real.tendsto_exp_atBot.comp (htime.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    apply squeeze_zero (fun _ => norm_nonneg _) (fun t =>
      FoodChainParams.test_bound (hC t) hf.measurable hf')
    simpa [Function.comp_def] using (hlim.const_mul C).const_mul 2
  intro j hj hp hn
  have hc := p.below_cut j hj hp hn
  have hl := path_limits hh hj.le hc hx
  refine ⟨?_, fun _ => persistence hh hj.le hc, ?_⟩
  · intro i hi
    filter_upwards [hl, hh x hx] with ω hω hy
    have hneg : p.logSlope j i < 0 := by
      unfold FoodChainParams.logSlope
      rw [ite_eq_right hi.not_gt]
      split
      · subst j; exact hn
      exact neg_lt_zero.mpr (p.rateDeath_pos i (by omega) i.isLt)
    refine ⟨extinction hneg (hω i).2 (fun t => ?_), ?_⟩
    · rw [(hy t).1]
      exact Real.exp_pos _
    have heq : p.logSlope j i =
        if i.val = j then p.invasionRate j hj else -p.rateDeath i.val i.isLt := by
      unfold FoodChainParams.logSlope
      rw [ite_eq_right hi.not_gt]
      split
      · subst j; rfl
      · rfl
    rw [← heq]
    exact (hω i).2
  filter_upwards [hl] with ω hω i
  exact (hω i).1

end WantedExt.Biology.StochasticLotkaVolterraFoodChainWanted
