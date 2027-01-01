/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.MachineLearning.StochasticApproximation.QLearning

/-!
# Stochastic approximation with a vanishing bias, and the convergence of SARSA

An asynchronous stochastic-approximation iteration
`x i (t + 1) = x i t + α i t * (F (x t) i - x i t + w i t + b i t)` with a weighted maximum-norm
contraction `F`, centred noise `w` and a bias `b` that tends to `0` almost surely converges almost
surely to the fixed point of `F`, provided that its iterates stay bounded and under the step-size,
filtration and noise hypotheses below (`ae_tendsto_of_contraction_of_tendsto_bias`). Tabular SARSA
is such an iteration for the Q-form Bellman operator `qBellman`, with the bias
`γ ∑_y p(s, a, y) ∑_b π_t(b | y) (Q_t(y, b) - max_c Q_t(y, c))`, which vanishes when the policies
become greedy (`ae_tendsto_optimalQ_sarsa`).

## Implementation notes

The first theorem applies the pathwise theorem `Contraction.tendsto_of_contraction_of_restart_tail`
to the noise `w + b`. The restarted recursion is additive in the noise; the restarted `w` has a
uniform tail by `Contraction.ae_uniform_tail_restart_of_bounded`, and with steps in `[0, 1]` the
restarted `b` stays within any bound on the late values of `b`.
-/

@[expose] public section

open MeasureTheory Filter Topology
open scoped ENNReal

open Cslib.MachineLearning.StochasticApproximation.AsyncIteration
open Cslib.MachineLearning.StochasticApproximation.NoiseAveraging
open Cslib.MachineLearning.StochasticApproximation.ScaledIterate
open Cslib.MachineLearning.StochasticApproximation.Contraction

namespace Cslib.MachineLearning.StochasticApproximation.VanishingBias

variable {Ω ι : Type*}

/-! ### The restarted bias -/

section Restart

-- The restarted recursion is additive in the noise.
private theorem restart_add (α w b : ℕ → Ω → ℝ) (t₀ : ℕ) (ω : Ω) :
    ∀ n, restart α (fun t ω => w t ω + b t ω) t₀ n ω =
      restart α w t₀ n ω + restart α b t₀ n ω
  | 0 => by simp [restart]
  | n + 1 => by
    simp only [restart]
    rw [restart_add α w b t₀ ω n]
    ring

-- With steps in `[0, 1]`, the restarted recursion stays within a bound on the late noise.
private theorem abs_restart_le_of_le {α b : ℕ → Ω → ℝ} {ω : Ω}
    (hα : ∀ t, α t ω ∈ Set.Icc (0 : ℝ) 1) {t₀ : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hb : ∀ s ≥ t₀, |b s ω| ≤ ε) : ∀ n, |restart α b t₀ n ω| ≤ ε
  | 0 => by simpa [restart] using hε
  | n + 1 => by
    have ih := abs_restart_le_of_le hα hε hb n
    have ha := hα (t₀ + n)
    simp only [restart]
    calc |(1 - α (t₀ + n) ω) * restart α b t₀ n ω + α (t₀ + n) ω * b (t₀ + n) ω|
        ≤ (1 - α (t₀ + n) ω) * ε + α (t₀ + n) ω * ε := by
          refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
          · rw [abs_mul, abs_of_nonneg (by linarith [ha.2])]
            exact mul_le_mul_of_nonneg_left ih (by linarith [ha.2])
          · rw [abs_mul, abs_of_nonneg ha.1]
            exact mul_le_mul_of_nonneg_left (hb _ (by omega)) ha.1
      _ = ε := by ring

end Restart

/-! ### Almost sure convergence -/

/-- **Stochastic approximation with a vanishing bias.** Let $\iota$ be a finite set of
coordinates, $(\Omega, \mathcal F, P)$ a probability space with a filtration
$(\mathcal F_t)_{t \in \mathbb N}$, and let $x_t \in \mathbb R^\iota$ follow
$$x_{t+1}(i) = x_t(i) + \alpha_t(i) \bigl(F(x_t)(i) - x_t(i) + w_t(i) + b_t(i)\bigr),$$
where $F : \mathbb R^\iota \to \mathbb R^\iota$ is Borel measurable, $x_0$ is
$\mathcal F_0$-measurable, the steps $\alpha_t(i)$ are $\mathcal F_t$-measurable, and $w_t(i)$ and
$b_t(i)$ are $\mathcal F_{t+1}$-measurable. Assume:

1. almost surely $0 \le \alpha_t(i) \le 1$, $\sum_t \alpha_t(i) = \infty$ and
$\sum_{t < n} \alpha_t(i)^2 \le C$ for all $i$ and $n$, for a constant $C$;
2. given $\mathcal F_t$, the noise $w_t(i)$ is centred, with conditional second moment at most
$\max(0, A + B M_t^2)$, where $M_t = \max_{s \le t} \max_j |x_s(j)|$ (in the form of the positive
and negative parts of the noise having the same conditional expectation);
3. almost surely $b_t(i) \to 0$ for every $i$;
4. for positive weights $v$ and $\|y\|_v = \max_i |y(i)| / v(i)$, there are $x^*$ and $\beta < 1$
with $\|F(y) - x^*\|_v \le \beta \|y - x^*\|_v$ for every $y$;
5. almost surely $\sup_{t, i} |x_t(i)| < \infty$.

Then $x_t \to x^*$ almost surely.

Source: derived here. Background: [S. Singh, T. Jaakkola, M. L. Littman and Cs. Szepesvári,
*Convergence Results for Single-Step On-Policy Reinforcement-Learning Algorithms*, Machine
Learning 38(3), 287–308, 2000][singh2000sarsa], read in the authors' copy: Section 3.1, Lemma 1
(stated there without proof). -/
theorem ae_tendsto_of_contraction_of_tendsto_bias {m0 : MeasurableSpace Ω} {μ : Measure Ω}
    [IsProbabilityMeasure μ] {ℱ : Filtration ℕ m0} [Finite ι] {F : (ι → ℝ) → ι → ℝ}
    {α w b : ι → ℕ → Ω → ℝ} {x : ℕ → Ω → ι → ℝ} {v xstar : ι → ℝ} {β A B C : ℝ}
    (hx : ∀ t ω i,
      x (t + 1) ω i = x t ω i + α i t ω * (F (x t ω) i - x t ω i + w i t ω + b i t ω))
    (hx0 : StronglyMeasurable[ℱ 0] (x 0)) (hw_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (w i t))
    (hb_meas : ∀ i t, StronglyMeasurable[ℱ (t + 1)] (b i t))
    (hα_adapted : ∀ i, StronglyAdapted ℱ (α i)) (hF_meas : Measurable F)
    (hw : ∀ i t, IsCenteredNoise (ℱ t) μ (w i t)
      fun ω => A + B * runMax (fun _ => 1) (fun s => x s ω) t ^ 2)
    (hα01 : ∀ᵐ ω ∂μ, ∀ i t, α i t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun n => ∑ t ∈ Finset.range n, α i t ω) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ i n, ∑ t ∈ Finset.range n, α i t ω ^ 2 ≤ C)
    (hb : ∀ᵐ ω ∂μ, ∀ i, Tendsto (fun t => b i t ω) atTop (𝓝 0))
    (hv : ∀ i, 0 < v i) (hβ1 : β < 1)
    (hF : ∀ y, weightedMaxNorm v (F y - xstar) ≤ β * weightedMaxNorm v (y - xstar))
    (hbdd : ∀ᵐ ω ∂μ, ∃ K, ∀ t i, |x t ω i| ≤ K) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => x t ω) atTop (𝓝 xstar) := by
  -- the iteration with the noise `w + b` and no delays
  have hasync : IsAsyncIteration F α (fun i t ω => w i t ω + b i t ω) (fun _ _ t _ => t) x :=
    fun t ω i => by
      have hdel : delayedState x (fun _ _ t _ => t) i t ω = x t ω := rfl
      rw [hx, hdel]
      ring
  have hx_adapted : StronglyAdapted ℱ x :=
    hasync.stronglyAdapted hF_meas hx0 hα_adapted (fun i t => (hw_meas i t).add (hb_meas i t))
      (fun _ _ _ => measurable_const) (fun _ _ _ _ => le_rfl)
  have htail := ae_uniform_tail_restart_of_bounded hx_adapted hw_meas hα_adapted hw hα01
    hα_div hα_sq hbdd
  filter_upwards [hα01, hα_div, htail, hb, hbdd] with ω hα hαd hW hbω hK
  -- the restarted noise `w + b` has a uniform tail
  refine tendsto_of_contraction_of_restart_tail hasync hv hβ1 hF hα hαd
    (fun _ _ => tendsto_id) (fun δ hδ => ?_) hK
  obtain ⟨T₁, hT₁⟩ := hW (δ / 2) (half_pos hδ)
  have hbev : ∀ᶠ t in atTop, ∀ i, |b i t ω| ≤ δ / 2 := by
    refine Filter.eventually_all.2 fun i => ?_
    have := (hbω i).eventually (Metric.closedBall_mem_nhds (0 : ℝ) (half_pos hδ))
    filter_upwards [this] with t ht
    simpa [Metric.mem_closedBall, Real.dist_eq] using ht
  obtain ⟨T₂, hT₂⟩ := Filter.eventually_atTop.1 hbev
  refine ⟨max T₁ T₂, fun i t₀ ht₀ n => ?_⟩
  rw [restart_add]
  have h1 := hT₁ i t₀ (le_of_max_le_left ht₀) n
  have h2 := abs_restart_le_of_le (fun t => hα i t) (half_pos hδ).le
    (fun s hs => hT₂ s ((le_of_max_le_right ht₀).trans hs) i) n
  linarith [abs_add_le (restart (α i) (w i) t₀ n ω) (restart (α i) (b i) t₀ n ω)]

/-! ### SARSA -/

section Sarsa

open Cslib.Algorithms.Lean.MarkovDecision

variable {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
  [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A]

omit [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] in
-- Evaluating measurable values at a measurable pair is measurable.
private theorem measurable_apply_pair [Finite S] [Finite A]
    {m : MeasurableSpace Ω} {f : Ω → S × A → ℝ} (hf : ∀ p, Measurable[m] fun ω => f ω p)
    {X : Ω → S × A} (hX : Measurable[m] X) : Measurable[m] fun ω => f ω (X ω) := by
  classical
  have := Fintype.ofFinite S
  have := Fintype.ofFinite A
  have e : (fun ω => f ω (X ω)) = fun ω => ∑ p, if X ω = p then f ω p else 0 := by
    funext ω
    rw [Finset.sum_ite_eq]
    simp
  rw [e]
  exact Finset.measurable_sum _ fun p _ =>
    Measurable.ite (hX (measurableSet_singleton p)) (hf p) measurable_const

variable {m0 : MeasurableSpace Ω} {ℱ : Filtration ℕ m0} {M : MDP S A ℝ} {γ : ℝ}
  {st : ℕ → Ω → S} {at' : ℕ → Ω → A} {sn : ℕ → Ω → S} {an : ℕ → Ω → A} {α : ℕ → Ω → ℝ}
  {π : ℕ → Ω → S → A → ℝ} {Q : ℕ → Ω → S × A → ℝ}

omit [Fintype S] [Fintype A] in
-- The SARSA iterates are adapted.
private theorem measurable_sarsa [Finite S] [Finite A]
    (hQ : ∀ t ω p, Q (t + 1) ω p = if p = (st t ω, at' t ω) then
      (1 - α t ω) * Q t ω p + α t ω * (M.reward p.1 p.2 + γ * Q t ω (sn t ω, an t ω))
      else Q t ω p)
    (hQ0 : Measurable[ℱ 0] (Q 0)) (hst : ∀ t, Measurable[ℱ t] (st t))
    (hat : ∀ t, Measurable[ℱ t] (at' t)) (hα : ∀ t, Measurable[ℱ t] (α t))
    (hsn : ∀ t, Measurable[ℱ (t + 1)] (sn t)) (han : ∀ t, Measurable[ℱ (t + 1)] (an t)) :
    ∀ t, Measurable[ℱ t] (Q t)
  | 0 => hQ0
  | t + 1 => by
    have ih := measurable_sarsa hQ hQ0 hst hat hα hsn han t
    have hle := ℱ.mono (Nat.le_succ t)
    have hQt : ∀ p, Measurable[ℱ (t + 1)] fun ω => Q t ω p := fun p =>
      ((measurable_pi_apply p).comp ih).mono hle le_rfl
    have hcur : Measurable[ℱ (t + 1)] fun ω => (st t ω, at' t ω) :=
      ((hst t).prodMk (hat t)).mono hle le_rfl
    have hnext : Measurable[ℱ (t + 1)] fun ω => Q t ω (sn t ω, an t ω) :=
      measurable_apply_pair hQt ((hsn t).prodMk (han t))
    refine @Measurable.of_eval Ω (S × A) (fun _ => ℝ) (ℱ (t + 1)) _ _ fun p => ?_
    have hset : MeasurableSet[ℱ (t + 1)] {ω | p = (st t ω, at' t ω)} := by
      have h := hcur (measurableSet_singleton p)
      convert h using 1
      ext ω
      simp [eq_comm]
    simp only [hQ]
    exact Measurable.ite hset (((measurable_const.sub ((hα t).mono hle le_rfl)).mul
      (hQt p)).add (((hα t).mono hle le_rfl).mul
        (measurable_const.add (measurable_const.mul hnext)))) (hQt p)

omit [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A] in
-- With steps in `[0, 1]`, the SARSA iterates stay bounded along the path.
private theorem abs_sarsa_le (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hQ : ∀ t ω p, Q (t + 1) ω p = if p = (st t ω, at' t ω) then
      (1 - α t ω) * Q t ω p + α t ω * (M.reward p.1 p.2 + γ * Q t ω (sn t ω, an t ω))
      else Q t ω p)
    {ω : Ω} (hα : ∀ t, α t ω ∈ Set.Icc (0 : ℝ) 1) :
    ∀ t p, |Q t ω p| ≤ max (∑ q, |Q 0 ω q|) ((∑ q : S × A, |M.reward q.1 q.2|) / (1 - γ)) := by
  set R := ∑ q : S × A, |M.reward q.1 q.2|
  set K := max (∑ q, |Q 0 ω q|) (R / (1 - γ))
  have h1γ : 0 < 1 - γ := by linarith
  have hRK : R + γ * K ≤ K := by
    have : R / (1 - γ) ≤ K := le_max_right _ _
    rw [div_le_iff₀ h1γ] at this
    linarith
  have hr : ∀ q : S × A, |M.reward q.1 q.2| ≤ R := fun q =>
    Finset.single_le_sum (f := fun q : S × A => |M.reward q.1 q.2|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ q)
  intro t
  induction t with
  | zero => exact fun p => (Finset.single_le_sum (f := fun q => |Q 0 ω q|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ p)).trans (le_max_left _ _)
  | succ t ih =>
    intro p
    rw [hQ]
    split_ifs
    · have ha := hα t
      calc |(1 - α t ω) * Q t ω p + α t ω * (M.reward p.1 p.2 + γ * Q t ω (sn t ω, an t ω))|
          ≤ (1 - α t ω) * K + α t ω * (R + γ * K) := by
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_mul, abs_of_nonneg (by linarith [ha.2])]
              exact mul_le_mul_of_nonneg_left (ih p) (by linarith [ha.2])
            · rw [abs_mul, abs_of_nonneg ha.1]
              refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add (hr p) ?_))
                ha.1
              rw [abs_mul, abs_of_nonneg hγ0]
              exact mul_le_mul_of_nonneg_left (ih _) hγ0
        _ ≤ K := by nlinarith [ha.1, ha.2]
    · exact ih p

-- The conditional mean of the SARSA target value at the pair `p`.
private noncomputable def sarsaMean (M : MDP S A ℝ) (ρ : S → A → ℝ) (q : S × A → ℝ)
    (p : S × A) : ℝ :=
  ∑ y, M.prob p.1 p.2 y * ∑ c, ρ y c * q (y, c)

omit [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A] in
-- The conditional mean is a mean of values of `q`.
private theorem abs_sarsaMean_le (hM : M.Stochastic) {ρ : S → A → ℝ}
    (hρ : ∀ y, (∀ c, 0 ≤ ρ y c) ∧ ∑ c, ρ y c = 1) (q : S × A → ℝ) (p : S × A) :
    |sarsaMean M ρ q p| ≤ weightedMaxNorm (fun _ => 1) q := by
  have hq : ∀ r, |q r| ≤ weightedMaxNorm (fun _ => 1) q := fun r => by
    simpa using abs_le_mul_weightedMaxNorm (fun _ => one_pos) q r
  unfold sarsaMean
  calc |∑ y, M.prob p.1 p.2 y * ∑ c, ρ y c * q (y, c)|
      ≤ ∑ y, M.prob p.1 p.2 y * ∑ c, ρ y c * weightedMaxNorm (fun _ => 1) q := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
        rw [abs_mul, abs_of_nonneg (hM.1 _ _ _)]
        refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
          (Finset.sum_le_sum fun c _ => ?_)) (hM.1 _ _ _)
        rw [abs_mul, abs_of_nonneg ((hρ y).1 c)]
        exact mul_le_mul_of_nonneg_left (hq _) ((hρ y).1 c)
    _ = weightedMaxNorm (fun _ => 1) q := by
        simp only [← Finset.sum_mul, (hρ _).2, one_mul, hM.2 p.1 p.2]

omit [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A] in
-- The conditional mean is measurable.
private theorem measurable_sarsaMean {m : MeasurableSpace Ω} {ρ : Ω → S → A → ℝ}
    {q : Ω → S × A → ℝ} (hρ : ∀ y c, Measurable[m] fun ω => ρ ω y c)
    (hq : ∀ r, Measurable[m] fun ω => q ω r) (p : S × A) :
    Measurable[m] fun ω => sarsaMean M (ρ ω) (q ω) p :=
  Finset.measurable_sum _ fun y _ => measurable_const.mul
    (Finset.measurable_sum _ fun c _ => (hρ y c).mul (hq (y, c)))

-- The SARSA noise is centred given the past, with conditional second moment at most `4 γ² M_t²`.
private theorem isCenteredNoise_sarsa {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hQm : ∀ t, Measurable[ℱ t] (Q t))
    (hst : ∀ t, Measurable[ℱ t] (st t)) (hat : ∀ t, Measurable[ℱ t] (at' t))
    (hsn : ∀ t, Measurable[ℱ (t + 1)] (sn t)) (han : ∀ t, Measurable[ℱ (t + 1)] (an t))
    (hπ : ∀ t ω y, (∀ c, 0 ≤ π t ω y c) ∧ ∑ c, π t ω y c = 1)
    (hπm : ∀ t y c, Measurable[ℱ t] fun ω => π t ω y c)
    (hlaw : ∀ t y c, μ[{ω | sn t ω = y ∧ an t ω = c}.indicator (fun _ => (1 : ℝ)) | ℱ t] =ᵐ[μ]
      fun ω => M.prob (st t ω) (at' t ω) y * π t ω y c)
    (p : S × A) (t : ℕ) :
    IsCenteredNoise (ℱ t) μ (fun ω => if p = (st t ω, at' t ω) then
        γ * (Q t ω (sn t ω, an t ω) - sarsaMean M (π t ω) (Q t ω) p) else 0)
      (fun ω => 0 + 4 * γ ^ 2 * runMax (fun _ => 1) (fun s => Q s ω) t ^ 2) := by
  have hm : ℱ t ≤ m0 := ℱ.le t
  have hm1 : ℱ (t + 1) ≤ m0 := ℱ.le (t + 1)
  have hle : ℱ t ≤ ℱ (t + 1) := ℱ.mono (Nat.le_succ t)
  set w := fun ω => if p = (st t ω, at' t ω) then
    γ * (Q t ω (sn t ω, an t ω) - sarsaMean M (π t ω) (Q t ω) p) else 0 with hwdef
  have hQt : ∀ r, Measurable[ℱ t] fun ω => Q t ω r := fun r => (measurable_pi_apply r).comp (hQm t)
  have hcur : MeasurableSet[ℱ t] {ω | p = (st t ω, at' t ω)} := by
    have h := ((hst t).prodMk (hat t)) (measurableSet_singleton p)
    convert h using 1
    ext ω
    simp [eq_comm]
  have hmean := measurable_sarsaMean (M := M) (hπm t) hQt p
  -- the value of the noise for each possible next pair
  let u : S × A → Ω → ℝ := fun c ω => if p = (st t ω, at' t ω) then
    γ * (Q t ω c - sarsaMean M (π t ω) (Q t ω) p) else 0
  have hu : ∀ c, Measurable[ℱ t] (u c) := fun c =>
    Measurable.ite hcur (measurable_const.mul ((hQt c).sub hmean)) measurable_const
  let E : S × A → Set Ω := fun c => {ω | (sn t ω, an t ω) = c}
  have hE : ∀ c, MeasurableSet[ℱ (t + 1)] (E c) := fun c =>
    ((hsn t).prodMk (han t)) (measurableSet_singleton c)
  have hwu : ∀ ω, w ω = u (sn t ω, an t ω) ω := fun ω => rfl
  -- the conditional probabilities of the next pairs
  set q : S × A → Ω → ℝ := fun c ω => M.prob (st t ω) (at' t ω) c.1 * π t ω c.1 c.2
  have hq0 : ∀ c ω, 0 ≤ q c ω := fun c ω => mul_nonneg (hM.1 _ _ _) ((hπ t ω c.1).1 c.2)
  have hprob : ∀ c, μ⁻[(E c).indicator (fun _ => (1 : ℝ≥0∞)) | ℱ t] =ᵐ[μ]
      fun ω => ENNReal.ofReal (q c ω) := by
    intro c
    have hset : E c = {ω | sn t ω = c.1 ∧ an t ω = c.2} := by
      ext ω
      simp [E, Prod.ext_iff]
    have h1 : (E c).indicator (fun _ => (1 : ℝ≥0∞)) =
        fun ω => ENNReal.ofReal ((E c).indicator (fun _ => (1 : ℝ)) ω) := by
      funext ω
      by_cases hω : ω ∈ E c <;> simp [hω]
    rw [h1]
    refine (condLExp_ofReal (ℱ t) ((integrable_const (1 : ℝ)).indicator (hm1 _ (hE c)))
      (Filter.Eventually.of_forall fun ω => Set.indicator_nonneg (fun _ _ => zero_le_one) ω)).trans
      ?_
    rw [hset]
    filter_upwards [hlaw t c.1 c.2] with ω hω
    rw [hω]
  -- the conditional expectation of `ofReal (± u (next pair))`
  have hcond : ∀ g : ℝ → ℝ, Measurable g →
      μ⁻[fun ω => ENNReal.ofReal (g (u (sn t ω, an t ω) ω)) | ℱ t] =ᵐ[μ]
        fun ω => ∑ c, ENNReal.ofReal (g (u c ω)) * ENNReal.ofReal (q c ω) := by
    intro g hg
    have hsum : (fun ω => ENNReal.ofReal (g (u (sn t ω, an t ω) ω))) =
        ∑ c, (fun ω => ENNReal.ofReal (g (u c ω))) * (E c).indicator (fun _ => (1 : ℝ≥0∞)) := by
      funext ω
      rw [Finset.sum_apply, Finset.sum_eq_single (sn t ω, an t ω)]
      · simp [E]
      · intro c _ hc
        have : ω ∉ E c := fun h => hc h.symm
        simp [this]
      · simp
    rw [hsum]
    have hmeas : ∀ c, AEMeasurable[m0] ((fun ω => ENNReal.ofReal (g (u c ω))) *
        (E c).indicator (fun _ => (1 : ℝ≥0∞))) μ := fun c =>
      (((ENNReal.measurable_ofReal.comp (hg.comp (hu c))).mono hm le_rfl).mul
        ((measurable_const.indicator (hE c)).mono hm1 le_rfl)).aemeasurable
    refine (condLExp_finsetSum (ℱ t) _ hmeas).trans ?_
    have hterm : ∀ c, μ⁻[(fun ω => ENNReal.ofReal (g (u c ω))) *
        (E c).indicator (fun _ => (1 : ℝ≥0∞)) | ℱ t] =ᵐ[μ]
          fun ω => ENNReal.ofReal (g (u c ω)) * ENNReal.ofReal (q c ω) := by
      intro c
      refine (condLExp_mul_of_measurable_left (ENNReal.measurable_ofReal.comp (hg.comp (hu c)))
        ((measurable_const.indicator (hE c)).mono hm1 le_rfl).aemeasurable).trans ?_
      filter_upwards [hprob c] with ω hω
      simp only [Pi.mul_apply, hω, Function.comp_apply]
    have hall : ∀ᵐ ω ∂μ, ∀ c, μ⁻[(fun ω => ENNReal.ofReal (g (u c ω))) *
        (E c).indicator (fun _ => (1 : ℝ≥0∞)) | ℱ t] ω =
          ENNReal.ofReal (g (u c ω)) * ENNReal.ofReal (q c ω) :=
      ae_all_iff.2 fun c => hterm c
    filter_upwards [hall] with ω hω
    rw [Finset.sum_apply]
    exact Finset.sum_congr rfl fun c _ => hω c
  -- the values of the noise have mean `0` under the conditional law
  have hzero : ∀ ω, ∑ c, q c ω * u c ω = 0 := by
    intro ω
    by_cases hp : p = (st t ω, at' t ω)
    · have hq1 : ∑ c, q c ω = 1 := by
        simp only [q, Fintype.sum_prod_type, ← Finset.mul_sum, (hπ t ω _).2, mul_one]
        exact hM.2 _ _
      have hqQ : ∑ c, q c ω * Q t ω c = sarsaMean M (π t ω) (Q t ω) p := by
        simp only [q, sarsaMean, Fintype.sum_prod_type, hp, Finset.mul_sum, mul_assoc]
      have e : ∀ c, q c ω * u c ω = γ * (q c ω * Q t ω c) -
          γ * sarsaMean M (π t ω) (Q t ω) p * q c ω := fun c => by
        simp only [u, hp, ite_true]
        ring
      simp only [e, Finset.sum_sub_distrib, ← Finset.mul_sum, hqQ, hq1]
      ring
    · simp [u, hp]
  refine ⟨?_, ?_⟩
  · -- the conditional second moment
    have hR : Measurable[ℱ t] fun ω => runMax (fun _ => 1) (fun s => Q s ω) t :=
      (stronglyAdapted_runMax (fun t => (hQm t).stronglyMeasurable) (fun _ => 1) t).measurable
    have hB : Measurable[ℱ t] fun ω =>
        0 + 4 * γ ^ 2 * runMax (fun _ => 1) (fun s => Q s ω) t ^ 2 :=
      measurable_const.add (measurable_const.mul (hR.pow_const 2))
    have hpt : (fun ω => ENNReal.ofReal (w ω ^ 2)) ≤ᵐ[μ]
        fun ω => ENNReal.ofReal (0 + 4 * γ ^ 2 * runMax (fun _ => 1) (fun s => Q s ω) t ^ 2) := by
      refine Filter.Eventually.of_forall fun ω => ENNReal.ofReal_le_ofReal ?_
      have hR := weightedMaxNorm_le_runMax (fun _ => 1) (fun s => Q s ω) (le_refl t)
      have hN := weightedMaxNorm_nonneg (fun _ => one_pos) (Q t ω)
      have h1 : |Q t ω (sn t ω, an t ω)| ≤ weightedMaxNorm (fun _ => 1) (Q t ω) := by
        simpa using abs_le_mul_weightedMaxNorm (fun _ => one_pos) (Q t ω) (sn t ω, an t ω)
      have h2 := abs_sarsaMean_le (M := M) hM (hπ t ω) (Q t ω) p
      have hw : |w ω| ≤ 2 * γ * runMax (fun _ => 1) (fun s => Q s ω) t := by
        simp only [hwdef]
        split_ifs
        · rw [abs_mul, abs_of_nonneg hγ0]
          have := abs_sub (Q t ω (sn t ω, an t ω)) (sarsaMean M (π t ω) (Q t ω) p)
          nlinarith
        · simp only [abs_zero]
          exact mul_nonneg (mul_nonneg zero_le_two hγ0) (hN.trans hR)
      have := sq_le_sq' (by linarith [abs_nonneg (w ω), abs_le.1 hw]) (abs_le.1 hw).2
      nlinarith [abs_nonneg (w ω), sq_abs (w ω)]
    have heq : μ⁻[fun ω => ENNReal.ofReal
        (0 + 4 * γ ^ 2 * runMax (fun _ => 1) (fun s => Q s ω) t ^ 2) | ℱ t] =
        fun ω => ENNReal.ofReal (0 + 4 * γ ^ 2 * runMax (fun _ => 1) (fun s => Q s ω) t ^ 2) :=
      condLExp_eq_self hm μ (ENNReal.measurable_ofReal.comp hB)
    refine (condLExp_mono hpt).trans ?_
    rw [heq]
  · -- the positive and negative parts have the same conditional expectation
    have hp := hcond id measurable_id
    have hn := hcond (fun x => -x) measurable_neg
    simp only [id] at hp hn
    change μ⁻[fun ω => ENNReal.ofReal (u (sn t ω, an t ω) ω) | ℱ t] =ᵐ[μ]
      μ⁻[fun ω => ENNReal.ofReal (-u (sn t ω, an t ω) ω) | ℱ t]
    refine hp.trans (Filter.EventuallyEq.trans (Filter.Eventually.of_forall fun ω => ?_) hn.symm)
    -- `∑ ofReal (x_c) = ∑ ofReal (-x_c)` when `∑ x_c = 0`
    have hx : ∀ (c : S × A) (r : ℝ), ENNReal.ofReal r * ENNReal.ofReal (q c ω) =
        ENNReal.ofReal (max (q c ω * r) 0) := fun c r => by
      rw [mul_comm, ← ENNReal.ofReal_mul (hq0 c ω)]
      rcases le_total 0 (q c ω * r) with h | h
      · rw [max_eq_left h]
      · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
    simp only [hx]
    rw [← ENNReal.ofReal_sum_of_nonneg fun c _ => le_max_right _ _,
      ← ENNReal.ofReal_sum_of_nonneg fun c _ => le_max_right _ _]
    congr 1
    have h := hzero ω
    have e : ∀ c, max (q c ω * -u c ω) 0 = max (q c ω * u c ω) 0 - q c ω * u c ω := fun c => by
      rw [mul_neg]
      rcases le_total 0 (q c ω * u c ω) with h' | h'
      · rw [max_eq_right (by linarith), max_eq_left h']
        ring
      · rw [max_eq_left (by linarith), max_eq_right h']
        ring
    simp only [e, Finset.sum_sub_distrib, h, sub_zero]

omit [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A] in
-- The SARSA bias vanishes when the policies become greedy.
private theorem tendsto_sarsa_bias [Nonempty A] (hM : M.Stochastic) {ω : Ω} {K : ℝ}
    (hK : ∀ t p, |Q t ω p| ≤ K) (hπ : ∀ t y, (∀ c, 0 ≤ π t ω y c) ∧ ∑ c, π t ω y c = 1)
    (hglie : ∀ y, Tendsto (fun t => ∑ c ∈ Finset.univ.filter
      (fun c => Q t ω (y, c) < qMax (Q t ω) y), π t ω y c) atTop (𝓝 0)) (p : S × A) :
    Tendsto (fun t => γ * (sarsaMean M (π t ω) (Q t ω) p -
      ∑ y, M.prob p.1 p.2 y * qMax (Q t ω) y)) atTop (𝓝 0) := by
  set g := fun t y => ∑ c ∈ Finset.univ.filter (fun c => Q t ω (y, c) < qMax (Q t ω) y),
    π t ω y c
  have hle : ∀ t y c, Q t ω (y, c) ≤ qMax (Q t ω) y := fun t y c =>
    Finset.le_sup' (fun b => Q t ω (y, b)) (Finset.mem_univ c)
  have hgap : ∀ t y c, qMax (Q t ω) y - Q t ω (y, c) ≤ 2 * K := fun t y c => by
    have h1 : qMax (Q t ω) y ≤ K :=
      Finset.sup'_le _ _ fun b _ => (le_abs_self _).trans (hK t (y, b))
    have h2 := neg_abs_le (Q t ω (y, c))
    linarith [hK t (y, c)]
  -- the bias as a sum over the non-greedy actions
  have hinner : ∀ t y, |∑ c, π t ω y c * Q t ω (y, c) - qMax (Q t ω) y| ≤ 2 * K * g t y := by
    intro t y
    have e : ∑ c, π t ω y c * Q t ω (y, c) - qMax (Q t ω) y =
        -∑ c, π t ω y c * (qMax (Q t ω) y - Q t ω (y, c)) := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hπ t y).2, one_mul]
      ring
    have hnn : ∀ c, 0 ≤ π t ω y c * (qMax (Q t ω) y - Q t ω (y, c)) := fun c =>
      mul_nonneg ((hπ t y).1 c) (sub_nonneg.2 (hle t y c))
    rw [e, abs_neg, abs_of_nonneg (Finset.sum_nonneg fun c _ => hnn c)]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun c => Q t ω (y, c) < qMax (Q t ω) y)]
    have hzero : ∑ c ∈ Finset.univ.filter (fun c => ¬ Q t ω (y, c) < qMax (Q t ω) y),
        π t ω y c * (qMax (Q t ω) y - Q t ω (y, c)) = 0 :=
      Finset.sum_eq_zero fun c hc => by
        have := (Finset.mem_filter.1 hc).2
        rw [show qMax (Q t ω) y - Q t ω (y, c) = 0 by linarith [hle t y c, not_lt.1 this],
          mul_zero]
    rw [hzero, add_zero, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => by
      rw [mul_comm (2 * K)]
      exact mul_le_mul_of_nonneg_left (hgap t y c) ((hπ t y).1 c)
  have hbound : ∀ t, ‖γ * (sarsaMean M (π t ω) (Q t ω) p -
      ∑ y, M.prob p.1 p.2 y * qMax (Q t ω) y)‖ ≤ |γ| * ∑ y, 2 * K * g t y := by
    intro t
    rw [Real.norm_eq_abs, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg γ)
    have e : sarsaMean M (π t ω) (Q t ω) p - ∑ y, M.prob p.1 p.2 y * qMax (Q t ω) y =
        ∑ y, M.prob p.1 p.2 y * (∑ c, π t ω y c * Q t ω (y, c) - qMax (Q t ω) y) := by
      simp only [sarsaMean, mul_sub, Finset.sum_sub_distrib]
    rw [e]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun y _ => ?_)
    have hp1 : M.prob p.1 p.2 y ≤ 1 := by
      rw [← hM.2 p.1 p.2]
      exact Finset.single_le_sum (f := fun y => M.prob p.1 p.2 y) (fun y _ => hM.1 _ _ _)
        (Finset.mem_univ y)
    have hg0 : 0 ≤ 2 * K * g t y := (abs_nonneg _).trans (hinner t y)
    rw [abs_mul, abs_of_nonneg (hM.1 _ _ _)]
    calc M.prob p.1 p.2 y * |∑ c, π t ω y c * Q t ω (y, c) - qMax (Q t ω) y|
        ≤ M.prob p.1 p.2 y * (2 * K * g t y) := mul_le_mul_of_nonneg_left (hinner t y)
          (hM.1 _ _ _)
      _ ≤ 2 * K * g t y := mul_le_of_le_one_left hg0 hp1
  refine squeeze_zero_norm hbound ?_
  have := (tendsto_finsetSum Finset.univ fun y _ => (hglie y).const_mul (2 * K)).const_mul |γ|
  simpa using this

omit [Fintype S] [DecidableEq S] [DecidableEq A] [MeasurableSpace S] [MeasurableSingletonClass S]
  [MeasurableSpace A] [MeasurableSingletonClass A] in
-- The largest value of measurable values is measurable.
private theorem measurable_qMax [Nonempty A] {m : MeasurableSpace Ω} {q : Ω → S × A → ℝ}
    (hq : ∀ r, Measurable[m] fun ω => q ω r) (y : S) : Measurable[m] fun ω => qMax (q ω) y := by
  have e : (fun ω => qMax (q ω) y) = Finset.univ.sup' Finset.univ_nonempty
      (fun b ω => q ω (y, b)) := by
    funext ω
    rw [Finset.sup'_apply]
    rfl
  rw [e]
  exact Finset.measurable_sup' _ fun b _ => hq (y, b)

/-- **SARSA converges.** Let $S$ and $A$ be finite sets of states and actions ($A$ nonempty), with
rewards $r(s, a)$, transition probabilities $p(s, a, y)$ and a discount $0 \le \gamma < 1$, and let
$Q^*$ be the optimal action values, the fixed point of
$Q \mapsto r(s, a) + \gamma \sum_y p(s, a, y) \max_c Q(y, c)$. On a probability space with a
filtration $(\mathcal F_t)_{t \in \mathbb N}$, let $Q_0$, the pairs $(s_t, a_t)$, the steps
$\alpha_t$ and the policies $\pi_t$ (with $\pi_t(\cdot \mid y)$ a probability vector on $A$ for
every state $y$) be $\mathcal F_t$-measurable, and let the next pairs $(s'_t, a'_t)$ be
$\mathcal F_{t+1}$-measurable, with conditional law
$$P(s'_t = y, a'_t = c \mid \mathcal F_t) = p(s_t, a_t, y)\, \pi_t(c \mid y).$$
SARSA updates the pair $(s_t, a_t)$ and keeps the other values:
$$Q_{t+1}(s_t, a_t) = (1 - \alpha_t) Q_t(s_t, a_t) + \alpha_t \bigl(r(s_t, a_t) +
  \gamma Q_t(s'_t, a'_t)\bigr).$$
For a pair $(s, a)$ write $\alpha_t(s, a) = \alpha_t$ if $(s, a) = (s_t, a_t)$ and $0$ otherwise.
Assume that almost surely $0 \le \alpha_t \le 1$ for all $t$; that for every pair
$\sum_t \alpha_t(s, a) = \infty$ and $\sum_{t < n} \alpha_t(s, a)^2 \le C$ for all $n$, for a
constant $C$; and that the policies become greedy: for every state $y$, the probability
$\pi_t(\cdot \mid y)$ of the actions $c$ with $Q_t(y, c) < \max_b Q_t(y, b)$ tends to $0$. Then
$Q_t \to Q^*$ almost surely.

Source: [S. Singh, T. Jaakkola, M. L. Littman and Cs. Szepesvári, *Convergence Results for
Single-Step On-Policy Reinforcement-Learning Algorithms*, Machine Learning 38(3), 287–308,
2000][singh2000sarsa], read in the authors' copy: Theorem 1 of Section 3.1, for policies that are
greedy in the limit with infinite exploration and with the next pair along the trajectory,
$(s_{t+1}, a_{t+1}) = (s'_t, a'_t)$. Derived here: a next pair given by its conditional law, which
need not be the pair updated next. Here the rewards are deterministic, the sums of squared steps
have a deterministic bound, infinite exploration is replaced by the conditions on the steps, the
convergence of the policies, which the source concludes, is not stated, and the proof goes through
the convergence of stochastic approximation with bounded iterates and a vanishing bias instead of
their Lemma 1. -/
theorem ae_tendsto_optimalQ_sarsa [Nonempty A] {μ : Measure Ω} [IsProbabilityMeasure μ] {C : ℝ}
    (hM : M.Stochastic) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hQ : ∀ t ω p, Q (t + 1) ω p = if p = (st t ω, at' t ω) then
      (1 - α t ω) * Q t ω p + α t ω * (M.reward p.1 p.2 + γ * Q t ω (sn t ω, an t ω))
      else Q t ω p)
    (hQ0 : Measurable[ℱ 0] (Q 0)) (hst : ∀ t, Measurable[ℱ t] (st t))
    (hat : ∀ t, Measurable[ℱ t] (at' t)) (hα : ∀ t, Measurable[ℱ t] (α t))
    (hπm : ∀ t y c, Measurable[ℱ t] fun ω => π t ω y c)
    (hsn : ∀ t, Measurable[ℱ (t + 1)] (sn t)) (han : ∀ t, Measurable[ℱ (t + 1)] (an t))
    (hπ : ∀ t ω y, (∀ c, 0 ≤ π t ω y c) ∧ ∑ c, π t ω y c = 1)
    (hlaw : ∀ t y c, μ[{ω | sn t ω = y ∧ an t ω = c}.indicator (fun _ => (1 : ℝ)) | ℱ t] =ᵐ[μ]
      fun ω => M.prob (st t ω) (at' t ω) y * π t ω y c)
    (hα01 : ∀ᵐ ω ∂μ, ∀ t, α t ω ∈ Set.Icc (0 : ℝ) 1)
    (hα_div : ∀ᵐ ω ∂μ, ∀ p, Tendsto (fun n => ∑ t ∈ Finset.range n,
      if p = (st t ω, at' t ω) then α t ω else 0) atTop atTop)
    (hα_sq : ∀ᵐ ω ∂μ, ∀ p n, ∑ t ∈ Finset.range n,
      (if p = (st t ω, at' t ω) then α t ω else 0) ^ 2 ≤ C)
    (hglie : ∀ᵐ ω ∂μ, ∀ y, Tendsto (fun t => ∑ c ∈ Finset.univ.filter
      (fun c => Q t ω (y, c) < qMax (Q t ω) y), π t ω y c) atTop (𝓝 0)) :
    ∀ᵐ ω ∂μ, Tendsto (fun t => Q t ω) atTop (𝓝 (optimalQ M γ hM hγ0 hγ1)) := by
  have hQm := measurable_sarsa hQ hQ0 hst hat hα hsn han
  have hQt : ∀ t r, Measurable[ℱ t] fun ω => Q t ω r := fun t r =>
    (measurable_pi_apply r).comp (hQm t)
  have hcur : ∀ t p, MeasurableSet[ℱ t] {ω | p = (st t ω, at' t ω)} := fun t p => by
    have h := ((hst t).prodMk (hat t)) (measurableSet_singleton p)
    convert h using 1
    ext ω
    simp [eq_comm]
  refine ae_tendsto_of_contraction_of_tendsto_bias (F := qBellman M γ)
    (α := fun p t ω => if p = (st t ω, at' t ω) then α t ω else 0)
    (w := fun p t ω => if p = (st t ω, at' t ω) then
      γ * (Q t ω (sn t ω, an t ω) - sarsaMean M (π t ω) (Q t ω) p) else 0)
    (b := fun p t ω => γ * (sarsaMean M (π t ω) (Q t ω) p -
      ∑ y, M.prob p.1 p.2 y * qMax (Q t ω) y))
    (v := fun _ => 1) (β := γ) (A := 0) (B := 4 * γ ^ 2) (C := C) (ℱ := ℱ)
    ?_ (hQ0.stronglyMeasurable) ?_ ?_ ?_ (measurable_qBellman M γ)
    (fun p t => isCenteredNoise_sarsa hM hγ0 hQm hst hat hsn han hπ hπm hlaw p t) ?_ hα_div
    hα_sq ?_ (fun _ => one_pos) hγ1 (weightedMaxNorm_qBellman_sub_optimalQ_le hM hγ0 hγ1) ?_
  · -- the update
    intro t ω p
    rw [hQ]
    by_cases hp : p = (st t ω, at' t ω)
    · simp only [hp, ite_true, qBellman, qValue]
      rw [← hp]
      ring
    · simp [hp]
  · -- the noise is measurable
    intro p t
    have hle := ℱ.mono (Nat.le_succ t)
    refine Measurable.stronglyMeasurable (Measurable.ite (hle _ (hcur t p)) ?_ measurable_const)
    exact measurable_const.mul ((measurable_apply_pair (fun r => (hQt t r).mono hle le_rfl)
      ((hsn t).prodMk (han t))).sub
        ((measurable_sarsaMean (hπm t) (hQt t) p).mono hle le_rfl))
  · -- the bias is measurable
    intro p t
    have hle := ℱ.mono (Nat.le_succ t)
    refine Measurable.stronglyMeasurable (Measurable.mono ?_ hle le_rfl)
    exact measurable_const.mul ((measurable_sarsaMean (hπm t) (hQt t) p).sub
      (Finset.measurable_sum _ fun y _ => measurable_const.mul (measurable_qMax (hQt t) y)))
  · -- the steps are adapted
    intro p t
    exact (Measurable.ite (hcur t p) (hα t) measurable_const).stronglyMeasurable
  · -- the steps lie in `[0, 1]`
    filter_upwards [hα01] with ω hω p t
    split_ifs
    · exact hω t
    · exact ⟨le_rfl, zero_le_one⟩
  · -- the bias vanishes
    filter_upwards [hα01, hglie] with ω hω hg p
    exact tendsto_sarsa_bias hM (abs_sarsa_le hγ0 hγ1 hQ hω) (fun t y => hπ t ω y) hg p
  · -- the iterates are bounded
    filter_upwards [hα01] with ω hω
    exact ⟨_, abs_sarsa_le hγ0 hγ1 hQ hω⟩

end Sarsa

end Cslib.MachineLearning.StochasticApproximation.VanishingBias
