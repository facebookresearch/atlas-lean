/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MDP.HistoryPolicyTrajectory
public import CSLibExt.Algorithms.Lean.MDP.EpsilonHorizon
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable

/-!
# Continuity of the utility and the error of truncated planning

For a finite Markov decision process with rewards bounded by `R`, a discount `0 ≤ γ < 1`, a
utility function `f` and a starting stock `c`, compare two optimal values with the same start and
stock: the supremum over history-dependent policies of `E f(c + Σ_{t ≥ 0} γ^t r_t)`, and the
supremum of `E f(c + Σ_{t < n} γ^t r_t + γ^n b(S_n))`, where the terminal value `b`, bounded by
`B`, plays the role of the approximation used for bootstrapping after `n` steps.

* `HistoryPolicy.optimalTruncatedUtility` and `HistoryPolicy.optimalUtility`: the two optimal
  values.
* `planning_error_le_tfae`: with `κ = R / (1 - γ) + B`, the two optimal values differ by at
  most `ε` for every such process, terminal value, state and stock, if and only if `f` moves by
  at most `ε` between points at distance at most `κ γ^n`, if and only if this holds for the
  processes with one state and one action.
* `planning_error_uniform_iff`: for `γ > 0` and `κ > 0`, the error tends to `0` uniformly if and
  only if `f` is uniformly continuous, and it is at most `C γ^n` for some `C` if and only if `f` is
  Lipschitz.

## References

* [B. Ávila Pires, M. Rowland, D. Borsa, Z. D. Guo, K. Khetarpal, A. Barreto, D. Abel, R. Munos
  and W. Dabney, *Optimizing Return Distributions with Distributional Dynamic Programming*,
  Journal of Machine Learning Research 26(185), 1–90, 2025][avilapires2025optimizing] (read:
  Sections 3.1, 3.2, 4.1, 4.3 and 9.1 and Appendix C.2).
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.MarkovDecision

open Finset MeasureTheory ProbabilityTheory

namespace HistoryPolicy

variable {S A : Type} [Fintype S] [Fintype A] [DecidableEq S]

/-- **Optimal expected utility of an $n$-step return with a terminal value.** Let $M$ be a
finite Markov decision process with rewards $r(s, a)$, let $f$ be a real function, $\gamma$ a
discount, $b$ a terminal value on the states, $s$ a state and $c$ a real stock. This is the
supremum, over all history-dependent randomized policies started at $s$, of the expectation of
$f\bigl(c + \sum_{t < n} \gamma^t r(S_t, A_t) + \gamma^n b(S_n)\bigr)$.

Source: introduced here, for the expected utilities of [B. Ávila Pires, M. Rowland, D. Borsa, Z. D.
Guo, K. Khetarpal, A. Barreto, D. Abel, R. Munos and W. Dabney, *Optimizing Return Distributions
with Distributional Dynamic Programming*, Journal of Machine Learning Research 26(185), 1–90,
2025][avilapires2025optimizing] (read: Section 3.1, p. 8, and Section 3.2, p. 9). -/
noncomputable def optimalTruncatedUtility (M : MDP S A ℝ) (hM : M.Stochastic) (f : ℝ → ℝ)
    (γ : ℝ) (n : ℕ) (b : S → ℝ) (s : S) (c : ℝ) : ℝ :=
  ⨆ π : HistoryPolicy (fun _ : S => (Set.univ : Set A)),
    ∑ h : History S A n, (law M hM π s n h).toReal *
      f (c + History.discountedReturn M γ n h + γ ^ n * b (History.last n h))

variable [MeasurableSpace S] [MeasurableSingletonClass S] [MeasurableSpace A]
  [MeasurableSingletonClass A]

/-- **Optimal expected utility of the discounted return.** Let $M$ be a finite Markov decision
process with rewards $r(s, a)$, let $f$ be a real function, $\gamma$ a discount, $s$ a state and
$c$ a real stock. This is the supremum, over all history-dependent randomized policies started
at $s$, of the expectation of $f\bigl(c + \sum_{t \ge 0} \gamma^t r(S_t, A_t)\bigr)$ under the law
of the trajectory. An expectation that does not exist and a supremum that is not finite are read as
$0$.

Source: [B. Ávila Pires, M. Rowland, D. Borsa, Z. D. Guo, K. Khetarpal, A. Barreto, D. Abel, R.
Munos and W. Dabney, *Optimizing Return Distributions with Distributional Dynamic Programming*,
Journal of Machine Learning Research 26(185), 1–90, 2025][avilapires2025optimizing] (read: Section
3.1, (4), p. 8, and Section 3.2, Definition 5, p. 9), for a finite process with real rewards
$r(s, a)$. -/
noncomputable def optimalUtility (M : MDP S A ℝ) (hM : M.Stochastic) (f : ℝ → ℝ) (γ : ℝ)
    (s : S) (c : ℝ) : ℝ :=
  ⨆ π : HistoryPolicy (fun _ : S => (Set.univ : Set A)),
    ∫ ω, f (c + ∑' t, γ ^ t * M.reward (ω t).1 (ω t).2) ∂trajectoryMeasure M hM π s

end HistoryPolicy

-- The two optimal values differ by at most `ε` for every finite process with rewards bounded
-- by `R`, every terminal value bounded by `B`, every state and every stock.
@[nolint docBlame]
def PlanningErrorLE (f : ℝ → ℝ) (γ R B : ℝ) (n : ℕ) (ε : ℝ) : Prop :=
  ∀ (S A : Type) [Fintype S] [Fintype A] [DecidableEq S] [MeasurableSpace S]
    [MeasurableSingletonClass S] [MeasurableSpace A] [MeasurableSingletonClass A]
    (M : MDP S A ℝ) (hM : M.Stochastic) (b : S → ℝ),
    (∀ s a, |M.reward s a| ≤ R) → (∀ s, |b s| ≤ B) → ∀ s c,
      |HistoryPolicy.optimalTruncatedUtility M hM f γ n b s c -
        HistoryPolicy.optimalUtility M hM f γ s c| ≤ ε

/-! ### Real-valued helpers -/

-- An oscillation bound at scale `δ` gives the bound `N ε` at scale `N δ`.
private lemma abs_sub_le_of_osc {f : ℝ → ℝ} {δ ε : ℝ}
    (hf : ∀ x y, |x - y| ≤ δ → |f x - f y| ≤ ε) (c : ℝ) :
    ∀ N : ℕ, ∀ x, |x - c| ≤ N * δ → |f x - f c| ≤ N * ε := by
  intro N
  induction N with
  | zero =>
    intro x hx
    simp only [Nat.cast_zero, zero_mul] at hx ⊢
    rw [sub_eq_zero.mp (abs_nonpos_iff.mp hx), sub_self, abs_zero]
  | succ N ih =>
    intro x hx
    have hN : (0 : ℝ) < N + 1 := by positivity
    push_cast at hx ⊢
    set y := c + (x - c) * (N / (N + 1))
    have hxy : x - y = (x - c) / (N + 1) := by
      simp only [y]
      field_simp
      ring
    have hyc : y - c = (x - c) * (N / (N + 1)) := by simp only [y]; ring
    have h1 : |x - y| ≤ δ := by
      rw [hxy, abs_div, abs_of_pos hN, div_le_iff₀ hN]
      linarith
    have h2 : |y - c| ≤ N * δ := by
      rw [hyc, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ N / (N + 1))]
      calc |x - c| * (N / (N + 1)) ≤ ((N + 1) * δ) * (N / (N + 1)) :=
            mul_le_mul_of_nonneg_right hx (by positivity)
        _ = N * δ := by field_simp
    calc |f x - f c| ≤ |f x - f y| + |f y - f c| := abs_sub_le _ _ _
      _ ≤ ε + N * ε := add_le_add (hf x y h1) (ih y h2)
      _ = (N + 1) * ε := by ring

-- Two bounded families that differ by at most `ε` have suprema that differ by at most `ε`.
private lemma abs_iSup_sub_iSup_le {ι : Type*} {F G : ι → ℝ} {ε K : ℝ} (hε : 0 ≤ ε)
    (hF : ∀ i, |F i| ≤ K) (hG : ∀ i, |G i| ≤ K) (h : ∀ i, |F i - G i| ≤ ε) :
    |(⨆ i, F i) - ⨆ i, G i| ≤ ε := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [hε]
  have hbF : BddAbove (Set.range F) := ⟨K, by rintro _ ⟨i, rfl⟩; exact (abs_le.mp (hF i)).2⟩
  have hbG : BddAbove (Set.range G) := ⟨K, by rintro _ ⟨i, rfl⟩; exact (abs_le.mp (hG i)).2⟩
  rw [abs_sub_le_iff]
  constructor
  · rw [sub_le_iff_le_add]
    exact ciSup_le fun i => (by linarith [(abs_le.mp (h i)).2, le_ciSup hbG i] :
      F i ≤ ε + ⨆ i, G i)
  · rw [sub_le_iff_le_add]
    exact ciSup_le fun i => (by linarith [(abs_le.mp (h i)).1, le_ciSup hbF i] :
      G i ≤ ε + ⨆ i, F i)

-- Discounted sums of a sequence bounded by `R`: summability, and bounds on the sum, on the
-- partial sums and on the tail.
private lemma discounted_sum_bounds {γ R : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) {x : ℕ → ℝ}
    (hx : ∀ t, |x t| ≤ R) (n : ℕ) :
    Summable (fun t => γ ^ t * x t) ∧
      |∑ t ∈ range n, γ ^ t * x t| ≤ R / (1 - γ) ∧
      |∑' t, γ ^ t * x t| ≤ R / (1 - γ) ∧
      |∑' t, γ ^ t * x t - ∑ t ∈ range n, γ ^ t * x t| ≤ γ ^ n * (R / (1 - γ)) := by
  have hgeo : Summable (fun t : ℕ => γ ^ t * R) :=
    (summable_geometric_of_lt_one hγ0 hγ1).mul_right R
  have hR : 0 ≤ R := (abs_nonneg _).trans (hx 0)
  have hsum : ∑' t : ℕ, γ ^ t * R = R / (1 - γ) := by
    rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1, div_eq_inv_mul]
  have hterm : ∀ t, ‖γ ^ t * x t‖ ≤ γ ^ t * R := fun t => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 t)]
    exact mul_le_mul_of_nonneg_left (hx t) (pow_nonneg hγ0 t)
  have hs : Summable (fun t => γ ^ t * x t) := hgeo.of_norm_bounded hterm
  refine ⟨hs, ?_, ?_, ?_⟩
  · calc |∑ t ∈ range n, γ ^ t * x t| ≤ ∑ t ∈ range n, γ ^ t * R :=
          (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => hterm t)
      _ ≤ ∑' t, γ ^ t * R :=
          hgeo.sum_le_tsum _ fun t _ => mul_nonneg (pow_nonneg hγ0 t) hR
      _ = R / (1 - γ) := hsum
  · calc |∑' t, γ ^ t * x t| = ‖∑' t, γ ^ t * x t‖ := (Real.norm_eq_abs _).symm
      _ ≤ ∑' t, γ ^ t * R := tsum_of_norm_bounded hgeo.hasSum hterm
      _ = R / (1 - γ) := hsum
  · rw [← hs.sum_add_tsum_nat_add n, add_sub_cancel_left]
    have hgeo' : HasSum (fun t => γ ^ n * (γ ^ t * R)) (γ ^ n * (R / (1 - γ))) := by
      rw [← hsum]
      exact hgeo.hasSum.mul_left _
    calc |∑' t, γ ^ (t + n) * x (t + n)| = ‖∑' t, γ ^ (t + n) * x (t + n)‖ :=
          (Real.norm_eq_abs _).symm
      _ ≤ γ ^ n * (R / (1 - γ)) := tsum_of_norm_bounded hgeo' fun t => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (pow_nonneg hγ0 _), pow_add]
          have h1 : 0 ≤ γ ^ t * γ ^ n := mul_nonneg (pow_nonneg hγ0 t) (pow_nonneg hγ0 n)
          calc γ ^ t * γ ^ n * |x (t + n)| ≤ γ ^ t * γ ^ n * R :=
                mul_le_mul_of_nonneg_left (hx (t + n)) h1
            _ = γ ^ n * (γ ^ t * R) := by ring

/-! ### Trajectories -/

-- The discounted return of the first `n` transitions of a trajectory.
private lemma discountedReturn_ofTrajectory {S A : Type} (M : MDP S A ℝ) (γ : ℝ)
    (ω : ℕ → S × A) (n : ℕ) :
    History.discountedReturn M γ n (History.ofTrajectory ω n) =
      ∑ t ∈ range n, γ ^ t * M.reward (ω t).1 (ω t).2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [sum_range_succ, ← ih]
    change History.discountedReturn M γ n (History.ofTrajectory ω n) +
      γ ^ n * M.reward (History.last n (History.ofTrajectory ω n)) (ω n).2 = _
    rw [History.last_ofTrajectory]

/-! ### From the oscillation of the utility to the planning error -/

-- If `f` moves by at most `ε` between points at distance at most `κ γ^n`, the two optimal
-- values differ by at most `ε`.
private lemma planning_error_le_of_osc {f : ℝ → ℝ} (hf : Measurable f) {γ R B ε : ℝ} {n : ℕ}
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hR : 0 ≤ R) (hB : 0 ≤ B)
    (hosc : ∀ x y, |x - y| ≤ (R / (1 - γ) + B) * γ ^ n → |f x - f y| ≤ ε) :
    PlanningErrorLE f γ R B n ε := by
  intro S A _ _ _ _ _ _ _ M hM b hr hb s c
  set κ := R / (1 - γ) + B with hκ
  have hκ0 : 0 ≤ κ := add_nonneg (div_nonneg hR (by linarith)) hB
  have hγn0 : 0 ≤ γ ^ n := pow_nonneg hγ0 n
  have hε : 0 ≤ ε := by
    have := hosc 0 0 (by simp only [sub_self, abs_zero]; positivity)
    simpa using this
  -- the arguments along a trajectory
  set r : ℕ → (ℕ → S × A) → ℝ := fun t ω => M.reward (ω t).1 (ω t).2
  have hrm : ∀ t, Measurable (r t) := fun t =>
    (measurable_of_finite (fun p : S × A => M.reward p.1 p.2)).comp (measurable_pi_apply t)
  set aN : (ℕ → S × A) → ℝ := fun ω =>
    c + ∑ t ∈ range n, γ ^ t * r t ω + γ ^ n * b (ω n).1
  set aS : (ℕ → S × A) → ℝ := fun ω => c + ∑' t, γ ^ t * r t ω
  have hbound := fun ω => discounted_sum_bounds hγ0 hγ1 (x := fun t => r t ω)
    (fun t => hr _ _) n
  have hbω : ∀ ω : ℕ → S × A, |γ ^ n * b (ω n).1| ≤ γ ^ n * B := fun ω => by
    rw [abs_mul, abs_of_nonneg hγn0]
    exact mul_le_mul_of_nonneg_left (hb _) hγn0
  have hγn1 : γ ^ n ≤ 1 := pow_le_one₀ hγ0 hγ1.le
  have haN : ∀ ω, |aN ω - c| ≤ κ := fun ω => by
    have h1 := (hbound ω).2.1
    have h2 := hbω ω
    calc |aN ω - c| = |∑ t ∈ range n, γ ^ t * r t ω + γ ^ n * b (ω n).1| := by
          simp only [aN]; ring_nf
      _ ≤ R / (1 - γ) + γ ^ n * B := (abs_add_le _ _).trans (add_le_add h1 h2)
      _ ≤ κ := by nlinarith
  have haS : ∀ ω, |aS ω - c| ≤ κ := fun ω => by
    have h1 := (hbound ω).2.2.1
    calc |aS ω - c| = |∑' t, γ ^ t * r t ω| := by simp only [aS]; ring_nf
      _ ≤ κ := by linarith
  have hdiff : ∀ ω, |aN ω - aS ω| ≤ κ * γ ^ n := fun ω => by
    have h1 := (hbound ω).2.2.2
    have h2 := hbω ω
    calc |aN ω - aS ω| =
        |(γ ^ n * b (ω n).1) - (∑' t, γ ^ t * r t ω - ∑ t ∈ range n, γ ^ t * r t ω)| := by
          simp only [aN, aS]; ring_nf
      _ ≤ γ ^ n * B + γ ^ n * (R / (1 - γ)) := (abs_sub _ _).trans (add_le_add h2 h1)
      _ = κ * γ ^ n := by rw [hκ]; ring
  -- measurability
  have haNm : Measurable aN := by
    refine (measurable_const.add (Finset.measurable_sum _ fun t _ =>
      measurable_const.mul (hrm t))).add (measurable_const.mul ?_)
    exact (measurable_of_finite b).comp (measurable_fst.comp (measurable_pi_apply n))
  have haSm : Measurable aS := by
    refine measurable_const.add (measurable_of_tendsto_metrizable
      (f := fun m ω => ∑ t ∈ range m, γ ^ t * r t ω)
      (fun m => Finset.measurable_sum _ fun t _ => measurable_const.mul (hrm t)) ?_)
    exact tendsto_pi_nhds.2 fun ω => (hbound ω).1.hasSum.tendsto_sum_nat
  -- the values of a policy
  have hval : ∀ π : HistoryPolicy (fun _ : S => (Set.univ : Set A)),
      ∑ h : History S A n, (HistoryPolicy.law M hM π s n h).toReal *
        f (c + History.discountedReturn M γ n h + γ ^ n * b (History.last n h)) =
      ∫ ω, f (aN ω) ∂HistoryPolicy.trajectoryMeasure M hM π s := fun π => by
    rw [← HistoryPolicy.integral_comp_ofTrajectory M hM π s n]
    refine integral_congr_ae (ae_of_all _ fun ω => ?_)
    simp only [aN, r, discountedReturn_ofTrajectory, History.last_ofTrajectory]
  -- if `γ ^ n = 0`, the two arguments agree
  rcases hγn0.eq_or_lt with h0 | hγn
  · have heq : aN = aS := funext fun ω => by
      have h := hdiff ω
      rw [← h0, mul_zero] at h
      exact sub_eq_zero.mp (abs_nonpos_iff.mp h)
    have hJ : HistoryPolicy.optimalTruncatedUtility M hM f γ n b s c =
        HistoryPolicy.optimalUtility M hM f γ s c := iSup_congr fun π => by rw [hval, heq]
    rw [hJ, sub_self, abs_zero]
    exact hε
  -- `f` is bounded on `[c - κ, c + κ]`
  set N : ℕ := ⌈(γ ^ n)⁻¹⌉₊
  have hN : 1 ≤ (N : ℝ) * γ ^ n := by
    have := Nat.le_ceil (γ ^ n)⁻¹
    rw [inv_le_iff_one_le_mul₀ hγn] at this
    exact this
  set K := |f c| + N * ε
  have hK : ∀ x, |x - c| ≤ κ → |f x| ≤ K := fun x hx => by
    have h := abs_sub_le_of_osc hosc c N x (hx.trans (by nlinarith))
    calc |f x| = |f c + (f x - f c)| := by ring_nf
      _ ≤ |f c| + |f x - f c| := abs_add_le _ _
      _ ≤ K := by linarith
  have hint : ∀ (μ : Measure (ℕ → S × A)) [IsProbabilityMeasure μ] (a : (ℕ → S × A) → ℝ),
      Measurable a → (∀ ω, |a ω - c| ≤ κ) → Integrable (fun ω => f (a ω)) μ ∧
        |∫ ω, f (a ω) ∂μ| ≤ K := by
    intro μ _ a ha hac
    have hbd : ∀ᵐ ω ∂μ, ‖f (a ω)‖ ≤ K := ae_of_all _ fun ω => hK _ (hac ω)
    refine ⟨Integrable.of_bound (hf.comp ha).aestronglyMeasurable K hbd, ?_⟩
    have := norm_integral_le_of_norm_le_const hbd
    simpa using this
  refine abs_iSup_sub_iSup_le hε (K := K) (fun π => ?_) (fun π => ?_) (fun π => ?_)
  · rw [hval]
    exact (hint _ aN haNm haN).2
  · exact (hint _ aS haSm haS).2
  · rw [hval, ← integral_sub (hint _ aN haNm haN).1 (hint _ aS haSm haS).1]
    have hbd : ∀ᵐ ω ∂HistoryPolicy.trajectoryMeasure M hM π s, ‖f (aN ω) - f (aS ω)‖ ≤ ε :=
      ae_of_all _ fun ω => hosc _ _ (hdiff ω)
    have := norm_integral_le_of_norm_le_const hbd
    simpa using this

/-! ### From the planning error of one-state processes to the oscillation of the utility -/

-- The history-dependent policies of a process with one action exist.
private lemma nonempty_historyPolicy_unit :
    Nonempty (HistoryPolicy (fun _ : Unit => (Set.univ : Set Unit))) :=
  ⟨⟨fun _ _ => PMF.pure (), fun _ _ a ha => (ha (Set.mem_univ a)).elim⟩⟩

-- The two optimal values of the process with one state, one action and reward `ρ`.
private lemma optimal_values_unit (M : MDP Unit Unit ℝ) (hM : M.Stochastic) (f : ℝ → ℝ)
    {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (n : ℕ) (β c : ℝ) :
    HistoryPolicy.optimalTruncatedUtility M hM f γ n (fun _ => β) () c =
        f (c + M.reward () () * ∑ t ∈ range n, γ ^ t + γ ^ n * β) ∧
      HistoryPolicy.optimalUtility M hM f γ () c = f (c + M.reward () () * (1 - γ)⁻¹) := by
  have := nonempty_historyPolicy_unit
  have hdr : ∀ (m : ℕ) (h : History Unit Unit m),
      History.discountedReturn M γ m h = M.reward () () * ∑ t ∈ range m, γ ^ t := by
    intro m
    induction m with
    | zero => intro h; simp [History.discountedReturn]
    | succ m ih =>
      intro h
      change History.discountedReturn M γ m h.1 + γ ^ m * M.reward _ h.2.1 = _
      rw [ih, sum_range_succ]
      ring
  constructor
  · unfold HistoryPolicy.optimalTruncatedUtility
    refine (iSup_congr fun π => ?_).trans ciSup_const
    simp only [hdr]
    have h := HistoryPolicy.integral_comp_ofTrajectory M hM π () n
      (fun _ => f (c + M.reward () () * ∑ t ∈ range n, γ ^ t + γ ^ n * β))
    rw [← h]
    simp
  · unfold HistoryPolicy.optimalUtility
    refine (iSup_congr fun π => ?_).trans ciSup_const
    have hts : ∑' t, γ ^ t * M.reward (() : Unit) () = M.reward () () * (1 - γ)⁻¹ := by
      rw [tsum_mul_right, tsum_geometric_of_lt_one hγ0 hγ1, mul_comm]
    simp only [hts]
    simp

-- If the two optimal values differ by at most `ε` for the processes with one state and one
-- action, `f` moves by at most `ε` between points at distance at most `κ γ^n`.
private lemma osc_of_unit {f : ℝ → ℝ} {γ R B ε : ℝ} {n : ℕ} (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hR : 0 ≤ R) (hB : 0 ≤ B)
    (h : ∀ (M : MDP Unit Unit ℝ) (hM : M.Stochastic) (β c : ℝ), |M.reward () ()| ≤ R →
      |β| ≤ B → |HistoryPolicy.optimalTruncatedUtility M hM f γ n (fun _ => β) () c -
        HistoryPolicy.optimalUtility M hM f γ () c| ≤ ε) :
    ∀ x y, |x - y| ≤ (R / (1 - γ) + B) * γ ^ n → |f x - f y| ≤ ε := by
  intro x y hxy
  set κ := R / (1 - γ) + B with hκ
  have h1γ : 0 < 1 - γ := by linarith
  have hκn : 0 ≤ κ * γ ^ n :=
    mul_nonneg (add_nonneg (div_nonneg hR h1γ.le) hB) (pow_nonneg hγ0 n)
  set d := x - y
  set σ := d / (κ * γ ^ n)
  -- `σ κ γ^n = d` and `|σ| ≤ 1`
  have hσd : σ * (κ * γ ^ n) = d := by
    rcases eq_or_lt_of_le hκn with h0 | hpos
    · have hd : d = 0 := abs_nonpos_iff.mp (h0 ▸ hxy)
      simp [σ, hd]
    · exact div_mul_cancel₀ d hpos.ne'
  have hσ1 : |σ| ≤ 1 := by
    rcases eq_or_lt_of_le hκn with h0 | hpos
    · simp [σ, ← h0]
    · rw [abs_div, abs_of_pos hpos]
      exact (div_le_one hpos).2 hxy
  set ρ := σ * R
  set β := -(σ * B)
  set c := x - ρ * (1 - γ)⁻¹
  let M : MDP Unit Unit ℝ := ⟨fun _ _ => ρ, fun _ _ _ => 1⟩
  have hM : M.Stochastic := ⟨fun _ _ _ => zero_le_one, fun _ _ => by simp [M]⟩
  have hρ : |M.reward () ()| ≤ R := by
    change |σ * R| ≤ R
    rw [abs_mul, abs_of_nonneg hR]
    nlinarith [abs_nonneg σ]
  have hβ : |β| ≤ B := by
    rw [abs_neg, abs_mul, abs_of_nonneg hB]
    nlinarith [abs_nonneg σ]
  have key := h M hM β c hρ hβ
  obtain ⟨hN, hS⟩ := optimal_values_unit M hM f hγ0 hγ1 n β c
  rw [hN, hS] at key
  have hx : c + M.reward () () * (1 - γ)⁻¹ = x := by
    change x - ρ * (1 - γ)⁻¹ + ρ * (1 - γ)⁻¹ = x
    ring
  have hy : c + M.reward () () * ∑ t ∈ range n, γ ^ t + γ ^ n * β = y := by
    change x - ρ * (1 - γ)⁻¹ + ρ * ∑ t ∈ range n, γ ^ t + γ ^ n * β = y
    have hgeom : ∑ t ∈ range n, γ ^ t = (1 - γ ^ n) * (1 - γ)⁻¹ := by
      rw [geom_sum_eq hγ1.ne, ← neg_div_neg_eq, neg_sub, neg_sub, div_eq_mul_inv]
    rw [hgeom]
    have hd' : d = x - y := rfl
    have : σ * (R / (1 - γ) + B) * γ ^ n = x - y := by rw [← hd', ← hσd, hκ]; ring
    simp only [ρ, β]
    field_simp
    field_simp at this
    linarith
  rw [hx, hy, abs_sub_comm] at key
  exact key

-- The planning error bound for all processes gives the oscillation bound.
private lemma osc_of_planning_error_le {f : ℝ → ℝ} {γ R B ε : ℝ} {n : ℕ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hR : 0 ≤ R) (hB : 0 ≤ B) (h : PlanningErrorLE f γ R B n ε) :
    ∀ x y, |x - y| ≤ (R / (1 - γ) + B) * γ ^ n → |f x - f y| ≤ ε :=
  osc_of_unit hγ0 hγ1 hR hB fun M hM β c hρ hβ =>
    h Unit Unit M hM (fun _ => β) (fun s a => by cases s; cases a; exact hρ) (fun _ => hβ) () c

/-! ### The two theorems -/

/-- **The error of truncated planning for an expected utility is controlled exactly by the
oscillation of the utility.** Let $0 \le \gamma < 1$ (with $0^0 = 1$), $R, B \ge 0$,
$\kappa = R/(1-\gamma) + B$, let $f$ be a measurable real function, $n$ a number of steps and
$\varepsilon$ a real number. For a finite Markov decision process with rewards bounded by $R$, a
terminal value $b$ on the states bounded by $B$, a state $s$ and a real stock $c$, let $J_n(s, c)$
be the supremum over history-dependent randomized policies of the expectation of
$f\bigl(c + \sum_{t<n} \gamma^t r_t + \gamma^n b(S_n)\bigr)$, and $J(s, c)$ the supremum of the
expectation of $f\bigl(c + \sum_{t \ge 0} \gamma^t r_t\bigr)$; both start at $s$ with stock $c$, and
the terminal value $b$ plays the role of the approximation used for bootstrapping after $n$ steps.
The following are equivalent:

1. $|f(x) - f(y)| \le \varepsilon$ whenever $|x - y| \le \kappa \gamma^n$;
2. $|J_n(s, c) - J(s, c)| \le \varepsilon$ for every such process (with states and actions in any
   finite sets), terminal value, state and stock;
3. the same for the processes with one state and one action.

Source: derived here. Background: [B. Ávila Pires, M. Rowland, D. Borsa, Z. D. Guo, K. Khetarpal, A.
Barreto, D. Abel, R. Munos and W. Dabney, *Optimizing Return Distributions with Distributional
Dynamic Programming*, Journal of Machine Learning Research 26(185), 1–90,
2025][avilapires2025optimizing] (read: Section 9.1, p. 43), which asks what dynamic programming
needs in the infinite-horizon discounted case and conjectures that some form of uniform continuity
may be necessary. -/
theorem planning_error_le_tfae {f : ℝ → ℝ} (hf : Measurable f) {γ R B : ℝ} (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hR : 0 ≤ R) (hB : 0 ≤ B) (n : ℕ) (ε : ℝ) :
    List.TFAE [∀ x y, |x - y| ≤ (R / (1 - γ) + B) * γ ^ n → |f x - f y| ≤ ε,
      PlanningErrorLE f γ R B n ε,
      ∀ (M : MDP Unit Unit ℝ) (hM : M.Stochastic) (β c : ℝ), |M.reward () ()| ≤ R → |β| ≤ B →
        |HistoryPolicy.optimalTruncatedUtility M hM f γ n (fun _ => β) () c -
          HistoryPolicy.optimalUtility M hM f γ () c| ≤ ε] := by
  tfae_have 1 → 2 := planning_error_le_of_osc hf hγ0 hγ1 hR hB
  tfae_have 2 → 3 := fun h M hM β c hρ hβ =>
    h Unit Unit M hM (fun _ => β) (fun s a => by cases s; cases a; exact hρ) (fun _ => hβ) () c
  tfae_have 3 → 1 := osc_of_unit hγ0 hγ1 hR hB
  tfae_finish

-- A bound `|f x - f y| ≤ L |x - y|` for `|x - y| ≤ δ` holds for all `x` and `y`.
private lemma abs_sub_le_mul_of_local {f : ℝ → ℝ} {L δ : ℝ} (hδ : 0 < δ)
    (h : ∀ x y, |x - y| ≤ δ → |f x - f y| ≤ L * |x - y|) (x y : ℝ) :
    |f x - f y| ≤ L * |x - y| := by
  set N : ℕ := ⌈|x - y| / δ⌉₊ + 1
  have hN : (0 : ℝ) < N := by positivity
  set p : ℕ → ℝ := fun k => y + k * ((x - y) / N)
  have hstep : ∀ k, |p (k + 1) - p k| = |x - y| / N := fun k => by
    simp only [p]
    push_cast
    rw [show y + (k + 1) * ((x - y) / N) - (y + k * ((x - y) / N)) = (x - y) / N by ring,
      abs_div, abs_of_pos hN]
  have hsmall : |x - y| / N ≤ δ := by
    rw [div_le_iff₀ hN]
    have := Nat.le_ceil (|x - y| / δ)
    rw [div_le_iff₀ hδ] at this
    have h1 : (⌈|x - y| / δ⌉₊ : ℝ) ≤ N := by simp [N]
    nlinarith
  have hpN : p N = x := by simp only [p]; field_simp; ring
  have hp0 : p 0 = y := by simp [p]
  calc |f x - f y| = |∑ k ∈ range N, (f (p (k + 1)) - f (p k))| := by
        rw [sum_range_sub (fun k => f (p k)), hpN, hp0]
    _ ≤ ∑ k ∈ range N, |f (p (k + 1)) - f (p k)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k ∈ range N, L * (|x - y| / N) := sum_le_sum fun k _ => by
        rw [← hstep k]
        exact h _ _ (by rw [hstep k]; exact hsmall)
    _ = L * |x - y| := by
        rw [sum_const, card_range, nsmul_eq_mul]
        field_simp

/-- **Uniform convergence of truncated planning for an expected utility holds exactly for
uniformly continuous utilities, and the rate $\gamma^n$ exactly for Lipschitz utilities.** Let
$0 < \gamma < 1$ and $R, B \ge 0$ with $\kappa = R/(1-\gamma) + B > 0$, and let $f$ be a real
function. For a finite Markov decision process with rewards bounded by $R$, a terminal value $b$
on the states bounded by $B$, a state $s$ and a real stock $c$, let $J_n(s, c)$ be the supremum
over history-dependent randomized policies of the expectation of
$f\bigl(c + \sum_{t<n} \gamma^t r_t + \gamma^n b(S_n)\bigr)$, and $J(s, c)$ the supremum of the
expectation of $f\bigl(c + \sum_{t \ge 0} \gamma^t r_t\bigr)$. Say that the planning error at step
$n$ is at most $\varepsilon$ if $|J_n(s, c) - J(s, c)| \le \varepsilon$ for every such process (with
states and actions in any finite sets), terminal value, state and stock. Then:

1. $f$ is uniformly continuous if and only if for every $\varepsilon > 0$ the planning error at
   step $n$ is at most $\varepsilon$ for all large $n$;
2. $f$ is Lipschitz if and only if there is a constant $C$ such that the planning error at step
   $n$ is at most $C \gamma^n$ for every $n$.

Source: derived here, for expected utilities. Background: [B. Ávila Pires, M. Rowland, D. Borsa, Z.
D. Guo, K. Khetarpal, A. Barreto, D. Abel, R. Munos and W. Dabney, *Optimizing Return Distributions
with Distributional Dynamic Programming*, Journal of Machine Learning Research 26(185), 1–90,
2025][avilapires2025optimizing] (read: Section 9.1, p. 43; Theorem 6, pp. 11–12; Lemma 12, p. 14),
which conjectures that some form of uniform continuity may be necessary and that Lipschitz
continuity is needed for uniform bounds, and whose Theorem 6 bounds the loss of the $n$-th iterate
of distributional value iteration by $L\gamma^n$ times a Wasserstein distance, for an $L$-Lipschitz
objective that is indifferent to mixtures and to $\gamma$. -/
theorem planning_error_uniform_iff {f : ℝ → ℝ} {γ R B : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hR : 0 ≤ R) (hB : 0 ≤ B) (hκ : 0 < R / (1 - γ) + B) :
    (UniformContinuous f ↔ ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, PlanningErrorLE f γ R B n ε) ∧
      ((∃ L, LipschitzWith L f) ↔ ∃ C : ℝ, ∀ n, PlanningErrorLE f γ R B n (C * γ ^ n)) := by
  set κ := R / (1 - γ) + B with hκdef
  refine ⟨⟨fun hU ε hε => ?_, fun h => ?_⟩, ⟨fun ⟨L, hL⟩ => ?_, fun ⟨C, hC⟩ => ?_⟩⟩
  · obtain ⟨δ, hδ, hfδ⟩ := Metric.uniformContinuous_iff.1 hU ε hε
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (div_pos hδ hκ) hγ1
    refine ⟨N, fun n hn => planning_error_le_of_osc hU.continuous.measurable hγ0.le hγ1 hR hB
      fun x y hxy => ?_⟩
    have hle : κ * γ ^ n < δ := by
      have := pow_le_pow_of_le_one hγ0.le hγ1.le hn
      rw [lt_div_iff₀ hκ] at hN
      nlinarith
    exact (hfδ (by rw [Real.dist_eq]; linarith)).le
  · refine Metric.uniformContinuous_iff.2 fun ε hε => ?_
    obtain ⟨N, hN⟩ := h (ε / 2) (by positivity)
    have hosc := osc_of_planning_error_le hγ0.le hγ1 hR hB (hN N le_rfl)
    refine ⟨κ * γ ^ N, mul_pos hκ (pow_pos hγ0 N), fun x y hxy => ?_⟩
    rw [Real.dist_eq] at hxy ⊢
    linarith [hosc x y hxy.le]
  · refine ⟨L * κ, fun n => planning_error_le_of_osc hL.continuous.measurable hγ0.le hγ1 hR hB
      fun x y hxy => ?_⟩
    have h := hL.dist_le_mul x y
    rw [Real.dist_eq, Real.dist_eq] at h
    calc |f x - f y| ≤ L * |x - y| := h
      _ ≤ L * (κ * γ ^ n) := mul_le_mul_of_nonneg_left hxy L.2
      _ = L * κ * γ ^ n := by ring
  · have hosc : ∀ n, ∀ x y, |x - y| ≤ κ * γ ^ n → |f x - f y| ≤ C * γ ^ n := fun n =>
      osc_of_planning_error_le hγ0.le hγ1 hR hB (hC n)
    have hC0 : 0 ≤ C := by
      have := hosc 0 0 0 (by simp only [sub_self, abs_zero]; positivity)
      simpa using this
    set L' := C / (κ * γ)
    have hL'0 : 0 ≤ L' := div_nonneg hC0 (mul_pos hκ hγ0).le
    -- the local bound at scale `κ`
    have hloc : ∀ x y, |x - y| ≤ κ → |f x - f y| ≤ L' * |x - y| := by
      intro x y hxy
      rcases eq_or_lt_of_le (abs_nonneg (x - y)) with h0 | hpos
      · rw [← h0, sub_eq_zero.mp (abs_eq_zero.mp h0.symm)]
        simp
      have hex : ∃ m : ℕ, κ * γ ^ m < |x - y| := by
        obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one (div_pos hpos hκ) hγ1
        exact ⟨m, by rwa [lt_div_iff₀ hκ, mul_comm] at hm⟩
      classical
      set m := Nat.find hex
      have hm : κ * γ ^ m < |x - y| := Nat.find_spec hex
      have hm0 : m ≠ 0 := fun h0 => by
        rw [h0, pow_zero, mul_one] at hm
        linarith
      obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      have hk' : |x - y| ≤ κ * γ ^ k := by
        have := Nat.find_min hex (show k < m by omega)
        exact not_lt.mp this
      have h1 := hosc k x y hk'
      rw [hk, pow_succ] at hm
      calc |f x - f y| ≤ C * γ ^ k := h1
        _ = L' * (κ * γ ^ k * γ) := by
            simp only [L']
            field_simp
        _ ≤ L' * |x - y| := mul_le_mul_of_nonneg_left (by rw [mul_assoc]; exact hm.le) hL'0
    refine ⟨⟨L', hL'0⟩, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    exact abs_sub_le_mul_of_local hκ hloc x y

end Cslib.Algorithms.Lean.MarkovDecision
