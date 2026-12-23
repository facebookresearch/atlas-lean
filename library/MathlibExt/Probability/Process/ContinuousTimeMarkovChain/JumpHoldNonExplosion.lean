/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHold
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import MathlibExt.Probability.Distributions.ExponentialMoments

/-!
# Non-explosion of countable-state jump–hold chains from an invariant measure

Let `S` be countable with measurable singletons, let `P : S → PMF S` be a jump kernel and
`q : S → ℝ` positive holding rates, and run the countable-state jump–hold chain
`JumpHold` (`MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHold`, jump times
`T n = ∑_{k < n} E k / q (Y k)`). If `P` admits a **finite invariant measure** `μ`
(`∑_x μ x * P x y = μ y` for every `y`, `∑_x μ x ≠ ∞`), then from every initial state `x₀` with
`μ x₀ ≠ 0` the chain is almost surely non-explosive: `T n → ∞` almost surely
(`ae_tendsto_jumpTime_of_invariant`). No upper bound on `q` is needed.

As a consequence, we prove Theorem 2 of Anderson–Cappelletti–Koyama–Kurtz (2018) in two forms:

* `ae_tendsto_jumpTime_of_stationary_general`: if a probability distribution `π` solves the
  forward equation `∑_{y ≠ x} π(y) q(y, x) = π(x) q(x)` with `∑_x π(x) q(x) < ∞`, the jump–hold
  chain is non-explosive from every initial state in the support of `π` (without needing the
  column bound `sup_y q(y, x) < ∞`).
* `ae_tendsto_jumpTime_of_stationary`: the source's statement of Theorem 2 keeping the column bound
  of Condition 1 as `_hbdd`, proved directly from `ae_tendsto_jumpTime_of_stationary_general`.

## Proof outline

Define `discount q n x ω = ENNReal.ofReal (Real.exp (-jumpTime q x ω n))` and
`u_n(x) = E_x[e^{-T_n}]`. The first-step decomposition `JumpHold.jumpTime_succ_eq`,
`ctmc_map_first_infinitePi`, and the Laplace transform of `Exp(1)` give
`u_{n+1}(x) = (∑_y P x y u_n(y)) * q(x) / (q(x) + 1)` (`lintegral_discount_succ`). The monotone
limit `w = ⨅ n, u_n` satisfies `w = a · P w` with `a(x) = q(x) / (q(x) + 1) < 1`. Pairing with the
finite invariant measure `μ` yields `∑_y μ y * (P w) y * (1 - a y) = 0`, whence `w x₀ = 0` and
`T n → ∞` almost surely.

## References

* D. F. Anderson, D. Cappelletti, M. Koyama, T. G. Kurtz, *Non-explosivity of stochastically
  modeled reaction networks that are complex balanced*, Bull. Math. Biol. 80 (2018) 2561–2579,
  Condition 1, equations (3) and (13), and Theorem 2 (arXiv:1708.09356).
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §2.7 (explosion and the
  equation `w = (q / (q + 1)) P w`).
-/

@[expose] public section

open Finset MeasureTheory Filter Topology ProbabilityTheory
open scoped ENNReal NNReal

namespace MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHoldNonExplosion

open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion

section InvariantMeasure

variable {S : Type*}

/-- The discount `e^{-T_n}` of the jump–hold chain started at `x`, defined directly from
`JumpHold.jumpTime`. -/
noncomputable def discount (q : S → ℝ) (n : ℕ) (x : S) (ω : ℕ → (S → S) × ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-JumpHold.jumpTime q x ω n))

theorem discount_succ (q : S → ℝ) (n : ℕ) (x : S) (ω : ℕ → (S → S) × ℝ) :
    discount q (n + 1) x ω =
      ENNReal.ofReal (Real.exp (-((ω 0).2 / q x))) *
        discount q n ((ω 0).1 x) (ctmcShift 1 ω) := by
  simp only [discount, JumpHold.jumpTime_succ_eq, neg_add, Real.exp_add]
  exact ENNReal.ofReal_mul (Real.exp_pos _).le

variable [Countable S] [MeasurableSpace S] [MeasurableSingletonClass S] {P : S → PMF S}
  {q : S → ℝ}

private theorem measurable_ctmcJumpChain_local (x : S) :
    ∀ k : ℕ, Measurable fun ω : ℕ → (S → S) × ℝ => ctmcJumpChain x ω k
  | 0 => measurable_const
  | k + 1 => by
    have ih := measurable_ctmcJumpChain_local x k
    have hev : Measurable fun p : S × (S → S) => p.2 p.1 :=
      measurable_from_prod_countable_right fun s => measurable_pi_apply s
    exact hev.comp (ih.prodMk (measurable_pi_apply k).fst)

/-- For countable `S` with measurable singletons, `discount q n x` is measurable. -/
theorem measurable_discount (n : ℕ) (x : S) : Measurable fun ω => discount q n x ω := by
  unfold discount JumpHold.jumpTime JumpHold.holdingTime
  refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.neg ?_))
  refine Finset.measurable_sum _ fun k _ => ?_
  exact ((measurable_pi_apply k).snd).div
    ((measurable_of_countable q).comp (measurable_ctmcJumpChain_local x k))

private theorem lintegral_exp_neg_mul_expMeasure_one_local {a : ℝ} (ha : 0 ≤ a) :
    ∫⁻ e, ENNReal.ofReal (Real.exp (-(a * e))) ∂expMeasure 1 = ENNReal.ofReal (1 / (1 + a)) := by
  have hneg : -(1 + a) < 0 := by linarith
  have hfun : (fun x : ℝ => 1 * Real.exp (-(1 * x)) * Real.exp (-(a * x))) =
      fun x => Real.exp (-(1 + a) * x) := by
    funext x; rw [one_mul, one_mul, ← Real.exp_add]; ring_nf
  have hint : Integrable (fun e : ℝ => Real.exp (-(a * e))) (expMeasure 1) := by
    rw [integrable_expMeasure_iff one_pos, hfun]
    exact integrableOn_exp_mul_Ioi hneg 0
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun e => (Real.exp_pos _).le),
    integral_expMeasure_eq_setIntegral one_pos, hfun, integral_exp_mul_Ioi hneg]
  congr 1
  simp only [mul_zero, Real.exp_zero]
  field_simp

omit [Countable S] [MeasurableSingletonClass S] in
private theorem ae_clock_nonneg_local (P : S → PMF S) :
    ∀ᵐ ω ∂JumpHold.inputMeasure P, ∀ k, 0 ≤ (ω k).2 := by
  rw [ae_all_iff]
  intro k
  have hprob : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  have hsnd : (JumpHold.stepMeasure P).map Prod.snd = expMeasure 1 := by
    rw [JumpHold.stepMeasure, Measure.map_snd_prod, measure_univ, one_smul]
  have hclk : (JumpHold.inputMeasure P).map (fun ω : ℕ → (S → S) × ℝ => (ω k).2) = expMeasure 1 :=
    ctmc_map_clock_infinitePi (JumpHold.stepMeasure P) hsnd k
  have h0 : expMeasure 1 (Set.Iio 0) = 0 := by
    rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
    refine (setLIntegral_congr_fun measurableSet_Iio fun x hx => gammaPDF_of_neg hx).trans ?_
    simp
  have hm : Measurable fun ω : ℕ → (S → S) × ℝ => (ω k).2 := (measurable_pi_apply k).snd
  have : (JumpHold.inputMeasure P) ((fun ω : ℕ → (S → S) × ℝ => (ω k).2) ⁻¹' Set.Iio 0) = 0 := by
    rw [← Measure.map_apply hm measurableSet_Iio, hclk, h0]
  rw [ae_iff]
  have hset : {ω : ℕ → (S → S) × ℝ | ¬ 0 ≤ (ω k).2} = (fun ω => (ω k).2) ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset, this]

/-- **First-step recursion of the Laplace functional.** For positive rates `q` (`∀ x, 0 < q x`),
countable `S` with measurable singletons, and every `n : ℕ` and `x : S`,
`u_{n+1}(x) = (∑_y P x y u_n(y)) · q(x) / (q(x) + 1)`, where `u_n(x) = E_x[e^{-T_n}]`. -/
theorem lintegral_discount_succ (hq : ∀ x, 0 < q x) (n : ℕ) (x : S) :
    ∫⁻ ω, discount q (n + 1) x ω ∂JumpHold.inputMeasure P =
      (∫⁻ y, (∫⁻ ω, discount q n y ω ∂JumpHold.inputMeasure P) ∂(P x).toMeasure) *
        ENNReal.ofReal (q x / (q x + 1)) := by
  classical
  have := isProbabilityMeasure_expMeasure (r := 1) one_pos
  set U : S → ℝ≥0∞ := fun y => ∫⁻ ω, discount q n y ω ∂JumpHold.inputMeasure P with hU
  set g : ℝ → ℝ≥0∞ := fun e => ENNReal.ofReal (Real.exp (-(e / q x))) with hg_def
  set F : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) → ℝ≥0∞ :=
    fun p => g p.1.2 * discount q n (p.1.1 x) p.2 with hF_def
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp
    ((measurable_id.div_const _).neg))
  have hFm : Measurable F := by
    have hD : Measurable fun p : S × (ℕ → (S → S) × ℝ) => discount q n p.1 p.2 :=
      measurable_from_prod_countable_right fun y => measurable_discount n y
    have h0 : Measurable fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) => g p.1.2 :=
      hgm.comp (measurable_snd.comp measurable_fst)
    have h1 : Measurable fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) => p.1.1 x :=
      (measurable_pi_apply x).comp (measurable_fst.comp measurable_fst)
    have h2 : Measurable fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) =>
        discount q n (p.1.1 x) p.2 :=
      hD.comp (f := fun p : ((S → S) × ℝ) × (ℕ → (S → S) × ℝ) => (p.1.1 x, p.2))
        (h1.prodMk measurable_snd)
    exact h0.mul h2
  have hmap : Measurable fun ω : ℕ → (S → S) × ℝ => (ω 0, ctmcShift 1 ω) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j => measurable_pi_apply (1 + j))
  have hfirst : (JumpHold.inputMeasure P).map (fun ω => (ω 0, ctmcShift 1 ω)) =
      (JumpHold.stepMeasure P).prod (JumpHold.inputMeasure P) :=
    ctmc_map_first_infinitePi (JumpHold.stepMeasure P)
  have heq : ∫⁻ ω, discount q (n + 1) x ω ∂JumpHold.inputMeasure P =
      ∫⁻ p, F p ∂(JumpHold.stepMeasure P).prod (JumpHold.inputMeasure P) := by
    rw [← hfirst, lintegral_map hFm hmap]
    exact lintegral_congr fun ω => discount_succ q n x ω
  rw [heq, lintegral_prod _ hFm.aemeasurable]
  have hstep : ∀ a : (S → S) × ℝ,
      ∫⁻ ω', F (a, ω') ∂JumpHold.inputMeasure P = U (a.1 x) * g a.2 := by
    intro a
    simp only [F, U]
    rw [lintegral_const_mul _ (measurable_discount n _), mul_comm]
  calc ∫⁻ a, ∫⁻ ω', F (a, ω') ∂JumpHold.inputMeasure P ∂JumpHold.stepMeasure P
      = ∫⁻ a, U (a.1 x) * g a.2 ∂JumpHold.stepMeasure P := lintegral_congr hstep
    _ = (∫⁻ f, U (f x) ∂Measure.infinitePi fun y => (P y).toMeasure) *
          ∫⁻ e, g e ∂expMeasure 1 :=
        lintegral_prod_mul (f := fun f : S → S => U (f x))
          ((measurable_of_countable U).comp
            (measurable_pi_apply x : Measurable fun f : S → S => f x)).aemeasurable
          hgm.aemeasurable
    _ = (∫⁻ y, U y ∂(P x).toMeasure) * ENNReal.ofReal (q x / (q x + 1)) := by
        congr 1
        · rw [← Measure.infinitePi_map_eval (fun y => (P y).toMeasure) x,
            lintegral_map (measurable_of_countable U) (measurable_pi_apply x)]
        · have hqx := hq x
          have h := lintegral_exp_neg_mul_expMeasure_one_local (div_nonneg zero_le_one hqx.le)
          have hg' : g = fun e => ENNReal.ofReal (Real.exp (-(1 / q x * e))) := by
            funext e; simp only [g]; ring_nf
          rw [hg', h]
          congr 1
          field_simp

/-- **Non-explosion from a finite invariant measure of the jump chain.** Let `S` be countable
with measurable singletons, `q > 0`, and let `μ` be an invariant measure of the jump kernel `P`
(`∑_x μ x P x y = μ y` for every `y`) of finite total mass. Then from every `x₀` with
`μ x₀ ≠ 0`, almost surely the jump times of the jump–hold chain tend to `∞`. -/
theorem ae_tendsto_jumpTime_of_invariant (hq : ∀ x, 0 < q x) {μ : S → ℝ≥0∞}
    (hμ : ∀ y, ∑' x, μ x * P x y = μ y) (hfin : ∑' x, μ x ≠ ∞) {x₀ : S} (hx₀ : μ x₀ ≠ 0) :
    ∀ᵐ ω ∂JumpHold.inputMeasure P, Tendsto (JumpHold.jumpTime q x₀ ω) atTop atTop := by
  classical
  set U : ℕ → S → ℝ≥0∞ := fun n y => ∫⁻ ω, discount q n y ω ∂JumpHold.inputMeasure P with hU
  set a : S → ℝ≥0∞ := fun x => ENNReal.ofReal (q x / (q x + 1)) with ha
  have hmono : ∀ y ω, (∀ k, 0 ≤ (ω k).2) → Monotone (JumpHold.jumpTime q y ω) := by
    intro y ω hω
    refine monotone_nat_of_le_succ fun n => ?_
    rw [JumpHold.jumpTime, JumpHold.jumpTime, sum_range_succ]
    have : 0 ≤ JumpHold.holdingTime q y ω n := div_nonneg (hω n) (hq _).le
    linarith
  have hmono_ae : ∀ y, ∀ᵐ ω ∂JumpHold.inputMeasure P,
      ∀ n, discount q (n + 1) y ω ≤ discount q n y ω := by
    intro y
    filter_upwards [ae_clock_nonneg_local P] with ω hω n
    rw [discount, discount]
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (neg_le_neg (hmono y ω hω n.le_succ)))
  have hle_one : ∀ n y, U n y ≤ 1 := by
    intro n y
    calc U n y ≤ ∫⁻ _, 1 ∂JumpHold.inputMeasure P := by
          refine lintegral_mono_ae ?_
          filter_upwards [ae_clock_nonneg_local P] with ω hω
          rw [discount]
          refine ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 ?_)
          linarith [JumpHold.jumpTime_nonneg hq hω y n]
      _ = 1 := by simp
  have hU_anti : Antitone U := by
    refine antitone_nat_of_succ_le fun n y => ?_
    exact lintegral_mono_ae ((hmono_ae y).mono fun ω h => h n)
  set w : S → ℝ≥0∞ := fun y => ⨅ n, U n y with hw
  have hw_int : ∀ y, ∫⁻ ω, ⨅ n, discount q n y ω ∂JumpHold.inputMeasure P = w y := fun y =>
    lintegral_iInf_ae (fun n => measurable_discount n y)
      (fun n => (hmono_ae y).mono fun ω h => h n) ((hle_one 0 y).trans_lt ENNReal.one_lt_top).ne
  have hw_le : ∀ y, w y ≤ 1 := fun y => (iInf_le _ 0).trans (hle_one 0 y)
  set Pw : S → ℝ≥0∞ := fun y => ∫⁻ z, w z ∂(P y).toMeasure with hPw
  have hPw_tsum : ∀ y, Pw y = ∑' z, w z * P y z := by
    intro y
    simp only [Pw]
    rw [lintegral_countable']
    congr 1 with z
    rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton z)]
  have hw_eq : ∀ y, w y = Pw y * a y := by
    intro y
    have h1 : w y = ⨅ n, U (n + 1) y :=
      le_antisymm (le_iInf fun n => iInf_le _ (n + 1))
        (le_iInf fun n => iInf_le_of_le n (hU_anti n.le_succ y))
    have hrec : ∀ n, U (n + 1) y = (∫⁻ z, U n z ∂(P y).toMeasure) * a y := fun n =>
      lintegral_discount_succ hq n y
    have ha0 : a y ≠ 0 := by
      simp only [a, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      have := hq y
      positivity
    rw [h1, funext hrec, ← ENNReal.iInf_mul_of_ne ha0 ENNReal.ofReal_ne_top]
    congr 1
    simp only [Pw, w]
    rw [lintegral_iInf (fun n => measurable_of_countable _) hU_anti]
    exact ((lintegral_mono fun z => hle_one 0 z).trans_lt (by simp)).ne
  have ha_le : ∀ y, a y ≤ 1 := fun y => by
    simp only [a]
    refine ENNReal.ofReal_le_one.2 ?_
    have := hq y
    rw [div_le_one (by linarith)]
    linarith
  have ha_lt : a x₀ < 1 := by
    simp only [a]
    rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos]
    have := hq x₀
    rw [div_lt_one (by linarith)]
    linarith
  have hinv : ∑' y, μ y * Pw y = ∑' z, μ z * w z := by
    simp_rw [hPw_tsum, ← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    congr 1 with z
    rw [← hμ z, ← ENNReal.tsum_mul_right]
    congr 1 with y
    ring
  have hsplit : ∑' y, μ y * Pw y = ∑' y, μ y * Pw y * a y + ∑' y, μ y * Pw y * (1 - a y) := by
    rw [← tsum_add]
    congr 1 with y
    rw [mul_assoc, mul_assoc, ← mul_add, ← mul_add (Pw y), add_tsub_cancel_of_le (ha_le y), mul_one]
  have hX : ∑' y, μ y * Pw y * a y = ∑' z, μ z * w z := by
    congr 1 with y
    rw [hw_eq y, mul_assoc]
  have hfin' : ∑' z, μ z * w z ≠ ∞ :=
    ne_top_of_le_ne_top hfin (tsum_le_tsum fun z => mul_le_of_le_one_right' (hw_le z))
  have hY : ∑' y, μ y * Pw y * (1 - a y) = 0 := by
    rw [hinv, hX] at hsplit
    have h2 : ∑' z, μ z * w z + ∑' y, μ y * Pw y * (1 - a y) = ∑' z, μ z * w z + 0 := by
      rw [add_zero]; exact hsplit.symm
    exact (ENNReal.add_right_inj hfin').1 h2
  have hPw0 : Pw x₀ = 0 := by
    have h := tsum_eq_zero_iff.1 hY x₀
    rcases mul_eq_zero.1 h with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact absurd h hx₀
      · exact h
    · exact absurd (tsub_eq_zero_iff_le.1 h) (not_le.2 ha_lt)
  have hw0 : w x₀ = 0 := by rw [hw_eq, hPw0, zero_mul]
  have hae : ∀ᵐ ω ∂JumpHold.inputMeasure P, ⨅ n, discount q n x₀ ω = 0 := by
    rw [← hw_int, lintegral_eq_zero_iff (Measurable.iInf fun n => measurable_discount n x₀)]
      at hw0
    exact hw0
  filter_upwards [hae, ae_clock_nonneg_local P] with ω hω hE
  refine tendsto_atTop_atTop_of_monotone (hmono x₀ ω hE) fun b => ?_
  have : ⨅ n, discount q n x₀ ω < ENNReal.ofReal (Real.exp (-b)) := by
    rw [hω, ENNReal.ofReal_pos]
    exact Real.exp_pos _
  obtain ⟨n, hn⟩ := iInf_lt_iff.1 this
  rw [discount, ENNReal.ofReal_lt_ofReal_iff (Real.exp_pos _), Real.exp_lt_exp] at hn
  exact ⟨n, by linarith⟩

end InvariantMeasure

section StationaryRates

variable {σ : Type*} [DecidableEq σ]

/-- The total jump rate `q(x) = ∑_{y ≠ x} q(x, y)`. -/
noncomputable def totalRate (q : σ → σ → ℝ) (x : σ) : ℝ :=
  ∑' y, if y = x then 0 else q x y

/-- The holding rate: the total rate, or `1` when the total rate is `0`. When the off-diagonal row
`y ↦ q x y` is nonnegative and summable, a zero total means that `x` is absorbing, and the `1` is
a fictitious self-loop. In general a zero total need not mean that: a row that is not summable has
total `0`, and real entries such as `1` and `-1` cancel. -/
noncomputable def holdRate (q : σ → σ → ℝ) (x : σ) : ℝ :=
  if totalRate q x = 0 then 1 else totalRate q x

/-- The jump quotients of the rates: `q(x, y)/q(x)` for `y ≠ x`, and staying put (`1` at `y = x`,
`0` elsewhere) when the total rate `q(x)` is `0`. When the off-diagonal row `y ↦ q x y` is
nonnegative and summable, they are the transition probabilities of the jump chain. In general they
are raw quotients: for a row with off-diagonal entries `2` and `-1` the total is `1` and one
quotient is `-1`. -/
noncomputable def jumpProb (q : σ → σ → ℝ) (x y : σ) : ℝ :=
  if totalRate q x = 0 then (if y = x then 1 else 0)
  else (if y = x then 0 else q x y / totalRate q x)

/-- **A stationary weight with integrable rates prevents explosion (without column bound).**
Let `σ` be countable with measurable singletons and let `q : σ → σ → ℝ` satisfy `0 ≤ q x y` and
summable off-diagonal rows `y ↦ if y = x then 0 else q x y`. Let `π` be a probability distribution
(`0 ≤ π x`, `∑ π = 1`) solving the forward equation `∑_{y ≠ x} π y * q y x = π x * totalRate q x`
for every `x`, with `x ↦ π x * totalRate q x` summable. Let `P` be the jump kernel with
`(P x y).toReal = jumpProb q x y`, and run the jump–hold chain `JumpHold` with kernel `P` and
holding rate `holdRate q`. Then from every `x₀` with `π x₀ ≠ 0`, almost surely the jump times tend
to infinity.

This is the general form of Theorem 2 of Anderson–Cappelletti–Koyama–Kurtz (2018) without the
column bound `sup_y q(y, x) < ∞`. -/
theorem ae_tendsto_jumpTime_of_stationary_general [Countable σ] [MeasurableSpace σ]
    [MeasurableSingletonClass σ] {q : σ → σ → ℝ} (hq : ∀ x y, 0 ≤ q x y)
    (hsum : ∀ x, Summable fun y => if y = x then 0 else q x y)
    {π : σ → ℝ} (hπ : ∀ x, 0 ≤ π x) (hπ1 : HasSum π 1)
    (hfwd : ∀ x, HasSum (fun y => if y = x then 0 else π y * q y x) (π x * totalRate q x))
    (h13 : Summable fun x => π x * totalRate q x)
    {P : σ → PMF σ} (hP : ∀ x y, (P x y).toReal = jumpProb q x y)
    {x₀ : σ} (hx₀ : π x₀ ≠ 0) :
    ∀ᵐ ω ∂JumpHold.inputMeasure P, Tendsto (JumpHold.jumpTime (holdRate q) x₀ ω) atTop atTop := by
  have hrow : ∀ x z, 0 ≤ if z = x then 0 else q x z := fun x z => by
    split_ifs
    exacts [le_rfl, hq x z]
  have hT0 : ∀ x, 0 ≤ totalRate q x := fun x => tsum_nonneg (hrow x)
  have hhold : ∀ x, 0 < holdRate q x := fun x => by
    unfold holdRate
    split_ifs with h
    · exact one_pos
    · exact lt_of_le_of_ne (hT0 x) (Ne.symm h)
  have hrow0 : ∀ x, totalRate q x = 0 → ∀ y, y ≠ x → q x y = 0 := by
    intro x h y hy
    have hle := (hsum x).le_tsum y fun z _ => hrow x z
    simp only [hy, ite_false] at hle
    exact le_antisymm (hle.trans_eq h) (hq x y)
  have hHas : ∀ y, HasSum (fun x => π x * holdRate q x * jumpProb q x y) (π y * holdRate q y) := by
    intro y
    have h1 := hfwd y
    have h2 : HasSum (fun x => if x = y ∧ totalRate q x = 0 then π x else 0)
        (if totalRate q y = 0 then π y else 0) := by
      convert hasSum_ite_eq y (if totalRate q y = 0 then π y else 0) using 1
      funext x
      by_cases hxy : x = y
      · subst hxy; simp
      · simp [hxy]
    convert h1.add h2 using 1
    · funext x
      simp only [holdRate, jumpProb]
      by_cases hT : totalRate q x = 0
      · by_cases hxy : x = y
        · subst hxy; simp [hT]
        · simp [hT, hxy, Ne.symm hxy, hrow0 x hT y (Ne.symm hxy)]
      · by_cases hxy : x = y
        · subst hxy; simp [hT]
        · simp only [hT, ite_false, hxy, Ne.symm hxy, false_and, add_zero]
          field_simp
    · unfold holdRate
      split_ifs with h <;> simp [h]
  have hf0 : ∀ y x, 0 ≤ π x * holdRate q x * jumpProb q x y := fun y x => by
    rw [← hP]
    exact mul_nonneg (mul_nonneg (hπ x) (hhold x).le) ENNReal.toReal_nonneg
  have hinv : ∀ y, ∑' x, ENNReal.ofReal (π x * holdRate q x) * P x y =
      ENNReal.ofReal (π y * holdRate q y) := by
    intro y
    have hPx : ∀ x, P x y = ENNReal.ofReal (jumpProb q x y) := fun x => by
      rw [← hP, ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
    simp_rw [hPx, ← ENNReal.ofReal_mul (mul_nonneg (hπ _) (hhold _).le)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (hf0 y) (hHas y).summable, (hHas y).tsum_eq]
  have hsumμ : Summable fun x => π x * holdRate q x := by
    refine Summable.of_nonneg_of_le (fun x => mul_nonneg (hπ x) (hhold x).le) (fun x => ?_)
      (h13.add hπ1.summable)
    unfold holdRate
    split_ifs with h
    · simp [h]
    · have := mul_nonneg (hπ x) (hT0 x)
      linarith [hπ x]
  have hfin : ∑' x, ENNReal.ofReal (π x * holdRate q x) ≠ ⊤ := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => mul_nonneg (hπ x) (hhold x).le) hsumμ]
    exact ENNReal.ofReal_ne_top
  have hμ0 : ENNReal.ofReal (π x₀ * holdRate q x₀) ≠ 0 :=
    (ENNReal.ofReal_pos.2 (mul_pos (lt_of_le_of_ne (hπ x₀) (Ne.symm hx₀)) (hhold x₀))).ne'
  exact ae_tendsto_jumpTime_of_invariant hhold hinv hfin hμ0

/-- **A stationary weight with integrable rates prevents explosion** (Anderson–Cappelletti–
Koyama–Kurtz 2018, Theorem 2). Let `σ` be countable with measurable singletons and let the rates
`q` satisfy Condition 1: `q x y ≥ 0`; for every `x` the off-diagonal rates `y ↦ q x y` are
summable; and for every `x`, `y ↦ q y x` is bounded above (`_hbdd`, the third clause of the
source's Condition 1; the proof via `ae_tendsto_jumpTime_of_stationary_general` does not use it).
Let `π` be a probability distribution (`π x ≥ 0`, `∑ π = 1`) that is a constant solution of the
forward equation: for every `x`, the family `y ↦ π y q y x` (`y ≠ x`) is summable with sum
`π x q(x)`; and assume `x ↦ π x q(x)` is summable. Let `P` be the jump kernel of the rates
(`P x y = q(x, y)/q(x)` for `y ≠ x`, and `P x x = 1` at an absorbing state, `jumpProb q`), and run
the jump–hold chain `JumpHold` with this kernel and holding rate `holdRate q` (the total rate
`q(x)`, padded to `1` at an absorbing state by a fictitious self-loop, so that the jump times count
jump–hold clock epochs, which diverge almost surely even from an absorbing state). Then from every
initial state `x₀` in the support of `π` (`π x₀ ≠ 0`) the chain is non-explosive: almost surely its
jump times tend to infinity.

Source: D. F. Anderson, D. Cappelletti, M. Koyama, T. G. Kurtz, "Non-explosivity of
stochastically modeled reaction networks that are complex balanced", Bull. Math. Biol. 80 (2018)
2561–2579, Theorem 2. -/
theorem ae_tendsto_jumpTime_of_stationary [Countable σ] [MeasurableSpace σ]
    [MeasurableSingletonClass σ] {q : σ → σ → ℝ} (hq : ∀ x y, 0 ≤ q x y)
    (hsum : ∀ x, Summable fun y => if y = x then 0 else q x y)
    (_hbdd : ∀ x, BddAbove (Set.range fun y => q y x))
    {π : σ → ℝ} (hπ : ∀ x, 0 ≤ π x) (hπ1 : HasSum π 1)
    (hfwd : ∀ x, HasSum (fun y => if y = x then 0 else π y * q y x) (π x * totalRate q x))
    (h13 : Summable fun x => π x * totalRate q x)
    {P : σ → PMF σ} (hP : ∀ x y, (P x y).toReal = jumpProb q x y)
    {x₀ : σ} (hx₀ : π x₀ ≠ 0) :
    ∀ᵐ ω ∂JumpHold.inputMeasure P, Tendsto (JumpHold.jumpTime (holdRate q) x₀ ω) atTop atTop :=
  ae_tendsto_jumpTime_of_stationary_general hq hsum hπ hπ1 hfwd h13 hP hx₀

end StationaryRates

end MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHoldNonExplosion
