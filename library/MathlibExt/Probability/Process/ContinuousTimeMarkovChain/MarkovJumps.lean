/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Data.Matrix.Basis
import all MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Group.LIntegral
import MathlibExt.Probability.Distributions.CompetingExponentialClocks
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpChainLaw
import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHold

/-!
# Markov jump counts and Markov rewards

Let $Q$ be a rate matrix on a finite type and let $X$ be the chain with generator $Q$ started at a
state $i$, built from i.i.d. steps in
`MathlibExt.Probability.Process.ContinuousTimeMarkovChain.Path` (`ctmcPath` under
`ctmcInputMeasure`), with jump chain $Y$ and jump times $T$ (`ctmcJumpChain`, `ctmcJumpTime`).
For states $a \ne b$, the *Markov jump count* $N_{ab}(t)$ is the number of indices $n \ge 0$ with
$Y_n = a$, $Y_{n+1} = b$ and $T_{n+1} \le t$: the number of jumps of the jump chain from $a$ to
$b$ by time $t$. The *Markov reward* $R_a(t) = \int_0^t \mathbf 1[X_s = a]\,ds$ is the time that
$X$ spends in $a$. With $P(s) = e^{sQ}$, their expectations jointly with the end state $X_t = j$
are

$$\mathbb E\big[N_{ab}(t)\,\mathbf 1[X_t = j]\big] = q_{ab} \int_0^t P_{ia}(s)\, P_{bj}(t-s)\, ds,
\qquad \mathbb E\big[R_a(t)\,\mathbf 1[X_t = j]\big] = \int_0^t P_{ia}(s)\, P_{aj}(t-s)\, ds.$$

## Main definitions

* `ctmcJumpCount`: the jump count $N_{ab}(t)$, valued in $[0, \infty]$.
* `ctmcOccupationTime`: the reward $R_a(t)$.

## Main results

* `IsRateMatrix.expectation_ctmcJumpCount_ctmcOccupationTime`: the two formulas, for all
  $a \ne b$ and for all $a$ respectively, their versions conditional on $X_t = j$ when
  $P_{ij}(t) > 0$ (the right-hand sides divided by $P_{ij}(t)$), and the jump formula as the
  $(i, j)$ entry of $q_{ab} \int_0^t e^{sQ} E_{ab}\, e^{(t-s)Q}\, ds$.

## Implementation notes

* The expectations are taken under `ctmcInputMeasure` for the chain started at $i$, which is the
  conditioning on $X_0 = i$. The jump count takes values in $[0, \infty]$, so its expectation is
  a lower Lebesgue integral; the reward lies in $[0, t]$ and its expectation is a Bochner
  integral. The expectations given $X_t = j$ are taken under `ProbabilityTheory.cond`.
* For $a \ne b$, $N_{ab}(t)$ is almost surely the number of jumps of the path $X$ from $a$ to $b$
  during $[0, t]$. Almost surely every exponential clock of the steps is positive, so every
  holding time at a state with a positive exit rate is positive. Such a state never jumps to
  itself, a state with exit rate $0$ holds forever, and almost surely the jump times tend to
  infinity (`ae_tendsto_ctmcJumpTime`). On a null event the two counts can differ, for example
  when a clock is not positive. This almost-sure identity is not proved here.
* The reward formula follows from Fubini's theorem in $(s, \omega)$ and the two-time law of the
  chain (`ctmcInputMeasure_real_ctmcPath_fdd`).
* For the jump formula, a first-step decomposition (`ctmc_map_first`, `ctmcPath_eq_ite`) writes the
  expected number of $a \to b$ jumps that are the $(n+1)$-st jump of the chain, jointly with
  $X_t = j$, as the $n$-th iterate of a renewal operator (one holding time and one jump) applied
  to the term of the first jump, and the probability that the chain is at $a$ between its $n$-th
  and $(n+1)$-st jumps at time $s$ as the $n$-th iterate applied to the probability of holding $a$
  beyond $s$. The term of the first jump is $q_{ab}$ times the convolution of the latter with
  $P_{bj}$ (`integral_expMeasure_renewal`), the renewal operator commutes with this convolution,
  and the occupation probabilities sum to $P_{ia}(s)$ by non-explosion (`ae_tendsto_ctmcJumpTime`)
  and Kolmogorov's identity (`ctmcInputMeasure_real_ctmcPath_eq`). The proof uses no Markov
  property at fixed times. It uses the private holding time `firstHold` of `Path` and two private
  lemmas of that module through `import all`.

## References

* V. N. Minin and M. A. Suchard, "Fast, accurate and simulation-free stochastic mapping",
  *Philosophical Transactions of the Royal Society B* 363 (2008), 3985–3995, §1 and §2,
  equations (1.3), (1.4), (2.2), (2.3) and (2.11).
* V. N. Minin and M. A. Suchard, "Counting labeled transitions in continuous-time Markov models of
  evolution", *Journal of Mathematical Biology* 56 (2008), 391–412 (not read).
* M. A. Suchard, P. Lemey, G. Baele, D. L. Ayres, A. J. Drummond and A. Rambaut, "Bayesian
  phylogenetic and phylodynamic data integration using BEAST 1.10", *Virus Evolution* 4 (2018),
  vey016, Section 2.
-/

@[expose] public section

open Finset MeasureTheory Filter Topology
open scoped ENNReal NNReal
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold (ctmcJumpChain_succ_eq)

namespace ProbabilityTheory

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
  {Q : Matrix ι ι ℝ}

/-- **Time spent in a state.** For a matrix $Q$, states $i$ and $a$, a time $t \ge 0$ and a step
sequence $\omega$, let $X$ be the path of the chain started at $i$ driven by $\omega$
(`ctmcPath`). The time that $X$ spends in $a$ during $[0, t]$ is

$$R_a(t) = \int_0^t \mathbf 1[X_s = a]\, ds,$$

an integral over real $s \in [0, t]$.

Source: introduced here, for the Markov reward $R_w(t)$ of V. N. Minin and M. A. Suchard,
*Philosophical Transactions of the Royal Society B* 363 (2008), 3985–3995, §1, equation (1.4),
with the reward vector $w$ of the state $a$ ($w_a = 1$ and $w_k = 0$ for $k \ne a$). -/
noncomputable def ctmcOccupationTime (Q : Matrix ι ι ℝ) (i a : ι) (t : ℝ≥0)
    (ω : ℕ → (ι → ι) × ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, if ctmcPath Q i ω s.toNNReal = a then 1 else 0

/-- **Number of jumps from one state to another.** For a matrix $Q$, states $i$, $a$ and $b$, a
time $t \ge 0$ and a step sequence $\omega$, let $Y$ be the jump chain (`ctmcJumpChain`) and $T$
the jump times, in $[0, \infty]$ (`ctmcJumpTime`), of the chain started at $i$ driven by
$\omega$, with $T_0 = 0$. The count is the number, in $[0, \infty]$, of indices $n \ge 0$ with
$Y_n = a$, $Y_{n+1} = b$ and $T_{n+1} \le t$. It is $\infty$ when infinitely many indices
qualify.

Source: introduced here, for the number $N_L(t)$ of labelled transitions of V. N. Minin and
M. A. Suchard, *Philosophical Transactions of the Royal Society B* 363 (2008), 3985–3995, §1,
equation (1.3), with the single label $L = \{(a, b)\}$; the source counts the transitions of the
path during $[0, t)$. -/
noncomputable def ctmcJumpCount (Q : Matrix ι ι ℝ) (i a b : ι) (t : ℝ≥0)
    (ω : ℕ → (ι → ι) × ℝ) : ℝ≥0∞ :=
  ∑' n, if ctmcJumpChain i ω n = a ∧ ctmcJumpChain i ω (n + 1) = b ∧
    ctmcJumpTime Q i ω (n + 1) ≤ t then 1 else 0

namespace IsRateMatrix

/-! ### The occupation time -/

private theorem measureReal_ctmcPath_two (hQ : IsRateMatrix Q) (i a j : ι) {s t : ℝ≥0}
    (hst : s ≤ t) :
    (ctmcInputMeasure hQ).real {ω | ctmcPath Q i ω s = a ∧ ctmcPath Q i ω t = j} =
      ctmcTransition Q s i a * ctmcTransition Q (t - s : ℝ≥0) a j := by
  have h := hQ.ctmcInputMeasure_real_ctmcPath_fdd i (n := 2) ![s, t - s] ![a, j]
  have hset : {ω | ∀ k : Fin 2, ctmcPath Q i ω (∑ l ∈ Iic k, (![s, t - s] : Fin 2 → ℝ≥0) l) =
      (![a, j] : Fin 2 → ι) k} = {ω | ctmcPath Q i ω s = a ∧ ctmcPath Q i ω t = j} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Fin.forall_fin_two]
    have h0 : ∑ l ∈ Iic (0 : Fin 2), (![s, t - s] : Fin 2 → ℝ≥0) l = s := by
      rw [show Iic (0 : Fin 2) = {0} by decide]; simp
    have h1 : ∑ l ∈ Iic (1 : Fin 2), (![s, t - s] : Fin 2 → ℝ≥0) l = t := by
      rw [show Iic (1 : Fin 2) = {0, 1} by decide, sum_pair (by decide)]
      simp [add_tsub_cancel_of_le hst]
    rw [h0, h1]
    simp
  rw [hset] at h
  rw [h, Fin.prod_univ_two]
  simp

omit [Fintype ι] in
private theorem measurable_occ_uncurry [Finite ι] (i a : ι) :
    Measurable fun p : ℝ × (ℕ → (ι → ι) × ℝ) =>
      (if ctmcPath Q i p.2 p.1.toNNReal = a then (1 : ℝ) else 0) := by
  have hm : Measurable fun p : ℝ × (ℕ → (ι → ι) × ℝ) => ctmcPath Q i p.2 p.1.toNNReal :=
    (measurable_ctmcPath_uncurry (Q := Q) i).comp
      ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)
  exact Measurable.ite (hm (measurableSet_singleton a)) measurable_const measurable_const

private theorem integral_ctmcOccupationTime_mul (hQ : IsRateMatrix Q) (i a j : ι) (t : ℝ≥0) :
    ∫ ω, ctmcOccupationTime Q i a t ω * (if ctmcPath Q i ω t = j then 1 else 0)
        ∂ctmcInputMeasure hQ =
      ∫ s in (0 : ℝ)..t, ctmcTransition Q s i a * ctmcTransition Q (t - s) a j := by
  set μ := ctmcInputMeasure hQ
  have ht : (0 : ℝ) ≤ t := t.2
  set F : ℝ × (ℕ → (ι → ι) × ℝ) → ℝ := fun p =>
    (if ctmcPath Q i p.2 p.1.toNNReal = a then (1 : ℝ) else 0) *
      (if ctmcPath Q i p.2 t = j then 1 else 0) with hF
  have hFm : Measurable F := (measurable_occ_uncurry i a).mul
    (Measurable.ite ((measurable_ctmcPath (Q := Q) i t).comp measurable_snd
      (measurableSet_singleton j)) measurable_const measurable_const)
  have hFb : ∀ p, ‖F p‖ ≤ 1 := by
    intro p; simp only [hF]; split_ifs <;> simp
  have hint : Integrable (Function.uncurry fun (ω : ℕ → (ι → ι) × ℝ) (s : ℝ) => F (s, ω))
      (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) t))) := by
    refine Integrable.of_bound ?_ 1 (Eventually.of_forall fun p => hFb (p.2, p.1))
    exact (hFm.comp (measurable_snd.prodMk measurable_fst)).aestronglyMeasurable
  have h1 : ∀ ω, ctmcOccupationTime Q i a t ω * (if ctmcPath Q i ω t = j then 1 else 0) =
      ∫ s in Set.Ioc (0 : ℝ) t, F (s, ω) := by
    intro ω
    rw [ctmcOccupationTime, intervalIntegral.integral_of_le ht, ← integral_mul_const]
  simp_rw [h1]
  rw [integral_integral_swap hint, intervalIntegral.integral_of_le ht]
  refine setIntegral_congr_fun measurableSet_Ioc fun s hs => ?_
  have hs0 : 0 ≤ s := hs.1.le
  have hst : s.toNNReal ≤ t := by
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hs0]; exact hs.2
  have hFi : ∀ ω, F (s, ω) = Set.indicator
      {ω | ctmcPath Q i ω s.toNNReal = a ∧ ctmcPath Q i ω t = j} (fun _ => (1 : ℝ)) ω := by
    intro ω
    simp only [hF, Set.indicator, Set.mem_ofPred_eq]
    split_ifs <;> simp_all
  simp only [hFi]
  have hmeas : MeasurableSet {ω | ctmcPath Q i ω s.toNNReal = a ∧ ctmcPath Q i ω t = j} :=
    ((measurable_ctmcPath (Q := Q) i _) (measurableSet_singleton a)).inter
      ((measurable_ctmcPath (Q := Q) i _) (measurableSet_singleton j))
  rw [integral_indicator_const _ hmeas, smul_eq_mul, mul_one,
    hQ.measureReal_ctmcPath_two i a j hst]
  congr 2
  · exact Real.coe_toNNReal _ hs0
  · rw [NNReal.coe_sub hst, Real.coe_toNNReal _ hs0]


/-! ### First-step decomposition of the jump events -/

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private theorem ctmcJumpTime_one' (i : ι) (ω : ℕ → (ι → ι) × ℝ) :
    ctmcJumpTime Q i ω 1 = firstHold Q i (ω 0) := by
  simp only [ctmcJumpTime, Finset.sum_range_one]
  rfl

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private theorem ctmcJumpTime_succ' (i : ι) (ω : ℕ → (ι → ι) × ℝ) (n : ℕ) :
    ctmcJumpTime Q i ω (n + 1) =
      firstHold Q i (ω 0) + ctmcJumpTime Q ((ω 0).1 i) (ctmcShift 1 ω) n := by
  rw [show n + 1 = 1 + n by omega, ctmcJumpTime_add, ctmcJumpTime_one']
  rfl

omit [DiscreteMeasurableSpace ι] in
private theorem lintegral_first_step (hQ : IsRateMatrix Q)
    {G : (ι → ι) × ℝ → (ℕ → (ι → ι) × ℝ) → ℝ≥0∞} (hG : Measurable (Function.uncurry G)) :
    ∫⁻ ω, G (ω 0) (ctmcShift 1 ω) ∂ctmcInputMeasure hQ =
      ∫⁻ x, ∫⁻ ω', G x ω' ∂ctmcInputMeasure hQ ∂ctmcStepMeasure hQ := by
  have hm : Measurable fun ω : ℕ → (ι → ι) × ℝ => (ω 0, ctmcShift 1 ω) :=
    (measurable_pi_apply 0).prodMk (Measurable.of_eval fun j => measurable_pi_apply (1 + j))
  calc ∫⁻ ω, G (ω 0) (ctmcShift 1 ω) ∂ctmcInputMeasure hQ
      = ∫⁻ p, Function.uncurry G p ∂(ctmcInputMeasure hQ).map
          (fun ω : ℕ → (ι → ι) × ℝ => (ω 0, ctmcShift 1 ω)) := (lintegral_map hG hm).symm
    _ = ∫⁻ p, Function.uncurry G p ∂(ctmcStepMeasure hQ).prod (ctmcInputMeasure hQ) := by
        rw [ctmc_map_first hQ]
    _ = _ := lintegral_prod _ hG.aemeasurable

/- `s₀ = h + (s₀ - h)` in `ℝ≥0∞` for a finite `h ≤ ofReal s₀`. -/
private theorem ofReal_eq_add_ofReal_sub {h : ℝ≥0∞} {s : ℝ} (hh : h ≤ ENNReal.ofReal s) :
    ENNReal.ofReal s = h + ENNReal.ofReal (s - h.toReal) := by
  have hfin : h ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
  rcases le_or_gt 0 s with hs | hs
  · have hhs : h.toReal ≤ s := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
      rwa [ENNReal.toReal_ofReal hs] at this
    calc ENNReal.ofReal s = ENNReal.ofReal (h.toReal + (s - h.toReal)) := by ring_nf
      _ = ENNReal.ofReal h.toReal + ENNReal.ofReal (s - h.toReal) :=
          ENNReal.ofReal_add ENNReal.toReal_nonneg (sub_nonneg.2 hhs)
      _ = h + ENNReal.ofReal (s - h.toReal) := by rw [ENNReal.ofReal_toReal hfin]
  · have h0 : h = 0 := by
      rw [ENNReal.ofReal_of_nonpos hs.le] at hh
      exact nonpos_iff_eq_zero.mp hh
    subst h0
    simp

/- Membership in `{T ≤ s}` and `{s < T'}` after splitting off a first holding time `h`. -/
private theorem add_le_ofReal_iff {h y : ℝ≥0∞} {s : ℝ} :
    h + y ≤ ENNReal.ofReal s ↔ h ≤ ENNReal.ofReal s ∧ y ≤ ENNReal.ofReal (s - h.toReal) := by
  constructor
  · intro hle
    have hh : h ≤ ENNReal.ofReal s := le_trans le_self_add hle
    refine ⟨hh, ?_⟩
    have hfin : h ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
    rw [ofReal_eq_add_ofReal_sub hh] at hle
    exact (ENNReal.add_le_add_iff_left hfin).1 hle
  · rintro ⟨hh, hy⟩
    rw [ofReal_eq_add_ofReal_sub hh]
    exact add_le_add le_rfl hy

private theorem ofReal_lt_add_iff {h y : ℝ≥0∞} {s : ℝ} (hh : h ≤ ENNReal.ofReal s) :
    ENNReal.ofReal s < h + y ↔ ENNReal.ofReal (s - h.toReal) < y := by
  have hfin : h ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
  rw [ofReal_eq_add_ofReal_sub hh]
  exact ENNReal.add_lt_add_iff_left hfin

/- The jump chain at step `n`, as a function of the start state and the steps, is measurable. -/
omit [Fintype ι] [DecidableEq ι] in
private theorem measurable_ctmcJumpChain_uncurry [Finite ι] (n : ℕ) :
    Measurable fun p : ι × (ℕ → (ι → ι) × ℝ) => ctmcJumpChain p.1 p.2 n :=
  measurable_from_prod_countable_right fun k => measurable_ctmcJumpChain k n

omit [Fintype ι] [DecidableEq ι] in
private theorem measurable_ctmcJumpTime_uncurry [Finite ι] (n : ℕ) :
    Measurable fun p : ι × (ℕ → (ι → ι) × ℝ) => ctmcJumpTime Q p.1 p.2 n :=
  measurable_from_prod_countable_right fun k => measurable_ctmcJumpTime k n

omit [Fintype ι] [DecidableEq ι] in
private theorem measurable_ctmcPath_uncurry₂ [Finite ι] :
    Measurable fun p : ι × ℝ × (ℕ → (ι → ι) × ℝ) => ctmcPath Q p.1 p.2.2 p.2.1.toNNReal := by
  refine measurable_from_prod_countable_right fun k => ?_
  exact (measurable_ctmcPath_uncurry (Q := Q) k).comp
    ((measurable_real_toNNReal.comp measurable_fst).prodMk measurable_snd)

variable (Q) in
/- The event that the chain from `i` is at `a` after its `n`-th jump and holds it at time `s`. -/
private def occSet (a i : ι) (s : ℝ) (n : ℕ) : Set (ℕ → (ι → ι) × ℝ) :=
  {ω | ctmcJumpChain i ω n = a ∧ ctmcJumpTime Q i ω n ≤ ENNReal.ofReal s ∧
    ENNReal.ofReal s < ctmcJumpTime Q i ω (n + 1)}

variable (Q) in
/- The event that the `(n+1)`-st jump of the chain from `i` goes from `a` to `b` by time `t`
and that the chain is at `j` at time `t`. -/
private def jumpSet (a b j i : ι) (t : ℝ) (n : ℕ) : Set (ℕ → (ι → ι) × ℝ) :=
  {ω | ctmcJumpChain i ω n = a ∧ ctmcJumpChain i ω (n + 1) = b ∧
    ctmcJumpTime Q i ω (n + 1) ≤ ENNReal.ofReal t ∧ ctmcPath Q i ω t.toNNReal = j}

omit [Fintype ι] [DecidableEq ι] in
private theorem measurableSet_occSet_uncurry [Finite ι] (a : ι) (n : ℕ) :
    MeasurableSet {p : ι × ℝ × (ℕ → (ι → ι) × ℝ) | p.2.2 ∈ occSet Q a p.1 p.2.1 n} := by
  have hY : Measurable fun p : ι × ℝ × (ℕ → (ι → ι) × ℝ) => ctmcJumpChain p.1 p.2.2 n :=
    (measurable_ctmcJumpChain_uncurry n).comp (measurable_fst.prodMk measurable_snd.snd)
  have hT : ∀ m, Measurable fun p : ι × ℝ × (ℕ → (ι → ι) × ℝ) => ctmcJumpTime Q p.1 p.2.2 m :=
    fun m => (measurable_ctmcJumpTime_uncurry m).comp (measurable_fst.prodMk measurable_snd.snd)
  have hs : Measurable fun p : ι × ℝ × (ℕ → (ι → ι) × ℝ) => ENNReal.ofReal p.2.1 :=
    ENNReal.measurable_ofReal.comp measurable_snd.fst
  exact (hY (measurableSet_singleton a)).inter
    ((measurableSet_le (hT n) hs).inter (measurableSet_lt hs (hT (n + 1))))

omit [Fintype ι] [DecidableEq ι] in
private theorem measurableSet_jumpSet_uncurry [Finite ι] (a b j : ι) (n : ℕ) :
    MeasurableSet {p : ι × ℝ × (ℕ → (ι → ι) × ℝ) | p.2.2 ∈ jumpSet Q a b j p.1 p.2.1 n} := by
  have hY : ∀ m, Measurable fun p : ι × ℝ × (ℕ → (ι → ι) × ℝ) => ctmcJumpChain p.1 p.2.2 m :=
    fun m => (measurable_ctmcJumpChain_uncurry m).comp (measurable_fst.prodMk measurable_snd.snd)
  have hT : ∀ m, Measurable fun p : ι × ℝ × (ℕ → (ι → ι) × ℝ) => ctmcJumpTime Q p.1 p.2.2 m :=
    fun m => (measurable_ctmcJumpTime_uncurry m).comp (measurable_fst.prodMk measurable_snd.snd)
  have hs : Measurable fun p : ι × ℝ × (ℕ → (ι → ι) × ℝ) => ENNReal.ofReal p.2.1 :=
    ENNReal.measurable_ofReal.comp measurable_snd.fst
  exact ((hY n (measurableSet_singleton a)).inter ((hY (n + 1) (measurableSet_singleton b)).inter
    ((measurableSet_le (hT (n + 1)) hs).inter
      ((measurable_ctmcPath_uncurry₂ (Q := Q)) (measurableSet_singleton j)))))

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private theorem mem_occSet_succ_iff (a i : ι) (s : ℝ) (n : ℕ) (ω : ℕ → (ι → ι) × ℝ) :
    ω ∈ occSet Q a i s (n + 1) ↔ firstHold Q i (ω 0) ≤ ENNReal.ofReal s ∧
      ctmcShift 1 ω ∈ occSet Q a ((ω 0).1 i) (s - (firstHold Q i (ω 0)).toReal) n := by
  simp only [occSet, Set.mem_ofPred_eq]
  rw [ctmcJumpChain_succ_eq, ctmcJumpTime_succ', ctmcJumpTime_succ' i ω (n + 1), add_le_ofReal_iff]
  constructor
  · rintro ⟨hY, ⟨hh, hT⟩, hlt⟩
    exact ⟨hh, hY, hT, (ofReal_lt_add_iff hh).1 hlt⟩
  · rintro ⟨hh, hY, hT, hlt⟩
    exact ⟨hY, ⟨hh, hT⟩, (ofReal_lt_add_iff hh).2 hlt⟩

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private theorem ctmcPath_of_firstHold_le (i : ι) (ω : ℕ → (ι → ι) × ℝ) {t : ℝ}
    (hh : firstHold Q i (ω 0) ≤ ENNReal.ofReal t) :
    ctmcPath Q i ω t.toNNReal =
      ctmcPath Q ((ω 0).1 i) (ctmcShift 1 ω) (t - (firstHold Q i (ω 0)).toReal).toNNReal := by
  have hfin : firstHold Q i (ω 0) ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hh
  have hH : ctmcHoldingTime Q i ω 0 = firstHold Q i (ω 0) := by
    rw [← ctmcJumpTime_one']; simp [ctmcJumpTime]
  rw [ctmcPath_eq_ite, ite_eq_right (by rw [hH, not_lt]; exact hh)]
  congr 1
  rw [hH]
  rcases le_or_gt 0 t with ht | ht
  · have hle : (firstHold Q i (ω 0)).toReal ≤ t := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hh
      rwa [ENNReal.toReal_ofReal ht] at this
    apply NNReal.eq
    rw [NNReal.coe_sub, Real.coe_toNNReal _ ht, Real.coe_toNNReal _ (sub_nonneg.2 hle),
      ENNReal.coe_toNNReal_eq_toReal]
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ ht, ENNReal.coe_toNNReal_eq_toReal]
    exact hle
  · have h0 : firstHold Q i (ω 0) = 0 := by
      rw [ENNReal.ofReal_of_nonpos ht.le] at hh
      exact nonpos_iff_eq_zero.mp hh
    rw [h0]
    simp [Real.toNNReal_of_nonpos ht.le]

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private theorem mem_jumpSet_succ_iff (a b j i : ι) (t : ℝ) (n : ℕ) (ω : ℕ → (ι → ι) × ℝ) :
    ω ∈ jumpSet Q a b j i t (n + 1) ↔ firstHold Q i (ω 0) ≤ ENNReal.ofReal t ∧
      ctmcShift 1 ω ∈ jumpSet Q a b j ((ω 0).1 i) (t - (firstHold Q i (ω 0)).toReal) n := by
  simp only [jumpSet, Set.mem_ofPred_eq]
  rw [ctmcJumpChain_succ_eq, ctmcJumpChain_succ_eq i ω (n + 1), ctmcJumpTime_succ' i ω (n + 1),
    add_le_ofReal_iff]
  constructor
  · rintro ⟨hY, hY', ⟨hh, hT⟩, hX⟩
    exact ⟨hh, hY, hY', hT, by rwa [ctmcPath_of_firstHold_le i ω hh] at hX⟩
  · rintro ⟨hh, hY, hY', hT, hX⟩
    exact ⟨hY, hY', ⟨hh, hT⟩, by rwa [ctmcPath_of_firstHold_le i ω hh]⟩

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private theorem mem_jumpSet_zero_iff (a b j i : ι) (t : ℝ) (ω : ℕ → (ι → ι) × ℝ) :
    ω ∈ jumpSet Q a b j i t 0 ↔ (i = a ∧ (ω 0).1 i = b ∧ firstHold Q i (ω 0) ≤ ENNReal.ofReal t) ∧
      ctmcPath Q ((ω 0).1 i) (ctmcShift 1 ω) (t - (firstHold Q i (ω 0)).toReal).toNNReal = j := by
  simp only [jumpSet, Set.mem_ofPred_eq, zero_add, ctmcJumpTime_one']
  constructor
  · rintro ⟨hY, hY', hh, hX⟩
    exact ⟨⟨hY, hY', hh⟩, by rwa [ctmcPath_of_firstHold_le i ω hh] at hX⟩
  · rintro ⟨⟨hY, hY', hh⟩, hX⟩
    exact ⟨hY, hY', hh, by rwa [ctmcPath_of_firstHold_le i ω hh]⟩

/- First-step decomposition of the measure of an event that splits off the first step. -/
omit [DiscreteMeasurableSpace ι] in
private theorem measure_eq_lintegral_first_step (hQ : IsRateMatrix Q) {S : Set (ℕ → (ι → ι) × ℝ)}
    {c : (ι → ι) × ℝ → Prop} [DecidablePred c] {T : (ι → ι) × ℝ → Set (ℕ → (ι → ι) × ℝ)}
    (hS : ∀ ω, ω ∈ S ↔ c (ω 0) ∧ ctmcShift 1 ω ∈ T (ω 0))
    (hmeas : MeasurableSet {p : ((ι → ι) × ℝ) × (ℕ → (ι → ι) × ℝ) | c p.1 ∧ p.2 ∈ T p.1}) :
    ctmcInputMeasure hQ S =
      ∫⁻ x, (if c x then ctmcInputMeasure hQ (T x) else 0) ∂ctmcStepMeasure hQ := by
  set E := {p : ((ι → ι) × ℝ) × (ℕ → (ι → ι) × ℝ) | c p.1 ∧ p.2 ∈ T p.1}
  have hSE : ∀ ω, S.indicator (1 : (ℕ → (ι → ι) × ℝ) → ℝ≥0∞) ω =
      E.indicator 1 (ω 0, ctmcShift 1 ω) := by
    intro ω
    by_cases h : ω ∈ S
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem (show (ω 0, ctmcShift 1 ω) ∈ E from
        (hS ω).1 h)]
      rfl
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (show (ω 0, ctmcShift 1 ω) ∉ E from
        fun hE => h ((hS ω).2 hE))]
  have hSm : MeasurableSet S := by
    have : S = (fun ω : ℕ → (ι → ι) × ℝ => (ω 0, ctmcShift 1 ω)) ⁻¹' E := by
      ext ω; exact hS ω
    rw [this]
    exact ((measurable_pi_apply 0).prodMk
      (Measurable.of_eval fun j => measurable_pi_apply (1 + j))) hmeas
  rw [← lintegral_indicator_one hSm]
  simp_rw [hSE]
  rw [lintegral_first_step hQ (G := fun x ω' => E.indicator 1 (x, ω'))
    (measurable_one.indicator hmeas)]
  refine lintegral_congr fun x => ?_
  by_cases hc : c x
  · have hTx : MeasurableSet (T x) := by
      have : MeasurableSet (Prod.mk x ⁻¹' E) := measurable_prodMk_left hmeas
      convert this using 1
      ext ω'
      simp [E, hc]
    rw [ite_eq_left hc, ← lintegral_indicator_one hTx]
    refine lintegral_congr fun ω' => ?_
    by_cases hω : ω' ∈ T x
    · rw [Set.indicator_of_mem hω, Set.indicator_of_mem (show (x, ω') ∈ E from ⟨hc, hω⟩)]
      rfl
    · rw [Set.indicator_of_notMem hω, Set.indicator_of_notMem (show (x, ω') ∉ E from
        fun h => hω h.2)]
  · rw [ite_eq_right hc]
    have : ∀ ω', E.indicator (1 : ((ι → ι) × ℝ) × (ℕ → (ι → ι) × ℝ) → ℝ≥0∞) (x, ω') = 0 :=
      fun ω' => Set.indicator_of_notMem (fun (h : (x, ω') ∈ E) => hc h.1) _
    simp only [this, lintegral_zero]

/- The renewal operator: one holding time and one jump of the chain. -/
private noncomputable def Kop (hQ : IsRateMatrix Q) (g : ι → ℝ → ℝ≥0∞) (i : ι) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (if firstHold Q i x ≤ ENNReal.ofReal t then g (x.1 i) (t - (firstHold Q i x).toReal) else 0)
    ∂ctmcStepMeasure hQ

/- The probability of holding `a` beyond time `s` from the start. -/
private noncomputable def Dfun (hQ : IsRateMatrix Q) (a i : ι) (s : ℝ) : ℝ≥0∞ :=
  if i = a then ctmcStepMeasure hQ {x | ENNReal.ofReal s < firstHold Q a x} else 0

/- The source term: the first jump goes from `a` to `b` by time `t`, then the chain moves to
`j` in the remaining time. -/
private noncomputable def hsrc (hQ : IsRateMatrix Q) (a b j i : ι) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ x, (if i = a ∧ x.1 i = b ∧ firstHold Q i x ≤ ENNReal.ofReal t then
    ENNReal.ofReal (ctmcTransition Q (t - (firstHold Q i x).toReal) b j) else 0) ∂ctmcStepMeasure hQ

omit [Fintype ι] [DecidableEq ι] [DiscreteMeasurableSpace ι] in
private theorem measurable_eval_fst (i : ι) :
    Measurable fun p : ((ι → ι) × ℝ) × (ℕ → (ι → ι) × ℝ) => p.1.1 i :=
  (measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)

omit [Fintype ι] [DecidableEq ι] [DiscreteMeasurableSpace ι] in
private theorem measurable_firstHold_fst (i : ι) :
    Measurable fun p : ((ι → ι) × ℝ) × (ℕ → (ι → ι) × ℝ) => firstHold Q i p.1 :=
  (measurable_firstHold i).comp measurable_fst

private theorem measure_occSet_succ (hQ : IsRateMatrix Q) (a i : ι) (s : ℝ) (n : ℕ) :
    ctmcInputMeasure hQ (occSet Q a i s (n + 1)) =
      Kop hQ (fun k u => ctmcInputMeasure hQ (occSet Q a k u n)) i s := by
  rw [measure_eq_lintegral_first_step hQ (c := fun x => firstHold Q i x ≤ ENNReal.ofReal s)
    (T := fun x => occSet Q a (x.1 i) (s - (firstHold Q i x).toReal) n)
    (fun ω => mem_occSet_succ_iff a i s n ω)]
  · rfl
  · have hmap : Measurable fun p : ((ι → ι) × ℝ) × (ℕ → (ι → ι) × ℝ) =>
        (p.1.1 i, s - (firstHold Q i p.1).toReal, p.2) :=
      (measurable_eval_fst i).prodMk
        ((measurable_const.sub (ENNReal.measurable_toReal.comp (measurable_firstHold_fst i))).prodMk
          measurable_snd)
    rw [Set.ofPred_and]
    exact (measurableSet_le (measurable_firstHold_fst i) measurable_const).inter
      (hmap (measurableSet_occSet_uncurry a n))

private theorem measure_jumpSet_succ (hQ : IsRateMatrix Q) (a b j i : ι) (t : ℝ) (n : ℕ) :
    ctmcInputMeasure hQ (jumpSet Q a b j i t (n + 1)) =
      Kop hQ (fun k u => ctmcInputMeasure hQ (jumpSet Q a b j k u n)) i t := by
  rw [measure_eq_lintegral_first_step hQ (c := fun x => firstHold Q i x ≤ ENNReal.ofReal t)
    (T := fun x => jumpSet Q a b j (x.1 i) (t - (firstHold Q i x).toReal) n)
    (fun ω => mem_jumpSet_succ_iff a b j i t n ω)]
  · rfl
  · have hmap : Measurable fun p : ((ι → ι) × ℝ) × (ℕ → (ι → ι) × ℝ) =>
        (p.1.1 i, t - (firstHold Q i p.1).toReal, p.2) :=
      (measurable_eval_fst i).prodMk
        ((measurable_const.sub (ENNReal.measurable_toReal.comp (measurable_firstHold_fst i))).prodMk
          measurable_snd)
    rw [Set.ofPred_and]
    exact (measurableSet_le (measurable_firstHold_fst i) measurable_const).inter
      (hmap (measurableSet_jumpSet_uncurry a b j n))

omit [DiscreteMeasurableSpace ι] in
private theorem measure_occSet_zero (hQ : IsRateMatrix Q) (a i : ι) (s : ℝ) :
    ctmcInputMeasure hQ (occSet Q a i s 0) = Dfun hQ a i s := by
  classical
  rw [measure_eq_lintegral_first_step hQ (c := fun x => i = a ∧ ENNReal.ofReal s < firstHold Q i x)
    (T := fun _ => Set.univ)]
  · simp only [measure_univ]
    have hm : MeasurableSet {x : (ι → ι) × ℝ | i = a ∧ ENNReal.ofReal s < firstHold Q i x} :=
      (MeasurableSet.const (i = a)).inter
        (measurableSet_lt measurable_const (measurable_firstHold i))
    have hfun : (fun x : (ι → ι) × ℝ =>
        if i = a ∧ ENNReal.ofReal s < firstHold Q i x then (1 : ℝ≥0∞) else 0) =
        {x | i = a ∧ ENNReal.ofReal s < firstHold Q i x}.indicator 1 := by
      funext x; simp [Set.indicator]
    rw [hfun, lintegral_indicator_one hm, Dfun]
    by_cases hia : i = a
    · subst hia; simp
    · simp [hia]
  · intro ω
    have h0 : ctmcJumpTime Q i ω 0 = 0 := by simp [ctmcJumpTime]
    simp only [occSet, Set.mem_ofPred_eq, ctmcJumpChain, h0, zero_add, ctmcJumpTime_one',
      zero_le, true_and, Set.mem_univ, and_true]
  · have : {p : ((ι → ι) × ℝ) × (ℕ → (ι → ι) × ℝ) |
        (i = a ∧ ENNReal.ofReal s < firstHold Q i p.1) ∧ p.2 ∈ (Set.univ : Set (ℕ → (ι → ι) × ℝ))} =
        {p | i = a} ∩ {p | ENNReal.ofReal s < firstHold Q i p.1} := by
      ext p; simp
    rw [this]
    exact (MeasurableSet.const (i = a)).inter
      (measurableSet_lt measurable_const (measurable_firstHold_fst i))

private theorem measure_ctmcPath_eq (hQ : IsRateMatrix Q) (k j : ι) (u : ℝ≥0) :
    ctmcInputMeasure hQ {ω | ctmcPath Q k ω u = j} = ENNReal.ofReal (ctmcTransition Q u k j) := by
  rw [← hQ.ctmcInputMeasure_real_ctmcPath_eq k j u, measureReal_def,
    ENNReal.ofReal_toReal (measure_ne_top _ _)]

private theorem measure_jumpSet_zero (hQ : IsRateMatrix Q) (a b j i : ι) {t : ℝ} (ht : 0 ≤ t) :
    ctmcInputMeasure hQ (jumpSet Q a b j i t 0) = hsrc hQ a b j i t := by
  classical
  rw [measure_eq_lintegral_first_step hQ
    (c := fun x => i = a ∧ x.1 i = b ∧ firstHold Q i x ≤ ENNReal.ofReal t)
    (T := fun x => {ω' | ctmcPath Q (x.1 i) ω' (t - (firstHold Q i x).toReal).toNNReal = j})
    (fun ω => mem_jumpSet_zero_iff a b j i t ω)]
  · refine lintegral_congr fun x => ?_
    split_ifs with hc
    · rw [measure_ctmcPath_eq, hc.2.1]
      have hle : (firstHold Q i x).toReal ≤ t := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hc.2.2
        rwa [ENNReal.toReal_ofReal ht] at this
      rw [Real.coe_toNNReal _ (sub_nonneg.2 hle)]
    · rfl
  · have hmap : Measurable fun p : ((ι → ι) × ℝ) × (ℕ → (ι → ι) × ℝ) =>
        (p.1.1 i, t - (firstHold Q i p.1).toReal, p.2) :=
      (measurable_eval_fst i).prodMk
        ((measurable_const.sub (ENNReal.measurable_toReal.comp (measurable_firstHold_fst i))).prodMk
          measurable_snd)
    have hP := hmap ((measurable_ctmcPath_uncurry₂ (Q := Q)) (measurableSet_singleton j))
    have : {p : ((ι → ι) × ℝ) × (ℕ → (ι → ι) × ℝ) |
        (i = a ∧ p.1.1 i = b ∧ firstHold Q i p.1 ≤ ENNReal.ofReal t) ∧
          p.2 ∈ {ω' | ctmcPath Q (p.1.1 i) ω' (t - (firstHold Q i p.1).toReal).toNNReal = j}} =
        ({p | i = a} ∩ ({p | p.1.1 i = b} ∩ {p | firstHold Q i p.1 ≤ ENNReal.ofReal t})) ∩
          ((fun p : ((ι → ι) × ℝ) × (ℕ → (ι → ι) × ℝ) =>
            (p.1.1 i, t - (firstHold Q i p.1).toReal, p.2)) ⁻¹'
            ((fun q : ι × ℝ × (ℕ → (ι → ι) × ℝ) => ctmcPath Q q.1 q.2.2 q.2.1.toNNReal) ⁻¹'
              {j})) := by
      ext p; simp
    rw [this]
    exact ((MeasurableSet.const (i = a)).inter (((measurable_eval_fst i)
      (measurableSet_singleton b)).inter
        (measurableSet_le (measurable_firstHold_fst i) measurable_const))).inter hP

/-! ### The renewal operator and convolutions in time -/

/- Convolution in time against a real kernel `φ`, on `(0, t]`. -/
private noncomputable def conv (φ : ℝ → ℝ) (g : ι → ℝ → ℝ≥0∞) (i : ι) (t : ℝ) : ℝ≥0∞ :=
  ∫⁻ s in Set.Ioc 0 t, g i s * ENNReal.ofReal (φ (t - s))

omit [Fintype ι] [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private theorem lintegral_shift_aux {G : ℝ → ℝ≥0∞} {φ : ℝ → ℝ} {t : ℝ} (σ : ℝ≥0∞) :
    ∫⁻ s in Set.Ioc 0 t, (if σ ≤ ENNReal.ofReal s then G (s - σ.toReal) else 0) *
        ENNReal.ofReal (φ (t - s)) =
      if σ ≤ ENNReal.ofReal t then
        ∫⁻ u in Set.Ioc 0 (t - σ.toReal), G u * ENNReal.ofReal (φ (t - σ.toReal - u))
      else 0 := by
  by_cases hσ : σ ≤ ENNReal.ofReal t
  · rw [ite_eq_left hσ]
    have hfin : σ ≠ ∞ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hσ
    set c := σ.toReal with hc
    have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
    have hσc : σ = ENNReal.ofReal c := (ENNReal.ofReal_toReal hfin).symm
    rw [← lintegral_indicator measurableSet_Ioc, ← lintegral_indicator measurableSet_Ioc,
      ← lintegral_add_right_eq_self _ c]
    refine lintegral_congr_ae ?_
    have hne : ∀ᵐ u ∂(volume : Measure ℝ), u ≠ 0 := by
      rw [ae_iff]; simp
    filter_upwards [hne] with u hu
    simp only [Set.indicator, Set.mem_Ioc]
    rcases lt_or_gt_of_ne hu with hneg | hpos
    · have h1 : ¬ (0 < u ∧ u ≤ t - c) := fun h => absurd h.1 (not_lt.2 hneg.le)
      rw [ite_eq_right h1]
      split_ifs with h2 h3
      · exfalso
        rw [hσc, ENNReal.ofReal_le_ofReal_iff (by linarith [h2.1])] at h3
        linarith
      · simp
      · rfl
    · have h1 : (0 < u + c ∧ u + c ≤ t) ↔ (0 < u ∧ u ≤ t - c) :=
        ⟨fun h => ⟨hpos, by linarith [h.2]⟩, fun h => ⟨by linarith, by linarith [h.2]⟩⟩
      have h3 : σ ≤ ENNReal.ofReal (u + c) := by
        rw [hσc]; exact ENNReal.ofReal_le_ofReal (by linarith)
      by_cases h2 : 0 < u ∧ u ≤ t - c
      · rw [ite_eq_left (h1.2 h2), ite_eq_left h2, ite_eq_left h3]
        congr 2
        · ring
        · ring_nf
      · rw [ite_eq_right (fun h => h2 (h1.1 h)), ite_eq_right h2]
  · rw [ite_eq_right hσ]
    have hz : ∀ s ∈ Set.Ioc (0 : ℝ) t, (if σ ≤ ENNReal.ofReal s then G (s - σ.toReal) else 0) *
        ENNReal.ofReal (φ (t - s)) = 0 := by
      intro s hs
      have : ¬ σ ≤ ENNReal.ofReal s := fun h => hσ (h.trans (ENNReal.ofReal_le_ofReal hs.2))
      simp [this]
    rw [setLIntegral_congr_fun measurableSet_Ioc hz, lintegral_zero]

private theorem Kop_conv (hQ : IsRateMatrix Q) {φ : ℝ → ℝ} (hφ : Measurable φ) {g : ι → ℝ → ℝ≥0∞}
    (hg : ∀ k, Measurable (g k)) (i : ι) (t : ℝ) :
    Kop hQ (conv φ g) i t = conv φ (Kop hQ g) i t := by
  have hgu : Measurable fun p : ι × ℝ => g p.1 p.2 := measurable_from_prod_countable_right hg
  set F : (ι → ι) × ℝ → ℝ → ℝ≥0∞ := fun x s =>
    (if firstHold Q i x ≤ ENNReal.ofReal s then g (x.1 i) (s - (firstHold Q i x).toReal) else 0) *
      ENNReal.ofReal (φ (t - s)) with hFdef
  have hF : Measurable (Function.uncurry F) := by
    refine Measurable.mul ?_ ?_
    · refine Measurable.ite ?_ ?_ measurable_const
      · exact measurableSet_le ((measurable_firstHold i).comp measurable_fst)
          (ENNReal.measurable_ofReal.comp measurable_snd)
      · exact hgu.comp (((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk
          (measurable_snd.sub (ENNReal.measurable_toReal.comp
            ((measurable_firstHold i).comp measurable_fst))))
    · exact ENNReal.measurable_ofReal.comp (hφ.comp (measurable_const.sub measurable_snd))
  calc Kop hQ (conv φ g) i t
      = ∫⁻ x, (∫⁻ s in Set.Ioc 0 t, F x s) ∂ctmcStepMeasure hQ := by
        refine lintegral_congr fun x => ?_
        rw [hFdef, lintegral_shift_aux (firstHold Q i x)]
        rfl
    _ = ∫⁻ s in Set.Ioc 0 t, ∫⁻ x, F x s ∂ctmcStepMeasure hQ :=
        lintegral_lintegral_swap hF.aemeasurable
    _ = conv φ (Kop hQ g) i t := by
        refine lintegral_congr fun s => ?_
        rw [hFdef, lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
        rfl

omit [DiscreteMeasurableSpace ι] in
private theorem Kop_const_mul (hQ : IsRateMatrix Q) {c : ℝ≥0∞} (hc : c ≠ ∞) (g : ι → ℝ → ℝ≥0∞)
    (i : ι) (t : ℝ) :
    Kop hQ (fun k u => c * g k u) i t = c * Kop hQ g i t := by
  rw [Kop, Kop, ← lintegral_const_mul' _ _ hc]
  refine lintegral_congr fun x => ?_
  split_ifs <;> simp

private theorem measurable_Kop (hQ : IsRateMatrix Q) {g : ι → ℝ → ℝ≥0∞} (hg : ∀ k, Measurable (g k))
    (i : ι) : Measurable (Kop hQ g i) := by
  have hgu : Measurable fun p : ι × ℝ => g p.1 p.2 := measurable_from_prod_countable_right hg
  refine Measurable.lintegral_prod_right' (f := fun p : ℝ × ((ι → ι) × ℝ) =>
    if firstHold Q i p.2 ≤ ENNReal.ofReal p.1 then g (p.2.1 i) (p.1 - (firstHold Q i p.2).toReal)
    else 0) ?_
  refine Measurable.ite ?_ ?_ measurable_const
  · exact measurableSet_le ((measurable_firstHold i).comp measurable_snd)
      (ENNReal.measurable_ofReal.comp measurable_fst)
  · exact hgu.comp (((measurable_pi_apply i).comp (measurable_fst.comp measurable_snd)).prodMk
      (measurable_fst.sub (ENNReal.measurable_toReal.comp
        ((measurable_firstHold i).comp measurable_snd))))

omit [DiscreteMeasurableSpace ι] in
private theorem measurable_Dfun (hQ : IsRateMatrix Q) (a i : ι) : Measurable (Dfun hQ a i) := by
  unfold Dfun
  split_ifs
  · have : (fun s : ℝ => ctmcStepMeasure hQ {x | ENNReal.ofReal s < firstHold Q a x}) =
        fun s => ∫⁻ x, {p : ℝ × ((ι → ι) × ℝ) | ENNReal.ofReal p.1 < firstHold Q a p.2}.indicator 1
          (s, x) ∂ctmcStepMeasure hQ := by
      funext s
      rw [← lintegral_indicator_one (measurableSet_lt measurable_const (measurable_firstHold a))]
      rfl
    rw [this]
    exact Measurable.lintegral_prod_right' (measurable_one.indicator
      (measurableSet_lt (ENNReal.measurable_ofReal.comp measurable_fst)
        ((measurable_firstHold a).comp measurable_snd)))
  · exact measurable_const

omit [DecidableEq ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private theorem offDiag_eq_zero_of_diag_eq_zero (hQ : IsRateMatrix Q) {a b : ι} (hab : a ≠ b)
    (h0 : Q a a = 0) : Q a b = 0 := by
  classical
  have hd := hQ.diag_eq a
  rw [h0, eq_comm, neg_eq_zero, Finset.sum_eq_zero_iff_of_nonneg] at hd
  · exact hd b (Finset.mem_erase.2 ⟨hab.symm, Finset.mem_univ b⟩)
  · exact fun j hj => hQ.nonneg_of_ne (Finset.ne_of_mem_erase hj).symm

private theorem hsrc_eq (hQ : IsRateMatrix Q) {a b : ι} (hab : a ≠ b) (j i : ι) {t : ℝ}
    (ht : 0 ≤ t) :
    hsrc hQ a b j i t =
      ENNReal.ofReal (Q a b) * conv (fun s => ctmcTransition Q s b j) (Dfun hQ a) i t := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure one_pos
  by_cases hia : i ≠ a
  · have h1 : hsrc hQ a b j i t = 0 := by simp [hsrc, hia]
    have h2 : conv (fun s => ctmcTransition Q s b j) (Dfun hQ a) i t = 0 := by
      simp [conv, Dfun, hia]
    rw [h1, h2, mul_zero]
  push Not at hia
  subst hia
  by_cases h0 : Q i i = 0
  · have hb : Q i b = 0 := hQ.offDiag_eq_zero_of_diag_eq_zero hab h0
    have : hsrc hQ i b j i t = 0 := by simp [hsrc, firstHold, h0]
    rw [this, hb]
    simp
  set q := -Q i i with hqdef
  have hq : 0 < q := lt_of_le_of_ne (neg_nonneg.2 (hQ.diag_nonpos i)) (fun h => h0 (by linarith))
  have hhold : ∀ x : (ι → ι) × ℝ, firstHold Q i x = ENNReal.ofReal (x.2 / q) := fun x => by
    simp [firstHold, h0, hqdef]
  set φ : ℝ → ℝ := fun s => ctmcTransition Q s b j with hφ
  have hφc : Continuous φ := continuous_ctmcTransition_apply Q b j
  have hφn : ∀ s, 0 ≤ s → 0 ≤ φ s := fun s hs => hQ.ctmcTransition_nonneg hs b j
  set I := ∫ s in (0 : ℝ)..t, Real.exp (-(q * s)) * φ (t - s) with hI
  -- the convolution side
  have hconv : conv φ (Dfun hQ i) i t = ENNReal.ofReal I := by
    have hD : ∀ s ∈ Set.Ioc (0 : ℝ) t, Dfun hQ i i s * ENNReal.ofReal (φ (t - s)) =
        ENNReal.ofReal (Real.exp (-(q * s)) * φ (t - s)) := by
      intro s hs
      have hset : {x : (ι → ι) × ℝ | ENNReal.ofReal s < firstHold Q i x} =
          Set.univ ×ˢ Set.Ioi (q * s) := by
        ext x
        simp only [Set.mem_ofPred_eq, hhold, Set.mem_prod, Set.mem_univ, true_and, Set.mem_Ioi]
        rw [ENNReal.ofReal_lt_ofReal_iff']
        constructor
        · rintro ⟨h1, -⟩
          rwa [lt_div_iff₀ hq, mul_comm] at h1
        · intro h1
          have h2 : s < x.2 / q := by rwa [lt_div_iff₀ hq, mul_comm]
          exact ⟨h2, lt_trans hs.1 h2⟩
      rw [Dfun, ite_eq_left rfl, hset, ctmcStepMeasure, Measure.prod_prod, measure_univ, one_mul,
        ← ENNReal.ofReal_toReal (measure_ne_top _ _), ← measureReal_def,
        expMeasure_real_Ioi_of_nonneg one_pos (mul_nonneg hq.le hs.1.le), one_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le]
    rw [conv, setLIntegral_congr_fun measurableSet_Ioc hD,
      ← ofReal_integral_eq_lintegral_ofReal, hI, intervalIntegral.integral_of_le ht]
    · exact (((Real.continuous_exp.comp (continuous_const.mul continuous_id).neg).mul
        (hφc.comp (continuous_const.sub continuous_id))).integrableOn_Icc).mono_set
        Set.Ioc_subset_Icc_self
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      exact mul_nonneg (Real.exp_pos _).le (hφn _ (by linarith [hs.2]))
  -- the source side
  have hs : hsrc hQ i b j i t = ENNReal.ofReal (Q i b / q) * ENNReal.ofReal (q * I) := by
    have hφ1 : ∀ s, 0 ≤ s → φ s ≤ 1 := by
      intro s hs
      rw [← hQ.sum_ctmcTransition s b]
      exact Finset.single_le_sum (fun l _ => hQ.ctmcTransition_nonneg hs b l)
        (Finset.mem_univ j)
    set g : ℝ → ℝ := fun e => if ENNReal.ofReal (e / q) ≤ ENNReal.ofReal t then
      φ (t - (ENNReal.ofReal (e / q)).toReal) else 0 with hg
    have hgm : Measurable g := by
      refine Measurable.ite (measurableSet_le (ENNReal.measurable_ofReal.comp
        (measurable_id.div_const q)) measurable_const) ?_ measurable_const
      exact hφc.measurable.comp (measurable_const.sub (ENNReal.measurable_toReal.comp
        (ENNReal.measurable_ofReal.comp (measurable_id.div_const q))))
    have hle : ∀ e, ENNReal.ofReal (e / q) ≤ ENNReal.ofReal t →
        (ENNReal.ofReal (e / q)).toReal ≤ t := by
      intro e h
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
      rwa [ENNReal.toReal_ofReal ht] at this
    have hgn : ∀ e, 0 ≤ g e := by
      intro e
      simp only [hg]
      split_ifs with h
      · exact hφn _ (sub_nonneg.2 (hle e h))
      · exact le_rfl
    have hgb : ∀ e, g e ≤ 1 := by
      intro e
      simp only [hg]
      split_ifs with h
      · exact hφ1 _ (sub_nonneg.2 (hle e h))
      · exact zero_le_one
    have hgi : Integrable g (expMeasure 1) :=
      Integrable.of_bound hgm.aestronglyMeasurable 1 (ae_of_all _ fun e => by
        rw [Real.norm_eq_abs, abs_of_nonneg (hgn e)]; exact hgb e)
    have hren := integral_expMeasure_renewal hq ht (c := 0) (f := φ) hgi (fun e he => by
      have he' : 0 ≤ e / q := div_nonneg he.le hq.le
      simp only [hg, ENNReal.toReal_ofReal he', ENNReal.ofReal_le_ofReal_iff ht]
      by_cases h : e / q ≤ t
      · rw [ite_eq_left h, ite_eq_right (not_lt.2 h)]
      · rw [ite_eq_right h, ite_eq_left (not_le.1 h)])
    have hsplit : hsrc hQ i b j i t = ∫⁻ x, (if x.1 i = b then (1 : ℝ≥0∞) else 0) *
        ENNReal.ofReal (g x.2) ∂ctmcStepMeasure hQ := by
      refine lintegral_congr fun x => ?_
      simp only [hhold x]
      by_cases hb : x.1 i = b <;>
        by_cases hT : ENNReal.ofReal (x.2 / q) ≤ ENNReal.ofReal t <;> simp [hb, hT, hg, hφ]
    have hm1 : Measurable fun ξ : ι → ι => if ξ i = b then (1 : ℝ≥0∞) else 0 :=
      Measurable.ite (measurableSet_eq_fun (measurable_pi_apply i) measurable_const)
        measurable_const measurable_const
    rw [hsplit, ctmcStepMeasure, lintegral_prod_mul (f := fun ξ : ι → ι =>
      if ξ i = b then (1 : ℝ≥0∞) else 0) (g := fun e => ENNReal.ofReal (g e))
      hm1.aemeasurable (ENNReal.measurable_ofReal.comp hgm).aemeasurable]
    have h1 : ∫⁻ ξ, (if ξ i = b then (1 : ℝ≥0∞) else 0)
        ∂(Measure.pi fun k => (hQ.ctmcJumpPMF k).toMeasure) = ENNReal.ofReal (Q i b / q) := by
      have : (fun ξ : ι → ι => if ξ i = b then (1 : ℝ≥0∞) else 0) =
          {ξ : ι → ι | ξ i = b}.indicator 1 := by
        funext ξ; simp [Set.indicator]
      have hpi : (Measure.pi fun k => (hQ.ctmcJumpPMF k).toMeasure) {ξ : ι → ι | ξ i = b} =
          ctmcStepMeasure hQ {s | s.1 i = b} := by
        rw [show {s : (ι → ι) × ℝ | s.1 i = b} = {ξ : ι → ι | ξ i = b} ×ˢ Set.univ by
          ext s; simp, ctmcStepMeasure, Measure.prod_prod, measure_univ, mul_one]
      rw [this, lintegral_indicator_one (measurableSet_eq_fun (measurable_pi_apply i)
        measurable_const), hpi, ctmcStepMeasure_apply_eq hQ i b]
      simp [IsRateMatrix.ctmcJumpPMF, ctmcJumpMatrix, h0, hab, hqdef]
    have h2 : ∫⁻ e, ENNReal.ofReal (g e) ∂expMeasure 1 = ENNReal.ofReal (q * I) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hgi (ae_of_all _ hgn), hren, zero_mul, zero_add]
    rw [h1, h2]
  rw [hs, hconv, ← ENNReal.ofReal_mul (div_nonneg (hQ.nonneg_of_ne hab) hq.le),
    ← ENNReal.ofReal_mul (hQ.nonneg_of_ne hab)]
  congr 1
  field_simp

omit [DiscreteMeasurableSpace ι] in
private theorem Kop_congr_nonneg (hQ : IsRateMatrix Q) {g g' : ι → ℝ → ℝ≥0∞}
    (h : ∀ k u, 0 ≤ u → g k u = g' k u) (i : ι) {t : ℝ} (ht : 0 ≤ t) :
    Kop hQ g i t = Kop hQ g' i t := by
  refine lintegral_congr fun x => ?_
  split_ifs with hx
  · refine h _ _ (sub_nonneg.2 ?_)
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
    rwa [ENNReal.toReal_ofReal ht] at this
  · rfl

private theorem measurable_iterate_Kop_Dfun (hQ : IsRateMatrix Q) (a : ι) (n : ℕ) (k : ι) :
    Measurable ((Kop hQ)^[n] (Dfun hQ a) k) := by
  induction n generalizing k with
  | zero => exact measurable_Dfun hQ a k
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact measurable_Kop hQ ih k

private theorem iterate_Kop_hsrc (hQ : IsRateMatrix Q) {a b : ι} (hab : a ≠ b) (j : ι) (n : ℕ)
    (i : ι)
    {t : ℝ} (ht : 0 ≤ t) :
    (Kop hQ)^[n] (hsrc hQ a b j) i t = ENNReal.ofReal (Q a b) *
      conv (fun s => ctmcTransition Q s b j) ((Kop hQ)^[n] (Dfun hQ a)) i t := by
  induction n generalizing i t with
  | zero => exact hsrc_eq hQ hab j i ht
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Kop_congr_nonneg hQ (g' := fun k u => ENNReal.ofReal (Q a b) *
        conv (fun s => ctmcTransition Q s b j) ((Kop hQ)^[n] (Dfun hQ a)) k u)
        (fun k u hu => ih k hu) i ht,
      Kop_const_mul hQ ENNReal.ofReal_ne_top,
      Kop_conv hQ (continuous_ctmcTransition_apply Q b j).measurable
        (measurable_iterate_Kop_Dfun hQ a n)]

private theorem measure_occSet_eq_iterate (hQ : IsRateMatrix Q) (a : ι) (n : ℕ) (i : ι) (s : ℝ) :
    ctmcInputMeasure hQ (occSet Q a i s n) = (Kop hQ)^[n] (Dfun hQ a) i s := by
  induction n generalizing i s with
  | zero => exact measure_occSet_zero hQ a i s
  | succ n ih =>
    rw [measure_occSet_succ, Function.iterate_succ_apply']
    congr 1
    funext k u
    exact ih k u

private theorem measure_jumpSet_eq_iterate (hQ : IsRateMatrix Q) (a b j : ι) (n : ℕ) (i : ι) {t : ℝ}
    (ht : 0 ≤ t) :
    ctmcInputMeasure hQ (jumpSet Q a b j i t n) = (Kop hQ)^[n] (hsrc hQ a b j) i t := by
  induction n generalizing i t with
  | zero => exact measure_jumpSet_zero hQ a b j i ht
  | succ n ih =>
    rw [measure_jumpSet_succ, Function.iterate_succ_apply']
    exact Kop_congr_nonneg hQ (fun k u hu => ih k hu) i ht

private theorem tsum_measure_occSet (hQ : IsRateMatrix Q) (a i : ι) {s : ℝ} (hs : 0 ≤ s) :
    ∑' n, ctmcInputMeasure hQ (occSet Q a i s n) = ENNReal.ofReal (ctmcTransition Q s i a) := by
  have hmeas : ∀ n, MeasurableSet (occSet Q a i s n) := fun n =>
    ((measurable_ctmcJumpChain i n) (measurableSet_singleton a)).inter
      ((measurableSet_le (measurable_ctmcJumpTime i n) measurable_const).inter
        (measurableSet_lt measurable_const (measurable_ctmcJumpTime i (n + 1))))
  have hdisj : Pairwise (Function.onFun Disjoint (occSet Q a i s)) := by
    intro m n hmn
    refine Set.disjoint_left.2 fun ω hm hn => ?_
    rcases lt_or_gt_of_ne hmn with h | h
    · have := ctmcJumpTime_mono (Q := Q) i ω (Nat.succ_le_of_lt h)
      exact absurd (lt_of_lt_of_le hm.2.2 this) (not_lt.2 hn.2.1)
    · have := ctmcJumpTime_mono (Q := Q) i ω (Nat.succ_le_of_lt h)
      exact absurd (lt_of_lt_of_le hn.2.2 this) (not_lt.2 hm.2.1)
  rw [← measure_iUnion hdisj hmeas]
  have hae : (⋃ n, occSet Q a i s n) =ᵐ[ctmcInputMeasure hQ]
      {ω | ctmcPath Q i ω s.toNNReal = a} := by
    filter_upwards [hQ.ae_tendsto_ctmcJumpTime i] with ω hω
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, occSet]
    constructor
    · rintro ⟨n, hY, h1, h2⟩
      rw [← hY]
      exact ctmcPath_eq_of_mem i ω h1 h2
    · intro hX
      have hex : ∃ n, ENNReal.ofReal s < ctmcJumpTime Q i ω (n + 1) := by
        have := (hω.comp (tendsto_add_atTop_nat 1)).eventually
          (lt_mem_nhds (ENNReal.ofReal_lt_top (r := s)))
        exact this.exists
      classical
      have hTn : ctmcJumpTime Q i ω (Nat.find hex) ≤ ENNReal.ofReal s := by
        rcases Nat.eq_zero_or_eq_succ_pred (Nat.find hex) with h0 | h0
        · rw [h0]; simp [ctmcJumpTime]
        · have := Nat.find_min hex (Nat.pred_lt_of_lt (Nat.pos_of_ne_zero (by omega)) :
            Nat.pred (Nat.find hex) < Nat.find hex)
          rw [h0]
          exact not_lt.mp this
      refine ⟨Nat.find hex, ?_, hTn, Nat.find_spec hex⟩
      rw [← hX]
      exact (ctmcPath_eq_of_mem i ω hTn (Nat.find_spec hex)).symm
  rw [measure_congr hae, measure_ctmcPath_eq, Real.coe_toNNReal _ hs]

omit [Fintype ι] [DecidableEq ι] in
private theorem measurableSet_jumpSet [Finite ι] (a b j i : ι) (t : ℝ) (n : ℕ) :
    MeasurableSet (jumpSet Q a b j i t n) :=
  (measurable_const.prodMk (measurable_const.prodMk measurable_id))
    (measurableSet_jumpSet_uncurry (Q := Q) a b j n)

private theorem lintegral_ctmcJumpCount_mul (hQ : IsRateMatrix Q) {a b : ι} (hab : a ≠ b) (i j : ι)
    (t : ℝ≥0) :
    ∫⁻ ω, ctmcJumpCount Q i a b t ω * {ω | ctmcPath Q i ω t = j}.indicator 1 ω
        ∂ctmcInputMeasure hQ =
      ENNReal.ofReal (Q a b *
        ∫ s in (0 : ℝ)..t, ctmcTransition Q s i a * ctmcTransition Q (t - s) b j) := by
  have ht : (0 : ℝ) ≤ t := t.2
  have hpt : ∀ ω, ctmcJumpCount Q i a b t ω * {ω | ctmcPath Q i ω t = j}.indicator 1 ω =
      ∑' n, (jumpSet Q a b j i t n).indicator 1 ω := by
    intro ω
    rw [ctmcJumpCount, ← ENNReal.tsum_mul_right]
    congr 1
    funext n
    simp only [Set.indicator, jumpSet, Set.mem_ofPred_eq, Pi.one_apply,
      ENNReal.ofReal_coe_nnreal, Real.toNNReal_coe]
    by_cases h1 : ctmcJumpChain i ω n = a <;> by_cases h2 : ctmcJumpChain i ω (n + 1) = b <;>
      by_cases h3 : ctmcJumpTime Q i ω (n + 1) ≤ t <;> by_cases h4 : ctmcPath Q i ω t = j <;>
      simp [h1, h2, h3, h4]
  simp_rw [hpt]
  rw [lintegral_tsum (fun n => (measurable_one.indicator
    (measurableSet_jumpSet a b j i t n)).aemeasurable)]
  simp_rw [lintegral_indicator_one (measurableSet_jumpSet _ _ _ _ _ _),
    measure_jumpSet_eq_iterate hQ a b j _ i ht, iterate_Kop_hsrc hQ hab j _ i ht]
  rw [ENNReal.tsum_mul_left]
  have hφc : Continuous fun s => ctmcTransition Q s b j := continuous_ctmcTransition_apply Q b j
  have hPc : Continuous fun s => ctmcTransition Q s i a := continuous_ctmcTransition_apply Q i a
  have hsum : ∑' n, conv (fun s => ctmcTransition Q s b j) ((Kop hQ)^[n] (Dfun hQ a)) i t =
      ENNReal.ofReal (∫ s in (0 : ℝ)..t,
        ctmcTransition Q s i a * ctmcTransition Q (t - s) b j) := by
    simp only [conv]
    rw [← lintegral_tsum fun n => ?_]
    · have hpt2 : ∀ s ∈ Set.Ioc (0 : ℝ) t,
          ∑' n, (Kop hQ)^[n] (Dfun hQ a) i s * ENNReal.ofReal (ctmcTransition Q (t - s) b j) =
            ENNReal.ofReal (ctmcTransition Q s i a * ctmcTransition Q (t - s) b j) := by
        intro s hs
        rw [ENNReal.tsum_mul_right]
        simp_rw [← measure_occSet_eq_iterate hQ a _ i s]
        rw [tsum_measure_occSet hQ a i hs.1.le,
          ENNReal.ofReal_mul (hQ.ctmcTransition_nonneg hs.1.le i a)]
      rw [setLIntegral_congr_fun measurableSet_Ioc hpt2,
        ← ofReal_integral_eq_lintegral_ofReal, intervalIntegral.integral_of_le ht]
      · exact ((hPc.mul (hφc.comp (continuous_const.sub continuous_id))).integrableOn_Icc).mono_set
          Set.Ioc_subset_Icc_self
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
        exact mul_nonneg (hQ.ctmcTransition_nonneg hs.1.le i a)
          (hQ.ctmcTransition_nonneg (by linarith [hs.2]) b j)
    · exact ((measurable_iterate_Kop_Dfun hQ a n i).mul (ENNReal.measurable_ofReal.comp
        (hφc.measurable.comp (measurable_const.sub measurable_id)))).aemeasurable
  rw [hsum, ← ENNReal.ofReal_mul (hQ.nonneg_of_ne hab)]

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private theorem mul_single_mul_apply (A B : Matrix ι ι ℝ) (a b i j : ι) :
    (A * Matrix.single a b (1 : ℝ) * B) i j = A i a * B b j := by
  simp [Matrix.mul_apply, Matrix.single_apply, ite_and, Finset.sum_ite_eq]

omit [MeasurableSpace ι] [DiscreteMeasurableSpace ι] in
private theorem intervalIntegral_matrix_apply (Q : Matrix ι ι ℝ) (a b i j : ι) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, Matrix.of.symm
        (ctmcTransition Q s * Matrix.single a b (1 : ℝ) * ctmcTransition Q (t - s))) i j =
      ∫ s in (0 : ℝ)..t, ctmcTransition Q s i a * ctmcTransition Q (t - s) b j := by
  have hc : Continuous fun s : ℝ => Matrix.of.symm
      (ctmcTransition Q s * Matrix.single a b (1 : ℝ) * ctmcTransition Q (t - s)) := by
    refine continuous_pi fun k => continuous_pi fun l => ?_
    have : (fun s : ℝ => Matrix.of.symm
        (ctmcTransition Q s * Matrix.single a b (1 : ℝ) * ctmcTransition Q (t - s)) k l) =
        fun s => ctmcTransition Q s k a * ctmcTransition Q (t - s) b l := by
      funext s
      exact mul_single_mul_apply _ _ a b k l
    rw [this]
    exact (continuous_ctmcTransition_apply Q k a).mul
      ((continuous_ctmcTransition_apply Q b l).comp (continuous_const.sub continuous_id))
  have h := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ι → ℝ) i)).intervalIntegral_comp_comm
    (hc.intervalIntegrable (μ := volume) 0 t)
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply,
    ContinuousLinearMap.proj_apply] at h
  rw [← h]
  simp [mul_single_mul_apply]

private theorem integral_ctmcOccupationTime_mul_indicator (hQ : IsRateMatrix Q) (i a j : ι)
    (t : ℝ≥0) :
    ∫ ω, ctmcOccupationTime Q i a t ω * {ω | ctmcPath Q i ω t = j}.indicator 1 ω
        ∂ctmcInputMeasure hQ =
      ∫ s in (0 : ℝ)..t, ctmcTransition Q s i a * ctmcTransition Q (t - s) a j := by
  rw [← integral_ctmcOccupationTime_mul hQ i a j t]
  congr 1
  funext ω
  simp only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply]

private theorem lintegral_cond_ctmcJumpCount (hQ : IsRateMatrix Q) {a b : ι} (hab : a ≠ b) (i j : ι)
    (t : ℝ≥0) (hP : 0 < ctmcTransition Q t i j) :
    ∫⁻ ω, ctmcJumpCount Q i a b t ω ∂(ctmcInputMeasure hQ)[|{ω | ctmcPath Q i ω t = j}] =
      ENNReal.ofReal ((Q a b *
        ∫ s in (0 : ℝ)..t, ctmcTransition Q s i a * ctmcTransition Q (t - s) b j) /
          ctmcTransition Q t i j) := by
  have hS : MeasurableSet {ω | ctmcPath Q i ω t = j} :=
    (measurable_ctmcPath (Q := Q) i t) (measurableSet_singleton j)
  rw [ProbabilityTheory.cond, lintegral_smul_measure, ← lintegral_indicator hS]
  have : ∀ ω, {ω | ctmcPath Q i ω t = j}.indicator (ctmcJumpCount Q i a b t) ω =
      ctmcJumpCount Q i a b t ω * {ω | ctmcPath Q i ω t = j}.indicator 1 ω := by
    intro ω
    by_cases h : ω ∈ {ω | ctmcPath Q i ω t = j}
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  simp_rw [this]
  rw [lintegral_ctmcJumpCount_mul hQ hab i j t, measure_ctmcPath_eq, smul_eq_mul, mul_comm,
    ← div_eq_mul_inv, ENNReal.ofReal_div_of_pos hP]

private theorem integral_cond_ctmcOccupationTime (hQ : IsRateMatrix Q) (i a j : ι) (t : ℝ≥0) :
    ∫ ω, ctmcOccupationTime Q i a t ω ∂(ctmcInputMeasure hQ)[|{ω | ctmcPath Q i ω t = j}] =
      (∫ s in (0 : ℝ)..t, ctmcTransition Q s i a * ctmcTransition Q (t - s) a j) /
        ctmcTransition Q t i j := by
  have hS : MeasurableSet {ω | ctmcPath Q i ω t = j} :=
    (measurable_ctmcPath (Q := Q) i t) (measurableSet_singleton j)
  rw [ProbabilityTheory.cond, integral_smul_measure, ← integral_indicator hS]
  have : ∀ ω, {ω | ctmcPath Q i ω t = j}.indicator (ctmcOccupationTime Q i a t) ω =
      ctmcOccupationTime Q i a t ω * {ω | ctmcPath Q i ω t = j}.indicator 1 ω := by
    intro ω
    by_cases h : ω ∈ {ω | ctmcPath Q i ω t = j}
    · simp [Set.indicator_of_mem h]
    · simp [Set.indicator_of_notMem h]
  simp_rw [this]
  have hp := hQ.ctmcTransition_nonneg t.2 i j
  have h1 : (ENNReal.ofReal (ctmcTransition Q t i j)).toReal = ctmcTransition Q t i j :=
    ENNReal.toReal_ofReal hp
  rw [integral_ctmcOccupationTime_mul_indicator hQ i a j t, measure_ctmcPath_eq, smul_eq_mul,
    ENNReal.toReal_inv, h1, mul_comm, div_eq_mul_inv]

/-- **Expected jumps and time in a state of a finite chain, given its end state.** Let $Q$ be a
rate matrix on a finite type and $i$ a state. Let $X$ be the chain with generator $Q$ started at
$i$, with jump chain $Y$ and jump times $T$, built from i.i.d. steps (`ctmcPath`, `ctmcJumpChain`
and `ctmcJumpTime` under `ctmcInputMeasure`), and let $P(s) = e^{sQ}$ (`ctmcTransition`). Let $j$
be a state and $t \ge 0$. For states $a \ne b$, let $N_{ab}(t)$ be the number, in $[0, \infty]$,
of indices $n \ge 0$ with $Y_n = a$, $Y_{n+1} = b$ and $T_{n+1} \le t$ (`ctmcJumpCount`). For a
state $a$, let $R_a(t) = \int_0^t \mathbf 1[X_s = a]\,ds$ (`ctmcOccupationTime`). Then:

1. for all states $a \ne b$, $\mathbb E\big[N_{ab}(t)\,\mathbf 1[X_t = j]\big]
   = q_{ab} \int_0^t P_{ia}(s)\, P_{bj}(t-s)\, ds$, with a lower Lebesgue integral on the left;
   if $P_{ij}(t) > 0$, then under the law of the chain conditioned on $X_t = j$
   (`ProbabilityTheory.cond`), $\mathbb E[N_{ab}(t)] = q_{ab} \int_0^t P_{ia}(s)\, P_{bj}(t-s)\, ds
   / P_{ij}(t)$; and $\mathbb E\big[N_{ab}(t)\,\mathbf 1[X_t = j]\big]$ is the $(i, j)$ entry of
   $q_{ab} \int_0^t e^{sQ} E_{ab}\, e^{(t-s)Q}\, ds$, where $E_{ab}$ is the matrix whose only
   nonzero entry is a $1$ at $(a, b)$ (`Matrix.single`) and the integral is taken entrywise;
2. for every state $a$, $\mathbb E\big[R_a(t)\,\mathbf 1[X_t = j]\big]
   = \int_0^t P_{ia}(s)\, P_{aj}(t-s)\, ds$, and if $P_{ij}(t) > 0$, then under the law of the
   chain conditioned on $X_t = j$, $\mathbb E[R_a(t)] = \int_0^t P_{ia}(s)\, P_{aj}(t-s)\, ds
   / P_{ij}(t)$.

Source: V. N. Minin and M. A. Suchard, "Fast, accurate and simulation-free stochastic mapping",
*Philosophical Transactions of the Royal Society B* 363 (2008), 3985–3995, §2: the formulas for
$\mathbb E\big[N_{ab}(t)\,\mathbf 1[X_t = j]\big]$ and
$\mathbb E\big[R_a(t)\,\mathbf 1[X_t = j]\big]$ and the matrix form are the $(i, j)$ entries of
its equations (2.3) and (2.11) for its local expectations (2.2), with the label set
$L = \{(a, b)\}$ and the reward vector of the state $a$; the source credits (2.3) to Ball and
Milne (2005). Derived here: the conditional forms given $X_t = j$, and the jump formulas for the
count above, of the jumps of the jump chain by time $t$; the source counts the transitions of the
path during $[0, t)$. -/
theorem expectation_ctmcJumpCount_ctmcOccupationTime (hQ : IsRateMatrix Q) (i j : ι)
    (t : ℝ≥0) :
    (∀ a b, a ≠ b →
      ∫⁻ ω, ctmcJumpCount Q i a b t ω * {ω | ctmcPath Q i ω t = j}.indicator 1 ω
          ∂ctmcInputMeasure hQ =
        ENNReal.ofReal (Q a b *
          ∫ s in (0 : ℝ)..t, ctmcTransition Q s i a * ctmcTransition Q (t - s) b j) ∧
      (0 < ctmcTransition Q t i j →
        ∫⁻ ω, ctmcJumpCount Q i a b t ω ∂(ctmcInputMeasure hQ)[|{ω | ctmcPath Q i ω t = j}] =
          ENNReal.ofReal ((Q a b *
            ∫ s in (0 : ℝ)..t, ctmcTransition Q s i a * ctmcTransition Q (t - s) b j) /
              ctmcTransition Q t i j)) ∧
      ∫⁻ ω, ctmcJumpCount Q i a b t ω * {ω | ctmcPath Q i ω t = j}.indicator 1 ω
          ∂ctmcInputMeasure hQ =
        ENNReal.ofReal ((Q a b • ∫ s in (0 : ℝ)..t, Matrix.of.symm
          (ctmcTransition Q s * Matrix.single a b (1 : ℝ) * ctmcTransition Q (t - s))) i j)) ∧
    (∀ a,
      ∫ ω, ctmcOccupationTime Q i a t ω * {ω | ctmcPath Q i ω t = j}.indicator 1 ω
          ∂ctmcInputMeasure hQ =
        ∫ s in (0 : ℝ)..t, ctmcTransition Q s i a * ctmcTransition Q (t - s) a j ∧
      (0 < ctmcTransition Q t i j →
        ∫ ω, ctmcOccupationTime Q i a t ω ∂(ctmcInputMeasure hQ)[|{ω | ctmcPath Q i ω t = j}] =
          (∫ s in (0 : ℝ)..t, ctmcTransition Q s i a * ctmcTransition Q (t - s) a j) /
            ctmcTransition Q t i j)) := by
  refine ⟨fun a b hab => ⟨lintegral_ctmcJumpCount_mul hQ hab i j t,
    fun hP => lintegral_cond_ctmcJumpCount hQ hab i j t hP, ?_⟩,
    fun a => ⟨integral_ctmcOccupationTime_mul_indicator hQ i a j t,
      fun _ => integral_cond_ctmcOccupationTime hQ i a j t⟩⟩
  rw [lintegral_ctmcJumpCount_mul hQ hab i j t, Pi.smul_apply, Pi.smul_apply, smul_eq_mul,
    intervalIntegral_matrix_apply]

end IsRateMatrix

end ProbabilityTheory
