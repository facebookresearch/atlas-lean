/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.Probability.Process.Filtration
public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import MathlibExt.Probability.MarkovMixing
public import MathlibExt.Probability.MarkovChainChapmanKolmogorov
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import MathlibExt.Probability.MarkovChainFunctionCK
import MathlibExt.Probability.MarkovChain.TotalVariationMixingTime
import MathlibExt.Probability.StationaryDistributionDerivative
import MathlibExt.Probability.FiniteMarkovChainConvergence

/-!
# Hoeffding's inequality along one trajectory of a Markov chain

Let $P$ be a real matrix on a finite set $E$ with measurable points and let $f : E \to \mathbb{R}$.
Let $X$ be an $E$-valued process adapted to a filtration $(\mathcal{F}_t)$ on a probability space,
with $\mathbb{E}[g(X_{t+1}) \mid \mathcal{F}_t] = (Pg)(X_t)$ almost surely for every $t$ and every
$g : E \to \mathbb{R}$. Given a solution $(m,h)$ of the Poisson equation $h - Ph = f - m$, how
likely is $S_n = \sum_{t<n} f(X_t)$ to be far from $nm$? The span of $h$ determines bounds on the
two tail probabilities, from any start.

* `poisson_concentration`: for such a process and any $(m, h)$ with $h - Ph = f - m$ and
  $h(x) - h(y) \le c$ for all $x, y$: $S_n - nm = h(X_0) - h(X_n) + M_n$ with
  $M_n = \sum_{t<n} (h(X_{t+1}) - (Ph)(X_t))$, $\mathbb{E}\, e^{\lambda M_n} \le
  e^{n \lambda^2 c^2 / 8}$ for every real $\lambda$, and for every $u \ge 0$ each of the events
  $S_n - nm \ge c + u$ and $S_n - nm \le -(c + u)$ has probability at most
  $e^{-2u^2/(nc^2)}$ (which is $1$ when $n = 0$ or $c = 0$).
* `average_concentration`: under the same hypotheses, for $n \ge 1$ and $\delta > 0$, with
  probability at least $1 - \delta$, $|S_n/n - m| \le c\,(1/n + \sqrt{\log(2/\delta)/(2n)})$.
* `isMarkovChain_condExp`: a Markov chain with kernel $\kappa$ relative to the filtration on such a
  state space is adapted and satisfies the conditional expectation identity above with $P(x,y) =
  \kappa(x,\{y\})$.
* `poisson_span_le`: if the rows of $P$ sum to $1$ and any two of them are at total variation
  distance at most $\alpha$, then every solution of $h - Ph = f - m$ satisfies
  $h(x) - h(y) \le D/(1 - \alpha)$ when $\alpha < 1$ and $f(x) - f(y) \le D$ for all $x, y$,
  and $h - f$ is constant when $\alpha = 0$.
* `exists_poisson_of_tvDist_lt_one`: if $P$ is stochastic on a nonempty finite set and any two
  rows are at total variation distance at most $\alpha < 1$, then $P$ has a stationary law $\pi$,
  no other real vector $v$ of total $1$ satisfies $vP = v$, the equation $h - Ph = f - \pi(f)$ has a
  solution, and every solution of $h - Ph = f - m$ has $m = \pi(f)$.
* `exists_average_concentration`: if $P$ is stochastic on a finite set with exactly one
  stationary law $\kappa$ (periodic chains included), then for every $f$ there is $C \ge 0$
  such that for every process as above, every $n \ge 1$ and every $\delta > 0$, with probability
  at least $1 - \delta$, $|S_n/n - \kappa(f)| \le C\,(1/n + \sqrt{\log(2/\delta)/(2n)})$.

**Reading.** Take the chain on two states that leaves state $0$ with probability $1/10$ and state
$1$ with probability $2/10$, and $f = (0, 1)$, so that $S_n$ counts the visits to state $1$ before
time $n$. Every solution has $m = 1/3$, and $h = (0, 10/3)$ solves the Poisson equation for this
$m$. The two rows of the transition matrix are at total variation distance $7/10$, and $h(1) - h(0)$
attains the bound $1/(1 - 7/10) = 10/3$. For $n \ge 1$ and $\delta > 0$, with probability at least
$1 - \delta$ the fraction of the first $n$ steps spent in state $1$ is within $(10/3)(1/n +
\sqrt{\log(2/\delta)/(2n)})$ of $1/3$, from any initial law. For the chain that always switches, the
two rows are at total variation distance $1$; still $h = (1/2, 0)$ solves the equation for $f = (1,
0)$ and $m = 1/2$, and $|S_n - n/2| \le 1/2$ for every $n$ along the trajectory $0, 1, 0, 1, \dots$.



## References

* P. W. Glynn and D. Ormoneit, *Hoeffding's inequality for uniformly ergodic Markov chains*,
  Statistics and Probability Letters 56 (2002).
* W. Hoeffding, *Probability inequalities for sums of bounded random variables*, Journal of the
  American Statistical Association 58 (1963).
* C. McDiarmid, *On the method of bounded differences*, Surveys in Combinatorics 1989, London
  Mathematical Society Lecture Note Series 141, Cambridge University Press (1989).
* Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge University
  Press (2025), Theorem 33.4.
* R. L. Dobrushin, *Central limit theorem for nonstationary Markov chains. I*, Theory of
  Probability and Its Applications 1 (1956).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Matrix
open MathlibExt.Probability.MarkovMixing

namespace MathlibExt.Probability.MarkovChain.TrajectoryHoeffding

universe u

variable {S : Type*} [Fintype S]

-- For equal totals, the positive parts of `q - q'` add up to the total variation distance.
private theorem sum_max_eq_tvDist (q q' : S → ℝ) (hs : ∑ y, q y = ∑ y, q' y) :
    ∑ y, max (q y - q' y) 0 = tvDist q q' := by
  rw [MathlibExt.Probability.TotalVariationMixing.tvDist_eq_sum_filter_le_sub hs,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hy : q' y ≤ q y
  · rw [ite_eq_left hy, max_eq_left (sub_nonneg.mpr hy)]
  · rw [ite_eq_right hy, max_eq_right (sub_nonpos.mpr (not_le.mp hy).le)]

-- For equal totals, `∑ (q - q') g ≤ c · TV(q, q')` when `g` varies by at most `c`.
private theorem sum_diff_mul_le (q q' g : S → ℝ) (hs : ∑ y, q y = ∑ y, q' y) {c : ℝ}
    (hg : ∀ y y', g y - g y' ≤ c) : ∑ y, (q y - q' y) * g y ≤ c * tvDist q q' := by
  rcases isEmpty_or_nonempty S with hS | hS
  · simp [tvDist]
  obtain ⟨y₀, hy₀⟩ := Finite.exists_min g
  have hd : ∑ y, (q y - q' y) = 0 := by rw [sum_sub_distrib, hs, sub_self]
  have h1 : ∑ y, (q y - q' y) * g y = ∑ y, (q y - q' y) * (g y - g y₀) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hd, zero_mul, sub_zero]
  rw [h1, ← sum_max_eq_tvDist q q' hs, mul_sum]
  refine sum_le_sum fun y _ => ?_
  have h0 : 0 ≤ g y - g y₀ := sub_nonneg.2 (hy₀ y)
  have h2 : g y - g y₀ ≤ c := hg y y₀
  rcases le_total 0 (q y - q' y) with hdy | hdy
  · rw [max_eq_left hdy]; nlinarith
  · rw [max_eq_right hdy]; nlinarith

-- One step of `P` multiplies the variation of a function by at most `α`.
private theorem mulVec_diff_le {P : Matrix S S ℝ} (hsum : ∀ x, ∑ y, P x y = 1) {α : ℝ}
    (hα : ∀ x x', tvDist (P x) (P x') ≤ α) {g : S → ℝ} {c : ℝ} (hg : ∀ y y', g y - g y' ≤ c)
    (x x' : S) : (P *ᵥ g) x - (P *ᵥ g) x' ≤ α * c := by
  have hc : 0 ≤ c := by simpa using hg x x
  have h := sum_diff_mul_le (P x) (P x') g (by rw [hsum, hsum]) hg
  have e : (P *ᵥ g) x - (P *ᵥ g) x' = ∑ y, (P x y - P x' y) * g y := by
    simp only [mulVec, dotProduct, ← sum_sub_distrib, sub_mul]
  rw [e]
  calc _ ≤ c * tvDist (P x) (P x') := h
    _ ≤ c * α := mul_le_mul_of_nonneg_left (hα x x') hc
    _ = α * c := mul_comm _ _


section Process

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
  [MeasurableSpace S] [MeasurableSingletonClass S] {𝓕 : Filtration ℕ m0} {X : ℕ → Ω → S}
  {P : Matrix S S ℝ}


-- A value of a function on a finite set is at most the sum of all absolute values.
omit [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem abs_le_sum_abs (g : S → ℝ) (x : S) : |g x| ≤ ∑ y, |g y| :=
  single_le_sum (fun y _ => abs_nonneg (g y)) (mem_univ x)

-- The exponential of `l a` is at most `exp (|l| R)` when `|a| ≤ R`.
private theorem abs_exp_mul_le {l a R : ℝ} (ha : |a| ≤ R) :
    |Real.exp (l * a)| ≤ Real.exp (|l| * R) := by
  rw [abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.2 ((le_abs_self _).trans
    (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ha (abs_nonneg l)))

-- Hoeffding's lemma for a law on a finite set, from Mathlib's sub-Gaussian bound for a bounded
-- variable.
omit [IsProbabilityMeasure μ] in
private theorem sum_mul_exp_le_of_law (p : S → ℝ) (hp0 : ∀ y, 0 ≤ p y) (hp1 : ∑ y, p y = 1)
    (g : S → ℝ) {c : ℝ} (hg : ∀ y y', g y - g y' ≤ c) (s : ℝ) :
    ∑ y, p y * Real.exp (s * (g y - ∑ z, p z * g z)) ≤ Real.exp (s ^ 2 * c ^ 2 / 8) := by
  have hS : Nonempty S := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  obtain ⟨ya, hya⟩ := Finite.exists_min g
  obtain ⟨yb, hyb⟩ := Finite.exists_max g
  have hsum : ∑ y, ENNReal.ofReal (p y) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun y _ => hp0 y), hp1, ENNReal.ofReal_one]
  set q : PMF S := PMF.ofFintype (fun y => ENNReal.ofReal (p y)) hsum with hqdef
  have hq : ∀ y, (q y).toReal = p y := fun y => by
    simp [hqdef, ENNReal.toReal_ofReal (hp0 y)]
  have hint : ∀ f : S → ℝ, ∫ y, f y ∂q.toMeasure = ∑ y, p y * f y := fun f => by
    rw [PMF.integral_eq_sum]
    simp only [hq, smul_eq_mul]
  have hH := (hasSubgaussianMGF_of_mem_Icc (μ := q.toMeasure) (X := g) (a := g ya) (b := g yb)
    (measurable_of_countable g).aemeasurable
    (Filter.Eventually.of_forall fun y => ⟨hya y, hyb y⟩)).mgf_le s
  simp only [mgf, hint] at hH
  refine hH.trans (Real.exp_le_exp.2 ?_)
  have hab : 0 ≤ g yb - g ya := sub_nonneg.2 (hya yb)
  have hc : g yb - g ya ≤ c := hg yb ya
  have e : (((‖g yb - g ya‖₊ / 2) ^ 2 : NNReal) : ℝ) = (g yb - g ya) ^ 2 / 4 := by
    push_cast
    rw [Real.norm_eq_abs, abs_of_nonneg hab]
    ring
  rw [e]
  have h2 : (g yb - g ya) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hab hc 2
  nlinarith [sq_nonneg s, mul_le_mul_of_nonneg_left h2 (sq_nonneg s)]

-- Almost surely, the row of `P` at the state of time `t` is a probability vector.
omit [IsProbabilityMeasure μ] [MeasurableSpace S] [MeasurableSingletonClass S] in
private theorem ae_row [IsFiniteMeasure μ]
    (hP : ∀ t (g : S → ℝ), μ[fun ω => g (X (t + 1) ω) | 𝓕 t] =ᵐ[μ] fun ω => (P *ᵥ g) (X t ω))
    (t : ℕ) : ∀ᵐ ω ∂μ, (∀ y, 0 ≤ P (X t ω) y) ∧ ∑ y, P (X t ω) y = 1 := by
  classical
  have h1 : ∀ y, ∀ᵐ ω ∂μ, 0 ≤ P (X t ω) y := by
    intro y
    have hy := hP t (fun z => if z = y then 1 else 0)
    have hnn := condExp_nonneg (μ := μ) (m := 𝓕 t)
      (f := fun ω => (fun z => if z = y then (1 : ℝ) else 0) (X (t + 1) ω))
      (Filter.Eventually.of_forall fun ω => by
        simp only [Pi.zero_apply]; split_ifs <;> norm_num)
    filter_upwards [hy, hnn] with ω h1 h2
    rw [h1] at h2
    simpa [mulVec, dotProduct] using h2
  have h2 : ∀ᵐ ω ∂μ, ∑ y, P (X t ω) y = 1 := by
    have hy := hP t (fun _ => 1)
    rw [condExp_const (𝓕.le t)] at hy
    filter_upwards [hy] with ω hω
    simpa [mulVec, dotProduct] using hω.symm
  filter_upwards [ae_all_iff.2 h1, h2] with ω h1 h2 using ⟨h1, h2⟩

-- One step of the chain: a bounded `𝓕 t`-measurable factor times `g (X (t + 1))` has the mean of
-- the same factor times `(P g) (X t)`.
omit [IsProbabilityMeasure μ] in
private theorem integral_mul_comp_succ [IsFiniteMeasure μ] (hX : ∀ t, Measurable[𝓕 t] (X t))
    (hP : ∀ t (g : S → ℝ), μ[fun ω => g (X (t + 1) ω) | 𝓕 t] =ᵐ[μ] fun ω => (P *ᵥ g) (X t ω))
    (t : ℕ) {Z : Ω → ℝ} (hZ : Measurable[𝓕 t] Z) {B : ℝ} (hB : ∀ ω, |Z ω| ≤ B) (g : S → ℝ) :
    ∫ ω, Z ω * g (X (t + 1) ω) ∂μ = ∫ ω, Z ω * (P *ᵥ g) (X t ω) ∂μ := by
  have hXm : Measurable (X (t + 1)) := (hX (t + 1)).mono (𝓕.le (t + 1)) le_rfl
  have hgm : Measurable fun ω => g (X (t + 1) ω) := (measurable_of_countable g).comp hXm
  have hZm : Measurable Z := hZ.mono (𝓕.le t) le_rfl
  have hG : Integrable (fun ω => g (X (t + 1) ω)) μ :=
    Integrable.of_bound hgm.aestronglyMeasurable (∑ y, |g y|)
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact abs_le_sum_abs g _)
  have hZG : Integrable (Z * fun ω => g (X (t + 1) ω)) μ := by
    refine Integrable.of_bound (hZm.mul hgm).aestronglyMeasurable (B * ∑ y, |g y|)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, Pi.mul_apply, abs_mul]
    exact mul_le_mul (hB ω) (abs_le_sum_abs g _) (abs_nonneg _) ((abs_nonneg _).trans (hB ω))
  have h1 := condExp_mul_of_stronglyMeasurable_left hZ.stronglyMeasurable hZG hG
  calc ∫ ω, Z ω * g (X (t + 1) ω) ∂μ
      = ∫ ω, (μ[Z * fun ω => g (X (t + 1) ω) | 𝓕 t]) ω ∂μ :=
        (integral_condExp (f := Z * fun ω => g (X (t + 1) ω)) (𝓕.le t)).symm
    _ = ∫ ω, Z ω * (P *ᵥ g) (X t ω) ∂μ := by
        refine integral_congr_ae ?_
        filter_upwards [h1, hP t g] with ω h1 h2
        rw [h1, Pi.mul_apply, h2]

-- The bound on the exponential moment of the sum of the increments.
private theorem integral_exp_mul_le (hX : ∀ t, Measurable[𝓕 t] (X t))
    (hP : ∀ t (g : S → ℝ), μ[fun ω => g (X (t + 1) ω) | 𝓕 t] =ᵐ[μ] fun ω => (P *ᵥ g) (X t ω))
    {h : S → ℝ} {c : ℝ} (hc : ∀ x y, h x - h y ≤ c) (l : ℝ) (n : ℕ) :
    ∫ ω, Real.exp (l * ∑ t ∈ range n, (h (X (t + 1) ω) - (P *ᵥ h) (X t ω))) ∂μ ≤
      Real.exp (n * l ^ 2 * c ^ 2 / 8) := by
  set K := ∑ x, |h x| + ∑ x, |(P *ᵥ h) x| with hK
  have hXm : ∀ s, Measurable (X s) := fun s => (hX s).mono (𝓕.le s) le_rfl
  have hAm : ∀ n, Measurable[𝓕 n]
      fun ω => ∑ t ∈ range n, (h (X (t + 1) ω) - (P *ᵥ h) (X t ω)) := by
    intro n
    refine Finset.measurable_fun_sum _ fun t ht => ?_
    have ht' : t + 1 ≤ n := Finset.mem_range.1 ht
    exact ((measurable_of_countable h).comp ((hX (t + 1)).mono (𝓕.mono ht') le_rfl)).sub
      ((measurable_of_countable (P *ᵥ h)).comp ((hX t).mono (𝓕.mono (by omega)) le_rfl))
  have hAb : ∀ n ω, |∑ t ∈ range n, (h (X (t + 1) ω) - (P *ᵥ h) (X t ω))| ≤ n * K := by
    intro n ω
    calc _ ≤ ∑ t ∈ range n, |h (X (t + 1) ω) - (P *ᵥ h) (X t ω)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ range n, K := sum_le_sum fun t _ =>
          (abs_sub _ _).trans (add_le_add (abs_le_sum_abs h _) (abs_le_sum_abs _ _))
      _ = n * K := by rw [sum_const, card_range, nsmul_eq_mul]
  have hint : ∀ n, Integrable
      (fun ω => Real.exp (l * ∑ t ∈ range n, (h (X (t + 1) ω) - (P *ᵥ h) (X t ω)))) μ :=
    fun n => Integrable.of_bound
      (((hAm n).mono (𝓕.le n) le_rfl).const_mul l).exp.aestronglyMeasurable
      (Real.exp (|l| * (n * K))) (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact abs_exp_mul_le (hAb n ω))
  induction n with
  | zero => simp
  | succ n ih =>
    set A := fun ω => ∑ t ∈ range n, (h (X (t + 1) ω) - (P *ᵥ h) (X t ω)) with hA
    set Z := fun ω => Real.exp (l * A ω) * Real.exp (-(l * (P *ᵥ h) (X n ω))) with hZ
    set φ := fun x => ∑ y, P x y * Real.exp (l * (h y - (P *ᵥ h) x)) with hφ
    have hZm : Measurable[𝓕 n] Z :=
      (((hAm n).const_mul l).exp).mul
        ((((measurable_of_countable (P *ᵥ h)).comp (hX n)).const_mul l).neg.exp)
    have hZb : ∀ ω, |Z ω| ≤ Real.exp (|l| * (n * K)) * ∑ x, |Real.exp (-(l * (P *ᵥ h) x))| := by
      intro ω
      rw [hZ, abs_mul]
      exact mul_le_mul (abs_exp_mul_le (hAb n ω)) (abs_le_sum_abs (fun x =>
        Real.exp (-(l * (P *ᵥ h) x))) _) (abs_nonneg _) (Real.exp_pos _).le
    have e1 : ∀ ω, Real.exp (l * ∑ t ∈ range (n + 1), (h (X (t + 1) ω) - (P *ᵥ h) (X t ω))) =
        Z ω * (fun z => Real.exp (l * h z)) (X (n + 1) ω) := by
      intro ω
      rw [sum_range_succ, hZ]
      simp only
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
    have e2 : ∀ ω, Z ω * (P *ᵥ fun z => Real.exp (l * h z)) (X n ω) =
        Real.exp (l * A ω) * φ (X n ω) := by
      intro ω
      simp only [hZ, hφ, mulVec, dotProduct]
      rw [mul_assoc]
      congr 1
      simp only [Finset.mul_sum]
      refine sum_congr rfl fun y _ => ?_
      rw [mul_left_comm, ← Real.exp_add]
      congr 2
      simp only [mul_sub, Finset.mul_sum]
      ring
    have hφb : ∀ᵐ ω ∂μ, φ (X n ω) ≤ Real.exp (l ^ 2 * c ^ 2 / 8) := by
      filter_upwards [ae_row hP n] with ω hω
      have hH := sum_mul_exp_le_of_law (P (X n ω)) hω.1 hω.2 h hc l
      simpa [hφ, mulVec, dotProduct] using hH
    have hAint : Integrable (fun ω => Real.exp (l * A ω)) μ := hint n
    have hprod : Integrable (fun ω => Real.exp (l * A ω) * φ (X n ω)) μ := by
      refine Integrable.of_bound
        ((((hAm n).mono (𝓕.le n) le_rfl).const_mul l).exp.mul
          ((measurable_of_countable φ).comp (hXm n))).aestronglyMeasurable
        (Real.exp (|l| * (n * K)) * ∑ x, |φ x|) (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (abs_exp_mul_le (hAb n ω)) (abs_le_sum_abs φ _) (abs_nonneg _)
        (Real.exp_pos _).le
    calc ∫ ω, Real.exp (l * ∑ t ∈ range (n + 1), (h (X (t + 1) ω) - (P *ᵥ h) (X t ω))) ∂μ
        = ∫ ω, Z ω * (fun z => Real.exp (l * h z)) (X (n + 1) ω) ∂μ := by simp only [e1]
      _ = ∫ ω, Z ω * (P *ᵥ fun z => Real.exp (l * h z)) (X n ω) ∂μ :=
          integral_mul_comp_succ hX hP n hZm hZb (fun z => Real.exp (l * h z))
      _ = ∫ ω, Real.exp (l * A ω) * φ (X n ω) ∂μ := by simp only [e2]
      _ ≤ ∫ ω, Real.exp (l * A ω) * Real.exp (l ^ 2 * c ^ 2 / 8) ∂μ := by
          refine integral_mono_ae hprod (hAint.mul_const _) ?_
          filter_upwards [hφb] with ω hω
          exact mul_le_mul_of_nonneg_left hω (Real.exp_pos _).le
      _ = (∫ ω, Real.exp (l * A ω) ∂μ) * Real.exp (l ^ 2 * c ^ 2 / 8) := integral_mul_const _ _
      _ ≤ Real.exp (n * l ^ 2 * c ^ 2 / 8) * Real.exp (l ^ 2 * c ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right ih (Real.exp_pos _).le
      _ = Real.exp ((n + 1 : ℕ) * l ^ 2 * c ^ 2 / 8) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring

/-- **Let $X$ be a finite-state process adapted to $(\mathcal{F}_t)$, with conditional law
$P(X_t,\cdot)$ for $X_{t+1}$ given $\mathcal{F}_t$. If $h - Ph = f - m$ and $h(x) - h(y) \le c$ for
all $x,y$, then $\sum_{t<n} f(X_t) - nm$ is $h(X_0) - h(X_n)$ plus a sum $M_n$ with $\mathbb{E}
e^{\lambda M_n} \le e^{n\lambda^2 c^2/8}$ for all real $\lambda$. Each tail of the centered sum at
distance $c+u$ has probability at most $e^{-2u^2/(nc^2)}$ for $u \ge 0$, read as $1$ if $nc^2 =
0$.** Let $E$ be a finite set whose points are measurable, $P$ a real matrix indexed by $E \times E$
and $(Pg)(x) = \sum_{y} P(x, y)\, g(y)$ for $g : E \to \mathbb{R}$. Let $(\Omega, \mu)$ be a
probability space with a filtration $(\mathcal{F}_t)_{t \in \mathbb{N}}$ and, for every $t$, an
$\mathcal{F}_t$-measurable map $X_t : \Omega \to E$ such that $\mathbb{E}[g(X_{t+1}) \mid
\mathcal{F}_t] = (Pg)(X_t)$ almost surely for every $t$ and every $g$. Let $f, h : E \to \mathbb{R}$
and $m, c \in \mathbb{R}$ with $h(x) - (Ph)(x) = f(x) - m$ and $h(x) - h(y) \le c$ for all $x, y \in
E$. Write $S_n = \sum_{t < n} f(X_t)$ and $M_n = \sum_{t < n} \bigl(h(X_{t+1}) - (Ph)(X_t)\bigr)$.
Then for every $n \in \mathbb{N}$:

1. $S_n - nm = h(X_0) - h(X_n) + M_n$ at every point of $\Omega$;
2. $\mathbb{E}\bigl[e^{\lambda M_n}\bigr] \le e^{n \lambda^2 c^2 / 8}$ for every
   $\lambda \in \mathbb{R}$;
3. $\mu(S_n - nm \ge c + u) \le \exp\bigl(-2u^2/(n c^2)\bigr)$ for every $u \ge 0$;
4. $\mu(S_n - nm \le -(c + u)) \le \exp\bigl(-2u^2/(n c^2)\bigr)$ for every $u \ge 0$.

With the convention $x / 0 = 0$, the bounds in items 3 and 4 are $1$ when $n = 0$ or $c = 0$.

Source: item 1 is the Poisson decomposition used by P. W. Glynn and D. Ormoneit, *Hoeffding's
inequality for uniformly ergodic Markov chains*, Statistics and Probability Letters 56 (2002), who
obtain a tail bound under a minorization condition with other constants. Item 2 uses the martingale
bounded differences argument of C. McDiarmid, *On the method of bounded differences*, Surveys in
Combinatorics 1989, London Mathematical Society Lecture Note Series 141, Cambridge University Press
(1989). Given the past, each increment has mean zero and lies almost surely in an interval of length
$c$. The exponential moment bound in item 2 follows by iterating the one-step lemma of W. Hoeffding,
*Probability inequalities for sums of bounded random variables*, Journal of the American Statistical
Association 58 (1963). Items 3 and 4 follow from item 2 and $|h(X_0) - h(X_n)| \le c$, as in the
proof of Glynn and Ormoneit for the solution that they construct. Derived here: items 3 and 4 for
every solution and every bound $c$ on its differences, with their proofs. -/
theorem poisson_concentration (hX : ∀ t, Measurable[𝓕 t] (X t))
    (hP : ∀ t (g : S → ℝ), μ[fun ω => g (X (t + 1) ω) | 𝓕 t] =ᵐ[μ] fun ω => (P *ᵥ g) (X t ω))
    {f h : S → ℝ} {m c : ℝ} (hpois : ∀ x, h x - (P *ᵥ h) x = f x - m)
    (hc : ∀ x y, h x - h y ≤ c) (n : ℕ) :
    (∀ ω, ∑ t ∈ range n, f (X t ω) - n * m =
        h (X 0 ω) - h (X n ω) + ∑ t ∈ range n, (h (X (t + 1) ω) - (P *ᵥ h) (X t ω))) ∧
    (∀ l : ℝ, ∫ ω, Real.exp (l * ∑ t ∈ range n, (h (X (t + 1) ω) - (P *ᵥ h) (X t ω))) ∂μ ≤
        Real.exp (n * l ^ 2 * c ^ 2 / 8)) ∧
    (∀ u, 0 ≤ u → μ.real {ω | c + u ≤ ∑ t ∈ range n, f (X t ω) - n * m} ≤
        Real.exp (-2 * u ^ 2 / (n * c ^ 2))) ∧
    (∀ u, 0 ≤ u → μ.real {ω | ∑ t ∈ range n, f (X t ω) - n * m ≤ -(c + u)} ≤
        Real.exp (-2 * u ^ 2 / (n * c ^ 2))) := by
  set M := fun ω => ∑ t ∈ range n, (h (X (t + 1) ω) - (P *ᵥ h) (X t ω)) with hM
  have hid : ∀ ω, ∑ t ∈ range n, f (X t ω) - n * m = h (X 0 ω) - h (X n ω) + M ω := by
    intro ω
    have e : ∀ t, f (X t ω) - m =
        (h (X t ω) - h (X (t + 1) ω)) + (h (X (t + 1) ω) - (P *ᵥ h) (X t ω)) :=
      fun t => by rw [← hpois]; ring
    have := sum_congr rfl fun t (_ : t ∈ range n) => e t
    rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, sum_add_distrib,
      sum_range_sub'] at this
    simp only [hM]
    linarith
  have hmgf : ∀ l : ℝ, ∫ ω, Real.exp (l * M ω) ∂μ ≤ Real.exp (n * l ^ 2 * c ^ 2 / 8) :=
    fun l => integral_exp_mul_le hX hP hc l n
  have hXm : ∀ s, Measurable (X s) := fun s => (hX s).mono (𝓕.le s) le_rfl
  have hMm : Measurable M := Finset.measurable_fun_sum _ fun t _ =>
    ((measurable_of_countable h).comp (hXm (t + 1))).sub
      ((measurable_of_countable (P *ᵥ h)).comp (hXm t))
  have hMb : ∀ ω, |M ω| ≤ n * (∑ x, |h x| + ∑ x, |(P *ᵥ h) x|) := by
    intro ω
    calc _ ≤ ∑ t ∈ range n, |h (X (t + 1) ω) - (P *ᵥ h) (X t ω)| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ t ∈ range n, (∑ x, |h x| + ∑ x, |(P *ᵥ h) x|) := sum_le_sum fun t _ =>
          (abs_sub _ _).trans (add_le_add (abs_le_sum_abs h _) (abs_le_sum_abs _ _))
      _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]
  have hint : ∀ l : ℝ, Integrable (fun ω => Real.exp (l * M ω)) μ :=
    fun l => Integrable.of_bound (hMm.const_mul l).exp.aestronglyMeasurable
      (Real.exp (|l| * (n * (∑ x, |h x| + ∑ x, |(P *ᵥ h) x|))))
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]
        exact abs_exp_mul_le (hMb ω))
  have hexp : ∀ u : ℝ, -(4 * u / (n * c ^ 2)) * u + n * (4 * u / (n * c ^ 2)) ^ 2 * c ^ 2 / 8 =
      -2 * u ^ 2 / (n * c ^ 2) := by
    intro u
    rcases eq_or_ne ((n : ℝ) * c ^ 2) 0 with hz | hz
    · simp [hz]
    · field_simp
      ring
  refine ⟨hid, hmgf, fun u hu => ?_, fun u hu => ?_⟩
  · have hlam : 0 ≤ 4 * u / (n * c ^ 2) := div_nonneg (by linarith) (by positivity)
    have hsub : {ω | c + u ≤ ∑ t ∈ range n, f (X t ω) - n * m} ⊆ {ω | u ≤ M ω} := by
      intro ω hω
      have h1 := hid ω
      have h2 := hc (X 0 ω) (X n ω)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith
    calc _ ≤ μ.real {ω | u ≤ M ω} := measureReal_mono hsub
      _ ≤ Real.exp (-(4 * u / (n * c ^ 2)) * u) * mgf M μ (4 * u / (n * c ^ 2)) :=
          measure_ge_le_exp_mul_mgf u hlam (hint _)
      _ ≤ Real.exp (-(4 * u / (n * c ^ 2)) * u) *
            Real.exp (n * (4 * u / (n * c ^ 2)) ^ 2 * c ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left (hmgf _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, hexp]
  · have hlam : 0 ≤ 4 * u / (n * c ^ 2) := div_nonneg (by linarith) (by positivity)
    have hsub : {ω | ∑ t ∈ range n, f (X t ω) - n * m ≤ -(c + u)} ⊆ {ω | u ≤ -M ω} := by
      intro ω hω
      have h1 := hid ω
      have h2 := hc (X n ω) (X 0 ω)
      simp only [Set.mem_ofPred_eq] at hω ⊢
      linarith
    have hmgf' : mgf (fun ω => -M ω) μ (4 * u / (n * c ^ 2)) ≤
        Real.exp (n * (4 * u / (n * c ^ 2)) ^ 2 * c ^ 2 / 8) := by
      have := hmgf (-(4 * u / (n * c ^ 2)))
      rw [neg_sq] at this
      refine le_of_eq_of_le ?_ this
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only
      congr 1
      ring
    have hint' : Integrable (fun ω => Real.exp (4 * u / (n * c ^ 2) * -M ω)) μ := by
      simpa [mul_neg, neg_mul] using hint (-(4 * u / (n * c ^ 2)))
    calc _ ≤ μ.real {ω | u ≤ -M ω} := measureReal_mono hsub
      _ ≤ Real.exp (-(4 * u / (n * c ^ 2)) * u) * mgf (fun ω => -M ω) μ (4 * u / (n * c ^ 2)) :=
          measure_ge_le_exp_mul_mgf u hlam hint'
      _ ≤ Real.exp (-(4 * u / (n * c ^ 2)) * u) *
            Real.exp (n * (4 * u / (n * c ^ 2)) ^ 2 * c ^ 2 / 8) :=
          mul_le_mul_of_nonneg_left hmgf' (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add, hexp]

/-- **Let $X$ be a finite-state process adapted to $(\mathcal{F}_t)$, with conditional law
$P(X_t,\cdot)$ for $X_{t+1}$ given $\mathcal{F}_t$. If $h - Ph = f - m$ and $h(x) - h(y) \le c$ for
all $x,y$, then for $n \ge 1$ and $\delta > 0$ the average $\frac{1}{n}\sum_{t<n} f(X_t)$ is within
$c\,(1/n + \sqrt{\log(2/\delta)/(2n)})$ of $m$ with probability at least $1-\delta$.** Let $E$ be a
finite set whose points are measurable, $P$ a real matrix indexed by $E \times E$ and $(Pg)(x) =
\sum_{y} P(x, y)\, g(y)$ for $g : E \to \mathbb{R}$. Let $(\Omega, \mu)$ be a probability space with
a filtration $(\mathcal{F}_t)_{t \in \mathbb{N}}$ and, for every $t$, an $\mathcal{F}_t$-measurable
map $X_t : \Omega \to E$ such that $\mathbb{E}[g(X_{t+1}) \mid \mathcal{F}_t] = (Pg)(X_t)$ almost
surely for every $t$ and every $g$. Let $f, h : E \to \mathbb{R}$ and $m, c \in \mathbb{R}$ with
$h(x) - (Ph)(x) = f(x) - m$ and $h(x) - h(y) \le c$ for all $x, y \in E$, and write $S_n = \sum_{t <
n} f(X_t)$. Then for every $n \ge 1$ and every $\delta > 0$,

$$\mu\Bigl(\Bigl|\frac{S_n}{n} - m\Bigr| \le c \Bigl(\frac{1}{n} +
\sqrt{\frac{\log(2/\delta)}{2n}}\Bigr)\Bigr) \ge 1 - \delta.$$

The square root of a negative number is $0$ here; this occurs only for $\delta > 2$, where the
bound $1 - \delta$ is negative.

Source: the method is that of P. W. Glynn and D. Ormoneit, *Hoeffding's inequality for uniformly
ergodic Markov chains*, Statistics and Probability Letters 56 (2002), who prove a tail bound for the
average of a uniformly ergodic chain under a minorization condition, with other constants. Derived
here: this bound, with its proof. -/
theorem average_concentration (hX : ∀ t, Measurable[𝓕 t] (X t))
    (hP : ∀ t (g : S → ℝ), μ[fun ω => g (X (t + 1) ω) | 𝓕 t] =ᵐ[μ] fun ω => (P *ᵥ g) (X t ω))
    {f h : S → ℝ} {m c : ℝ} (hpois : ∀ x, h x - (P *ᵥ h) x = f x - m)
    (hc : ∀ x y, h x - h y ≤ c) {n : ℕ} (hn : 1 ≤ n) {δ : ℝ} (hδ : 0 < δ) :
    1 - δ ≤ μ.real {ω | |(∑ t ∈ range n, f (X t ω)) / n - m| ≤
      c * (1 / n + Real.sqrt (Real.log (2 / δ) / (2 * n)))} := by
  obtain ⟨ω₀⟩ := nonempty_of_isProbabilityMeasure μ
  have hc0 : 0 ≤ c := by simpa using hc (X 0 ω₀) (X 0 ω₀)
  set good := {ω | |(∑ t ∈ range n, f (X t ω)) / n - m| ≤
      c * (1 / n + Real.sqrt (Real.log (2 / δ) / (2 * n)))} with hgood
  have key : μ.real goodᶜ ≤ δ → 1 - δ ≤ μ.real good := by
    intro hs
    have h1 : μ.real (Set.univ : Set Ω) ≤ μ.real good + μ.real goodᶜ := by
      rw [← Set.union_compl_self good]
      exact measureReal_union_le good goodᶜ
    rw [probReal_univ] at h1
    linarith
  rcases le_or_gt 1 δ with hδ1 | hδ1
  · linarith [measureReal_nonneg (μ := μ) (s := good)]
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hid := (poisson_concentration hX hP hpois hc n).1
  apply key
  rcases hc0.eq_or_lt with hc0 | hcpos
  · -- `c = 0`: `h` is constant and the sum equals `n m` almost surely.
    have hconst : ∀ x y, h x = h y := fun x y =>
      le_antisymm (by linarith [hc x y]) (by linarith [hc y x])
    have hrow : ∀ᵐ ω ∂μ, ∀ t, ∑ y, P (X t ω) y = 1 :=
      ae_all_iff.2 fun t => (ae_row hP t).mono fun ω h => h.2
    have hae : ∀ᵐ ω ∂μ, ω ∈ good := by
      filter_upwards [hrow] with ω hω
      have hD : ∀ t, h (X (t + 1) ω) - (P *ᵥ h) (X t ω) = 0 := by
        intro t
        have : (P *ᵥ h) (X t ω) = h (X (t + 1) ω) := by
          simp only [mulVec, dotProduct, hconst _ (X (t + 1) ω), ← sum_mul, hω t, one_mul]
        rw [this, sub_self]
      have hS : ∑ t ∈ range n, f (X t ω) - n * m = 0 := by
        rw [hid ω, hconst (X 0 ω) (X n ω), sum_congr rfl fun t _ => hD t]
        simp
      have : (∑ t ∈ range n, f (X t ω)) / n - m = 0 := by
        rw [div_sub' hn0.ne', hS, zero_div]
      simp only [hgood, Set.mem_ofPred_eq, this, abs_zero, ← hc0, zero_mul, le_refl]
    have : μ goodᶜ = 0 := ae_iff.1 hae
    rw [measureReal_def, this, ENNReal.toReal_zero]
    exact hδ.le
  · set L := Real.log (2 / δ) with hL
    have hL0 : 0 < L := Real.log_pos (by rw [lt_div_iff₀ hδ]; linarith)
    set u := c * Real.sqrt (n * L / 2) with hu
    have hu0 : 0 ≤ u := mul_nonneg hc0 (Real.sqrt_nonneg _)
    obtain ⟨-, -, hup, hlow⟩ := poisson_concentration hX hP hpois hc n
    have hval : Real.exp (-2 * u ^ 2 / (n * c ^ 2)) = δ / 2 := by
      have hu2 : u ^ 2 = c ^ 2 * (n * L / 2) := by
        rw [hu, mul_pow, Real.sq_sqrt (by positivity)]
      have : -2 * u ^ 2 / (n * c ^ 2) = -L := by
        rw [hu2]; field_simp
      rw [this, Real.exp_neg, hL, Real.exp_log (by positivity)]
      field_simp
    have hroot : n * Real.sqrt (L / (2 * n)) = Real.sqrt (n * L / 2) := by
      have e : n * L / 2 = L / (2 * n) * n ^ 2 := by field_simp
      rw [e, Real.sqrt_mul' _ (by positivity), Real.sqrt_sq hn0.le, mul_comm]
    have hsub : goodᶜ ⊆ {ω | c + u ≤ ∑ t ∈ range n, f (X t ω) - n * m} ∪
        {ω | ∑ t ∈ range n, f (X t ω) - n * m ≤ -(c + u)} := by
      intro ω hω
      simp only [hgood, Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hω
      have e1 : n * (c * (1 / n + Real.sqrt (L / (2 * n)))) = c + u := by
        rw [hu, ← hroot]; field_simp
      have e2 : n * |(∑ t ∈ range n, f (X t ω)) / n - m| = |∑ t ∈ range n, f (X t ω) - n * m| := by
        rw [← abs_of_pos hn0, ← abs_mul, abs_of_pos hn0, mul_sub, mul_div_cancel₀ _ hn0.ne']
      have hlt : c + u < |∑ t ∈ range n, f (X t ω) - n * m| := by
        rw [← e1, ← e2]
        exact mul_lt_mul_of_pos_left hω hn0
      rcases le_or_gt 0 (∑ t ∈ range n, f (X t ω) - n * m) with hs | hs
      · left
        rw [abs_of_nonneg hs] at hlt
        exact hlt.le
      · right
        rw [abs_of_neg hs] at hlt
        simp only [Set.mem_ofPred_eq]
        linarith
    calc μ.real goodᶜ ≤ μ.real ({ω | c + u ≤ ∑ t ∈ range n, f (X t ω) - n * m} ∪
          {ω | ∑ t ∈ range n, f (X t ω) - n * m ≤ -(c + u)}) := measureReal_mono hsub
      _ ≤ μ.real {ω | c + u ≤ ∑ t ∈ range n, f (X t ω) - n * m} +
          μ.real {ω | ∑ t ∈ range n, f (X t ω) - n * m ≤ -(c + u)} := measureReal_union_le _ _
      _ ≤ δ / 2 + δ / 2 := add_le_add ((hup u hu0).trans hval.le) ((hlow u hu0).trans hval.le)
      _ = δ := by ring

/-- **If $X$ is a Markov chain with respect to $(\mathcal{F}_t)$ with transition kernel $\kappa$ on
a finite set $E$ whose points are measurable, then $X$ is adapted and $\mathbb{E}[g(X_{t+1}) \mid
\mathcal{F}_t] = \sum_y \kappa(X_t, \{y\})\,g(y)$ almost surely for every $t$ and every $g : E \to
\mathbb{R}$.** Let $E$ be a finite set whose points are measurable, $\kappa$ a Markov kernel from
$E$ to $E$, $(\Omega, \mu)$ a probability space with a filtration $(\mathcal{F}_t)_{t \in
\mathbb{N}}$, and $X_t : \Omega \to E$ maps adapted to it such that $\mu(X_{t+1} \in B \mid
\mathcal{F}_t) = \kappa(X_t, B)$ almost surely for every $t$ and every measurable $B \subseteq E$.
Let $P(x, y) = \kappa(x, \{y\})$. Then every $X_t$ is $\mathcal{F}_t$-measurable and, for every $t
\in \mathbb{N}$ and every $g : E \to \mathbb{R}$, $\mathbb{E}[g(X_{t+1}) \mid \mathcal{F}_t] =
\sum_{y} P(X_t, y)\, g(y)$ almost surely.

Source: adaptedness is part of the Markov chain hypothesis. The conditional expectation formula is
the one-step Chapman–Kolmogorov equation for bounded measurable functions of a Markov chain,
`MarkovChainFunctionCK.IsMarkovChain.condExp_one_step_eq_integral`, specialized to a finite set,
with the kernel integral written as a sum. -/
theorem isMarkovChain_condExp {κ : ProbabilityTheory.Kernel S S} [IsMarkovKernel κ]
    (hMC : MarkovChainChapmanKolmogorov.IsMarkovChain X 𝓕 κ μ) :
    (∀ t, Measurable[𝓕 t] (X t)) ∧
    ∀ t (g : S → ℝ), μ[fun ω => g (X (t + 1) ω) | 𝓕 t] =ᵐ[μ]
      fun ω => ((Matrix.of fun x y => (κ x {y}).toReal) *ᵥ g) (X t ω) := by
  refine ⟨fun t => hMC.adapted t, fun t g => ?_⟩
  have hg : StronglyMeasurable g := (measurable_of_countable g).stronglyMeasurable
  have hgb : ∃ C, ∀ y, ‖g y‖ ≤ C :=
    ⟨∑ y, ‖g y‖, fun y => single_le_sum (fun i _ => norm_nonneg (g i)) (mem_univ y)⟩
  refine (MarkovChainFunctionCK.IsMarkovChain.condExp_one_step_eq_integral hMC t hg hgb).trans
    (Filter.Eventually.of_forall fun ω => ?_)
  simp only [mulVec, dotProduct, Matrix.of_apply]
  rw [integral_fintype Integrable.of_finite]
  simp only [measureReal_def, smul_eq_mul]

end Process

/-- **If the rows of a real matrix $P$ sum to $1$ and any two rows are at total variation
distance at most $\alpha$, then every solution of $h - Ph = f - m$ satisfies
$h(x) - h(y) \le D/(1 - \alpha)$ when $\alpha < 1$ and $f(x) - f(y) \le D$ for all $x, y$, and
$h(x) - h(y) = f(x) - f(y)$ when $\alpha = 0$.** Let $E$ be a finite set, $P$ a real matrix
indexed by $E \times E$ with $\sum_{y} P(x, y) = 1$ for every $x$, and
$(Pg)(x) = \sum_{y} P(x, y)\, g(y)$ for $g : E \to \mathbb{R}$. For $p, q : E \to \mathbb{R}$ let
$d_{TV}(p, q) = \frac{1}{2} \sum_{y} |p(y) - q(y)|$, and let $\alpha \in \mathbb{R}$ with
$d_{TV}(P(x, \cdot), P(x', \cdot)) \le \alpha$ for all $x, x' \in E$. Let
$f, h : E \to \mathbb{R}$ and $m, D \in \mathbb{R}$ with $h(x) - (Ph)(x) = f(x) - m$ and
$f(x) - f(y) \le D$ for all $x, y \in E$. Then:

1. if $\alpha < 1$, then $h(x) - h(y) \le D / (1 - \alpha)$ for all $x, y \in E$;
2. if $\alpha = 0$, then $h(x) - h(y) = f(x) - f(y)$ for all $x, y \in E$.

When $E$ is nonempty, taking $D = \max f - \min f$ in item 1 gives $\max h - \min h \le (\max f -
\min f)/(1 - \alpha)$ for $\alpha < 1$. Item 2 gives $\max h - \min h = \max f - \min f$ for
$\alpha = 0$ on a nonempty $E$.

Source: for a stochastic matrix on a nonempty finite set, the largest total variation distance
between two rows is Dobrushin's contraction coefficient: Y. Polyanskiy and Y. Wu, *Information
Theory: From Coding to Learning*, Cambridge University Press (2025), Theorem 33.4; R. L. Dobrushin,
*Central limit theorem for nonstationary Markov chains. I*, Theory of Probability and Its
Applications 1 (1956). Derived here: the two conclusions for the Poisson equation with real rows of
total $1$, with their proofs. -/
theorem poisson_span_le {P : Matrix S S ℝ} (hsum : ∀ x, ∑ y, P x y = 1) {α : ℝ}
    (hα : ∀ x x', tvDist (P x) (P x') ≤ α) {f h : S → ℝ} {m D : ℝ}
    (hpois : ∀ x, h x - (P *ᵥ h) x = f x - m) (hD : ∀ x y, f x - f y ≤ D) :
    (α < 1 → ∀ x y, h x - h y ≤ D / (1 - α)) ∧ (α = 0 → ∀ x y, h x - h y = f x - f y) := by
  refine ⟨fun hα1 x y => ?_, fun hα0 x y => ?_⟩
  · have : Nonempty S := ⟨x⟩
    obtain ⟨xM, hxM⟩ := Finite.exists_max h
    obtain ⟨xm, hxm⟩ := Finite.exists_min h
    have hall : ∀ a b, h a - h b ≤ h xM - h xm := fun a b => by linarith [hxM a, hxm b]
    have hstep := mulVec_diff_le hsum hα hall xM xm
    have hCle : h xM - h xm ≤ D + α * (h xM - h xm) := by
      linarith [hpois xM, hpois xm, hD xM xm]
    have h1α : 0 < 1 - α := by linarith
    have hC : h xM - h xm ≤ D / (1 - α) := by
      rw [le_div_iff₀ h1α]
      linarith
    exact (hall x y).trans hC
  · have hrow : ∀ z, P x z = P y z := by
      intro z
      have h0 : tvDist (P x) (P y) ≤ 0 := hα0 ▸ hα x y
      have hsum0 : ∑ w, |P x w - P y w| = 0 := by
        refine le_antisymm ?_ (sum_nonneg fun w _ => abs_nonneg _)
        rw [tvDist] at h0
        linarith
      exact sub_eq_zero.1 (abs_eq_zero.1
        ((sum_eq_zero_iff_of_nonneg fun w _ => abs_nonneg (P x w - P y w)).1 hsum0 z (mem_univ z)))
    have hPh : (P *ᵥ h) x = (P *ᵥ h) y := by
      simp only [mulVec, dotProduct, hrow]
    linarith [hpois x, hpois y]

/-- **If $P$ is a stochastic matrix on a nonempty finite set and any two rows are at total variation
distance at most $\alpha < 1$, then $P$ has a stationary law $\pi$, every real vector $v$ of total
$1$ with $vP = v$ equals $\pi$, the equation $h - Ph = f - \pi(f)$ has a solution, and every
solution of $h - Ph = f - m$ has $m = \pi(f)$.** Let $E$ be a nonempty finite set, $P$ a matrix
indexed by $E \times E$ with nonnegative entries and $\sum_{y} P(x, y) = 1$ for every $x$, and write
$(Pg)(x) = \sum_{y} P(x, y)\, g(y)$ and $(vP)(y) = \sum_{x} v(x) P(x, y)$. For $p, q : E \to
\mathbb{R}$ let $d_{TV}(p, q) = \frac{1}{2} \sum_{y} |p(y) - q(y)|$, and let $\alpha < 1$ with
$d_{TV}(P(x, \cdot), P(x', \cdot)) \le \alpha$ for all $x, x' \in E$. Let $f : E \to \mathbb{R}$.
Then there is $\pi : E \to \mathbb{R}$, with $\pi(f) = \sum_{y} \pi(y) f(y)$, such that:

1. $\pi(y) \ge 0$ for every $y$, $\sum_{y} \pi(y) = 1$ and $\pi P = \pi$;
2. every $\pi' : E \to \mathbb{R}$ with $\sum_{y} \pi'(y) = 1$ and $\pi' P = \pi'$ equals $\pi$;
3. some $h : E \to \mathbb{R}$ satisfies $h(x) - (Ph)(x) = f(x) - \pi(f)$ for every $x$;
4. every $m \in \mathbb{R}$ and $h : E \to \mathbb{R}$ with $h(x) - (Ph)(x) = f(x) - m$ for every
   $x$ satisfy $m = \pi(f)$.

Source: for vectors $\pi'$ with nonnegative entries, item 2 follows from Dobrushin's contraction
(not formalized): Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, Cambridge
University Press (2025), Theorem 33.4; R. L. Dobrushin, *Central limit theorem for nonstationary
Markov chains. I*, Theory of Probability and Its Applications 1 (1956). For real vectors of total
$1$ fixed by $P$, item 2 then follows because, when the stationary law is unique, every real vector
fixed by $P$ is a multiple of it. Item 3 uses the existence of a solution of the Poisson equation
for a centred function when the stationary law is unique. Derived here: the contraction application
to stationary probability vectors and the identification of $m$ in item 4. -/
theorem exists_poisson_of_tvDist_lt_one [Nonempty S] [DecidableEq S] {P : Matrix S S ℝ}
    (hP : P ∈ rowStochastic ℝ S) {α : ℝ} (hα : ∀ x x', tvDist (P x) (P x') ≤ α) (hα1 : α < 1)
    (f : S → ℝ) :
    ∃ π : S → ℝ, ((∀ y, 0 ≤ π y) ∧ ∑ y, π y = 1 ∧ π ᵥ* P = π) ∧
      (∀ π' : S → ℝ, ∑ y, π' y = 1 → π' ᵥ* P = π' → π' = π) ∧
      (∃ h : S → ℝ, ∀ x, h x - (P *ᵥ h) x = f x - π ⬝ᵥ f) ∧
      ∀ (m : ℝ) (h : S → ℝ), (∀ x, h x - (P *ᵥ h) x = f x - m) → m = π ⬝ᵥ f := by
  obtain ⟨π, hπ0, hπ1, hπP⟩ := FiniteMarkovChainConvergence.exists_stationary hP
  have hsum : ∀ x, ∑ y, P x y = 1 := (mem_rowStochastic_iff_sum.1 hP).2
  have hconst : ∀ v : S → ℝ, ∑ y, v y = 1 → ∀ a : ℝ, v ⬝ᵥ (fun _ => a) = a := by
    intro v hv a
    simp only [dotProduct, ← sum_mul, hv, one_mul]
  have huniq_prob : ∀ π' : S → ℝ, (∀ y, 0 ≤ π' y) → ∑ y, π' y = 1 →
      π' ᵥ* P = π' → π' = π := by
    intro π' _ h1 hst
    let g : S → ℝ := fun y => if 0 < π' y - π y then 1 else 0
    have hg : ∀ y y', g y - g y' ≤ 1 := fun y y' => by
      simp only [g]; split_ifs <;> norm_num
    have hdot : ∑ y, (π' y - π y) * g y = ∑ y, (π' y - π y) * (P *ᵥ g) y := by
      have e1 : π' ⬝ᵥ (P *ᵥ g) = π' ⬝ᵥ g := by rw [dotProduct_mulVec, hst]
      have e2 : π ⬝ᵥ (P *ᵥ g) = π ⬝ᵥ g := by rw [dotProduct_mulVec, hπP]
      simp only [dotProduct] at e1 e2
      simp only [sub_mul, sum_sub_distrib, e1, e2]
    have hK := sum_diff_mul_le π' π (P *ᵥ g) (by rw [h1, hπ1]) (mulVec_diff_le hsum hα hg)
    have htv : ∑ y, (π' y - π y) * g y = tvDist π' π := by
      rw [← sum_max_eq_tvDist π' π (by rw [h1, hπ1])]
      refine sum_congr rfl fun y _ => ?_
      simp only [g]
      split_ifs with hy
      · rw [max_eq_left hy.le, mul_one]
      · rw [max_eq_right (not_lt.1 hy), mul_zero]
    have htv0 : 0 ≤ tvDist π' π := by rw [tvDist]; positivity
    have hle : tvDist π' π ≤ α * 1 * tvDist π' π := (htv.symm.trans hdot).le.trans hK
    have htv1 : tvDist π' π ≤ 0 := by nlinarith
    have hzero : ∑ y, |π' y - π y| = 0 := by
      refine le_antisymm ?_ (sum_nonneg fun y _ => abs_nonneg _)
      rw [tvDist] at htv1
      linarith
    funext y
    exact sub_eq_zero.1 (abs_eq_zero.1
      ((sum_eq_zero_iff_of_nonneg fun z _ => abs_nonneg (π' z - π z)).1 hzero y (mem_univ y)))
  have huniq : ∀ π' : S → ℝ, ∑ y, π' y = 1 → π' ᵥ* P = π' → π' = π := by
    intro π' h1 hst
    simpa [h1] using
      (MathlibExt.Probability.eq_smul_of_vecMul_eq_self hP huniq_prob hst)
  have hf : π ⬝ᵥ (f - fun _ => π ⬝ᵥ f) = 0 := by
    rw [dotProduct_sub, hconst π hπ1, sub_self]
  obtain ⟨h, hh⟩ := exists_sub_mulVec_eq hP ⟨hπ1, hπP⟩ (fun v _ hv1 hvP => huniq v hv1 hvP) hf
  refine ⟨π, ⟨hπ0, hπ1, hπP⟩, huniq, ⟨h, fun x => by simpa using congrFun hh x⟩, ?_⟩
  intro m h' hh'
  have hfun : π ⬝ᵥ (h' - P *ᵥ h') = π ⬝ᵥ (f - fun _ => m) := by
    congr 1
    funext x
    simp [hh' x]
  rw [dotProduct_sub, dotProduct_mulVec, hπP, sub_self, dotProduct_sub, hconst π hπ1] at hfun
  linarith

/-- **If $P$ is a stochastic matrix on a finite set with exactly one stationary law $\kappa$, then
for every real function $f$ on that set there is $C \ge 0$ such that every Markov chain $X$ with
transition matrix $P$, from any start, satisfies $|\frac{1}{n}\sum_{t<n} f(X_t) - \kappa(f)| \le
C\,(1/n + \sqrt{\log(2/\delta)/(2n)})$ with probability at least $1 - \delta$, for every $n \ge 1$
and every $\delta > 0$.** Let $E$ be a finite set whose points are measurable, $P$ a matrix indexed
by $E \times E$ with nonnegative entries and $\sum_{y} P(x, y) = 1$ for every $x$, and write
$(Pg)(x) = \sum_{y} P(x, y)\, g(y)$ and $(vP)(y) = \sum_{x} v(x) P(x, y)$. Let $\kappa : E \to
\mathbb{R}$ with $\sum_{y} \kappa(y) = 1$ and $\kappa P = \kappa$, such that every $v : E \to
\mathbb{R}$ with $v \ge 0$, $\sum_{y} v(y) = 1$ and $vP = v$ equals $\kappa$. Let $f : E \to
\mathbb{R}$ and $\kappa(f) = \sum_{y} \kappa(y) f(y)$. Then there is $C \ge 0$ with the following
property. Let $(\Omega, \mu)$ be a probability space with a filtration $(\mathcal{F}_t)_{t \in
\mathbb{N}}$ and, for every $t$, an $\mathcal{F}_t$-measurable map $X_t : \Omega \to E$ such that
$\mathbb{E}[g(X_{t+1}) \mid \mathcal{F}_t] = (Pg)(X_t)$ almost surely for every $t$ and every $g : E
\to \mathbb{R}$, and write $S_n = \sum_{t < n} f(X_t)$. Then for every $n \ge 1$ and every $\delta >
0$,

$$\mu\Bigl(\Bigl|\frac{S_n}{n} - \kappa(f)\Bigr| \le C \Bigl(\frac{1}{n} +
\sqrt{\frac{\log(2/\delta)}{2n}}\Bigr)\Bigr) \ge 1 - \delta,$$

where the square root of a negative number is $0$. The matrix $P$ may be periodic.

Source: derived here, with its proof. The method, a solution of the Poisson equation and a sum of
martingale increments, is that of P. W. Glynn and D. Ormoneit, *Hoeffding's inequality for uniformly
ergodic Markov chains*, Statistics and Probability Letters 56 (2002), who assume a minorization
condition. -/
theorem exists_average_concentration [MeasurableSpace S] [MeasurableSingletonClass S]
    [DecidableEq S] {P : Matrix S S ℝ} (hP : P ∈ rowStochastic ℝ S) {κ : S → ℝ}
    (hκ : ∑ s, κ s = 1 ∧ κ ᵥ* P = κ)
    (huniq : ∀ v : S → ℝ, (∀ s, 0 ≤ v s) → ∑ s, v s = 1 → v ᵥ* P = v → v = κ) (f : S → ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type u} [mΩ : MeasurableSpace Ω] (μ : Measure Ω)
      [IsProbabilityMeasure μ] (𝓕 : Filtration ℕ mΩ) (X : ℕ → Ω → S),
      (∀ t, Measurable[𝓕 t] (X t)) →
      (∀ t (g : S → ℝ), μ[fun ω => g (X (t + 1) ω) | 𝓕 t] =ᵐ[μ] fun ω => (P *ᵥ g) (X t ω)) →
      ∀ n : ℕ, 1 ≤ n → ∀ δ : ℝ, 0 < δ →
        1 - δ ≤ μ.real {ω | |(∑ t ∈ range n, f (X t ω)) / n - κ ⬝ᵥ f| ≤
          C * (1 / n + Real.sqrt (Real.log (2 / δ) / (2 * n)))} := by
  have hf : κ ⬝ᵥ (f - fun _ => κ ⬝ᵥ f) = 0 := by
    rw [dotProduct_sub]
    have : κ ⬝ᵥ (fun _ => κ ⬝ᵥ f) = κ ⬝ᵥ f := by
      simp only [dotProduct, ← sum_mul, hκ.1, one_mul]
    rw [this, sub_self]
  obtain ⟨h, hh⟩ := exists_sub_mulVec_eq hP hκ huniq hf
  have hpois : ∀ x, h x - (P *ᵥ h) x = f x - κ ⬝ᵥ f := fun x => by simpa using congrFun hh x
  have hc : ∀ x y, h x - h y ≤ ⨆ x, ⨆ y, (h x - h y) := fun x y =>
    le_ciSup_of_le (Finite.bddAbove_range _) x
      (le_ciSup (f := fun y => h x - h y) (Finite.bddAbove_range _) y)
  refine ⟨⨆ x, ⨆ y, (h x - h y), ?_, ?_⟩
  · rcases isEmpty_or_nonempty S with hS | ⟨⟨x⟩⟩
    · simp
    · simpa using hc x x
  · intro Ω mΩ μ hμ 𝓕 X hX hPX n hn δ hδ
    exact average_concentration hX hPX hpois hc hn hδ

end MathlibExt.Probability.MarkovChain.TrajectoryHoeffding
