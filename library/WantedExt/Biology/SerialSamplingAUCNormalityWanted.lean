/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Biophysics.SerialSamplingAUC
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

/-!
# Asymptotic normality of the serial-sampling area-to-infinity estimator

The repository page states that, as the number of subjects at every sampling time tends to
infinity, the estimated terminal rate of the serial-sampling estimator of the area under the mean
concentration curve to infinity is consistent, and the centred and scaled estimate converges in
distribution to a centred Gaussian law. The estimator is the one constructed in
`Domains.Biology.Biophysics.SerialSamplingAUC`.

## References

* [M. J. Wolfsegger and T. Jaki, *Estimation of AUC from 0 to Infinity in Serial Sacrifice
  Designs*][wolfsegger2005estimation] (not read; unverified)
-/

@[expose] public section

namespace WantedExt.Biology.SerialSamplingAUCNormalityWanted

open MeasureTheory ProbabilityTheory Filter Topology
open WantedExt.Biology.Biophysics.SerialSamplingAUC

/-- **Asymptotic normality of the serial-sampling area-to-infinity estimator.** The repository page
states the following. Fix sampling times $t_j$, strictly increasing and starting at $0$, an index
$K$ such that the times $t_j$ with $j \le K$ (the early times) and those with $j > K$ (the terminal
times) each number at least two, and shifts $c_j$. For each $n \ge 1$, consider the serial sampling
design with $n$ subjects at every time: positive concentration measurements $x_{ij}$
($1 \le i \le n$) at the times $t_j$, all mutually independent and square-integrable, those at time
$t_j$ with a common law. Write $\mu_j$ and $\sigma_j^2$ for the mean and the variance of a
measurement at $t_j$. Let $\ln x_{ij}$ be square-integrable for $j > K$, with variance $\tau_j^2$,
and put $y_{ij} = \ln x_{ij} + c_j$ and $m_j = \mathbb E[y_{ij}]$. Let $w_j$ ($j \le K$) be the
linear trapezoidal weights on the early times: half the gap to the neighbouring time at either end
and half the gap between the two neighbouring times in between. For $j > K$ let
$a_j = t_j - \bar t$, where $\bar t$ is the mean of the terminal times, and
$u_j = a_j / \sum_{l > K} a_l^2$. Put $\lambda = -\sum_{j > K} u_j m_j$ and assume $\lambda > 0$. In
the design with $n$ subjects let $\bar x_j$ and $\bar y_j$ be the means of the $x_{ij}$ and of the
$y_{ij}$ over $i$, let $\hat\lambda = -\sum_{j > K} u_j \bar y_j$, and where $\hat\lambda \ne 0$ let

$$\widehat{\mathrm{AUC}}_{0-\infty} = \sum_{j \le K} w_j \bar x_j + \frac{\bar x_K}{\hat\lambda}.$$

Then, as $n \to \infty$, $\hat\lambda \to \lambda$ in probability, so $\hat\lambda \ne 0$ with
probability tending to one, and, whatever value the estimator is given on the event
$\hat\lambda = 0$,

$$\sqrt n \Bigl(\widehat{\mathrm{AUC}}_{0-\infty} - \sum_{j \le K} w_j \mu_j - \frac{\mu_K}{\lambda}
\Bigr) \xrightarrow{\ d\ } \mathcal N(0, \xi^2),$$

$$\xi^2 = \sum_{j < K} w_j^2 \sigma_j^2 + \sigma_K^2 \Bigl(w_K + \frac{1}{\lambda}\Bigr)^2 +
\frac{\mu_K^2}{\lambda^4} \sum_{j > K} u_j^2 \tau_j^2.$$

If moreover $m_j = \alpha - \lambda_0 t_j$ for every terminal $j$, then $\lambda = \lambda_0$, so
the centring $\mu_K / \lambda$ is the area of the log-linear mean tail with rate $\lambda_0$.

The design with index $n$ has $n + 1$ subjects at every time, so the scaling is $\sqrt{n + 1}$. That
the law at each time is the same in every design is implicit on the page and made explicit here; the
limits fail without it. All designs are taken on one probability space; the conclusions depend only
on the law of each design. The value on the event $\hat\lambda = 0$ is any measurable function, and
the Gaussian law of variance $0$ is the point mass at $0$.

Source: as stated on the repository page
`asymptotic-normality-of-the-serial-sampling-area-to-infinity-estimator.md` in the folder
`pharmacokinetic-observation-models/` of `graph/roadmap/Biology/pharmacokinetics/`, which credits
[M. J. Wolfsegger and T. Jaki, *Estimation of AUC from 0 to Infinity in Serial Sacrifice
Designs*][wolfsegger2005estimation] (Section 'Asymptotic Distribution', Lemma 1, eqs. (24)-(25),
proof eqs. (26)-(28); variance components eqs. (11)-(13)) (not read; unverified). -/
public theorem_wanted serialSamplingAUC_asymptoticNormality {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {J : ℕ} (K : Fin J) (hK : 0 < K.val)
    (hTerminal : K.val + 2 < J) (t : Fin J → ℝ) (hZero : t ⟨0, Nat.zero_lt_of_lt K.isLt⟩ = 0)
    (hTimes : StrictMono t) (c : Fin J → ℝ) (X : (n : ℕ) → Fin J → Fin (n + 1) → Ω → ℝ)
    (hPos : ∀ n j i ω, 0 < X n j i ω) (hVariance : ∀ n j i, MemLp (X n j i) 2 P)
    (hSameLaw : ∀ n j i i', IdentDistrib (X n j i) (X n j i') P P)
    (hIndependent : ∀ n,
      iIndepFun (fun p : Sigma (fun _ : Fin J => Fin (n + 1)) => X n p.1 p.2) P)
    (hLaw : ∀ n j, IdentDistrib (X n j 0) (X 0 j 0) P P)
    (hLog : ∀ j, K < j → MemLp (fun ω => Real.log (X 0 j 0 ω)) 2 P) :
    let early := Finset.univ.filter fun j : Fin J => j ≤ K
    let beforeK := Finset.univ.filter fun j : Fin J => j < K
    let terminal := Finset.univ.filter fun j : Fin J => K < j
    let prev (j : Fin J) := t ⟨j.val - 1, (Nat.sub_le _ _).trans_lt j.isLt⟩
    let w (j : Fin J) :=
      if h : j.val < K.val then
        let next := t ⟨j.val + 1, by have := K.isLt; omega⟩
        (next - if j.val = 0 then t j else prev j) / 2
      else if j = K then (t K - prev K) / 2 else 0
    let tBar := (∑ j ∈ terminal, t j) / (terminal.card : ℝ)
    let a (j : Fin J) := t j - tBar
    let u (j : Fin J) := a j / (∑ l ∈ terminal, (a l) ^ 2)
    let μ (j : Fin J) := ∫ ω, X 0 j 0 ω ∂P
    let m (j : Fin J) := (∫ ω, Real.log (X 0 j 0 ω) ∂P) + c j
    let lam := -(∑ j ∈ terminal, u j * m j)
    let σ2 (j : Fin J) := Var[X 0 j 0; P]
    let τ2 (j : Fin J) := Var[fun ω => Real.log (X 0 j 0 ω); P]
    let ξ2 := (∑ j ∈ beforeK, w j ^ 2 * σ2 j) + σ2 K * (w K + 1 / lam) ^ 2 +
      μ K ^ 2 / lam ^ 4 * ∑ j ∈ terminal, u j ^ 2 * τ2 j
    let out (n : ℕ) := (serialSamplingAUC K hK hTerminal t hZero hTimes (fun _ => n + 1)
      (fun _ => n.succ_pos) P (X n) c (hPos n) (hVariance n) (hSameLaw n) (hIndependent n)).1
    0 < lam →
      TendstoInMeasure P (fun n => (out n).1) atTop (fun _ => lam) ∧
      Tendsto (fun n => P {ω | (out n).1 ω ≠ 0}) atTop (𝓝 1) ∧
      (∀ v : ℕ → Ω → ℝ, (∀ n, Measurable (v n)) →
        TendstoInDistribution
          (fun (n : ℕ) ω => Real.sqrt ((n : ℝ) + 1) *
            (((out n).2.1 ω).getD (v n ω) - ((∑ j ∈ early, w j * μ j) + μ K / lam)))
          atTop id (fun _ => P) (gaussianReal 0 ξ2.toNNReal)) ∧
      ∀ α lam₀ : ℝ, (∀ j ∈ terminal, m j = α - lam₀ * t j) → lam = lam₀

end WantedExt.Biology.SerialSamplingAUCNormalityWanted
