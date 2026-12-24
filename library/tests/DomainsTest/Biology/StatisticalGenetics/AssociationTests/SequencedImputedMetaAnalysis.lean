/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.StatisticalGenetics.AssociationTests.SequencedImputedMetaAnalysis
import MathlibExt.Probability.Distributions.GaussianCdf

/-! # Tests for the combined sequenced and imputed statistic

The law of the combined statistic $Z_{nm}$ for $n = 100$ sequenced and $m = 400$ imputed
individuals with $r = 1/2$ (so $n + r^2 m = 200$), and in the boundary cases $r = 1$, $n = 0$,
$m = 0$ with $n \ge 1$, and $n = m = 0$; the rejection probability $1/20$ at level $\alpha = 1/20$
when $\eta = 0$; the rejection probability $1$ at level $\alpha = 1$; and the comparisons of the
mean of $Z_{nm}$ with the means of the sequenced and of the imputed statistic alone.
-/

namespace DomainsTest.Biology.StatisticalGenetics.SequencedImputedMetaAnalysis

open MeasureTheory ProbabilityTheory
open Domains.Biology.StatisticalGenetics.SequencedImputedMetaAnalysis

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {Zseq Zimp Znm : Ω → ℝ} {η : ℝ}

/-- For $n = 100$, $m = 400$ and $r = 1/2$: if $Z^{\mathrm{seq}}$ and $Z^{\mathrm{imp}}$ are
independent with law $N(10\eta, 1)$ each, then
$Z_{nm} = (1/2)^{1/2} Z^{\mathrm{seq}} + (1/2)^{1/2} Z^{\mathrm{imp}}$ has law
$N(\eta\sqrt{200}, 1)$. -/
example (hseq : HasLaw Zseq (gaussianReal (η * 10) 1) P)
    (himp : HasLaw Zimp (gaussianReal (η * 10) 1) P) (hind : IndepFun Zseq Zimp P)
    (hZ : ∀ ω, Znm ω = √(1 / 2) * Zseq ω + √(1 / 2) * Zimp ω) :
    HasLaw Znm (gaussianReal (η * √200) 1) P := by
  have h1 : √((100 : ℕ) : ℝ) = 10 := by
    rw [show ((100 : ℕ) : ℝ) = 10 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have h2 : √((1 / 2 : ℝ) ^ 2 * ((400 : ℕ) : ℝ)) = 10 := by
    rw [show (1 / 2 : ℝ) ^ 2 * ((400 : ℕ) : ℝ) = 10 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hc : ((100 : ℕ) : ℝ) / ((100 : ℕ) + (1 / 2 : ℝ) ^ 2 * ((400 : ℕ) : ℝ)) = 1 / 2 := by
    norm_num
  have h := (combinedStatistic_effectiveSampleSize 100 400 (1 / 2) η (Znm := Znm) (by rwa [h1])
    (by rwa [h2]) hind (fun ω => by rw [hc, hZ]; norm_num)).1
  convert h using 3
  norm_num

/-- For $r = 1$ and all $n$, $m$: if $Z^{\mathrm{seq}}$ and $Z^{\mathrm{imp}}$ are independent
with laws $N(\eta\sqrt n, 1)$ and $N(\eta\sqrt m, 1)$, then
$Z_{nm} = (n/(n + m))^{1/2} Z^{\mathrm{seq}} + (1 - n/(n + m))^{1/2} Z^{\mathrm{imp}}$ has law
$N(\eta\sqrt{n + m}, 1)$. -/
example (n m : ℕ) (hseq : HasLaw Zseq (gaussianReal (η * √n) 1) P)
    (himp : HasLaw Zimp (gaussianReal (η * √m) 1) P) (hind : IndepFun Zseq Zimp P)
    (hZ : ∀ ω, Znm ω = √(n / (n + m)) * Zseq ω + √(1 - n / (n + m)) * Zimp ω) :
    HasLaw Znm (gaussianReal (η * √(n + m)) 1) P := by
  simpa using (combinedStatistic_effectiveSampleSize n m 1 η hseq (by simpa using himp) hind
    (by simpa using hZ)).1

/-- For $n = 0$: if $Z^{\mathrm{seq}}$ and $Z^{\mathrm{imp}}$ are independent with laws
$N(0, 1)$ and $N(\eta\sqrt{r^2 m}, 1)$ and $Z_{nm} = Z^{\mathrm{imp}}$ (the weight $c$ is $0$),
then $Z_{nm}$ has law $N(\eta\sqrt{r^2 m}, 1)$. -/
example (m : ℕ) (r : ℝ) (hseq : HasLaw Zseq (gaussianReal 0 1) P)
    (himp : HasLaw Zimp (gaussianReal (η * √(r ^ 2 * m)) 1) P) (hind : IndepFun Zseq Zimp P)
    (hZ : ∀ ω, Znm ω = Zimp ω) :
    HasLaw Znm (gaussianReal (η * √(r ^ 2 * m)) 1) P := by
  simpa using (combinedStatistic_effectiveSampleSize 0 m r η (by simpa using hseq) himp hind
    (by simpa using hZ)).1

/-- For $m = 0$ and $n \ge 1$: if $Z^{\mathrm{seq}}$ and $Z^{\mathrm{imp}}$ are independent with
laws $N(\eta\sqrt n, 1)$ and $N(0, 1)$ and $Z_{nm} = Z^{\mathrm{seq}}$ (the weight $c$ is $1$),
then $Z_{nm}$ has law $N(\eta\sqrt n, 1)$. -/
example (n : ℕ) (hn : 1 ≤ n) (r : ℝ) (hseq : HasLaw Zseq (gaussianReal (η * √n) 1) P)
    (himp : HasLaw Zimp (gaussianReal 0 1) P) (hind : IndepFun Zseq Zimp P)
    (hZ : ∀ ω, Znm ω = Zseq ω) :
    HasLaw Znm (gaussianReal (η * √n) 1) P := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  simpa using (combinedStatistic_effectiveSampleSize n 0 r η hseq (by simpa using himp) hind
    (by simpa [hn0] using hZ)).1

/-- For $n = m = 0$: if $Z^{\mathrm{seq}}$ and $Z^{\mathrm{imp}}$ are independent with law
$N(0, 1)$ each and $Z_{nm} = Z^{\mathrm{imp}}$ (the weight $c = 0/0$ is read as $0$), then
$Z_{nm}$ has law $N(0, 1)$. -/
example (r : ℝ) (hseq : HasLaw Zseq (gaussianReal 0 1) P) (himp : HasLaw Zimp (gaussianReal 0 1) P)
    (hind : IndepFun Zseq Zimp P) (hZ : ∀ ω, Znm ω = Zimp ω) :
    HasLaw Znm (gaussianReal 0 1) P := by
  simpa using (combinedStatistic_effectiveSampleSize 0 0 r η (by simpa using hseq)
    (by simpa using himp) hind (by simpa using hZ)).1

/-- Under $\eta = 0$, for all $n$, $m$ and $r$, the test that rejects when
$|Z_{nm}| > z_{1 - 1/40}$ rejects with probability $1/20$. -/
example (n m : ℕ) (r : ℝ) (hseq : HasLaw Zseq (gaussianReal 0 1) P)
    (himp : HasLaw Zimp (gaussianReal 0 1) P) (hind : IndepFun Zseq Zimp P)
    (hZ : ∀ ω, Znm ω =
      √(n / (n + r ^ 2 * m)) * Zseq ω + √(1 - n / (n + r ^ 2 * m)) * Zimp ω) :
    P.real {ω | cdfQuantile (gaussianReal 0 1) (1 - 1 / 40) < |Znm ω|} = 1 / 20 := by
  have h := ((combinedStatistic_effectiveSampleSize n m r 0 (by simpa using hseq)
    (by simpa using himp) hind hZ).2.2.2 (1 / 20) (by norm_num) (by norm_num)).2 rfl
  rw [show (1 : ℝ) - 1 / 20 / 2 = 1 - 1 / 40 by norm_num] at h
  exact h

/-- At level $\alpha = 1$: the quantile $z_{1/2}$ is $0$, and for all $n$, $m$, $r$ and $\eta$ the
test that rejects when $|Z_{nm}| > 0$ rejects with probability $1$. -/
example (n m : ℕ) (r : ℝ) (hseq : HasLaw Zseq (gaussianReal (η * √n) 1) P)
    (himp : HasLaw Zimp (gaussianReal (η * √(r ^ 2 * m)) 1) P) (hind : IndepFun Zseq Zimp P)
    (hZ : ∀ ω, Znm ω =
      √(n / (n + r ^ 2 * m)) * Zseq ω + √(1 - n / (n + r ^ 2 * m)) * Zimp ω) :
    cdfQuantile (gaussianReal 0 1) (1 - 1 / 2) = 0 ∧ P.real {ω | 0 < |Znm ω|} = 1 := by
  have hz : cdfQuantile (gaussianReal 0 1) (1 - 1 / 2) = 0 := by
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← cdf_gaussianReal_zero,
      cdfQuantile_cdf_of_strictMono _ (strictMono_cdf_gaussianReal 0 one_ne_zero)]
  have h := ((combinedStatistic_effectiveSampleSize n m r η hseq himp hind hZ).2.2.2 1
    (by norm_num) le_rfl).1
  rw [hz] at h
  exact ⟨hz, by simpa using h⟩

/-- For $\eta \ge 0$ and all $n$, $m$, $r$, the mean of $Z_{nm}$ is at least the mean of the
sequenced statistic alone ($a = 1$, $b = 0$). -/
example (n m : ℕ) (r : ℝ) (hη : 0 ≤ η) (hseq : HasLaw Zseq (gaussianReal (η * √n) 1) P)
    (himp : HasLaw Zimp (gaussianReal (η * √(r ^ 2 * m)) 1) P) (hind : IndepFun Zseq Zimp P)
    (hZ : ∀ ω, Znm ω =
      √(n / (n + r ^ 2 * m)) * Zseq ω + √(1 - n / (n + r ^ 2 * m)) * Zimp ω) :
    ∫ ω, Zseq ω ∂P ≤ ∫ ω, Znm ω ∂P := by
  have h := ((combinedStatistic_effectiveSampleSize n m r η hseq himp hind hZ).2.1 hη).2
    ⟨1, 0, by norm_num, rfl⟩
  simpa using h

/-- For every $\eta$ and all $n$, $m$, $r$, the absolute mean of $Z_{nm}$ is at least the
absolute mean of the imputed statistic alone ($a = 0$, $b = 1$). -/
example (n m : ℕ) (r : ℝ) (hseq : HasLaw Zseq (gaussianReal (η * √n) 1) P)
    (himp : HasLaw Zimp (gaussianReal (η * √(r ^ 2 * m)) 1) P) (hind : IndepFun Zseq Zimp P)
    (hZ : ∀ ω, Znm ω =
      √(n / (n + r ^ 2 * m)) * Zseq ω + √(1 - n / (n + r ^ 2 * m)) * Zimp ω) :
    |∫ ω, Zimp ω ∂P| ≤ |∫ ω, Znm ω ∂P| := by
  have h := (combinedStatistic_effectiveSampleSize n m r η hseq himp hind hZ).2.2.1.2
    ⟨0, 1, by norm_num, rfl⟩
  simpa using h

end DomainsTest.Biology.StatisticalGenetics.SequencedImputedMetaAnalysis
