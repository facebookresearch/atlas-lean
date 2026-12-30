/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.SimplicialContagion
public import MathlibExt.Analysis.ODE.ScalarAutonomous
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Bistability and a discontinuous transition in simplicial contagion

For the simplicial contagion model of order $D = 2$ in mean field, with rescaled infectivities
$\lambda \ge 0$ and $\lambda_\Delta > 0$ and time in units of the recovery time, the density of
infectious vertices obeys $\rho' = f(\rho)$ with
$f(\rho) = -\rho + \lambda \rho (1 - \rho) + \lambda_\Delta \rho^2 (1 - \rho)$.

* `drift`, `discriminant`, `rootPlus`, `rootMinus` and `criticalInfectivity`: the drift $f$, the
  roots $\rho^*_\pm$ of its quadratic factor, and $\lambda_c = 2\sqrt{\lambda_\Delta} -
  \lambda_\Delta$.
* `isIntegralCurveOn_drift_of_meanField`: for a recovery rate $\mu > 0$, a solution of the
  order-two mean-field equation `WantedExt.Biology.SimplicialContagionWanted.meanField`, read on
  the time scale $1/\mu$, solves $\rho' = f(\rho)$.
* `drift_eq_mul_roots`: for $\lambda_\Delta > 0$ and real roots,
  $f(\rho) = -\lambda_\Delta \rho (\rho - \rho^*_+)(\rho - \rho^*_-)$.
* `phase_of_lt_one_of_le_one`: for $0 < \lambda_\Delta \le 1$ and $0 \le \lambda < 1$, $\rho = 0$ is
  the only steady state in $[0, 1]$; it is stable and attracts every solution starting in
  $[0, 1]$.
* `phase_of_one_lt`: for $\lambda_\Delta > 0$ and $\lambda > 1$, $\rho^*_- < 0 < \rho^*_+ < 1$,
  $\rho = 0$ is unstable, and $\rho^*_+$ is stable and attracts every solution starting in $(0, 1]$.
* `tendsto_rootPlus_nhdsGT_one`: for $\lambda_\Delta \le 1$, $\rho^*_+ \to 0$ as
  $\lambda \downarrow 1$.
* `phase_of_lt_criticalInfectivity`, `phase_bistable` and `rootPlus_criticalInfectivity`: for
  $\lambda_\Delta > 1$, $\lambda_c < 1$; for $0 \le \lambda < \lambda_c$ the only steady state is
  $0$; for $0 \le \lambda$ and $\lambda_c < \lambda < 1$ the model is bistable with critical mass
  $\rho^*_-$; and at $\lambda = \lambda_c$ the two roots meet at a positive density.

Stability is Lyapunov stability of `MathlibExt.Dynamics.EquilibriumStability` for the solutions
of $\rho' = f(\rho)$ on $[0, \infty)$, and instability is its negation.
-/

public section

open Real Set Filter Topology
open MathlibExt.Analysis.ODE MathlibExt.Dynamics.EquilibriumStability

namespace Domains.Biology.Epidemiology.SimplicialContagionBistability

/-- **Mean-field drift of simplicial contagion of order two.** For real numbers $\lambda$,
$\lambda_\Delta$ and $\rho$, the drift is

$$f(\rho) = -\rho + \lambda \rho (1 - \rho) + \lambda_\Delta \rho^2 (1 - \rho).$$

In the model $\lambda = \beta \langle k_1 \rangle / \mu \ge 0$ and $\lambda_\Delta = \beta_\Delta
\langle k_2 \rangle / \mu > 0$ are the infectivities through edges and through triangles,
rescaled by the recovery rate $\mu$, and $\rho \in [0, 1]$ is the density of infectious vertices.

The Lean form, for all real $\lambda$, $\lambda_\Delta$ and $\rho$, is introduced here.

Source: as defined on the repository page [Bistability and discontinuous transition in simplicial contagion](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/simplicial-contagion-model/bistability-and-discontinuous-transition-in-simplicial-contagion.md),
which credits [I. Iacopini, G. Petri, A. Barrat and V. Latora, *Simplicial models of social
contagion* (Results ("Mean field approach"), Eqs. (2)–(4))][iacopini2019simplicial]
(not read; unverified) and [S. Majhi, M. Perc and D. Ghosh, *Dynamics on higher-order networks:
a review* (section 4.1)][majhi2022dynamics] (not read; unverified). -/
def drift (lam lamΔ ρ : ℝ) : ℝ := -ρ + lam * ρ * (1 - ρ) + lamΔ * ρ ^ 2 * (1 - ρ)

/-- **Discriminant of the simplicial contagion steady-state equation.** For real numbers
$\lambda$ and $\lambda_\Delta$, the discriminant is

$$\Delta = (\lambda - \lambda_\Delta)^2 - 4 \lambda_\Delta (1 - \lambda)$$

of the quadratic $\lambda_\Delta \rho^2 + (\lambda - \lambda_\Delta) \rho + 1 - \lambda$, which
equals $1 - \lambda (1 - \rho) - \lambda_\Delta \rho (1 - \rho)$.

The Lean form is introduced here.

Source: as defined on the repository page [Bistability and discontinuous transition in simplicial contagion](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/simplicial-contagion-model/bistability-and-discontinuous-transition-in-simplicial-contagion.md),
which credits [I. Iacopini, G. Petri, A. Barrat and V. Latora, *Simplicial models of social
contagion* (Results ("Mean field approach"), Eqs. (2)–(4))][iacopini2019simplicial]
(not read; unverified) and [S. Majhi, M. Perc and D. Ghosh, *Dynamics on higher-order networks:
a review* (section 4.1)][majhi2022dynamics] (not read; unverified). -/
def discriminant (lam lamΔ : ℝ) : ℝ := (lam - lamΔ) ^ 2 - 4 * lamΔ * (1 - lam)

/-- **Upper steady-state root of simplicial contagion.** For real numbers $\lambda$ and
$\lambda_\Delta$, the root is

$$\rho^*_+ = \frac{\lambda_\Delta - \lambda + \sqrt{\Delta}}{2 \lambda_\Delta}, \qquad
\Delta = (\lambda - \lambda_\Delta)^2 - 4 \lambda_\Delta (1 - \lambda).$$

The square root $\sqrt{\Delta}$ is read as $0$ when $\Delta < 0$, and the quotient as $0$ when
$\lambda_\Delta = 0$.

The Lean form is introduced here.

Source: as defined on the repository page [Bistability and discontinuous transition in simplicial contagion](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/simplicial-contagion-model/bistability-and-discontinuous-transition-in-simplicial-contagion.md),
which credits [I. Iacopini, G. Petri, A. Barrat and V. Latora, *Simplicial models of social
contagion* (Results ("Mean field approach"), Eqs. (2)–(4))][iacopini2019simplicial]
(not read; unverified) and [S. Majhi, M. Perc and D. Ghosh, *Dynamics on higher-order networks:
a review* (section 4.1)][majhi2022dynamics] (not read; unverified). -/
noncomputable def rootPlus (lam lamΔ : ℝ) : ℝ :=
  (lamΔ - lam + √(discriminant lam lamΔ)) / (2 * lamΔ)

/-- **Lower steady-state root of simplicial contagion.** For real numbers $\lambda$ and
$\lambda_\Delta$, the root is

$$\rho^*_- = \frac{\lambda_\Delta - \lambda - \sqrt{\Delta}}{2 \lambda_\Delta}, \qquad
\Delta = (\lambda - \lambda_\Delta)^2 - 4 \lambda_\Delta (1 - \lambda).$$

The square root $\sqrt{\Delta}$ is read as $0$ when $\Delta < 0$, and the quotient as $0$ when
$\lambda_\Delta = 0$.

The Lean form is introduced here.

Source: as defined on the repository page [Bistability and discontinuous transition in simplicial contagion](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/simplicial-contagion-model/bistability-and-discontinuous-transition-in-simplicial-contagion.md),
which credits [I. Iacopini, G. Petri, A. Barrat and V. Latora, *Simplicial models of social
contagion* (Results ("Mean field approach"), Eqs. (2)–(4))][iacopini2019simplicial]
(not read; unverified) and [S. Majhi, M. Perc and D. Ghosh, *Dynamics on higher-order networks:
a review* (section 4.1)][majhi2022dynamics] (not read; unverified). -/
noncomputable def rootMinus (lam lamΔ : ℝ) : ℝ :=
  (lamΔ - lam - √(discriminant lam lamΔ)) / (2 * lamΔ)

/-- **Critical edge infectivity of simplicial contagion.** For a real number $\lambda_\Delta$, the
critical value is

$$\lambda_c = 2 \sqrt{\lambda_\Delta} - \lambda_\Delta.$$

The square root $\sqrt{\lambda_\Delta}$ is read as $0$ when $\lambda_\Delta < 0$.

The Lean form is introduced here.

Source: as defined on the repository page [Bistability and discontinuous transition in simplicial contagion](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/simplicial-contagion-model/bistability-and-discontinuous-transition-in-simplicial-contagion.md),
which credits [I. Iacopini, G. Petri, A. Barrat and V. Latora, *Simplicial models of social
contagion* (Results ("Mean field approach"), Eqs. (2)–(4))][iacopini2019simplicial]
(not read; unverified) and [S. Majhi, M. Perc and D. Ghosh, *Dynamics on higher-order networks:
a review* (section 4.1)][majhi2022dynamics] (not read; unverified). -/
noncomputable def criticalInfectivity (lamΔ : ℝ) : ℝ := 2 * √lamΔ - lamΔ

variable {lam lamΔ : ℝ}

theorem drift_def (lam lamΔ ρ : ℝ) :
    drift lam lamΔ ρ = -ρ + lam * ρ * (1 - ρ) + lamΔ * ρ ^ 2 * (1 - ρ) := by
  rw [drift]

theorem discriminant_def (lam lamΔ : ℝ) :
    discriminant lam lamΔ = (lam - lamΔ) ^ 2 - 4 * lamΔ * (1 - lam) := by
  rw [discriminant]

theorem rootPlus_def (lam lamΔ : ℝ) :
    rootPlus lam lamΔ = (lamΔ - lam + √(discriminant lam lamΔ)) / (2 * lamΔ) := by
  rw [rootPlus]

theorem rootMinus_def (lam lamΔ : ℝ) :
    rootMinus lam lamΔ = (lamΔ - lam - √(discriminant lam lamΔ)) / (2 * lamΔ) := by
  rw [rootMinus]

theorem criticalInfectivity_def (lamΔ : ℝ) :
    criticalInfectivity lamΔ = 2 * √lamΔ - lamΔ := by
  rw [criticalInfectivity]

theorem drift_eq_neg_mul (lam lamΔ ρ : ℝ) :
    drift lam lamΔ ρ = -ρ * (lamΔ * ρ ^ 2 + (lam - lamΔ) * ρ + (1 - lam)) := by
  rw [drift_def]
  ring

theorem locallyLipschitz_drift (lam lamΔ : ℝ) : LocallyLipschitz (drift lam lamΔ) := by
  have h : drift lam lamΔ = fun ρ => -ρ + lam * ρ * (1 - ρ) + lamΔ * ρ ^ 2 * (1 - ρ) :=
    funext (drift_def lam lamΔ)
  rw [h]
  exact ContDiff.locallyLipschitz (𝕂 := ℝ) (by fun_prop)

private lemma discriminant_eq (lam lamΔ : ℝ) :
    discriminant lam lamΔ = (lam + lamΔ) ^ 2 - 4 * lamΔ := by
  rw [discriminant_def]
  ring

private lemma roots_sum (hlamΔ : lamΔ ≠ 0) :
    rootPlus lam lamΔ + rootMinus lam lamΔ = (lamΔ - lam) / lamΔ := by
  rw [rootPlus_def, rootMinus_def]
  field_simp
  ring

private lemma roots_prod (hlamΔ : lamΔ ≠ 0) (hd : 0 ≤ discriminant lam lamΔ) :
    rootPlus lam lamΔ * rootMinus lam lamΔ = (1 - lam) / lamΔ := by
  have hs : √(discriminant lam lamΔ) ^ 2 = (lam - lamΔ) ^ 2 - 4 * lamΔ * (1 - lam) := by
    rw [sq_sqrt hd, discriminant_def]
  rw [rootPlus_def, rootMinus_def]
  field_simp
  linear_combination (-1 : ℝ) * hs

private lemma rootMinus_lt_rootPlus (hlamΔ : 0 < lamΔ) (hd : 0 < discriminant lam lamΔ) :
    rootMinus lam lamΔ < rootPlus lam lamΔ := by
  rw [rootPlus_def, rootMinus_def]
  gcongr
  linarith [sqrt_pos.2 hd]

/-- With real roots, the quadratic factor of the drift factors through `ρ±`. -/
private lemma quadratic_eq_mul (hlamΔ : lamΔ ≠ 0) (hd : 0 ≤ discriminant lam lamΔ) (ρ : ℝ) :
    lamΔ * ρ ^ 2 + (lam - lamΔ) * ρ + (1 - lam) =
      lamΔ * (ρ - rootPlus lam lamΔ) * (ρ - rootMinus lam lamΔ) := by
  have hsum := roots_sum (lam := lam) hlamΔ
  have hprod := roots_prod hlamΔ hd
  have h : lamΔ * (ρ - rootPlus lam lamΔ) * (ρ - rootMinus lam lamΔ) =
      lamΔ * ρ ^ 2 - lamΔ * (rootPlus lam lamΔ + rootMinus lam lamΔ) * ρ +
        lamΔ * (rootPlus lam lamΔ * rootMinus lam lamΔ) := by ring
  rw [h, hsum, hprod]
  field_simp
  ring

/-- **Factorization of the simplicial contagion drift.** Let $\lambda$ and $\lambda_\Delta > 0$ be
real numbers with $\Delta = (\lambda - \lambda_\Delta)^2 - 4 \lambda_\Delta (1 - \lambda) \ge 0$,
and $\rho^*_\pm = (\lambda_\Delta - \lambda \pm \sqrt{\Delta}) / (2 \lambda_\Delta)$. Then for
every real $\rho$,

$$-\rho + \lambda \rho (1 - \rho) + \lambda_\Delta \rho^2 (1 - \rho)
  = -\lambda_\Delta \, \rho \, (\rho - \rho^*_+)(\rho - \rho^*_-),$$

and $1 - \lambda (1 - \rho) - \lambda_\Delta \rho (1 - \rho) = 0$ exactly when $\rho = \rho^*_+$
or $\rho = \rho^*_-$.

Source: Derived here from the repository page [Bistability and discontinuous transition in simplicial contagion](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/simplicial-contagion-model/bistability-and-discontinuous-transition-in-simplicial-contagion.md),
which credits [I. Iacopini, G. Petri, A. Barrat and V. Latora, *Simplicial models of social
contagion* (Results ("Mean field approach"), Eqs. (2)–(4))][iacopini2019simplicial]
(not read; unverified) and [S. Majhi, M. Perc and D. Ghosh, *Dynamics on higher-order networks:
a review* (section 4.1)][majhi2022dynamics] (not read; unverified). -/
theorem drift_eq_mul_roots (hlamΔ : 0 < lamΔ) (hd : 0 ≤ discriminant lam lamΔ) (ρ : ℝ) :
    drift lam lamΔ ρ = -lamΔ * ρ * (ρ - rootPlus lam lamΔ) * (ρ - rootMinus lam lamΔ) ∧
      (1 - lam * (1 - ρ) - lamΔ * ρ * (1 - ρ) = 0 ↔
        ρ = rootPlus lam lamΔ ∨ ρ = rootMinus lam lamΔ) := by
  have hq := quadratic_eq_mul hlamΔ.ne' hd ρ
  refine ⟨?_, ?_⟩
  · rw [drift_eq_neg_mul, hq]
    ring
  · have h : 1 - lam * (1 - ρ) - lamΔ * ρ * (1 - ρ) =
        lamΔ * ρ ^ 2 + (lam - lamΔ) * ρ + (1 - lam) := by ring
    rw [h, hq, mul_assoc, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero]
    simp [hlamΔ.ne']

/-- **The rescaled mean-field density of simplicial contagion of order two.** Let $K$ be a
simplicial complex on $N$ vertices, $\beta_1, \beta_2$ real infectivities, $\mu > 0$ the recovery
rate, and $\langle k_1 \rangle, \langle k_2 \rangle$ the average numbers of edges and triangles
at a vertex. If a density $\rho$ satisfies the mean-field equation
$\rho'(t) = -\mu \rho + \beta_1 \langle k_1 \rangle \rho (1 - \rho) + \beta_2 \langle k_2 \rangle
\rho^2 (1 - \rho)$ at every $t \ge 0$, then $\sigma(t) = \rho(t / \mu)$ satisfies, at every
$t \ge 0$ (with the derivative taken within $[0, \infty)$),

$$\sigma' = -\sigma + \lambda \sigma (1 - \sigma) + \lambda_\Delta \sigma^2 (1 - \sigma), \qquad
\lambda = \frac{\beta_1 \langle k_1 \rangle}{\mu}, \quad
\lambda_\Delta = \frac{\beta_2 \langle k_2 \rangle}{\mu}.$$

Source: Derived here from the repository page [Bistability and discontinuous transition in simplicial contagion](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/simplicial-contagion-model/bistability-and-discontinuous-transition-in-simplicial-contagion.md),
which credits [I. Iacopini, G. Petri, A. Barrat and V. Latora, *Simplicial models of social
contagion* (Results ("Mean field approach"), Eqs. (2)–(4))][iacopini2019simplicial]
(not read; unverified) and [S. Majhi, M. Perc and D. Ghosh, *Dynamics on higher-order networks:
a review* (section 4.1)][majhi2022dynamics] (not read; unverified). -/
theorem isIntegralCurveOn_drift_of_meanField {N : ℕ} (K : AbstractSimplicialComplex (Fin N))
    (β : ℕ → ℝ) {μ : ℝ} (hμ : 0 < μ) {ρ : ℝ → ℝ}
    (hρ : ∀ t, 0 ≤ t →
      HasDerivAt ρ (WantedExt.Biology.SimplicialContagionWanted.meanField K 2 β μ (ρ t)) t) :
    IsIntegralCurveOn (fun t => ρ (t / μ))
      (fun _ => drift (β 1 * WantedExt.Biology.SimplicialContagionWanted.averageDegree K 1 / μ)
        (β 2 * WantedExt.Biology.SimplicialContagionWanted.averageDegree K 2 / μ)) (Ici 0) := by
  intro t ht
  have h := (hρ (t / μ) (div_nonneg ht hμ.le)).comp t ((hasDerivAt_id t).div_const μ)
  refine (h.congr_deriv ?_).hasDerivWithinAt
  have hsum : Finset.Icc 1 2 = ({1, 2} : Finset ℕ) := by decide
  simp only [WantedExt.Biology.SimplicialContagionWanted.meanField, hsum, drift_def]
  rw [Finset.sum_pair (by norm_num)]
  field_simp
  ring

/-- Solutions of the simplicial contagion equation on `[0, ∞)`. -/
local notation "Sol" lam:max lamΔ:max =>
  fun x : ℝ → ℝ => IsIntegralCurveOn x (fun _ => drift lam lamΔ) (Ici 0)

/-- If the drift is positive on `(a, c)` and vanishes at `a` and `c`, then `a` is not Lyapunov
stable: solutions starting in `(a, c)` exist and tend to `c`. This mirrors
`MathlibExt.Analysis.ODE.not_isLyapunovStable_of_neg` (`ScalarAutonomous.lean`), whose proof it
adapts with the order reversed. -/
private lemma not_isLyapunovStable_of_pos {F : ℝ → ℝ} (hF : LocallyLipschitz F) {a c : ℝ}
    (hac : a < c) (hFa : F a = 0) (hFc : F c = 0) (hpos : ∀ y ∈ Ioo a c, 0 < F y) {D : Set ℝ}
    (hD : Ioo a c ⊆ D) :
    ¬ IsLyapunovStable (fun x => IsIntegralCurveOn x (fun _ => F) (Ici 0)) a D := by
  intro hst
  obtain ⟨δ, hδ, h⟩ := hst ((c - a) / 2) (by linarith)
  set y₀ := min (a + δ / 2) ((a + c) / 2) with hy₀_def
  have hy₀ : y₀ ∈ Ioo a c :=
    ⟨lt_min (by linarith) (by linarith), min_lt_of_right_lt (by linarith)⟩
  obtain ⟨K, hK⟩ := LocallyLipschitzOn.exists_lipschitzOnWith_of_compact isCompact_Icc
    (hF.locallyLipschitzOn (s := Icc a c))
  obtain ⟨x, hx0, -, hx⟩ := exists_forall_hasDerivAt_mem_Icc hac.le hK hFa.ge hFc.le 0
    (Ioo_subset_Icc_self hy₀)
  have hxi : IsIntegralCurveOn x (fun _ => F) (Ici 0) := fun t ht => (hx t ht).hasDerivWithinAt
  obtain ⟨-, -, hlim⟩ := tendsto_of_forall_mem_Ico_pos hF hxi (a := c)
    (by rw [hx0]; exact hy₀.2.le) hFc
    (fun y hy => hpos y ⟨lt_of_lt_of_le (by rw [hx0]; exact hy₀.1) hy.1, hy.2⟩)
  have hclose : |x 0 - a| < δ := by
    rw [hx0, abs_sub_lt_iff]
    constructor <;> linarith [min_le_left (a + δ / 2) ((a + c) / 2), hy₀.1]
  obtain ⟨T, hT⟩ := Metric.tendsto_atTop.1 hlim ((c - a) / 2) (by linarith)
  have h1 := h x hxi (hD (by rw [hx0]; exact hy₀)) hclose (max T 0) (le_max_right _ _)
  have h2 := hT (max T 0) (le_max_left _ _)
  rw [Real.dist_eq] at h2
  linarith [(abs_lt.1 h1).2, (abs_lt.1 h2).1]

/-- The quadratic factor of the drift is positive on `[0, ∞)` when `lamΔ ≤ 1` and `lam < 1`. -/
private lemma quadratic_pos_of_le_one (hlamΔ : 0 < lamΔ) (hlamΔ1 : lamΔ ≤ 1) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1) {ρ : ℝ} (hρ : 0 ≤ ρ) : 0 < lamΔ * ρ ^ 2 + (lam - lamΔ) * ρ + (1 - lam) := by
  rcases le_or_gt lamΔ lam with h | h
  · nlinarith [sq_nonneg ρ]
  · nlinarith [sq_nonneg (2 * lamΔ * ρ - (lamΔ - lam)), mul_pos hlamΔ (sub_pos.2 hlam)]

/-- **Simplicial contagion with weak triangle infectivity below the edge threshold.** Let
$0 < \lambda_\Delta \le 1$ and $0 \le \lambda < 1$ be real numbers and consider
$\rho' = -\rho + \lambda \rho (1 - \rho) + \lambda_\Delta \rho^2 (1 - \rho)$ on $[0, \infty)$.
A solution is a function $\rho : \mathbb{R} \to \mathbb{R}$ whose derivative at every $t \ge 0$
(from the right at $t = 0$) is the right-hand side at $\rho(t)$. A steady state $\rho^*$ is
Lyapunov stable for the solutions starting in a set $D$ if for every $\varepsilon > 0$ there is
$\delta > 0$ such that every solution with $\rho(0) \in D$ and $|\rho(0) - \rho^*| < \delta$
satisfies $|\rho(t) - \rho^*| < \varepsilon$ for all $t \ge 0$; without a set, $D = \mathbb{R}$.
Then $\rho = 0$ is the only steady state in $[0, 1]$; it is Lyapunov stable, and every solution
starting in $[0, 1]$ tends to $0$.

Source: Derived here from the repository page [Bistability and discontinuous transition in simplicial contagion](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/simplicial-contagion-model/bistability-and-discontinuous-transition-in-simplicial-contagion.md),
which credits [I. Iacopini, G. Petri, A. Barrat and V. Latora, *Simplicial models of social
contagion* (Results ("Mean field approach"), Eqs. (2)–(4))][iacopini2019simplicial]
(not read; unverified) and [S. Majhi, M. Perc and D. Ghosh, *Dynamics on higher-order networks:
a review* (section 4.1)][majhi2022dynamics] (not read; unverified). -/
theorem phase_of_lt_one_of_le_one (hlamΔ : 0 < lamΔ) (hlamΔ1 : lamΔ ≤ 1) (hlam0 : 0 ≤ lam)
    (hlam : lam < 1) :
    (∀ ρ ∈ Icc (0 : ℝ) 1, drift lam lamΔ ρ = 0 ↔ ρ = 0) ∧
      IsLyapunovStable (Sol lam lamΔ) 0 univ ∧ IsGloballyAttracting (Sol lam lamΔ) 0 (Icc 0 1) := by
  have hneg : ∀ y ∈ Ioi (0 : ℝ), drift lam lamΔ y < 0 := fun y hy => by
    rw [drift_eq_neg_mul]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hy)
      (quadratic_pos_of_le_one hlamΔ hlamΔ1 hlam0 hlam (le_of_lt hy))
  -- near `0` from below the quadratic factor is still positive
  have hq0 : ∀ᶠ y in 𝓝 (0 : ℝ), 0 < lamΔ * y ^ 2 + (lam - lamΔ) * y + (1 - lam) :=
    (show Continuous fun y : ℝ => lamΔ * y ^ 2 + (lam - lamΔ) * y + (1 - lam) by fun_prop)
      |>.continuousAt.eventually (lt_mem_nhds (by simpa using sub_pos.2 hlam))
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hq0
  have hpos : ∀ y ∈ Ioo (-ε) 0, 0 < drift lam lamΔ y := fun y hy => by
    rw [drift_eq_neg_mul]
    refine mul_pos (neg_pos.2 hy.2) (hball ?_)
    rw [Real.dist_eq, sub_zero, abs_lt]
    exact ⟨hy.1, hy.2.trans hε⟩
  have hF := locallyLipschitz_drift lam lamΔ
  have hd0 : drift lam lamΔ 0 = 0 := by simp [drift_def]
  refine ⟨fun ρ hρ => ⟨fun h => ?_, fun h => h ▸ hd0⟩, ?_, ?_⟩
  · by_contra hne
    exact (hneg ρ (lt_of_le_of_ne hρ.1 (Ne.symm hne))).ne h
  · exact (isLyapunovStable_of_pos_of_neg hF (neg_lt_zero.2 hε) zero_lt_one hd0 hpos
      (fun y hy => hneg y hy.1) univ).1
  · intro x hx hx0
    exact (tendsto_of_forall_mem_Ioc_neg hF hx hx0.1 hd0 fun y hy => hneg y hy.1).2.2

/-- Above the edge threshold the roots are real, of opposite signs, and the upper one is below
`1`. -/
private lemma roots_of_one_lt (hlamΔ : 0 < lamΔ) (hlam : 1 < lam) :
    0 < discriminant lam lamΔ ∧ rootMinus lam lamΔ < 0 ∧ 0 < rootPlus lam lamΔ ∧
      rootPlus lam lamΔ < 1 := by
  have hd : 0 < discriminant lam lamΔ := by
    rw [discriminant_def]
    nlinarith [sq_nonneg (lam - lamΔ)]
  have hprod := roots_prod hlamΔ.ne' hd.le
  have hlt := rootMinus_lt_rootPlus hlamΔ hd
  have hneg : rootPlus lam lamΔ * rootMinus lam lamΔ < 0 := by
    rw [hprod]
    exact div_neg_of_neg_of_pos (by linarith) hlamΔ
  have hm : rootMinus lam lamΔ < 0 := by
    by_contra h
    replace h := not_lt.1 h
    nlinarith
  have hp : 0 < rootPlus lam lamΔ := by
    by_contra h
    replace h := not_lt.1 h
    nlinarith
  refine ⟨hd, hm, hp, ?_⟩
  have h1 := quadratic_eq_mul hlamΔ.ne' hd.le 1
  by_contra h
  replace h := not_lt.1 h
  have : lamΔ * (1 - rootPlus lam lamΔ) * (1 - rootMinus lam lamΔ) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hlamΔ.le (by linarith))
      (by linarith)
  nlinarith

/-- **Simplicial contagion above the edge threshold.** Let $\lambda_\Delta > 0$ and $\lambda > 1$
be real numbers and consider $\rho' = -\rho + \lambda \rho (1 - \rho) + \lambda_\Delta \rho^2
(1 - \rho)$ on $[0, \infty)$, with $\rho^*_\pm = (\lambda_\Delta - \lambda \pm \sqrt{\Delta}) /
(2 \lambda_\Delta)$ and $\Delta = (\lambda - \lambda_\Delta)^2 - 4 \lambda_\Delta (1 - \lambda)$.
A solution is a function $\rho : \mathbb{R} \to \mathbb{R}$ whose derivative at every $t \ge 0$
(from the right at $t = 0$) is the right-hand side at $\rho(t)$. A steady state $\rho^*$ is
Lyapunov stable for the solutions starting in a set $D$ if for every $\varepsilon > 0$ there is
$\delta > 0$ such that every solution with $\rho(0) \in D$ and $|\rho(0) - \rho^*| < \delta$
satisfies $|\rho(t) - \rho^*| < \varepsilon$ for all $t \ge 0$; without a set, $D = \mathbb{R}$.
Then $\Delta > 0$ and $\rho^*_- < 0 < \rho^*_+ < 1$; the steady states in $[0, 1]$ are $0$ and
$\rho^*_+$; $\rho = 0$ is not Lyapunov stable for the solutions starting in $[0, 1]$; and
$\rho^*_+$ is Lyapunov stable and attracts every solution starting in $(0, 1]$.

Source: Derived here from the repository page [Bistability and discontinuous transition in simplicial contagion](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/simplicial-contagion-model/bistability-and-discontinuous-transition-in-simplicial-contagion.md),
which credits [I. Iacopini, G. Petri, A. Barrat and V. Latora, *Simplicial models of social
contagion* (Results ("Mean field approach"), Eqs. (2)–(4))][iacopini2019simplicial]
(not read; unverified) and [S. Majhi, M. Perc and D. Ghosh, *Dynamics on higher-order networks:
a review* (section 4.1)][majhi2022dynamics] (not read; unverified). -/
theorem phase_of_one_lt (hlamΔ : 0 < lamΔ) (hlam : 1 < lam) :
    0 < discriminant lam lamΔ ∧ rootMinus lam lamΔ < 0 ∧ 0 < rootPlus lam lamΔ ∧
      rootPlus lam lamΔ < 1 ∧
      (∀ ρ ∈ Icc (0 : ℝ) 1, drift lam lamΔ ρ = 0 ↔ ρ = 0 ∨ ρ = rootPlus lam lamΔ) ∧
      ¬ IsLyapunovStable (Sol lam lamΔ) 0 (Icc 0 1) ∧
      IsLyapunovStable (Sol lam lamΔ) (rootPlus lam lamΔ) univ ∧
      IsGloballyAttracting (Sol lam lamΔ) (rootPlus lam lamΔ) (Ioc 0 1) := by
  obtain ⟨hd, hm, hp, hp1⟩ := roots_of_one_lt hlamΔ hlam
  have hfac := fun ρ => (drift_eq_mul_roots hlamΔ hd.le ρ).1
  have hF := locallyLipschitz_drift lam lamΔ
  have hd0 : drift lam lamΔ 0 = 0 := by simp [drift_def]
  have hdp : drift lam lamΔ (rootPlus lam lamΔ) = 0 := by rw [hfac]; ring
  have hpos : ∀ y ∈ Ioo (rootMinus lam lamΔ) (rootPlus lam lamΔ), 0 < y → 0 < drift lam lamΔ y :=
    fun y hy hy0 => by
      rw [hfac]
      have := mul_pos (mul_pos hlamΔ hy0) (mul_pos (sub_pos.2 hy.2) (sub_pos.2 hy.1))
      nlinarith
  have hneg : ∀ y ∈ Ioi (rootPlus lam lamΔ), drift lam lamΔ y < 0 := fun y hy => by
    rw [hfac]
    have hy0 : 0 < y := hp.trans hy
    have := mul_pos (mul_pos hlamΔ hy0) (mul_pos (sub_pos.2 hy) (sub_pos.2 (hm.trans hy0)))
    nlinarith
  refine ⟨hd, hm, hp, hp1, fun ρ hρ => ⟨fun h => ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hfac, mul_eq_zero, mul_eq_zero, mul_eq_zero] at h
    rcases h with ((h | h) | h) | h
    · exact absurd h (neg_ne_zero.2 hlamΔ.ne')
    · exact Or.inl h
    · exact Or.inr (sub_eq_zero.1 h)
    · exact absurd (sub_eq_zero.1 h) (by linarith [hρ.1])
  · rintro (h | h) <;> rw [h]
    exacts [hd0, hdp]
  · exact not_isLyapunovStable_of_pos hF hp hd0 hdp
      (fun y hy => hpos y ⟨hm.trans hy.1, hy.2⟩ hy.1)
      (fun y hy => ⟨hy.1.le, hy.2.le.trans hp1.le⟩)
  · exact (isLyapunovStable_of_pos_of_neg hF hp (lt_add_one _) hdp
      (fun y hy => hpos y ⟨hm.trans hy.1, hy.2⟩ hy.1) (fun y hy => hneg y hy.1) univ).1
  · intro x hx hx0
    rcases le_total (x 0) (rootPlus lam lamΔ) with h | h
    · exact (tendsto_of_forall_mem_Ico_pos hF hx h hdp fun y hy =>
        hpos y ⟨hm.trans_le (hx0.1.le.trans hy.1), hy.2⟩ (hx0.1.trans_le hy.1)).2.2
    · exact (tendsto_of_forall_mem_Ioc_neg hF hx h hdp fun y hy => hneg y hy.1).2.2

/-- **The endemic root vanishes at the edge threshold for weak triangle infectivity.** For a real
number $\lambda_\Delta \le 1$ (in the model $0 < \lambda_\Delta \le 1$), the root
$\rho^*_+ = (\lambda_\Delta - \lambda + \sqrt{\Delta}) / (2 \lambda_\Delta)$, with
$\Delta = (\lambda - \lambda_\Delta)^2 - 4 \lambda_\Delta (1 - \lambda)$, tends to $0$ as $\lambda$
decreases to $1$, that is, the endemic branch of the steady states joins $\rho = 0$
continuously at $\lambda = 1$.

Source: Derived here from the repository page [Bistability and discontinuous transition in simplicial contagion](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/simplicial-contagion-model/bistability-and-discontinuous-transition-in-simplicial-contagion.md),
which credits [I. Iacopini, G. Petri, A. Barrat and V. Latora, *Simplicial models of social
contagion* (Results ("Mean field approach"), Eqs. (2)–(4))][iacopini2019simplicial]
(not read; unverified) and [S. Majhi, M. Perc and D. Ghosh, *Dynamics on higher-order networks:
a review* (section 4.1)][majhi2022dynamics] (not read; unverified). -/
theorem tendsto_rootPlus_nhdsGT_one (hlamΔ1 : lamΔ ≤ 1) :
    Tendsto (fun lam => rootPlus lam lamΔ) (𝓝[>] 1) (𝓝 0) := by
  have hc : Continuous fun lam => rootPlus lam lamΔ := by
    have h : (fun lam => rootPlus lam lamΔ) =
        fun lam => (lamΔ - lam + √((lam - lamΔ) ^ 2 - 4 * lamΔ * (1 - lam))) / (2 * lamΔ) :=
      funext fun lam => by rw [rootPlus_def, discriminant_def]
    rw [h]
    fun_prop
  have h1 : rootPlus 1 lamΔ = 0 := by
    rw [rootPlus_def, discriminant_def, show ((1 : ℝ) - lamΔ) ^ 2 - 4 * lamΔ * (1 - 1) =
      (1 - lamΔ) ^ 2 by ring, sqrt_sq (by linarith)]
    ring
  exact h1 ▸ (hc.tendsto 1).mono_left nhdsWithin_le_nhds

theorem criticalInfectivity_lt_one (h : 1 < lamΔ) : criticalInfectivity lamΔ < 1 := by
  rw [criticalInfectivity_def]
  have hs := sq_sqrt (zero_le_one.trans h.le)
  nlinarith [sq_nonneg (√lamΔ - 1)]

/-- **Simplicial contagion below the critical edge infectivity.** Let $\lambda_\Delta > 1$ and
$0 \le \lambda < \lambda_c = 2 \sqrt{\lambda_\Delta} - \lambda_\Delta$ be real numbers. Then
$\lambda_c < 1$, the discriminant $\Delta = (\lambda - \lambda_\Delta)^2 - 4 \lambda_\Delta
(1 - \lambda)$ is negative, and $\rho = 0$ is the only real zero of
$-\rho + \lambda \rho (1 - \rho) + \lambda_\Delta \rho^2 (1 - \rho)$, that is, the only steady
state.

Source: Derived here from the repository page [Bistability and discontinuous transition in simplicial contagion](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/simplicial-contagion-model/bistability-and-discontinuous-transition-in-simplicial-contagion.md),
which credits [I. Iacopini, G. Petri, A. Barrat and V. Latora, *Simplicial models of social
contagion* (Results ("Mean field approach"), Eqs. (2)–(4))][iacopini2019simplicial]
(not read; unverified) and [S. Majhi, M. Perc and D. Ghosh, *Dynamics on higher-order networks:
a review* (section 4.1)][majhi2022dynamics] (not read; unverified). -/
theorem phase_of_lt_criticalInfectivity (h : 1 < lamΔ) (hlam0 : 0 ≤ lam)
    (hlam : lam < criticalInfectivity lamΔ) :
    criticalInfectivity lamΔ < 1 ∧ discriminant lam lamΔ < 0 ∧
      ∀ ρ, drift lam lamΔ ρ = 0 ↔ ρ = 0 := by
  have h0 : 0 < lamΔ := zero_lt_one.trans h
  have hs := sq_sqrt h0.le
  rw [criticalInfectivity_def] at hlam
  have hd : discriminant lam lamΔ < 0 := by
    rw [discriminant_eq]
    have h2 : lam + lamΔ < 2 * √lamΔ := by linarith
    nlinarith [sqrt_nonneg lamΔ]
  refine ⟨criticalInfectivity_lt_one h, hd, fun ρ => ⟨fun hρ => ?_, fun hρ => by
    simp [hρ, drift_def]⟩⟩
  have hq : 0 < lamΔ * ρ ^ 2 + (lam - lamΔ) * ρ + (1 - lam) := by
    rw [discriminant_def] at hd
    nlinarith [sq_nonneg (2 * lamΔ * ρ + (lam - lamΔ))]
  rw [drift_eq_neg_mul, mul_eq_zero] at hρ
  rcases hρ with hρ | hρ
  · exact neg_eq_zero.1 hρ
  · exact absurd hρ hq.ne'

/-- **Bistability in simplicial contagion.** Let $\lambda_\Delta > 1$ and $\lambda$ be real numbers
with $0 \le \lambda$ and $\lambda_c = 2 \sqrt{\lambda_\Delta} - \lambda_\Delta < \lambda < 1$, and
consider $\rho' = -\rho + \lambda \rho (1 - \rho) + \lambda_\Delta \rho^2 (1 - \rho)$ on
$[0, \infty)$, with $\rho^*_\pm = (\lambda_\Delta - \lambda \pm \sqrt{\Delta}) / (2 \lambda_\Delta)$
and $\Delta = (\lambda - \lambda_\Delta)^2 - 4 \lambda_\Delta (1 - \lambda)$.
A solution is a function $\rho : \mathbb{R} \to \mathbb{R}$ whose derivative at every $t \ge 0$
(from the right at $t = 0$) is the right-hand side at $\rho(t)$. A steady state $\rho^*$ is
Lyapunov stable for the solutions starting in a set $D$ if for every $\varepsilon > 0$ there is
$\delta > 0$ such that every solution with $\rho(0) \in D$ and $|\rho(0) - \rho^*| < \delta$
satisfies $|\rho(t) - \rho^*| < \varepsilon$ for all $t \ge 0$; without a set, $D = \mathbb{R}$.
Then $0 < \rho^*_- < \rho^*_+ < 1$, and the steady states in $[0, 1]$ are $0$, $\rho^*_-$
and $\rho^*_+$. The steady states $\rho = 0$ and $\rho^*_+$ are Lyapunov stable, and $\rho^*_-$ is
not Lyapunov stable for the solutions starting in $[0, 1]$. Every solution with
$0 \le \rho(0) < \rho^*_-$ tends to $0$, and every solution with $\rho^*_- < \rho(0) \le 1$ tends
to $\rho^*_+$, that is, $\rho^*_-$ is a critical mass.

Source: Derived here from the repository page [Bistability and discontinuous transition in simplicial contagion](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/simplicial-contagion-model/bistability-and-discontinuous-transition-in-simplicial-contagion.md),
which credits [I. Iacopini, G. Petri, A. Barrat and V. Latora, *Simplicial models of social
contagion* (Results ("Mean field approach"), Eqs. (2)–(4))][iacopini2019simplicial]
(not read; unverified) and [S. Majhi, M. Perc and D. Ghosh, *Dynamics on higher-order networks:
a review* (section 4.1)][majhi2022dynamics] (not read; unverified). -/
theorem phase_bistable (h : 1 < lamΔ) (hlam0 : 0 ≤ lam) (hc : criticalInfectivity lamΔ < lam)
    (hlam : lam < 1) :
    0 < rootMinus lam lamΔ ∧ rootMinus lam lamΔ < rootPlus lam lamΔ ∧ rootPlus lam lamΔ < 1 ∧
      (∀ ρ ∈ Icc (0 : ℝ) 1, drift lam lamΔ ρ = 0 ↔
        ρ = 0 ∨ ρ = rootMinus lam lamΔ ∨ ρ = rootPlus lam lamΔ) ∧
      IsLyapunovStable (Sol lam lamΔ) 0 univ ∧
      IsLyapunovStable (Sol lam lamΔ) (rootPlus lam lamΔ) univ ∧
      ¬ IsLyapunovStable (Sol lam lamΔ) (rootMinus lam lamΔ) (Icc 0 1) ∧
      IsGloballyAttracting (Sol lam lamΔ) 0 (Ico 0 (rootMinus lam lamΔ)) ∧
      IsGloballyAttracting (Sol lam lamΔ) (rootPlus lam lamΔ) (Ioc (rootMinus lam lamΔ) 1) := by
  have h0 : 0 < lamΔ := zero_lt_one.trans h
  have hs := sq_sqrt h0.le
  rw [criticalInfectivity_def] at hc
  have hd : 0 < discriminant lam lamΔ := by
    rw [discriminant_eq]
    have h2 : 2 * √lamΔ < lam + lamΔ := by linarith
    nlinarith [sqrt_nonneg lamΔ]
  have hfac := fun ρ => (drift_eq_mul_roots h0 hd.le ρ).1
  have hsum := roots_sum (lam := lam) h0.ne'
  have hprod := roots_prod h0.ne' hd.le
  have hlt := rootMinus_lt_rootPlus h0 hd
  have hprodpos : 0 < rootPlus lam lamΔ * rootMinus lam lamΔ := by
    rw [hprod]
    exact div_pos (by linarith) h0
  have hsumpos : 0 < rootPlus lam lamΔ + rootMinus lam lamΔ := by
    rw [hsum]
    exact div_pos (by linarith) h0
  have hm : 0 < rootMinus lam lamΔ := by
    by_contra hm
    replace hm := not_lt.1 hm
    nlinarith
  have hp1 : rootPlus lam lamΔ < 1 := by
    have hsum1 : rootPlus lam lamΔ + rootMinus lam lamΔ ≤ 1 := by
      rw [hsum, div_le_one h0]
      linarith
    have h1 := quadratic_eq_mul h0.ne' hd.le 1
    by_contra hp
    replace hp := not_lt.1 hp
    have : lamΔ * (1 - rootPlus lam lamΔ) * (1 - rootMinus lam lamΔ) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos h0.le (by linarith))
        (by linarith)
    nlinarith
  have hF := locallyLipschitz_drift lam lamΔ
  have hd0 : drift lam lamΔ 0 = 0 := by simp [drift_def]
  have hdm : drift lam lamΔ (rootMinus lam lamΔ) = 0 := by rw [hfac]; ring
  have hdp : drift lam lamΔ (rootPlus lam lamΔ) = 0 := by rw [hfac]; ring
  have hbelow : ∀ y ∈ Iio (0 : ℝ), 0 < drift lam lamΔ y := fun y hy => by
    rw [hfac]
    have := mul_pos (mul_pos h0 (neg_pos.2 hy))
      (mul_pos (sub_pos.2 (hy.trans (hm.trans hlt))) (sub_pos.2 (hy.trans hm)))
    nlinarith
  have hlow : ∀ y ∈ Ioo 0 (rootMinus lam lamΔ), drift lam lamΔ y < 0 := fun y hy => by
    rw [hfac]
    have := mul_pos (mul_pos h0 hy.1)
      (mul_pos (sub_pos.2 (hy.2.trans hlt)) (sub_pos.2 hy.2))
    nlinarith
  have hmid : ∀ y ∈ Ioo (rootMinus lam lamΔ) (rootPlus lam lamΔ), 0 < drift lam lamΔ y :=
    fun y hy => by
      rw [hfac]
      have := mul_pos (mul_pos h0 (hm.trans hy.1)) (mul_pos (sub_pos.2 hy.2) (sub_pos.2 hy.1))
      nlinarith
  have hhigh : ∀ y ∈ Ioi (rootPlus lam lamΔ), drift lam lamΔ y < 0 := fun y hy => by
    rw [hfac]
    have hy0 : 0 < y := (hm.trans hlt).trans hy
    have := mul_pos (mul_pos h0 hy0) (mul_pos (sub_pos.2 hy) (sub_pos.2 (hlt.trans hy)))
    nlinarith
  refine ⟨hm, hlt, hp1, fun ρ hρ => ⟨fun hz => ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hfac, mul_eq_zero, mul_eq_zero, mul_eq_zero] at hz
    rcases hz with ((hz | hz) | hz) | hz
    · exact absurd hz (neg_ne_zero.2 h0.ne')
    · exact Or.inl hz
    · exact Or.inr (Or.inr (sub_eq_zero.1 hz))
    · exact Or.inr (Or.inl (sub_eq_zero.1 hz))
  · rintro (hz | hz | hz) <;> rw [hz]
    exacts [hd0, hdm, hdp]
  · exact (isLyapunovStable_of_pos_of_neg hF (neg_one_lt_zero) hm hd0
      (fun y hy => hbelow y hy.2) hlow univ).1
  · exact (isLyapunovStable_of_pos_of_neg hF hlt (lt_add_one _) hdp hmid
      (fun y hy => hhigh y hy.1) univ).1
  · exact not_isLyapunovStable_of_neg hF hm hdm hd0 hlow
      (fun y hy => ⟨hy.1.le, (hy.2.trans hlt).le.trans hp1.le⟩)
  · intro x hx hx0
    exact (tendsto_of_forall_mem_Ioc_neg hF hx hx0.1 hd0 fun y hy =>
      hlow y ⟨hy.1, hy.2.trans_lt hx0.2⟩).2.2
  · intro x hx hx0
    rcases le_total (x 0) (rootPlus lam lamΔ) with hle | hle
    · exact (tendsto_of_forall_mem_Ico_pos hF hx hle hdp fun y hy =>
        hmid y ⟨hx0.1.trans_le hy.1, hy.2⟩).2.2
    · exact (tendsto_of_forall_mem_Ioc_neg hF hx hle hdp fun y hy => hhigh y hy.1).2.2

/-- **The double root at the critical edge infectivity.** For a real number $\lambda_\Delta > 1$
and $\lambda_c = 2 \sqrt{\lambda_\Delta} - \lambda_\Delta$, the discriminant
$(\lambda_c - \lambda_\Delta)^2 - 4 \lambda_\Delta (1 - \lambda_c)$ vanishes and

$$\rho^*_+ = \rho^*_- = \frac{\lambda_\Delta - \lambda_c}{2 \lambda_\Delta} > 0
\qquad \text{at } \lambda = \lambda_c,$$

that is, the endemic branch of steady states appears at a positive density.

Source: Derived here from the repository page [Bistability and discontinuous transition in simplicial contagion](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/epidemiology/epidemics-on-networks/stochastic-network-spatial-and-vector-models/simplicial-contagion-model/bistability-and-discontinuous-transition-in-simplicial-contagion.md),
which credits [I. Iacopini, G. Petri, A. Barrat and V. Latora, *Simplicial models of social
contagion* (Results ("Mean field approach"), Eqs. (2)–(4))][iacopini2019simplicial]
(not read; unverified) and [S. Majhi, M. Perc and D. Ghosh, *Dynamics on higher-order networks:
a review* (section 4.1)][majhi2022dynamics] (not read; unverified). -/
theorem rootPlus_criticalInfectivity (h : 1 < lamΔ) :
    discriminant (criticalInfectivity lamΔ) lamΔ = 0 ∧
      rootPlus (criticalInfectivity lamΔ) lamΔ = (lamΔ - criticalInfectivity lamΔ) / (2 * lamΔ) ∧
      rootMinus (criticalInfectivity lamΔ) lamΔ =
        (lamΔ - criticalInfectivity lamΔ) / (2 * lamΔ) ∧
      0 < (lamΔ - criticalInfectivity lamΔ) / (2 * lamΔ) := by
  have h0 : 0 < lamΔ := zero_lt_one.trans h
  have hs := sq_sqrt h0.le
  have hd : discriminant (criticalInfectivity lamΔ) lamΔ = 0 := by
    rw [discriminant_eq, criticalInfectivity_def]
    nlinarith
  refine ⟨hd, ?_, ?_, ?_⟩
  · rw [rootPlus_def, hd, sqrt_zero, add_zero]
  · rw [rootMinus_def, hd, sqrt_zero, sub_zero]
  · rw [criticalInfectivity_def]
    have : √lamΔ < lamΔ := (sqrt_lt' h0).2 (lt_self_pow₀ h one_lt_two)
    exact div_pos (by linarith) (by linarith)

end Domains.Biology.Epidemiology.SimplicialContagionBistability
