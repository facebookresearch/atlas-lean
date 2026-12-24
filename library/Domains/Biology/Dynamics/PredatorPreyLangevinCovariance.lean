/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Predation cross-covariance in chemical Langevin predator–prey models

Demographic events $k$ with intensities $f_k(x)$ and stoichiometric jumps $\nu_k$ in a system of
size $\Omega$ give the chemical Langevin diffusion with drift $b(x) = \sum_k f_k(x)\,\nu_k$ and
covariance $a(x) = \frac1\Omega \sum_k f_k(x)\,\nu_k \nu_k^{\mathsf T}$. For predation with the
Holling type II intensity $f(x) = mNP/(1 + N)$ and conversion efficiency $e$, three closures with
the same drift are compared: the Bernoulli-coupled closure (each predation event removes one prey
and, with probability $e$, adds one predator), the effective coupled closure with the single jump
$(-1, e)$, and the split-channel closure with independent prey-loss and predator-gain channels.
The two coupled closures give the predator–prey covariance $-e f(x)/\Omega$ and the split closure
gives $0$.

## Main definitions

* `langevinDrift S f x`, `langevinCovariance Ω S f x`: the drift $S f(x)$ and the covariance
  $\frac1\Omega S \operatorname{diag} f(x) S^{\mathsf T}$ of the chemical Langevin approximation for
  a stoichiometric matrix $S$, whose columns are the jumps, and intensities $f$.
* `hollingPredation m x`: the predation intensity $mNP/(1 + N)$.
* `bernoulliStoich`, `bernoulliRates`; `effectiveStoich`, `effectiveRates`; `splitStoich`,
  `splitRates`: the three predation closures.
* `bernoulliJumpLaw e`: for $0 \le e \le 1$, the law of the jump of one predation event of the
  Bernoulli closure.

## Main results

* `predation_cross_covariance`: the predator–prey covariance of each closure, its sign, and the
  equality of the three drifts.
* `bernoulli_ne_split`: the Bernoulli and split closures have the same drift but different
  covariances, an algebraic comparison of the two formulas for every $e > 0$ that is a comparison
  of the closures' chemical Langevin drift and covariance for $0 < e \le 1$.
* `langevinCovariance_bernoulli_eq_integral`: the Bernoulli covariance is $\frac1\Omega f(x)$ times
  the second moments of `bernoulliJumpLaw e`; in particular $\mathbb E[\nu_1 \nu_2] = -e$.
* `quadratic_blowup`: the field $(N, P) \mapsto (N^2, 0)$ is locally Lipschitz, but its solution
  from $(1, 1)$ is $(1/(1 - t), 1)$ and leaves every bounded set before $t = 1$.

## Implementation notes

The definitions are not exposed. `langevinDrift_def`, `langevinCovariance_def`,
`hollingPredation_apply`, `bernoulliStoich_def`, `bernoulliRates_def`, `effectiveStoich_def`,
`effectiveRates_def`, `splitStoich_def`, `splitRates_def`, `bernoulliJumpLaw_def` and
`quadraticField_apply` unfold them for importing modules.

## References

* [J. Yu and L. S. Wang, *Beyond Diagonal Noise: A Better Predator-Prey Modeling Framework with
  Cross-Covariance* (§4, (10)–(15); §5, (20)–(30) and Proposition 5.1)][yuwang2026diagonal].
-/

public section

open Matrix Filter Topology MeasureTheory

namespace Domains.Biology.Dynamics.PredatorPreyLangevinCovariance

section Langevin

variable {σ K : Type*} [Fintype K]

/-- **Chemical Langevin drift.** For a set of species $\sigma$, a finite set of event channels
$K$, a stoichiometric matrix $S \in \mathbb R^{\sigma \times K}$ whose column $\nu_k$ is the jump
of channel $k$, intensities $f_k : \mathbb R^\sigma \to \mathbb R$ and a state $x$, the drift is
$b(x) = S f(x) = \sum_k f_k(x)\,\nu_k$.

Source: [J. Yu and L. S. Wang, *Beyond Diagonal Noise: A Better Predator-Prey Modeling Framework
with Cross-Covariance* (§5, (21))][yuwang2026diagonal]. -/
def langevinDrift (S : Matrix σ K ℝ) (f : K → (σ → ℝ) → ℝ) (x : σ → ℝ) : σ → ℝ :=
  S *ᵥ fun k => f k x

-- Unfolds `langevinDrift`.
theorem langevinDrift_def (S : Matrix σ K ℝ) (f : K → (σ → ℝ) → ℝ) (x : σ → ℝ) :
    langevinDrift S f x = S *ᵥ fun k => f k x := by
  rw [langevinDrift]

/-- **Chemical Langevin covariance.** For a system size $\Omega$, a stoichiometric matrix $S$ whose
column $\nu_k$ is the jump of channel $k$, intensities $f_k$ and a state $x$, the diffusion
covariance is

$$a(x) = \frac1\Omega\, S \operatorname{diag} f(x)\, S^{\mathsf T}
= \frac1\Omega \sum_k f_k(x)\,\nu_k \nu_k^{\mathsf T}.$$

At $\Omega = 0$ the covariance is the zero matrix, with $1/0$ read as $0$.

Source: [J. Yu and L. S. Wang, *Beyond Diagonal Noise: A Better Predator-Prey Modeling Framework
with Cross-Covariance* (§5, (22))][yuwang2026diagonal]. -/
noncomputable def langevinCovariance [DecidableEq K] (Ω : ℝ) (S : Matrix σ K ℝ)
    (f : K → (σ → ℝ) → ℝ) (x : σ → ℝ) : Matrix σ σ ℝ :=
  Ω⁻¹ • (S * diagonal (fun k => f k x) * Sᵀ)

-- Unfolds `langevinCovariance`.
theorem langevinCovariance_def [DecidableEq K] (Ω : ℝ) (S : Matrix σ K ℝ)
    (f : K → (σ → ℝ) → ℝ) (x : σ → ℝ) :
    langevinCovariance Ω S f x = Ω⁻¹ • (S * diagonal (fun k => f k x) * Sᵀ) := by
  rw [langevinCovariance]

/-- **Coordinates of the chemical Langevin drift.** For a stoichiometric matrix
$S \in \mathbb R^{\sigma \times K}$ with finitely many channels $K$, intensities $f_k$ and a state
$x$, coordinate $i$ of the drift $S f(x)$ is $\sum_k f_k(x)\,S_{ik}$.

Source: derived here. -/
theorem langevinDrift_apply (S : Matrix σ K ℝ) (f : K → (σ → ℝ) → ℝ) (x : σ → ℝ) (i : σ) :
    langevinDrift S f x i = ∑ k, f k x * S i k := by
  simp [langevinDrift, mulVec, dotProduct, mul_comm]

/-- **Entries of the chemical Langevin covariance.** For a system size $\Omega$, a stoichiometric
matrix $S$ whose column $\nu_k$ is the jump of channel $k$ (finitely many channels), intensities
$f_k$ and a state $x$, entry $(i, j)$ of the covariance
$\frac1\Omega S \operatorname{diag} f(x)\, S^{\mathsf T}$ is
$\frac1\Omega \sum_k f_k(x)\,(\nu_k)_i (\nu_k)_j$, with $1/0$ read as $0$.

Source: derived here. -/
theorem langevinCovariance_apply [DecidableEq K] (Ω : ℝ) (S : Matrix σ K ℝ)
    (f : K → (σ → ℝ) → ℝ) (x : σ → ℝ) (i j : σ) :
    langevinCovariance Ω S f x i j = Ω⁻¹ * ∑ k, f k x * (S i k * S j k) := by
  rw [langevinCovariance, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.mul_diagonal, Matrix.transpose_apply]
  ring

end Langevin

/-! ### Predation closures -/

/-- **Holling type II predation intensity.** For a predation rate $m$ and a state $x = (N, P)$,
coordinate 1 the prey density $N$ and coordinate 2 the predator density $P$ (Lean indices 0 and 1),
the intensity of predation is $f(x) = mNP/(1 + N)$. The source uses it on $D = (0, \infty)^2$; the
definition takes every $x$, and at $N = -1$ it is $0$, with quotients by $0$ read as $0$.

Source: [J. Yu and L. S. Wang, *Beyond Diagonal Noise: A Better Predator-Prey Modeling Framework
with Cross-Covariance* (§5, (23))][yuwang2026diagonal]. -/
noncomputable def hollingPredation (m : ℝ) (x : Fin 2 → ℝ) : ℝ :=
  m * x 0 * x 1 / (1 + x 0)

-- Unfolds `hollingPredation`.
theorem hollingPredation_apply (m : ℝ) (x : Fin 2 → ℝ) :
    hollingPredation m x = m * x 0 * x 1 / (1 + x 0) := by
  rw [hollingPredation]

/-- **Bernoulli-coupled predation channels.** The stoichiometric matrix of the two predation
channels of the Bernoulli-coupled closure: predation with successful conversion, jump $(-1, 1)$,
and predation without conversion, jump $(-1, 0)$ (prey first, predator second).

Source: [J. Yu and L. S. Wang, *Beyond Diagonal Noise: A Better Predator-Prey Modeling Framework
with Cross-Covariance* (§4, (10))][yuwang2026diagonal]. -/
def bernoulliStoich : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1, -1; 1, 0]

-- Unfolds `bernoulliStoich`.
theorem bernoulliStoich_def : bernoulliStoich = !![-1, -1; 1, 0] := by
  rw [bernoulliStoich]

/-- **Bernoulli-coupled predation intensities.** For a predation rate $m$ and a conversion
efficiency $e$, the intensities $e f(x)$ and $(1 - e) f(x)$ of predation with and without
conversion, where $f$ is the Holling type II intensity (`hollingPredation`). For $0 \le e \le 1$
they split predation events of intensity $f(x)$ by a conversion that succeeds with probability
$e$.

Source: [J. Yu and L. S. Wang, *Beyond Diagonal Noise: A Better Predator-Prey Modeling Framework
with Cross-Covariance* (§4, before (10), and (14))][yuwang2026diagonal]. -/
noncomputable def bernoulliRates (m e : ℝ) : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  ![fun x => e * hollingPredation m x, fun x => (1 - e) * hollingPredation m x]

-- Unfolds `bernoulliRates`.
theorem bernoulliRates_def (m e : ℝ) :
    bernoulliRates m e =
      ![fun x => e * hollingPredation m x, fun x => (1 - e) * hollingPredation m x] := by
  rw [bernoulliRates]

/-- **Effective coupled predation channel.** For a conversion efficiency $e$, the stoichiometric
matrix of the single effective predation channel with jump $(-1, e)$.

Source: [J. Yu and L. S. Wang, *Beyond Diagonal Noise: A Better Predator-Prey Modeling Framework
with Cross-Covariance* (§5, (26))][yuwang2026diagonal]. -/
def effectiveStoich (e : ℝ) : Matrix (Fin 2) (Fin 1) ℝ :=
  !![-1; e]

-- Unfolds `effectiveStoich`.
theorem effectiveStoich_def (e : ℝ) : effectiveStoich e = !![-1; e] := by
  rw [effectiveStoich]

/-- **Effective coupled predation intensity.** For a predation rate $m$, the intensity of the
effective predation channel, the Holling type II intensity $f(x)$ (`hollingPredation`).

Source: [J. Yu and L. S. Wang, *Beyond Diagonal Noise: A Better Predator-Prey Modeling Framework
with Cross-Covariance* (§5, (26))][yuwang2026diagonal]. -/
noncomputable def effectiveRates (m : ℝ) : Fin 1 → (Fin 2 → ℝ) → ℝ :=
  ![hollingPredation m]

-- Unfolds `effectiveRates`.
theorem effectiveRates_def (m : ℝ) : effectiveRates m = ![hollingPredation m] := by
  rw [effectiveRates]

/-- **Split predation channels.** The stoichiometric matrix of the split-channel closure: a
prey-loss channel with jump $(-1, 0)$ and an independent predator-gain channel with jump
$(0, 1)$.

Source: [J. Yu and L. S. Wang, *Beyond Diagonal Noise: A Better Predator-Prey Modeling Framework
with Cross-Covariance* (§4, after (15), and §5, before (29))][yuwang2026diagonal]. -/
def splitStoich : Matrix (Fin 2) (Fin 2) ℝ :=
  !![-1, 0; 0, 1]

-- Unfolds `splitStoich`.
theorem splitStoich_def : splitStoich = !![-1, 0; 0, 1] := by
  rw [splitStoich]

/-- **Split predation intensities.** For a predation rate $m$ and a conversion efficiency $e$,
the intensities $f(x)$ of prey loss and $e f(x)$ of predator gain, where $f$ is the Holling type
II intensity (`hollingPredation`).

Source: [J. Yu and L. S. Wang, *Beyond Diagonal Noise: A Better Predator-Prey Modeling Framework
with Cross-Covariance* (§4, after (15), and §5, before (29))][yuwang2026diagonal]. -/
noncomputable def splitRates (m e : ℝ) : Fin 2 → (Fin 2 → ℝ) → ℝ :=
  ![hollingPredation m, fun x => e * hollingPredation m x]

-- Unfolds `splitRates`.
theorem splitRates_def (m e : ℝ) :
    splitRates m e = ![hollingPredation m, fun x => e * hollingPredation m x] := by
  rw [splitRates]

/-- **Structural predation cross-covariance.** Let $m$ be a predation rate, $e$ a conversion
efficiency, $\Omega$ a system size and $x = (N, P)$ a state, prey first and predator second, and let
$f(x) = mNP/(1 + N)$ be the Holling type II predation intensity. For event channels with jumps
$\nu_k \in \mathbb R^2$ and intensities $f_k$, the chemical Langevin drift is
$b(x) = \sum_k f_k(x)\,\nu_k$ and the covariance is
$a(x) = \frac1\Omega \sum_k f_k(x)\,\nu_k \nu_k^{\mathsf T}$; quotients with a zero denominator are
read as $0$. The Bernoulli-coupled closure has the jumps $(-1, 1)$ and $(-1, 0)$ with intensities
$e f(x)$ and $(1 - e) f(x)$, the effective closure the single jump $(-1, e)$ with intensity $f(x)$,
and the split-channel closure the jumps $(-1, 0)$ and $(0, 1)$ with intensities $f(x)$ and $e f(x)$.
Their predator–prey entries $a_{12}(x)$ are $-e f(x)/\Omega$, $-e f(x)/\Omega$ and $0$ (at
$\Omega = 0$ all three are $0$), and all three drifts equal $(-f(x), e f(x))$. For $m > 0$,
$x \in D = (0, \infty)^2$ and a conversion efficiency $0 \le e \le 1$, where every intensity is
nonnegative, these entries are the predation contribution to the predator–prey covariance. If
$m > 0$, $e > 0$, $\Omega > 0$ and $x \in D$, the two coupled entries are negative.

Source: [J. Yu and L. S. Wang, *Beyond Diagonal Noise: A Better Predator-Prey Modeling Framework
with Cross-Covariance* (§5, (24)–(30) and Proposition 5.1)][yuwang2026diagonal], stated there for
$x \in D$ and $e \in (0, 1]$; the identities are derived here for every $x$, $e$ and
$\Omega$. -/
theorem predation_cross_covariance (m e Ω : ℝ) (x : Fin 2 → ℝ) :
    langevinCovariance Ω bernoulliStoich (bernoulliRates m e) x 0 1 =
        -(Ω⁻¹ * (e * hollingPredation m x)) ∧
      langevinCovariance Ω (effectiveStoich e) (effectiveRates m) x 0 1 =
        -(Ω⁻¹ * (e * hollingPredation m x)) ∧
      langevinCovariance Ω splitStoich (splitRates m e) x 0 1 = 0 ∧
      (0 < m → 0 < e → 0 < Ω → 0 < x 0 → 0 < x 1 →
        langevinCovariance Ω bernoulliStoich (bernoulliRates m e) x 0 1 < 0 ∧
          langevinCovariance Ω (effectiveStoich e) (effectiveRates m) x 0 1 < 0) ∧
      langevinDrift bernoulliStoich (bernoulliRates m e) x =
        ![-hollingPredation m x, e * hollingPredation m x] ∧
      langevinDrift (effectiveStoich e) (effectiveRates m) x =
        ![-hollingPredation m x, e * hollingPredation m x] ∧
      langevinDrift splitStoich (splitRates m e) x =
        ![-hollingPredation m x, e * hollingPredation m x] := by
  have hB : langevinCovariance Ω bernoulliStoich (bernoulliRates m e) x 0 1 =
      -(Ω⁻¹ * (e * hollingPredation m x)) := by
    rw [langevinCovariance_apply, Fin.sum_univ_two]
    simp only [bernoulliStoich, bernoulliRates, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one]
    ring
  have hE : langevinCovariance Ω (effectiveStoich e) (effectiveRates m) x 0 1 =
      -(Ω⁻¹ * (e * hollingPredation m x)) := by
    rw [langevinCovariance_apply, Fin.sum_univ_one]
    simp only [effectiveStoich, effectiveRates, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one]
    ring
  refine ⟨hB, hE, ?_, fun hm he hΩ hN hP => ?_, ?_, ?_, ?_⟩
  · rw [langevinCovariance_apply, Fin.sum_univ_two]
    simp only [splitStoich, splitRates, of_apply, cons_val', cons_val_zero, cons_val_one,
      empty_val', cons_val_fin_one]
    ring
  · have hf : 0 < hollingPredation m x := by
      unfold hollingPredation
      positivity
    have h : 0 < Ω⁻¹ * (e * hollingPredation m x) := by positivity
    rw [hB, hE]
    exact ⟨by linarith, by linarith⟩
  · funext i
    fin_cases i <;>
      simp only [langevinDrift_apply, Fin.sum_univ_two, bernoulliStoich, bernoulliRates, of_apply,
        cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.zero_eta,
        Fin.mk_one] <;> ring
  · funext i
    fin_cases i <;>
      simp only [langevinDrift_apply, Fin.sum_univ_one, effectiveStoich, effectiveRates, of_apply,
        cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.zero_eta,
        Fin.mk_one] <;> ring
  · funext i
    fin_cases i <;>
      simp only [langevinDrift_apply, Fin.sum_univ_two, splitStoich, splitRates, of_apply,
        cons_val', cons_val_zero, cons_val_one, empty_val', cons_val_fin_one, Fin.zero_eta,
        Fin.mk_one] <;> ring

/-- **Drift equivalence does not imply covariance equivalence.** Let $m > 0$, $e > 0$, $\Omega > 0$
and $x = (N, P) \in D = (0, \infty)^2$, and let $f(x) = mNP/(1 + N)$. Consider the channels of the
Bernoulli-coupled closure (jumps $(-1, 1)$ and $(-1, 0)$ with rates $e f(x)$ and $(1 - e) f(x)$)
and of the split-channel closure (jumps $(-1, 0)$ and $(0, 1)$ with rates $f(x)$ and $e f(x)$).
The two closures give the same value of $\sum_k f_k(x)\,\nu_k$ and different values of
$\frac1\Omega \sum_k f_k(x)\,\nu_k \nu_k^{\mathsf T}$, where $\nu_k$ and $f_k$ are the jumps and
rates of the closure's channels. This is an algebraic comparison of the two formulas for every
$e > 0$. Only for a conversion efficiency $0 < e \le 1$, where every rate is nonnegative, are they
the chemical Langevin drift and covariance of the two closures; for $e > 1$ the rate
$(1 - e) f(x)$ is negative.

Source: [J. Yu and L. S. Wang, *Beyond Diagonal Noise: A Better Predator-Prey Modeling Framework
with Cross-Covariance* (§5, after Proposition 5.1)][yuwang2026diagonal]; the proof is derived
here. -/
theorem bernoulli_ne_split {m e Ω : ℝ} (hm : 0 < m) (he : 0 < e) (hΩ : 0 < Ω) {x : Fin 2 → ℝ}
    (hN : 0 < x 0) (hP : 0 < x 1) :
    langevinDrift bernoulliStoich (bernoulliRates m e) x =
        langevinDrift splitStoich (splitRates m e) x ∧
      langevinCovariance Ω bernoulliStoich (bernoulliRates m e) x ≠
        langevinCovariance Ω splitStoich (splitRates m e) x := by
  obtain ⟨-, -, hS, hneg, hdB, -, hdS⟩ := predation_cross_covariance m e Ω x
  refine ⟨hdB.trans hdS.symm, fun h => ?_⟩
  have h01 := congrFun (congrFun h 0) 1
  rw [hS] at h01
  exact absurd h01 (hneg hm he hΩ hN hP).1.ne

/-! ### The Bernoulli closure as one predation event with a random jump -/

/-- **Jump law of a Bernoulli-coupled predation event.** For a real number $e$, the measure
$\max(e, 0)\,\delta_{(-1, 1)} + \max(1 - e, 0)\,\delta_{(-1, 0)}$ on $\mathbb R^2$, where $\delta_v$
is the unit point mass at $v$ and coordinates list prey first and predator second. For a
conversion efficiency $0 \le e \le 1$ it is $e\,\delta_{(-1, 1)} + (1 - e)\,\delta_{(-1, 0)}$, the
law of the jump of one predation event that removes one prey and, with probability $e$, adds one
predator.

Source: [J. Yu and L. S. Wang, *Beyond Diagonal Noise: A Better Predator-Prey Modeling Framework
with Cross-Covariance* (§4, the sentence before (10), and (10))][yuwang2026diagonal]. -/
noncomputable def bernoulliJumpLaw (e : ℝ) : Measure (Fin 2 → ℝ) :=
  ENNReal.ofReal e • Measure.dirac ![-1, 1] + ENNReal.ofReal (1 - e) • Measure.dirac ![-1, 0]

-- Unfolds `bernoulliJumpLaw`.
theorem bernoulliJumpLaw_def (e : ℝ) :
    bernoulliJumpLaw e =
      ENNReal.ofReal e • Measure.dirac ![-1, 1] +
        ENNReal.ofReal (1 - e) • Measure.dirac ![-1, 0] := by
  rw [bernoulliJumpLaw]

/-- **The Bernoulli jump law is a probability measure.** For $0 \le e \le 1$, the measure
$e\,\delta_{(-1, 1)} + (1 - e)\,\delta_{(-1, 0)}$ on $\mathbb R^2$, where $\delta_v$ is the unit
point mass at $v$, is a probability measure.

Source: derived here. -/
theorem isProbabilityMeasure_bernoulliJumpLaw {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) :
    IsProbabilityMeasure (bernoulliJumpLaw e) := by
  constructor
  have h : ENNReal.ofReal e + ENNReal.ofReal (1 - e) = 1 := by
    rw [← ENNReal.ofReal_add he0 (by linarith), add_sub_cancel, ENNReal.ofReal_one]
  simpa [bernoulliJumpLaw] using h

/-- **Integrals against the Bernoulli jump law.** For $0 \le e \le 1$ and every function
$g : \mathbb R^2 \to \mathbb R$, the integral of $g$ against
$e\,\delta_{(-1, 1)} + (1 - e)\,\delta_{(-1, 0)}$, with $\delta_v$ the unit point mass at $v$, is
$e\,g(-1, 1) + (1 - e)\,g(-1, 0)$.

Source: derived here. -/
theorem integral_bernoulliJumpLaw {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (g : (Fin 2 → ℝ) → ℝ) :
    ∫ ν, g ν ∂(bernoulliJumpLaw e) = e * g ![-1, 1] + (1 - e) * g ![-1, 0] := by
  have hi (a : Fin 2 → ℝ) (c : ℝ) : Integrable g (ENNReal.ofReal c • Measure.dirac a) :=
    (integrable_dirac eNorm_lt_top).smul_measure ENNReal.ofReal_ne_top
  rw [bernoulliJumpLaw, integral_add_measure (hi _ _) (hi _ _), integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac, ENNReal.toReal_ofReal he0,
    ENNReal.toReal_ofReal (by linarith), smul_eq_mul, smul_eq_mul]

/-- **The Bernoulli closure as an expectation over the jump law.** Let $0 \le e \le 1$ be a
conversion efficiency, $m$ a predation rate, $\Omega$ a system size and $x = (N, P)$ a state, let
$f(x) = mNP/(1 + N)$, and let $J = (J_1, J_2)$ be a random jump equal to $(-1, 1)$ with
probability $e$ and to $(-1, 0)$ with probability $1 - e$. Every entry $(i, j)$ of the chemical
Langevin covariance $\frac1\Omega \sum_k f_k(x)\,\nu_k \nu_k^{\mathsf T}$ of the Bernoulli-coupled
closure, whose channels have the jumps $\nu_1 = (-1, 1)$ and $\nu_2 = (-1, 0)$ and the intensities
$e f(x)$ and $(1 - e) f(x)$, equals $\frac1\Omega f(x)\,\mathbb E[J_i J_j]$, with quotients by $0$
read as $0$; in particular $\mathbb E[J_1 J_2] = -e$.

Source: derived here, for the predation channels of [J. Yu and L. S. Wang, *Beyond Diagonal Noise: A
Better Predator-Prey Modeling Framework with Cross-Covariance* (§4, (10) and (14), with the
Bernoulli-conversion reading in the sentence before (10); §5, (24))][yuwang2026diagonal]; the
Expansion section of the ATLAS roadmap page *Predation cross-covariance in chemical Langevin
predator–prey models* computes $\mathbb E[\nu_1 \nu_2] = -e$ for this jump. -/
theorem langevinCovariance_bernoulli_eq_integral {e : ℝ} (he0 : 0 ≤ e) (he1 : e ≤ 1) (m Ω : ℝ)
    (x : Fin 2 → ℝ) (i j : Fin 2) :
    langevinCovariance Ω bernoulliStoich (bernoulliRates m e) x i j =
        Ω⁻¹ * (hollingPredation m x * ∫ ν, ν i * ν j ∂(bernoulliJumpLaw e)) ∧
      ∫ ν, ν 0 * ν 1 ∂(bernoulliJumpLaw e) = -e := by
  refine ⟨?_, ?_⟩
  · rw [langevinCovariance_apply, Fin.sum_univ_two, integral_bernoulliJumpLaw he0 he1]
    have h0 : ∀ i, bernoulliStoich i 0 = (![-1, 1] : Fin 2 → ℝ) i := fun i => by
      fin_cases i <;> rfl
    have h1 : ∀ i, bernoulliStoich i 1 = (![-1, 0] : Fin 2 → ℝ) i := fun i => by
      fin_cases i <;> rfl
    simp only [h0, h1, bernoulliRates, cons_val_zero, cons_val_one]
    ring
  · rw [integral_bernoulliJumpLaw he0 he1]
    simp only [cons_val_zero, cons_val_one]
    ring

/-! ### A locally Lipschitz drift that explodes -/

/-- **A quadratic drift.** The vector field $(N, P) \mapsto (N^2, 0)$ on $\mathbb R^2$, the drift of
$dN = N^2\,dt$, $dP = 0$.

Source: the ATLAS roadmap page *Predation cross-covariance in chemical Langevin predator–prey
models*, which gives this system after its Theorem 7.1. -/
def quadraticField (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![x 0 ^ 2, 0]

-- Unfolds `quadraticField`.
theorem quadraticField_apply (x : Fin 2 → ℝ) : quadraticField x = ![x 0 ^ 2, 0] := by
  rw [quadraticField]

/-- **A locally Lipschitz drift whose solution explodes.** Write states as $x = (N, P)$, prey
first (Lean indices 0 and 1). The field $(N, P) \mapsto (N^2, 0)$ is locally Lipschitz on
$\mathbb R^2$. The curve $(1/(1 - t), 1)$ starts at $(1, 1) \in D = (0, \infty)^2$, solves
$\dot N = N^2$, $\dot P = 0$ for $t < 1$, and its first coordinate tends to $+\infty$ as
$t \to 1^-$. Every curve $x(t) = (N(t), P(t))$ with $x(0) = (1, 1)$ that is differentiable at each
$t \in [0, T)$ (two-sided at $t = 0$ too) with derivative $(N(t)^2, 0)$ has $T \le 1$ and equals
$(1/(1 - t), 1)$ on $[0, T)$. So the ordinary differential equation $dN = N^2\,dt$, $dP = 0$ from
$(1, 1)$ explodes at $t = 1$.

Source: the ATLAS roadmap page *Predation cross-covariance in chemical Langevin predator–prey
models*, which gives this system after its Theorem 7.1 as one with locally Lipschitz coefficients
that explodes at $t = 1$ from $(1, 1)$; the explicit solution, its uniqueness, the bound $T \le 1$
and the proofs are derived here. -/
theorem quadratic_blowup :
    LocallyLipschitz quadraticField ∧
      (∀ t < 1, HasDerivAt (fun s : ℝ => ![(1 - s)⁻¹, 1])
        (quadraticField ![(1 - t)⁻¹, 1]) t) ∧
      Tendsto (fun t : ℝ => (1 - t)⁻¹) (𝓝[<] 1) atTop ∧
      ∀ (T : ℝ) (x : ℝ → Fin 2 → ℝ), x 0 = ![1, 1] →
        (∀ t ∈ Set.Ico 0 T, HasDerivAt x (quadraticField (x t)) t) →
          T ≤ 1 ∧ ∀ t ∈ Set.Ico 0 T, x t = ![(1 - t)⁻¹, 1] := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ContDiff.locallyLipschitz (𝕂 := ℝ) (contDiff_pi.2 fun i => ?_)
    fin_cases i
    · exact (contDiff_apply ℝ (fun _ : Fin 2 => ℝ) 0).pow 2
    · exact contDiff_const
  · intro t ht
    have hne : 1 - t ≠ 0 := by linarith
    refine hasDerivAt_pi.2 fun i => ?_
    fin_cases i
    · have h : HasDerivAt (fun s : ℝ => (1 - s)⁻¹) ((1 - t)⁻¹ ^ 2) t := by
        have h0 := ((hasDerivAt_id t).const_sub 1).inv hne
        convert h0 using 1
        · funext s
          simp
        · simp only [id]
          field_simp
      simpa [quadraticField] using h
    · simpa [quadraticField] using hasDerivAt_const t (1 : ℝ)
  · have h : Tendsto (fun t : ℝ => 1 - t) (𝓝[<] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
      · have h1 : Tendsto (fun t : ℝ => 1 - t) (𝓝 1) (𝓝 (1 - 1)) :=
          (continuous_const.sub continuous_id).tendsto (1 : ℝ)
        rw [sub_self] at h1
        exact h1.mono_left nhdsWithin_le_nhds
      · filter_upwards [self_mem_nhdsWithin] with t ht
        exact sub_pos.2 ht
    exact tendsto_inv_nhdsGT_zero.comp h
  · intro T x hx0 hx
    have hcomp : ∀ t ∈ Set.Ico 0 T, HasDerivAt (fun s => x s 0) (x t 0 ^ 2) t ∧
        HasDerivAt (fun s => x s 1) 0 t := by
      intro t ht
      have h := hasDerivAt_pi.1 (hx t ht)
      exact ⟨by simpa [quadraticField] using h 0, by simpa [quadraticField] using h 1⟩
    -- the prey coordinate is nondecreasing, so at least `1`
    have hmono : MonotoneOn (fun s => x s 0) (Set.Ico 0 T) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 T) ?_ ?_ ?_
      · exact fun t ht => (hcomp t ht).1.continuousAt.continuousWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        exact (hcomp t (Set.Ioo_subset_Ico_self ht)).1.differentiableAt.differentiableWithinAt
      · intro t ht
        rw [interior_Ico] at ht
        rw [(hcomp t (Set.Ioo_subset_Ico_self ht)).1.deriv]
        positivity
    have hge : ∀ t ∈ Set.Ico 0 T, 1 ≤ x t 0 := by
      intro t ht
      have h0 : (0 : ℝ) ∈ Set.Ico 0 T := ⟨le_rfl, lt_of_le_of_lt ht.1 ht.2⟩
      have := hmono h0 ht ht.1
      simpa [hx0] using this
    -- `1 / x₀ + t` and `x₁` are constant
    have hconst : ∀ t ∈ Set.Ico 0 T, (x t 0)⁻¹ + t = 1 ∧ x t 1 = 1 := by
      intro t ht
      have hsub : Set.Icc 0 t ⊆ Set.Ico 0 T := fun s hs => ⟨hs.1, lt_of_le_of_lt hs.2 ht.2⟩
      have hg : ∀ s ∈ Set.Ico 0 T, HasDerivAt (fun r => (x r 0)⁻¹ + r) 0 s := by
        intro s hs
        have hne : x s 0 ≠ 0 := by linarith [hge s hs]
        have h := ((hcomp s hs).1.inv hne).add (hasDerivAt_id s)
        convert h using 1
        · funext r
          simp
        · field_simp
          ring
      have c1 := constant_of_has_deriv_right_zero (f := fun r => (x r 0)⁻¹ + r)
        (fun s hs => (hg s (hsub hs)).continuousAt.continuousWithinAt)
        (fun s hs => (hg s (hsub (Set.Ico_subset_Icc_self hs))).hasDerivWithinAt) t
        ⟨ht.1, le_rfl⟩
      have c2 := constant_of_has_deriv_right_zero (f := fun r => x r 1)
        (fun s hs => (hcomp s (hsub hs)).2.continuousAt.continuousWithinAt)
        (fun s hs => (hcomp s (hsub (Set.Ico_subset_Icc_self hs))).2.hasDerivWithinAt) t
        ⟨ht.1, le_rfl⟩
      simp only [hx0, cons_val_zero, cons_val_one, inv_one, add_zero] at c1 c2
      exact ⟨c1, c2⟩
    have hlt : ∀ t ∈ Set.Ico 0 T, t < 1 := by
      intro t ht
      have h := (hconst t ht).1
      have hpos : 0 < (x t 0)⁻¹ := inv_pos.2 (by linarith [hge t ht])
      linarith
    refine ⟨?_, fun t ht => ?_⟩
    · by_contra hT
      push Not at hT
      exact lt_irrefl _ (hlt 1 ⟨zero_le_one, hT⟩)
    · obtain ⟨h0, h1⟩ := hconst t ht
      have hne : x t 0 ≠ 0 := by linarith [hge t ht]
      funext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, cons_val_zero]
        rw [show 1 - t = (x t 0)⁻¹ by linarith, inv_inv]
      · simpa using h1

end Domains.Biology.Dynamics.PredatorPreyLangevinCovariance
