/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.RegularVariation
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

/-! # Self-similar and non-self-similar Ostwald ripening in the Lifshitz–Slyozov–Wagner model -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- **Measure-valued weak solutions of the LSW equations in the radius variable.** For $\alpha > 0$
a family $(\mu_t)_{t \in \mathbb{R}}$ of measures on $\mathbb{R}$ (the number distributions of
particle radii) is a weak solution on $[0, \infty)$ of

$$\partial_t f + \partial_R \bigl(v(t, R) f\bigr) = 0,\qquad
  v(t, R) = \frac{\alpha}{R} \Bigl(\frac{1}{\bar R(t)} - \frac{1}{R}\Bigr),\qquad
  \bar R(t) = \frac{\int R\, d\mu_t(R)}{\mu_t(\mathbb{R})},$$

with particles removed when they reach $R = 0$, when: for $t \ge 0$, $\mu_t$ is a finite measure
with $\mu_t((-\infty, 0]) = 0$, $\mu_t(\mathbb{R}) > 0$, and $R \mapsto R$ and $R \mapsto R^3$
integrable; and for every $C^1$ test function $\phi$ with compact support contained in
$(0, \infty)$ and every $t \ge 0$, the map $s \mapsto \int \phi'(R)\, v(s, R)\, d\mu_s(R)$ is
integrable on $[0, t]$ and

$$\int \phi\, d\mu_t = \int \phi\, d\mu_0 + \int_0^t \int \phi'(R)\, v(s, R)\, d\mu_s(R)\, ds .$$

The test functions vanish near $R = 0$, which encodes the removal of particles there. Division by
$0$ gives $0$, and an integral of a function that is not integrable is taken to be $0$.

Source: B. Niethammer and R. L. Pego, *Non-self-similar behavior in the LSW theory of Ostwald
ripening*, Journal of Statistical Physics 95 (1999), no. 5–6, 867–902,
https://doi.org/10.1023/a:1004546215920, read in the version arXiv:cond-mat/9808036v2, Sec. 1,
eqs. (1)–(3) (the equations in the volume variable); I. M. Lifshitz and V. V. Slyozov, *The kinetics
of precipitation from supersaturated solid solutions*, Journal of Physics and Chemistry of Solids 19
(1961), no. 1–2, 35–50, https://doi.org/10.1016/0022-3697(61)90054-3 (not read; unverified),
credited in Sec. 1 of Niethammer and Pego for the radius form. The cited sources do not state the
measure-valued weak formulation; it is a choice of this definition. -/
def IsLSWWeakSolution (α : ℝ) (μ : ℝ → Measure ℝ) : Prop :=
  let Rbar : Measure ℝ → ℝ := fun ν => (∫ R, R ∂ν) / (ν univ).toReal
  let vel : ℝ → ℝ → ℝ := fun Rb R => α / R * (1 / Rb - 1 / R)
  (∀ t, 0 ≤ t → IsFiniteMeasure (μ t) ∧ μ t (Iic 0) = 0 ∧ 0 < μ t univ ∧
    Integrable (fun R => R) (μ t) ∧ Integrable (fun R => R ^ 3) (μ t)) ∧
  ∀ φ : ℝ → ℝ, ContDiff ℝ 1 φ → HasCompactSupport φ → tsupport φ ⊆ Ioi 0 → ∀ t, 0 ≤ t →
    IntegrableOn (fun s => ∫ R, deriv φ R * vel (Rbar (μ s)) R ∂(μ s)) (Icc 0 t) ∧
    ∫ R, φ R ∂(μ t) = ∫ R, φ R ∂(μ 0) + ∫ s in (0 : ℝ)..t,
      ∫ R, deriv φ R * vel (Rbar (μ s)) R ∂(μ s)

/-- **The self-similar solutions of the LSW equations.** Let $\alpha > 0$ and
$\gamma \in (0, \tfrac49]$, and let $z_\gamma > 0$ be the smallest positive root of
$\gamma z^3 - 3z + 3$. Then there is a profile
$F_\gamma : \mathbb{R} \to \mathbb{R}$ with $F_\gamma \ge 0$, $F_\gamma > 0$ and $C^\infty$ on
$(0, z_\gamma)$, and $F_\gamma = 0$ on $[z_\gamma, \infty)$, such that for every
$\bar R(0) > 0$, with $\bar R(t) = (\bar R(0)^3 + \gamma \alpha t)^{1/3}$, the measures
$\mu_t = f(t, R)\, dR$ with density

$$f(t, R) = \bar R(t)^{-4} F_\gamma\bigl(R / \bar R(t)\bigr)$$

(negative values of the density read as $0$) form a measure-valued weak solution of the LSW
equations in the radius variable whose mean radius at time $t \ge 0$ is $\bar R(t)$. Near the edge
of the support:

1. for $\gamma = \tfrac49$, $F_\gamma(z) / (z_\gamma - z)^k \to 0$ as $z \to z_\gamma^-$ for
   every $k \in \mathbb{N}$;
2. for $\gamma < \tfrac49$, $F_\gamma(z) / (z_\gamma - z)^{p(\gamma)} \to C_\gamma$ as
   $z \to z_\gamma^-$ for some $C_\gamma > 0$, where
   $p(\gamma) = \gamma z_\gamma^2 / (1 - \gamma z_\gamma^2) - 1$ (a real power).

Source: B. Niethammer and R. L. Pego, *Non-self-similar behavior in the LSW theory of Ostwald
ripening*, Journal of Statistical Physics 95 (1999), no. 5–6, 867–902,
https://doi.org/10.1023/a:1004546215920, read in the version arXiv:cond-mat/9808036v2, Sec. 4,
eqs. (11)–(20) and Lemma 4.2, in the volume variable rescaled by the largest volume. The cited
sources do not state the family in the radius variable rescaled by the mean radius, its
parametrization by $\gamma$, or the edge exponent $p(\gamma)$; they are part of the statement to
prove. I. M. Lifshitz and V. V. Slyozov, *The kinetics of precipitation from supersaturated solid
solutions*, Journal of Physics and Chemistry of Solids 19 (1961), no. 1–2, 35–50,
https://doi.org/10.1016/0022-3697(61)90054-3 (not read; unverified), and C. Wagner, *Theorie der
Alterung von Niederschlägen durch Umlösen (Ostwald-Reifung)*, Zeitschrift für Elektrochemie,
Berichte der Bunsengesellschaft für physikalische Chemie 65 (1961), no. 7–8, 581–591,
https://doi.org/10.1002/bbpc.19610650704 (not read; unverified), are credited with the classical
profile in Secs. 1 and 4 of Niethammer and Pego. -/
public theorem_wanted lsw_self_similar_family (α : ℝ) (hα : 0 < α) (γ : ℝ) (hγ : 0 < γ)
    (hγ' : γ ≤ 4 / 9) (zγ : ℝ) (hzγ : 0 < zγ) (hroot : γ * zγ ^ 3 - 3 * zγ + 3 = 0)
    (hfirst : ∀ z ∈ Ioo 0 zγ, 0 < γ * z ^ 3 - 3 * z + 3) :
    let Rbar : Measure ℝ → ℝ := fun ν => (∫ R, R ∂ν) / (ν univ).toReal
    let selfSimilar : (ℝ → ℝ) → ℝ → Measure ℝ := fun F Rb =>
      volume.withDensity fun R => ENNReal.ofReal (Rb⁻¹ ^ 4 * F (R / Rb))
    let law : ℝ → ℝ → ℝ := fun R₀ t => (R₀ ^ 3 + γ * α * t) ^ ((1 : ℝ) / 3)
    ∃ F : ℝ → ℝ, (∀ z, 0 ≤ F z) ∧ (∀ z ∈ Ioo 0 zγ, 0 < F z) ∧ ContDiffOn ℝ ∞ F (Ioo 0 zγ) ∧
      (∀ z, zγ ≤ z → F z = 0) ∧
      (∀ R₀ : ℝ, 0 < R₀ →
        IsLSWWeakSolution α (fun t => selfSimilar F (law R₀ t)) ∧
        ∀ t, 0 ≤ t → Rbar (selfSimilar F (law R₀ t)) = law R₀ t) ∧
      (γ = 4 / 9 → ∀ k : ℕ, Tendsto (fun z => F z / (zγ - z) ^ k) (𝓝[<] zγ) (𝓝 0)) ∧
      (γ < 4 / 9 → ∃ C : ℝ, 0 < C ∧
        Tendsto (fun z => F z / (zγ - z) ^ (γ * zγ ^ 2 / (1 - γ * zγ ^ 2) - 1)) (𝓝[<] zγ)
          (𝓝 C))

/-- **Solutions of the LSW equations as volume rankings.** In units where the volume $v$ of a
particle evolves by $\dot v = v^{1/3} \theta(t) - 1$, a pair $(v, \theta)$ with
$v : \mathbb{R} \times \mathbb{R} \to \mathbb{R}$ (the volume $v(t, \varphi)$ of the particle of
rank $\varphi \in [0, 1]$ at time $t$) and $\theta : \mathbb{R} \to \mathbb{R}$ is a solution when,
for every $t \ge 0$:

* $\varphi \mapsto v(t, \varphi)$ is nonnegative and decreasing on $[0, 1]$, right-continuous at
  every $\varphi \in [0, 1)$, with $v(t, 1) = 0$;
* $v$ is continuous in $t$ for the supremum distance on $[0, 1]$: for every $\varepsilon > 0$
  there is $\delta > 0$ with $|v(s, \varphi) - v(t, \varphi)| < \varepsilon$ for all
  $\varphi \in [0, 1]$ and $s \ge 0$ with $|s - t| < \delta$;
* $\theta$ is integrable and essentially bounded on $[0, t]$;
* the total volume is conserved,
  $\int_0^1 v(t, \varphi)\, d\varphi = \int_0^1 v(0, \varphi)\, d\varphi$; and
* $v(t, \varphi) = v(0, \varphi) + \int_0^t \bigl(v(s, \varphi)^{1/3} \theta(s) - 1\bigr)\, ds$ for
  every $\varphi \in [0, 1]$ with $v(t, \varphi) > 0$.

Here $v^{1/3}$ is the real power.

Source: B. Niethammer and R. L. Pego, *Non-self-similar behavior in the LSW theory of Ostwald
ripening*, Journal of Statistical Physics 95 (1999), no. 5–6, 867–902,
https://doi.org/10.1023/a:1004546215920, read in the version arXiv:cond-mat/9808036v2, Sec. 2.1,
Theorem 2.1 and eq. (1). -/
def IsLSWVolumeRankingSolution (v : ℝ → ℝ → ℝ) (θ : ℝ → ℝ) : Prop :=
  ∀ t, 0 ≤ t →
    (AntitoneOn (v t) (Icc 0 1) ∧ (∀ φ ∈ Icc (0 : ℝ) 1, 0 ≤ v t φ) ∧
      (∀ φ ∈ Ico (0 : ℝ) 1, ContinuousWithinAt (v t) (Ici φ) φ) ∧ v t 1 = 0) ∧
    (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ s, 0 ≤ s → |s - t| < δ →
      ∀ φ ∈ Icc (0 : ℝ) 1, |v s φ - v t φ| < ε) ∧
    (IntegrableOn θ (Icc 0 t) ∧ ∃ M : ℝ, ∀ᵐ s ∂(volume.restrict (Icc 0 t)), |θ s| ≤ M) ∧
    ∫ φ in (0 : ℝ)..1, v t φ = ∫ φ in (0 : ℝ)..1, v 0 φ ∧
    ∀ φ ∈ Icc (0 : ℝ) 1, 0 < v t φ →
      v t φ = v 0 φ + ∫ s in (0 : ℝ)..t, (v s φ ^ (1 / 3 : ℝ) * θ s - 1)

/-- **The rescaled distribution of an LSW solution.** For a volume ranking $v$ let
$\bar v(t) = v(t, 0)$ be the largest volume, $V = \int_0^1 v(0, \varphi)\, d\varphi$ the total
volume, and $\phi(t, y) = \sup \{x \in [0, 1] : v(t, x) > y\}$ the fraction of the initial
particles that have volume greater than $y$ at time $t$ (the supremum of the empty set is $0$).
A function $\psi$ is the rescaled distribution of $v$ when

$$\psi(t, u) = \frac{\bar v(t)}{V}\, \phi\bigl(t, \bar v(t)(1 - u)\bigr)$$

for all $t$ and $u$. Division by $0$ gives $0$. At time $t$ this is the source's rescaled
distribution at $\tau = \ln(\bar v(t) / \bar v(0))$.

Source: B. Niethammer and R. L. Pego, *Non-self-similar behavior in the LSW theory of Ostwald
ripening*, Journal of Statistical Physics 95 (1999), no. 5–6, 867–902,
https://doi.org/10.1023/a:1004546215920, read in the version arXiv:cond-mat/9808036v2, Sec. 5.1,
eq. (21), with $\phi$ as in eq. (6) of Sec. 2.1. -/
def IsLSWRescaledDistribution (v : ℝ → ℝ → ℝ) (ψ : ℝ → ℝ → ℝ) : Prop :=
  ∀ t u, ψ t u = v t 0 / (∫ φ in (0 : ℝ)..1, v 0 φ) *
    sSup {x : ℝ | x ∈ Icc 0 1 ∧ v t 0 * (1 - u) < v t x}

/-- **The stationary rescaled profiles.** For $\kappa \ge 1$, a function
$\Psi : \mathbb{R} \to \mathbb{R}$ is the stationary rescaled profile with parameter $\kappa$
when $\Psi$ is continuous on $[0, 1]$, $\Psi(0) = 0$, $\Psi > 0$ on $(0, 1]$,
$\int_0^1 \Psi = 1$, and for every $u \in (0, 1)$

$$\Psi'(u) = \frac{\Psi(u)}{u\,(\kappa Q(u) - 1)},\qquad
  Q(u) = \frac{3\bigl(1 - (1 - u)^{1/3}\bigr)}{u}.$$

With $\kappa = 1 + 1/p$, $p \in (0, \infty)$, this is the source's profile $\Psi_p$, and with
$\kappa = 1$ the source's classical profile $\Psi_\infty$.

Source: B. Niethammer and R. L. Pego, *Non-self-similar behavior in the LSW theory of Ostwald
ripening*, Journal of Statistical Physics 95 (1999), no. 5–6, 867–902,
https://doi.org/10.1023/a:1004546215920, read in the version arXiv:cond-mat/9808036v2, Sec. 4,
eqs. (16)–(18) and Lemma 4.2. -/
def IsLSWStationaryProfile (κ : ℝ) (Ψ : ℝ → ℝ) : Prop :=
  ContinuousOn Ψ (Icc 0 1) ∧ Ψ 0 = 0 ∧ (∀ u ∈ Ioc (0 : ℝ) 1, 0 < Ψ u) ∧
    ∫ u in (0 : ℝ)..1, Ψ u = 1 ∧
    ∀ u ∈ Ioo (0 : ℝ) 1,
      HasDerivAt Ψ (Ψ u / (u * (κ * (3 * (1 - (1 - u) ^ (1 / 3 : ℝ)) / u) - 1))) u

/-- **Niethammer–Pego: no convergence to the classical profile.** Let $(v, \theta)$ be a solution
of the LSW equations as volume rankings with no atom at the largest initial volume
($v(0, \varphi) < v(0, 0)$ for every $\varphi \in (0, 1]$), and let $\psi$ be its rescaled
distribution. If $\psi(0, u) \ge a u^q$ for every $u \in (0, 1]$, for some $a > 0$ and some real
$q$, then $\psi(t, u)$ does not converge, for every $u \in [0, 1]$, to $\Psi_\infty(u)$ as
$t \to \infty$, where $\Psi_\infty$ is the stationary rescaled profile with $\kappa = 1$.

The source states convergence in the time $\tau = \ln(\bar v(t) / \bar v(0))$, which increases to
$\infty$ with $t$ (Proposition 3.2). The power $u^q$ is the real power.

Source: B. Niethammer and R. L. Pego, *Non-self-similar behavior in the LSW theory of Ostwald
ripening*, Journal of Statistical Physics 95 (1999), no. 5–6, 867–902,
https://doi.org/10.1023/a:1004546215920, read in the version arXiv:cond-mat/9808036v2, Sec. 5.3.1,
Corollaries 5.3 and 5.4. -/
public theorem_wanted niethammerPego_no_classical_limit (v : ℝ → ℝ → ℝ) (θ : ℝ → ℝ)
    (hv : IsLSWVolumeRankingSolution v θ) (htip : ∀ φ ∈ Ioc (0 : ℝ) 1, v 0 φ < v 0 0)
    (ψ : ℝ → ℝ → ℝ) (hψ : IsLSWRescaledDistribution v ψ) (a q : ℝ) (ha : 0 < a)
    (hlow : ∀ u ∈ Ioc (0 : ℝ) 1, a * u ^ q ≤ ψ 0 u) (Ψ : ℝ → ℝ)
    (hΨ : IsLSWStationaryProfile 1 Ψ) :
    ¬ ∀ u ∈ Icc (0 : ℝ) 1, Tendsto (fun t => ψ t u) atTop (𝓝 (Ψ u))

/-- **Niethammer–Pego: convergence requires regularly varying data.** Let $(v, \theta)$ be a
solution of the LSW equations as volume rankings with no atom at the largest initial volume, let
$\psi$ be its rescaled distribution, let $p > 0$, and let $\Psi_p$ be the stationary rescaled
profile with $\kappa = 1 + 1/p$. If $\psi(t, u) \to \Psi_p(u)$ as $t \to \infty$ for every
$u \in [0, 1]$, then $\psi(0, \cdot)$ varies regularly at $0$, with exponent $p$:
$\psi(0, \lambda x) / (\lambda^p \psi(0, x)) \to 1$ as $x \to 0^+$ for every $\lambda > 0$. This is
written here, equivalently, as: $x \mapsto \psi(0, 1/x)$ is regularly varying at infinity with
index $-p$, that is, $\psi(0, 1/x) = x^{-p} L(x)$ for all large $x$ with $L$ eventually positive
and $L(cx) / L(x) \to 1$ as $x \to \infty$ for every $c > 0$.

The source also treats $p = 0$, which is not stated here, and states convergence in the time
$\tau = \ln(\bar v(t) / \bar v(0))$, which increases to $\infty$ with $t$ (Proposition 3.2).

Source: B. Niethammer and R. L. Pego, *Non-self-similar behavior in the LSW theory of Ostwald
ripening*, Journal of Statistical Physics 95 (1999), no. 5–6, 867–902,
https://doi.org/10.1023/a:1004546215920, read in the version arXiv:cond-mat/9808036v2, Sec. 5.3.3,
Theorem 5.10, with Definition 5.5. -/
public theorem_wanted niethammerPego_regular_variation_necessary (v : ℝ → ℝ → ℝ) (θ : ℝ → ℝ)
    (hv : IsLSWVolumeRankingSolution v θ) (htip : ∀ φ ∈ Ioc (0 : ℝ) 1, v 0 φ < v 0 0)
    (ψ : ℝ → ℝ → ℝ) (hψ : IsLSWRescaledDistribution v ψ) (p : ℝ) (hp : 0 < p) (Ψ : ℝ → ℝ)
    (hΨ : IsLSWStationaryProfile (1 + 1 / p) Ψ)
    (hconv : ∀ u ∈ Icc (0 : ℝ) 1, Tendsto (fun t => ψ t u) atTop (𝓝 (Ψ u))) :
    MathlibExt.Probability.RegularVariation.IsRegularlyVarying (fun x => ψ 0 x⁻¹) (-p)

/-- **Niethammer–Pego: a convergence criterion.** Let $(v, \theta)$ be a solution of the LSW
equations as volume rankings with no atom at the largest initial volume and let $\psi$ be its
rescaled distribution. Let

$$I(t) = \frac{1}{\psi(t, 1)} \int_0^1 \frac13 (1 - u)^{-2/3} \psi(t, u)\, du ,$$

which equals $1 - 1/(3\kappa)$ for the source's mean-field parameter $\kappa$ (eq. (24)), and
assume $I(t) \to c$ as $t \to \infty$ with $c \in (\tfrac23, 1]$, that is,
$\kappa \to \kappa^* \in (1, \infty]$. Put $p = 3(1 - c) / (3c - 2)$, which is $1/(\kappa^* - 1)$.
Then $\psi(t, u)$ converges as $t \to \infty$ for every $u \in [0, 1]$ exactly when
$x \mapsto \psi(0, 1/x)$ is regularly varying at infinity with index $-p$, that is, exactly when
$\psi(0, \cdot)$ varies regularly at $0$, with exponent $p$.

The powers are real powers, division by $0$ gives $0$, and the source states convergence in the
time $\tau = \ln(\bar v(t) / \bar v(0))$, which increases to $\infty$ with $t$
(Proposition 3.2).

Source: B. Niethammer and R. L. Pego, *Non-self-similar behavior in the LSW theory of Ostwald
ripening*, Journal of Statistical Physics 95 (1999), no. 5–6, 867–902,
https://doi.org/10.1023/a:1004546215920, read in the version arXiv:cond-mat/9808036v2, Sec. 5.4,
Theorem 5.11, with eq. (24). -/
public theorem_wanted niethammerPego_convergence_criterion (v : ℝ → ℝ → ℝ) (θ : ℝ → ℝ)
    (hv : IsLSWVolumeRankingSolution v θ) (htip : ∀ φ ∈ Ioc (0 : ℝ) 1, v 0 φ < v 0 0)
    (ψ : ℝ → ℝ → ℝ) (hψ : IsLSWRescaledDistribution v ψ) (c : ℝ) (hc : c ∈ Ioc (2 / 3 : ℝ) 1)
    (hI : Tendsto (fun t => (∫ u in (0 : ℝ)..1, (1 / 3) * (1 - u) ^ (-(2 / 3 : ℝ)) * ψ t u) /
      ψ t 1) atTop (𝓝 c)) :
    (∀ u ∈ Icc (0 : ℝ) 1, ∃ l : ℝ, Tendsto (fun t => ψ t u) atTop (𝓝 l)) ↔
      MathlibExt.Probability.RegularVariation.IsRegularlyVarying (fun x => ψ 0 x⁻¹)
        (-(3 * (1 - c) / (3 * c - 2)))

/-- **Niethammer–Pego: initial data with no self-similar limit.** Let $(v, \theta)$ be a solution
of the LSW equations as volume rankings with no atom at the largest initial volume and let $\psi$
be its rescaled distribution. If $a u^p \le \psi(0, u) \le A u^p$ for every $u \in (0, 1]$, for
some $p > 0$ and $0 < a \le A$, but $\psi(0, \cdot)$ is not regularly varying at $0$ with exponent
$p$ (written, as above, through $x \mapsto \psi(0, 1/x)$ and index $-p$ at infinity), then for
some $u \in [0, 1]$ the value $\psi(t, u)$ has no limit as $t \to \infty$.

The powers are real powers, and the source states convergence in the time
$\tau = \ln(\bar v(t) / \bar v(0))$, which increases to $\infty$ with $t$ (Proposition 3.2).

Source: B. Niethammer and R. L. Pego, *Non-self-similar behavior in the LSW theory of Ostwald
ripening*, Journal of Statistical Physics 95 (1999), no. 5–6, 867–902,
https://doi.org/10.1023/a:1004546215920, read in the version arXiv:cond-mat/9808036v2, Sec. 6, p. 29
(a bounded function $h_0$ that is not locally flat at infinity), from Corollary 5.3 and
Theorem 5.10. -/
public theorem_wanted niethammerPego_no_limit (v : ℝ → ℝ → ℝ) (θ : ℝ → ℝ)
    (hv : IsLSWVolumeRankingSolution v θ) (htip : ∀ φ ∈ Ioc (0 : ℝ) 1, v 0 φ < v 0 0)
    (ψ : ℝ → ℝ → ℝ) (hψ : IsLSWRescaledDistribution v ψ) (p a A : ℝ) (hp : 0 < p)
    (ha : 0 < a) (haA : a ≤ A)
    (hbounds : ∀ u ∈ Ioc (0 : ℝ) 1, a * u ^ p ≤ ψ 0 u ∧ ψ 0 u ≤ A * u ^ p)
    (hirr : ¬ MathlibExt.Probability.RegularVariation.IsRegularlyVarying
      (fun x => ψ 0 x⁻¹) (-p)) :
    ∃ u ∈ Icc (0 : ℝ) 1, ¬ ∃ l : ℝ, Tendsto (fun t => ψ t u) atTop (𝓝 l)

end WantedExt.Chemistry.ThermodynamicsCoagulation
