/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.EulerMascheroni

/-!
# Groundwater free-boundary flow and porous convection

Formal target statements for three exact results built on Darcy's law:

1. **Charny's exact Dupuit discharge** (Charny 1951): the exact free-boundary
   solution of steady unconfined seepage through a rectangular aquifer between two reservoirs
   carries exactly the Dupuit discharge `K (H₁² - H₂²) / (2L)`, with or without a seepage face.
2. **Theis's confined-aquifer similarity solution** (Theis 1935; Cooper and Jacob 1946): the
   drawdown `s = Q W(u) / (4πT)`, `u = r² S / (4 T t)`, solves the radial diffusion problem for a
   constant-rate well, is the unique similarity solution, and the well function has the
   convergent series `W(u) = -γ - ln u - ∑ (-u)^k / (k k!)`.
3. **Horton–Rogers–Lapwood porous convection threshold** (Horton and Rogers 1945; Lapwood 1948):
   normal modes of the Darcy–Boussinesq conduction state have real growth rates
   `σ = Ra a²/(j²π² + a²) - (j²π² + a²)`; the conduction state is linearly stable iff
   `Ra_D ≤ 4π²`, the marginal mode is `j = 1`, `a = π`, and the thermal energy of every
   classical periodic perturbation decays exponentially for `Ra_D < 4π²`.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory

namespace WantedExt.EarthScience.GroundwaterFreeBoundaryPorousConvectionWanted

noncomputable section

/-! ## Charny's exact Dupuit seepage discharge -/

-- Unconfined seepage domain. $\Omega = \{(x, z) : 0 < x < L,\ 0 < z < \eta(x)\}$.
private def seepageDomain (L : ℝ) (η : ℝ → ℝ) : Set (ℝ × ℝ) :=
  {p | 0 < p.1 ∧ p.1 < L ∧ 0 < p.2 ∧ p.2 < η p.1}

-- Horizontal partial derivative $\partial_x \varphi(x, z)$.
private def partialX (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => φ (x, p.2)) p.1

-- Vertical partial derivative $\partial_z \varphi(x, z)$.
private def partialZ (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun z => φ (p.1, z)) p.2

-- Boundary gradient trace. $(\partial_x \varphi, \partial_z \varphi)$ at $p$, taken as the
-- derivative of $\varphi$ within the closed flow region minus the finite set of corner points.
private def boundaryGrad (L : ℝ) (η : ℝ → ℝ) (corners : Finset (ℝ × ℝ)) (φ : ℝ × ℝ → ℝ)
    (p : ℝ × ℝ) : ℝ × ℝ :=
  (fderivWithin ℝ φ (closure (seepageDomain L η) \ (corners : Set (ℝ × ℝ))) p (1, 0),
    fderivWithin ℝ φ (closure (seepageDomain L η) \ (corners : Set (ℝ × ℝ))) p (0, 1))

-- Darcy discharge. $q(x) = -K \int_0^{\eta(x)} \partial_x \varphi(x, z)\,dz$.
private def darcyDischarge (K : ℝ) (η : ℝ → ℝ) (φ : ℝ × ℝ → ℝ) (x : ℝ) : ℝ :=
  -K * ∫ z in (0 : ℝ)..η x, partialX φ (x, z)

-- Dupuit discharge. $K (H_1^2 - H_2^2) / (2L)$.
private def dupuitDischarge (K H₁ H₂ L : ℝ) : ℝ :=
  K * (H₁ ^ 2 - H₂ ^ 2) / (2 * L)

/-- **Charny's exact Dupuit seepage discharge.**
Let $K > 0$, $L > 0$ and $0 \le H_2 < H_1$. Let $\eta : \mathbb{R} \to \mathbb{R}$ be continuous on
$[0, L]$, $C^1$ on $(0, L)$ minus a finite set $E$, and positive on $(0, L)$, with $\eta(0) = H_1$
and $\eta(L) \ge H_2$ (so a seepage face $H_2 < z < \eta(L)$ at $x = L$ may be present or absent),
and let $\Omega = \{(x, z) : 0 < x < L,\ 0 < z < \eta(x)\}$. Let $F \subset \mathbb{R}^2$ be finite
and let $\varphi : \mathbb{R}^2 \to \mathbb{R}$ be $C^2$ on $\Omega$ with
$\partial_x^2 \varphi + \partial_z^2 \varphi = 0$ on $\Omega$, bounded on $\Omega$, continuous on
$\overline{\Omega}$ and $C^1$ on $\overline{\Omega} \setminus F$, such that
$z \mapsto \partial_x \varphi(x, z)$ is integrable on $[0, \eta(x)]$ for every $0 < x < L$. On the
boundary, let $(\partial_x \varphi, \partial_z \varphi)$ denote the derivative of $\varphi$ within
$\overline{\Omega} \setminus F$. Assume $\varphi(0, z) = H_1$ for $0 < z < H_1$;
$\varphi(L, z) = H_2$ for $0 < z < H_2$; $\varphi(L, z) = z$ for $H_2 < z < \eta(L)$;
$\partial_z \varphi(x, 0) = 0$ for $0 < x < L$ with $(x, 0) \notin F$;
$\varphi(x, \eta(x)) = \eta(x)$ for $0 < x < L$; and
$-\eta'(x)\,\partial_x \varphi(x, \eta(x)) + \partial_z \varphi(x, \eta(x)) = 0$ for
$x \in (0, L) \setminus E$ with $(x, \eta(x)) \notin F$. Then for every $0 < x < L$ the discharge
$-K \int_0^{\eta(x)} \partial_x \varphi(x, z)\,dz$ equals $K(H_1^2 - H_2^2)/(2L)$.

Sources:
- I. A. Charny, A rigorous derivation of Dupuit's formula for unconfined seepage with seepage
  surface, *Doklady Akademii Nauk SSSR* 79 (1951), the note beginning on p. 937, for the exact
  discharge formula and its independence of the seepage face (not read; unverified).
- P. Ya. Polubarinova-Kochina, *Theory of Ground Water Movement*, translated by J. M. R. De
  Wiest, Princeton University Press (1962), Chapter VII, on seepage through a rectangular dam
  with a seepage face, which presents Dupuit's discharge formula and Charny's proof that it is
  exact, for the setup and the discharge formula (not read; unverified). -/
public theorem_wanted charny_exact_dupuit_seepage_discharge
    (K L H₁ H₂ : ℝ) (η : ℝ → ℝ) (φ : ℝ × ℝ → ℝ)
    (corners : Finset (ℝ × ℝ)) (kinks : Finset ℝ)
    (hK : 0 < K) (hL : 0 < L) (hH₂ : 0 ≤ H₂) (hH : H₂ < H₁)
    (hη_cont : ContinuousOn η (Icc 0 L))
    (hη_pw : ContDiffOn ℝ 1 η (Ioo 0 L \ (kinks : Set ℝ)))
    (hη_pos : ∀ x ∈ Ioo 0 L, 0 < η x)
    (hη0 : η 0 = H₁) (hηL : H₂ ≤ η L)
    (hφ_smooth : ContDiffOn ℝ 2 φ (seepageDomain L η))
    (hφ_harm : ∀ p ∈ seepageDomain L η,
      partialX (partialX φ) p + partialZ (partialZ φ) p = 0)
    (hφ_cont : ContinuousOn φ (closure (seepageDomain L η)))
    (hφ_C1 : ContDiffOn ℝ 1 φ (closure (seepageDomain L η) \ (corners : Set (ℝ × ℝ))))
    (hφ_bdd : ∃ B : ℝ, ∀ p ∈ seepageDomain L η, |φ p| ≤ B)
    (hφ_trace : ∀ x ∈ Ioo 0 L,
      IntervalIntegrable (fun z => partialX φ (x, z)) volume 0 (η x))
    (hleft : ∀ z ∈ Ioo 0 H₁, φ (0, z) = H₁)
    (hright : ∀ z ∈ Ioo 0 H₂, φ (L, z) = H₂)
    (hseep : ∀ z ∈ Ioo H₂ (η L), φ (L, z) = z)
    (hbase : ∀ x ∈ Ioo 0 L, (x, 0) ∉ corners →
      (boundaryGrad L η corners φ (x, 0)).2 = 0)
    (hfree : ∀ x ∈ Ioo 0 L, φ (x, η x) = η x)
    (hnoflux : ∀ x ∈ Ioo 0 L \ (kinks : Set ℝ), (x, η x) ∉ corners →
      -deriv η x * (boundaryGrad L η corners φ (x, η x)).1 +
        (boundaryGrad L η corners φ (x, η x)).2 = 0) :
    ∀ x ∈ Ioo 0 L, darcyDischarge K η φ x = dupuitDischarge K H₁ H₂ L

/-! ## Theis's confined-aquifer similarity solution -/

-- Theis well function. $W(u) = \int_u^\infty e^{-y} / y\,dy$.
private def wellFunction (u : ℝ) : ℝ :=
  ∫ y in Ioi u, Real.exp (-y) / y

-- Theis similarity variable. $u = r^2 S / (4 T t)$.
private def theisVariable (S T r t : ℝ) : ℝ :=
  r ^ 2 * S / (4 * T * t)

-- Theis drawdown. $s(r, t) = Q\, W(r^2 S / (4 T t)) / (4 \pi T)$.
private def theisDrawdown (Q S T r t : ℝ) : ℝ :=
  Q / (4 * Real.pi * T) * wellFunction (theisVariable S T r t)

-- Radial derivative $\partial_r s(r, t)$.
private def radialDeriv (s : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun ρ => s ρ t) r

-- Second radial derivative $\partial_r^2 s(r, t)$.
private def radialDeriv2 (s : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun ρ => deriv (fun ρ' => s ρ' t) ρ) r

-- Time derivative $\partial_t s(r, t)$.
private def timeDeriv (s : ℝ → ℝ → ℝ) (r t : ℝ) : ℝ :=
  deriv (fun τ => s r τ) t

-- Radial confined-aquifer equation.
-- $S \partial_t s = T (\partial_r^2 s + \frac{1}{r} \partial_r s)$ at every $r > 0$, $t > 0$.
private def IsRadialAquiferSolution (S T : ℝ) (s : ℝ → ℝ → ℝ) : Prop :=
  ∀ r t : ℝ, 0 < r → 0 < t →
    S * timeDeriv s r t = T * (radialDeriv2 s r t + (1 / r) * radialDeriv s r t)

/-- **Theis's nonequilibrium confined-aquifer similarity solution.**
Let $T, S, Q > 0$. Let $W(u) = \int_u^\infty e^{-y}/y\,dy$, $u(r, t) = r^2 S/(4Tt)$ and
$s(r, t) = \frac{Q}{4\pi T} W(u(r, t))$. Say that a function $\tilde s(r, t)$ solves the radial
equation if $S\,\partial_t \tilde s = T(\partial_r^2 \tilde s + \frac{1}{r}\partial_r \tilde s)$ at
every $r > 0$ and $t > 0$. Then:
1. $s$ is $C^k$ on $\{(r, t) : r > 0,\ t > 0\}$ for every $k \in \mathbb{N}$ and solves the radial
   equation; $s(r, t) \to 0$ as $t \to 0^+$ for every $r > 0$; $s(r, t) \to 0$ as $r \to \infty$ for
   every $t > 0$; and $2\pi T r\,\partial_r s(r, t) \to -Q$ as $r \to 0^+$ for every $t > 0$.
   Moreover, if $F : \mathbb{R} \to \mathbb{R}$ is $C^2$ on $(0, \infty)$, $F(v) \to 0$ as
   $v \to \infty$, $(r, t) \mapsto F(u(r, t))$ solves the radial equation, and
   $2\pi T r\,\partial_r F(u(r, t)) \to -Q$ as $r \to 0^+$ for every $t > 0$, then
   $F(v) = \frac{Q}{4\pi T} W(v)$ for every $v > 0$.
2. For every $u > 0$ the series $\sum_{k \ge 1} (-u)^k/(k\,k!)$ converges to
   $-\gamma - \ln u - W(u)$, where $\gamma$ is the Euler–Mascheroni constant. There is a constant
   $C$ such that $|W(u) - (-\gamma - \ln u)| \le C u$ for every $0 < u \le 1$.

Sources:
- C. V. Theis, The relation between the lowering of the piezometric surface and the rate and
  duration of discharge of a well using ground-water storage, *Transactions, American Geophysical
  Union* 16 (1935), no. 2, pp. 519-524,
  [DOI:10.1029/tr016i002p00519](https://doi.org/10.1029/tr016i002p00519), at the derivation of the
  drawdown formula with the exponential-integral well function $W(u)$ and the series for $W(u)$, for
  item 1 and the series in item 2 (not read; unverified).
- H. H. Cooper and C. E. Jacob, A generalized graphical method for evaluating formation constants
  and summarizing well-field history, *Transactions, American Geophysical Union* 27 (1946), no.
  4, pp. 526-534, [DOI:10.1029/tr027i004p00526](https://doi.org/10.1029/tr027i004p00526), at the
  truncation of the series for $W(u)$ to its logarithmic terms for small $u$, for the last
  sentence of item 2 (not read; unverified). -/
public theorem_wanted theis_confined_aquifer_similarity_solution
    (T S Q : ℝ) (hT : 0 < T) (hS : 0 < S) (hQ : 0 < Q) :
    let s := theisDrawdown Q S T
    ((∀ k : ℕ, ContDiffOn ℝ k (fun p : ℝ × ℝ => s p.1 p.2)
        (Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ))) ∧
      IsRadialAquiferSolution S T s ∧
      (∀ r : ℝ, 0 < r → Tendsto (fun t => s r t) (𝓝[>] 0) (𝓝 0)) ∧
      (∀ t : ℝ, 0 < t → Tendsto (fun r => s r t) atTop (𝓝 0)) ∧
      (∀ t : ℝ, 0 < t →
        Tendsto (fun r => 2 * Real.pi * T * r * radialDeriv s r t) (𝓝[>] 0) (𝓝 (-Q)))) ∧
    (∀ F : ℝ → ℝ, ContDiffOn ℝ 2 F (Ioi 0) → Tendsto F atTop (𝓝 0) →
      IsRadialAquiferSolution S T (fun r t => F (theisVariable S T r t)) →
      (∀ t : ℝ, 0 < t →
        Tendsto (fun r => 2 * Real.pi * T * r *
            radialDeriv (fun r' t' => F (theisVariable S T r' t')) r t)
          (𝓝[>] 0) (𝓝 (-Q))) →
      ∀ u : ℝ, 0 < u → F u = Q / (4 * Real.pi * T) * wellFunction u) ∧
    (∀ u : ℝ, 0 < u →
      HasSum (fun k : ℕ => (-u) ^ (k + 1) / ((k + 1 : ℝ) * ((k + 1).factorial : ℝ)))
        (-Real.eulerMascheroniConstant - Real.log u - wellFunction u)) ∧
    (∃ C : ℝ, ∀ u : ℝ, 0 < u → u ≤ 1 →
      |wellFunction u - (-Real.eulerMascheroniConstant - Real.log u)| ≤ C * u)

/-! ## Horton–Rogers–Lapwood porous convection threshold -/

-- Rayleigh–Darcy number. $\mathrm{Ra}_D = \rho_0 g \beta_T \Delta T K D / (\mu \kappa_m)$.
private def rayleighDarcy (ρ₀ g βT ΔT K D μ κm : ℝ) : ℝ :=
  ρ₀ * g * βT * ΔT * K * D / (μ * κm)

-- Coordinate partial derivative. $\partial_i f(x) = Df(x)\, e_i$ on $\mathbb{R}^3$, with
-- coordinates $x_0 = x$, $x_1 = y$, $x_2 = z$ and $z$ vertical.
private def partialDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 3 → ℝ) → E) (i : Fin 3) (x : Fin 3 → ℝ) : E :=
  fderiv ℝ f x (Pi.single i (1 : ℝ))

-- Laplacian. $\Delta f = \sum_i \partial_i^2 f$ on $\mathbb{R}^3$.
private def laplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) : E :=
  ∑ i, partialDeriv (partialDeriv f i) i x

-- Horizontal Laplacian. $\Delta_H f = \partial_x^2 f + \partial_y^2 f$.
private def horizontalLaplacian {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : (Fin 3 → ℝ) → E) (x : Fin 3 → ℝ) : E :=
  partialDeriv (partialDeriv f 0) 0 x + partialDeriv (partialDeriv f 1) 1 x

-- Normal-mode field. $c \sin(j\pi z)\, e^{i(kx + ly) + \sigma t}$.
private def normalModeField (c : ℂ) (j : ℕ) (k l : ℝ) (σ : ℂ) (x : Fin 3 → ℝ) (t : ℝ) : ℂ :=
  c * (Real.sin ((j : ℝ) * Real.pi * x 2) : ℂ) *
    Complex.exp (Complex.I * ((k * x 0 + l * x 1 : ℝ) : ℂ) + σ * (t : ℂ))

-- Linearized Horton–Rogers–Lapwood normal mode. Nontrivial amplitudes $(W, \Theta)$ with
-- $\Delta w = \mathrm{Ra}\, \Delta_H \theta$ and $\partial_t \theta = w + \Delta \theta$
-- in $0 < z < 1$.
private def IsLinearizedHRLMode (Ra : ℝ) (j : ℕ) (k l : ℝ) (σ W Θ : ℂ) : Prop :=
  (W ≠ 0 ∨ Θ ≠ 0) ∧
  ∀ (x : Fin 3 → ℝ) (t : ℝ), 0 < x 2 → x 2 < 1 →
    laplacian (fun y => normalModeField W j k l σ y t) x =
        (Ra : ℂ) * horizontalLaplacian (fun y => normalModeField Θ j k l σ y t) x ∧
    deriv (fun τ => normalModeField Θ j k l σ x τ) t =
        normalModeField W j k l σ x t + laplacian (fun y => normalModeField Θ j k l σ y t) x

-- Normal-mode growth rate. $\sigma = \mathrm{Ra}\, a^2 / (j^2\pi^2 + a^2) - (j^2\pi^2 + a^2)$.
private def hrlGrowthRate (Ra : ℝ) (j : ℕ) (a : ℝ) : ℝ :=
  Ra * a ^ 2 / ((j : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2) - ((j : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2)

-- Linear stability of the conduction state. Every normal mode with $j \ge 1$ and
-- $k^2 + l^2 > 0$ has $\operatorname{Re} \sigma \le 0$.
private def IsLinearlyStableConduction (Ra : ℝ) : Prop :=
  ∀ (j : ℕ) (k l : ℝ) (σ W Θ : ℂ), 0 < j → 0 < k ^ 2 + l ^ 2 →
    IsLinearizedHRLMode Ra j k l σ W Θ → σ.re ≤ 0

-- Periodicity cell. $[0, \ell_0) \times [0, \ell_1) \times (0, 1)$.
private def periodicCell (ℓ₀ ℓ₁ : ℝ) : Set (Fin 3 → ℝ) :=
  {x | 0 ≤ x 0 ∧ x 0 < ℓ₀ ∧ 0 ≤ x 1 ∧ x 1 < ℓ₁ ∧ 0 < x 2 ∧ x 2 < 1}

-- Thermal energy. $\int_{\mathrm{cell}} \theta^2$ over one periodicity cell.
private def thermalEnergy (ℓ₀ ℓ₁ : ℝ) (θ : (Fin 3 → ℝ) → ℝ) : ℝ :=
  ∫ x in periodicCell ℓ₀ ℓ₁, θ x ^ 2

-- Nonlinear Darcy–Boussinesq perturbation. A $C^2$, horizontally periodic solution of
-- $u = -\nabla p + \mathrm{Ra}\, \theta e_z$, $\nabla \cdot u = 0$,
-- $\partial_t \theta + u \cdot \nabla \theta = w + \Delta \theta$ for $t > 0$, $0 < z < 1$, with
-- $w = \theta = 0$ at $z = 0, 1$.
private def IsDarcyBoussinesqPerturbation (Ra ℓ₀ ℓ₁ : ℝ)
    (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ) (p θ : ℝ → (Fin 3 → ℝ) → ℝ) : Prop :=
  ContDiff ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) => u q.1 q.2) ∧
  ContDiff ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) => p q.1 q.2) ∧
  ContDiff ℝ 2 (fun q : ℝ × (Fin 3 → ℝ) => θ q.1 q.2) ∧
  (∀ (t : ℝ) (x : Fin 3 → ℝ),
    u t (x + Pi.single 0 ℓ₀) = u t x ∧ u t (x + Pi.single 1 ℓ₁) = u t x ∧
    p t (x + Pi.single 0 ℓ₀) = p t x ∧ p t (x + Pi.single 1 ℓ₁) = p t x ∧
    θ t (x + Pi.single 0 ℓ₀) = θ t x ∧ θ t (x + Pi.single 1 ℓ₁) = θ t x) ∧
  (∀ (t : ℝ) (x : Fin 3 → ℝ), 0 < t → 0 < x 2 → x 2 < 1 →
    (∀ i : Fin 3, u t x i = -partialDeriv (p t) i x + (if i = 2 then Ra * θ t x else 0)) ∧
    ∑ i, partialDeriv (fun y => u t y i) i x = 0 ∧
    deriv (fun τ => θ τ x) t + ∑ i, u t x i * partialDeriv (θ t) i x =
      u t x 2 + laplacian (θ t) x) ∧
  (∀ (t : ℝ) (x : Fin 3 → ℝ), 0 ≤ t → (x 2 = 0 ∨ x 2 = 1) → u t x 2 = 0 ∧ θ t x = 0)

/-- **Horton–Rogers–Lapwood porous convection threshold.**
Let $\rho_0, g, \beta_T, \Delta T, K, D, \mu, \kappa_m > 0$ and
$\mathrm{Ra}_D = \rho_0 g \beta_T \Delta T K D/(\mu \kappa_m)$. On $\mathbb{R}^3$ with coordinates
$(x, y, z)$, let $\Delta$ be the Laplacian and $\Delta_H = \partial_x^2 + \partial_y^2$. For
$j \in \mathbb{N}$, $k, l \in \mathbb{R}$ and $\sigma, W, \Theta \in \mathbb{C}$, call
$(j, k, l, \sigma, W, \Theta)$ a normal mode if $(W, \Theta) \ne (0, 0)$ and the fields $w = W e$
and $\theta = \Theta e$, with $e(x, y, z, t) = \sin(j\pi z)\,e^{i(kx + ly) + \sigma t}$, satisfy
$\Delta w = \mathrm{Ra}_D\,\Delta_H \theta$ and $\partial_t \theta = w + \Delta \theta$ at every
point with $0 < z < 1$. Let $\sigma(j, a) = \mathrm{Ra}_D\,a^2/(j^2\pi^2 + a^2) - (j^2\pi^2 + a^2)$,
and call the conduction state linearly stable if every normal mode with $j \ge 1$ and
$k^2 + l^2 > 0$ has $\operatorname{Re}\sigma \le 0$. For $\ell_0, \ell_1 > 0$, a periodic
perturbation is a triple of functions $u(t, x) \in \mathbb{R}^3$, $p(t, x)$ and $\theta(t, x)$ of
$(t, x) \in \mathbb{R} \times \mathbb{R}^3$, each $C^2$ in $(t, x)$, $\ell_0$-periodic in $x$ and
$\ell_1$-periodic in $y$, such that $u = -\nabla p + \mathrm{Ra}_D\,\theta e_z$,
$\nabla \cdot u = 0$ and $\partial_t \theta + u \cdot \nabla \theta = w + \Delta \theta$, where
$w = u_z$, for $t > 0$ and $0 < z < 1$, and $w = \theta = 0$ at $z = 0$ and $z = 1$ for $t \ge 0$;
its energy is $E(t) = \int \theta(t, x)^2\,dx$ over the cell
$[0, \ell_0) \times [0, \ell_1) \times (0, 1)$. Then:
1. for $j \ge 1$ and $k^2 + l^2 > 0$, every normal mode has $\sigma = \sigma(j, \sqrt{k^2 + l^2})$,
   and a normal mode with this $\sigma$ exists;
2. every normal mode with $j \ge 1$ and $k^2 + l^2 > 0$ has $\operatorname{Im}\sigma = 0$;
3. for $j \ge 1$ and $a > 0$, $\sigma(j, a) = 0$ if and only if
   $\mathrm{Ra}_D = (j^2\pi^2 + a^2)^2/a^2$;
4. the conduction state is linearly stable if and only if $\mathrm{Ra}_D \le 4\pi^2$;
5. if $\mathrm{Ra}_D = 4\pi^2$, then for $j \ge 1$ and $a > 0$, $\sigma(j, a) = 0$ if and only if
   $j = 1$ and $a = \pi$;
6. if $\mathrm{Ra}_D < 4\pi^2$, there is $c > 0$ such that for all $\ell_0, \ell_1 > 0$ and every
   periodic perturbation, $E(t) \le e^{-ct} E(0)$ for every $t \ge 0$.

Sources:
- C. W. Horton and F. T. Rogers, Convection currents in a porous medium, *Journal of Applied
  Physics* 16 (1945), no. 6, pp. 367-370,
  [DOI:10.1063/1.1707601](https://doi.org/10.1063/1.1707601), at the linear stability analysis of a
  porous layer heated from below, for the critical value $4\pi^2$ (not read; unverified).
- E. R. Lapwood, Convection of a fluid in a porous medium, *Proceedings of the Cambridge
  Philosophical Society* 44 (1948), no. 4, pp. 508-521,
  [DOI:10.1017/s030500410002452x](https://doi.org/10.1017/s030500410002452x), at the normal-mode
  analysis with impermeable isothermal boundaries, for the growth rates, the neutral curve and the
  critical mode $j=1$, $a=\pi$ (not read; unverified).
- D. A. Nield and A. Bejan, *Convection in Porous Media*, 5th ed., Springer (2017),
  [DOI:10.1007/978-3-319-49562-0](https://doi.org/10.1007/978-3-319-49562-0), Chapter 6, Internal
  Natural Convection: Heating from Below, §6.1, the Horton–Rogers–Lapwood problem, for the scaling,
  the definition of $\mathrm{Ra}_D$ and the linear results (not read; unverified).
- B. Straughan, *The Energy Method, Stability, and Nonlinear Convection*, 2nd ed., Springer
  (2004), [DOI:10.1007/978-0-387-21740-6](https://doi.org/10.1007/978-0-387-21740-6), §3.4.1, The
  Darcy equations, p. 56, for the Darcy–Boussinesq equations, and §4.2.1, The Bénard problem for
  the Darcy equations, pp. 64-69, for the global nonlinear stability in $L^2$ for
  $\mathrm{Ra}_D<4\pi^2$ (not read; unverified). -/
public theorem_wanted horton_rogers_lapwood_porous_convection
    (ρ₀ g βT ΔT K D μ κm : ℝ) (hρ₀ : 0 < ρ₀) (hg : 0 < g) (hβT : 0 < βT) (hΔT : 0 < ΔT)
    (hK : 0 < K) (hD : 0 < D) (hμ : 0 < μ) (hκm : 0 < κm) :
    let Ra := rayleighDarcy ρ₀ g βT ΔT K D μ κm
    (∀ (j : ℕ) (k l : ℝ), 0 < j → 0 < k ^ 2 + l ^ 2 →
      (∀ σ W Θ : ℂ, IsLinearizedHRLMode Ra j k l σ W Θ →
        σ = (hrlGrowthRate Ra j (Real.sqrt (k ^ 2 + l ^ 2)) : ℂ)) ∧
      ∃ W Θ : ℂ, IsLinearizedHRLMode Ra j k l
        (hrlGrowthRate Ra j (Real.sqrt (k ^ 2 + l ^ 2)) : ℂ) W Θ) ∧
    (∀ (j : ℕ) (k l : ℝ) (σ W Θ : ℂ), 0 < j → 0 < k ^ 2 + l ^ 2 →
      IsLinearizedHRLMode Ra j k l σ W Θ → σ.im = 0) ∧
    (∀ (j : ℕ) (a : ℝ), 0 < j → 0 < a →
      (hrlGrowthRate Ra j a = 0 ↔ Ra = ((j : ℝ) ^ 2 * Real.pi ^ 2 + a ^ 2) ^ 2 / a ^ 2)) ∧
    (IsLinearlyStableConduction Ra ↔ Ra ≤ 4 * Real.pi ^ 2) ∧
    (Ra = 4 * Real.pi ^ 2 → ∀ (j : ℕ) (a : ℝ), 0 < j → 0 < a →
      (hrlGrowthRate Ra j a = 0 ↔ j = 1 ∧ a = Real.pi)) ∧
    (Ra < 4 * Real.pi ^ 2 → ∃ c > 0, ∀ (ℓ₀ ℓ₁ : ℝ) (u : ℝ → (Fin 3 → ℝ) → Fin 3 → ℝ)
      (p θ : ℝ → (Fin 3 → ℝ) → ℝ), 0 < ℓ₀ → 0 < ℓ₁ →
      IsDarcyBoussinesqPerturbation Ra ℓ₀ ℓ₁ u p θ →
      ∀ t : ℝ, 0 ≤ t → thermalEnergy ℓ₀ ℓ₁ (θ t) ≤ Real.exp (-c * t) * thermalEnergy ℓ₀ ℓ₁ (θ 0))

end

end WantedExt.EarthScience.GroundwaterFreeBoundaryPorousConvectionWanted
