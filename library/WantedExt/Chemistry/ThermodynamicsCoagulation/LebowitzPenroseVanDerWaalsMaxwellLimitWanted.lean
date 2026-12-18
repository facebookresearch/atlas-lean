/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.LiminfLimsup

/-! # The Lebowitz–Penrose van der Waals–Maxwell Kac limit theorem -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open MeasureTheory Set Filter Topology

/-- **Free energy density of a hard-core gas with a Kac tail.** Fix $d \ge 1$, $\beta > 0$, a
hard-core diameter $r_0 > 0$, functions $q, \varphi : \mathbb{R} \to \mathbb{R}$, $\gamma \ge 0$
and $\rho_{\mathrm{cp}} > 0$. For $N$ particles at positions $x_1, \dots, x_N$ in
$\mathbb{R}^d$ the Boltzmann weight is $0$ if two of them are at distance less than $r_0$, and
otherwise $\exp\bigl(-\beta \sum_{i<j} w_\gamma(|x_i - x_j|)\bigr)$ with
$w_\gamma(r) = q(r) + \gamma^d \varphi(\gamma r)$; that is, the pair potential is $+\infty$ below
$r_0$ and $w_\gamma$ from $r_0$ on. For the cube $\Lambda_L = [0, L]^d$ the canonical partition
function is

$$Z_L(N, \gamma) = \frac{1}{N!} \int_{\Lambda_L^N} (\text{Boltzmann weight})\, dx_1 \cdots dx_N .$$

A function $f$ is the free energy density on $(0, \rho_{\mathrm{cp}})$ when for every
$\rho \in (0, \rho_{\mathrm{cp}})$, every sequence of sides $L_k \to \infty$ and every sequence of
particle numbers $N_k$ with $N_k / L_k^d \to \rho$,

$$-\frac{1}{\beta L_k^d} \ln Z_{L_k}(N_k, \gamma) \to f(\rho).$$

The logarithm of $0$ is taken to be $0$. For $\gamma = 0$ and $d \ge 1$ the tail term vanishes,
so the definition then concerns the gas with the hard core and $q$ only.

Sources: J. L. Lebowitz, A. Mazel and E. Presutti, *Liquid–vapor phase transitions for systems with
finite-range interactions*, Journal of Statistical Physics 94 (1999), no. 5–6, 955–1025,
https://doi.org/10.1023/a:1004591218510, read in the version arXiv:cond-mat/9809145v1, Sec. 1,
eqs. (1.2)–(1.4) and the paragraph after them, which describe the free energy of the system with
$\alpha = 0$ as the reference free energy $a_0$, convex in the density, crediting J. L. Lebowitz and
O. Penrose, *Rigorous treatment of the van der Waals–Maxwell theory of the liquid-vapor transition*,
Journal of Mathematical Physics 7 (1966), no. 1, 98–113, https://doi.org/10.1063/1.1704821
(not read; unverified). The finite-volume partition function, the conventions and the form of the
limit are choices of this definition. -/
def IsKacFreeEnergyDensity (d : ℕ) (β r₀ γ : ℝ) (q φ : ℝ → ℝ) (ρcp : ℝ) (f : ℝ → ℝ) : Prop :=
  let weight : (N : ℕ) → (Fin N → EuclideanSpace ℝ (Fin d)) → ℝ := fun _ x =>
    (∏ i, ∏ j, if i < j ∧ dist (x i) (x j) < r₀ then (0 : ℝ) else 1) *
      Real.exp (-β * ∑ i, ∑ j,
        if i < j then q (dist (x i) (x j)) + γ ^ d * φ (γ * dist (x i) (x j)) else 0)
  let Z : ℝ → ℕ → ℝ := fun L N =>
    (N.factorial : ℝ)⁻¹ * ∫ x in Set.pi Set.univ (fun _ : Fin N =>
      ({y | ∀ i, 0 ≤ y i ∧ y i ≤ L} : Set (EuclideanSpace ℝ (Fin d)))), weight N x
  ∀ ρ ∈ Ioo 0 ρcp, ∀ (L : ℕ → ℝ) (N : ℕ → ℕ), Tendsto L atTop atTop →
    Tendsto (fun k => (N k : ℝ) / L k ^ d) atTop (𝓝 ρ) →
    Tendsto (fun k => -(1 / (β * L k ^ d)) * Real.log (Z (L k) (N k))) atTop (𝓝 (f ρ))

/-- **The Lebowitz–Penrose theorem (van der Waals theory with Maxwell's rule).** Fix $d \ge 1$,
$\beta > 0$ and a hard-core diameter $r_0 > 0$. Let the reference potential be $+\infty$ on
$(0, r_0)$ and given on $[r_0, \infty)$ by a measurable $q : \mathbb{R} \to \mathbb{R}$, bounded
on $[r_0, \infty)$, with $|q(r)| \le C r^{-d-\varepsilon}$ for $r \ge r_1$ (some
$C, \varepsilon, r_1 > 0$). Let the Kac tail $\varphi : \mathbb{R} \to \mathbb{R}$ be bounded and
nonpositive on $[0, \infty)$, not almost everywhere zero there, continuous at almost every point
of $[0, \infty)$ relative to $[0, \infty)$ (Lebesgue's criterion for Riemann integrability on
compact intervals of a bounded function), with $|\varphi(r)| \le C (1 + r)^{-d-\varepsilon}$ for
$r \ge 0$ (some $C, \varepsilon > 0$), and put $a = -\frac12 \int_{\mathbb{R}^d} \varphi(|x|)\, dx$.
For $\gamma > 0$ the pair potential is $w_\gamma(r) = q(r) + \gamma^d \varphi(\gamma r)$ beyond
the hard core. Let $\rho_{\mathrm{cp}}$ be the close-packing density of hard spheres of diameter
$r_0$: the upper limit as $L \to \infty$ of $M_L / L^d$, where $M_L$ is the largest number of
points of $[0, L]^d$ with pairwise distances at least $r_0$ (the supremum of a set of natural
numbers that is empty or unbounded is taken to be $0$, and the upper limit is that of the real
numbers). Free energy densities are meant in the sense of the definition above. Then:

1. $a > 0$;
2. the free energy density $f_0$ for the hard core and $q$ without the Kac tail exists on
   $(0, \rho_{\mathrm{cp}})$ and is convex there, and for every $\gamma > 0$ the free energy
   density $f_\gamma$ of $w_\gamma$ exists on $(0, \rho_{\mathrm{cp}})$ and is convex there;
3. for all such $f_0$ and $f_\gamma$ and every $\rho \in (0, \rho_{\mathrm{cp}})$,
   $\lim_{\gamma \to 0^+} f_\gamma(\rho) = \operatorname{CE}[f_0 - a \rho^2](\rho)$, where
   $\operatorname{CE}[g](\rho)$ is the supremum of $h(\rho)$ over convex functions $h$ on
   $(0, \rho_{\mathrm{cp}})$ with $h \le g$ there (the largest convex minorant; the supremum is
   that of the real numbers).

Sources: J. L. Lebowitz, A. Mazel and E. Presutti, *Liquid–vapor phase transitions for systems with
finite-range interactions*, Journal of Statistical Physics 94 (1999), no. 5–6, 955–1025,
https://doi.org/10.1023/a:1004591218510, read in the version arXiv:cond-mat/9809145v1, Sec. 1,
eqs. (1.2)–(1.4) and the paragraph after them (for Kac potentials $-\alpha \gamma^d J(\gamma r)$
with $J > 0$ and $\int J = 1$ added to suitable short-range interactions in dimension $d$, the free
energy tends, after the thermodynamic limit and then $\gamma \to 0$, to the convex envelope of
$a_0(\rho) - \tfrac12 \alpha \rho^2$), crediting J. L. Lebowitz and O. Penrose, *Rigorous treatment
of the van der Waals–Maxwell theory of the liquid-vapor transition*, Journal of Mathematical Physics
7 (1966), no. 1, 98–113, https://doi.org/10.1063/1.1704821 (not read; unverified); S. Friedli and
Y. Velenik, *Statistical Mechanics of Lattice Systems: A Concrete Mathematical Introduction*,
Cambridge University Press, 2017, https://doi.org/10.1017/9781316882603, read in the authors' online
version, Sec. 4.10, Definitions 4.28–4.29 and Theorem 4.31, eq. (4.71), pp. 198–201, which state and
prove the lattice-gas version, and Sec. 4.11, p. 206, which credits Lebowitz and Penrose with the
general result and says that the proof of Theorem 4.31 follows theirs. The continuum statement below
is Lebowitz and Penrose's claim as reported in these sources and is a target to prove: the cited
sources read here do not state the hypotheses on $q$ and $\varphi$, the close-packing density, the
existence and convexity of $f_0$ and $f_\gamma$ on $(0, \rho_{\mathrm{cp}})$ or the definition of
the limit through all sequences $N_k / L_k^d \to \rho$; they are part of the statement to prove. -/
public theorem_wanted lebowitzPenrose_vanDerWaals_maxwell (d : ℕ) (hd : 1 ≤ d) (β r₀ : ℝ)
    (hβ : 0 < β) (hr₀ : 0 < r₀) (q : ℝ → ℝ) (hq_meas : Measurable q)
    (hq_bdd : ∃ M : ℝ, ∀ r, r₀ ≤ r → |q r| ≤ M)
    (hq_decay : ∃ C ε r₁ : ℝ, 0 < C ∧ 0 < ε ∧ 0 < r₁ ∧
      ∀ r, r₁ ≤ r → |q r| ≤ C * r ^ (-(d : ℝ) - ε))
    (φ : ℝ → ℝ) (hφ_bdd : ∃ M : ℝ, ∀ r, 0 ≤ r → |φ r| ≤ M)
    (hφ_nonpos : ∀ r, 0 ≤ r → φ r ≤ 0)
    (hφ_ne : ¬ ∀ᵐ r ∂(volume.restrict (Ici (0 : ℝ))), φ r = 0)
    (hφ_riemann : ∀ᵐ r ∂(volume.restrict (Ici (0 : ℝ))), ContinuousWithinAt φ (Ici 0) r)
    (hφ_decay : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ r, 0 ≤ r → |φ r| ≤ C * (1 + r) ^ (-(d : ℝ) - ε)) :
    let packing : ℝ → ℕ := fun L =>
      sSup {N : ℕ | ∃ x : Fin N → EuclideanSpace ℝ (Fin d), (∀ i, ∀ k, 0 ≤ x i k ∧ x i k ≤ L) ∧
        Pairwise fun i j => r₀ ≤ dist (x i) (x j)}
    let ρcp := limsup (fun L : ℝ => (packing L : ℝ) / L ^ d) atTop
    let a := -(1 / 2) * ∫ x : EuclideanSpace ℝ (Fin d), φ ‖x‖
    let CE : (ℝ → ℝ) → ℝ → ℝ := fun g x =>
      sSup {y | ∃ h : ℝ → ℝ, ConvexOn ℝ (Ioo 0 ρcp) h ∧ (∀ z ∈ Ioo 0 ρcp, h z ≤ g z) ∧ y = h x}
    0 < a ∧
    (∃ f₀ : ℝ → ℝ, IsKacFreeEnergyDensity d β r₀ 0 q φ ρcp f₀ ∧ ConvexOn ℝ (Ioo 0 ρcp) f₀) ∧
    (∀ γ : ℝ, 0 < γ → ∃ f : ℝ → ℝ,
      IsKacFreeEnergyDensity d β r₀ γ q φ ρcp f ∧ ConvexOn ℝ (Ioo 0 ρcp) f) ∧
    ∀ (f₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ), IsKacFreeEnergyDensity d β r₀ 0 q φ ρcp f₀ →
      (∀ γ : ℝ, 0 < γ → IsKacFreeEnergyDensity d β r₀ γ q φ ρcp (f γ)) →
      ∀ ρ ∈ Ioo 0 ρcp, Tendsto (fun γ => f γ ρ) (𝓝[>] 0)
        (𝓝 (CE (fun r => f₀ r - a * r ^ 2) ρ))

end WantedExt.Chemistry.ThermodynamicsCoagulation
