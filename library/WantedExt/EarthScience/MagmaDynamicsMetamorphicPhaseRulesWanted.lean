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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.OpenPartialHomeomorph.Defs

/-!
# Magma dynamics and metamorphic phase rules

Formal target statements for two foundational results in mathematical petrology
and melt migration:

1. **McKenzie compaction length and magma solitary waves** (McKenzie 1984;
   Scott and Stevenson 1984; Barcilon and Richter 1986): dispersion of linear
   porosity waves, existence and uniqueness of solitary porosity waves for
   permeability exponent `n > 1` and amplitude `A > 1`, and the closed-form
   implicit profile for `n = 3`.
2. **Schreinemakers's metamorphic phase-diagram rule** (Schreinemakers
   1915–1925; Zen 1966): reaction-space dimension `2`, unique phase-absent
   univariant reactions, non-collinear univariant normals, stable/metastable
   half-curves, and the divariant sectors between stable half-curves around a
   nondegenerate invariant point of `c` components and `c + 2` phases.
-/

set_option autoImplicit false

open Filter Set

namespace WantedExt.EarthScience.MagmaDynamicsMetamorphicPhaseRulesWanted

noncomputable section

-- Solitary-wave potential.
-- $V(c, n, f) = \int_1^f \frac{c (s - 1) - (s^n - 1)}{c s^n}\,ds$.
private def magmaWavePotential (c n f : ℝ) : ℝ :=
  ∫ s in (1 : ℝ)..f, (c * (s - 1) - (s ^ n - 1)) / (c * s ^ n)

-- Implicit cubic-permeability soliton coordinate.
-- $\Xi_A(f) = \sqrt{A + 1/2}\, (2 r + \frac{1}{q} \ln \frac{q + r}{q - r})$ with
-- $r = \sqrt{A - f}$ and $q = \sqrt{A - 1}$.
private def magmaSolitonN3Coord (A f : ℝ) : ℝ :=
  Real.sqrt (A + (1 / 2 : ℝ)) *
    (2 * Real.sqrt (A - f) +
      (1 / Real.sqrt (A - 1)) *
        Real.log ((Real.sqrt (A - 1) + Real.sqrt (A - f)) /
          (Real.sqrt (A - 1) - Real.sqrt (A - f))))

/-- **McKenzie compaction length and magma solitary waves.**
The setting is the dimensionless one-dimensional magma equation
$\partial_t f + \partial_z(f^n) - \partial_z(f^n\,\partial_z\partial_t f) = 0$ for the porosity
$\phi = \phi_0 f$ with permeability exponent $n$, in which lengths are measured in units of the
compaction length $\delta_c = \sqrt{k_0(\zeta + 4\eta/3)/\mu}$ and speeds in units of the
percolation speed $w_0 = k_0\,\Delta\rho\,g/(\mu\phi_0)$. Let $n > 1$ and $A > 1$, and for real $c$
and $y$ let $V(c, n, y) = \int_1^y \frac{c(s - 1) - (s^n - 1)}{c\,s^n}\,ds$. Then:
1. For all real $\kappa$ and $\omega$, the function $\psi(z, t) = \cos(\kappa z - \omega t)$
   satisfies $\partial_t \psi + n\,\partial_z \psi - \partial_z^2 \partial_t \psi = 0$ at every
   $(z, t) \in \mathbb{R}^2$ if and only if $\omega = n\kappa/(1 + \kappa^2)$.
2. There is exactly one real $c$ such that $c > n$, $\int_1^A (c(s - 1) - (s^n - 1))/s^n\,ds = 0$,
   and there is exactly one function $f : \mathbb{R} \to \mathbb{R}$ with the following properties:
   $f$ is $C^2$; $f(0) = A$; $f(-\xi) = f(\xi)$ and $1 < f(\xi) \le A$ for every $\xi$; there are
   $\alpha > 0$ and $C > 0$ with $|f(\xi) - 1| \le C e^{-\alpha|\xi|}$ for every $\xi$;
   $\frac{1}{2} f'(\xi)^2 = V(c, n, f(\xi))$ for every $\xi$; and $c$ and $f$ satisfy item 3.
3. If $n = 3$, then $c = 2A + 1$, and $|\xi| = \Xi_A(f(\xi))$ for every $\xi$ with $1 < f(\xi) < A$,
   where $\Xi_A(y) = \sqrt{A + 1/2}\,\bigl(2r + \frac{1}{q}\ln\frac{q + r}{q - r}\bigr)$ with
   $r = \sqrt{A - y}$ and $q = \sqrt{A - 1}$.

Sources:
- D. McKenzie, The generation and compaction of partially molten rock, *Journal of Petrology* 25
  (1984), no. 3, pp. 713-765,
  [DOI:10.1093/petrology/25.3.713](https://doi.org/10.1093/petrology/25.3.713), at the sections that
  derive the equations of melt percolation through a compacting matrix and define the compaction
  length, for the compaction length and the percolation speed in the preamble (not read;
  unverified).
- D. R. Scott and D. J. Stevenson, Magma solitons, *Geophysical Research Letters* 11 (1984), no. 11,
  pp. 1161-1164, [DOI:10.1029/gl011i011p01161](https://doi.org/10.1029/gl011i011p01161), at the
  derivation of the dimensionless one-dimensional magma equation and of its solitary-wave solutions,
  including the closed form for $n=3$, for the magma equation and items 2 and 3 (not read;
  unverified).
- V. Barcilon and F. M. Richter, Nonlinear waves in compacting media, *Journal of Fluid
  Mechanics* 164 (1986), pp. 429-448,
  [DOI:10.1017/s0022112086002628](https://doi.org/10.1017/s0022112086002628), at the linear
  dispersion analysis of the magma equation and the construction of its solitary waves for
  general $n$, for items 1 and 2 (not read; unverified). -/
public theorem_wanted mckenzie_magma_compaction_solitary_waves
    (n A : ℝ) (hn : 1 < n) (hA : 1 < A) :
    (∀ κ ω : ℝ,
      (∀ z t : ℝ,
        deriv (fun τ => Real.cos (κ * z - ω * τ)) t +
          n * deriv (fun ζ => Real.cos (κ * ζ - ω * t)) z -
          deriv (fun ζ => deriv (fun ζ' =>
            deriv (fun τ => Real.cos (κ * ζ' - ω * τ)) t) ζ) z = 0) ↔
      ω = n * κ / (1 + κ ^ 2)) ∧
    (∃! c : ℝ, n < c ∧
      (∫ s in (1 : ℝ)..A, (c * (s - 1) - (s ^ n - 1)) / s ^ n) = 0 ∧
      ∃! f : ℝ → ℝ,
        ContDiff ℝ 2 f ∧
        f 0 = A ∧
        (∀ ξ : ℝ, f (-ξ) = f ξ) ∧
        (∀ ξ : ℝ, 1 < f ξ ∧ f ξ ≤ A) ∧
        (∃ α > 0, ∃ C > 0, ∀ ξ : ℝ, |f ξ - 1| ≤ C * Real.exp (-α * |ξ|)) ∧
        (∀ ξ : ℝ, (1 / 2 : ℝ) * (deriv f ξ) ^ 2 = magmaWavePotential c n (f ξ)) ∧
        (n = 3 →
          c = 2 * A + 1 ∧
          ∀ ξ : ℝ, 1 < f ξ → f ξ < A → |ξ| = magmaSolitonN3Coord A (f ξ)))

-- Stoichiometric reaction space.
-- $\mathcal{R} = \{\nu \in \mathbb{R}^{c+2} : \sum_k \nu_k x_k = 0\}$ for $c + 2$ phases of fixed
-- compositions $x_k \in \mathbb{R}^c$.
private def reactionSpace {c : ℕ} (x : Fin (c + 2) → Fin c → ℝ) :
    Submodule ℝ (Fin (c + 2) → ℝ) where
  carrier := {ν | ∀ j : Fin c, ∑ k : Fin (c + 2), ν k * x k j = 0}
  add_mem' := by
    intro u v hu hv j
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, hu j, hv j, add_zero]
  zero_mem' := by
    intro j
    simp
  smul_mem' := by
    intro a u hu j
    simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, hu j, mul_zero]

-- Molar volume. $V_k(P, T) = \partial_P G_k(P, T)$.
private noncomputable def molarVolume (G : ℝ × ℝ → ℝ) (P T : ℝ) : ℝ :=
  deriv (fun p => G (p, T)) P

-- Molar entropy. $S_k(P, T) = -\partial_T G_k(P, T)$.
private noncomputable def molarEntropy (G : ℝ × ℝ → ℝ) (P T : ℝ) : ℝ :=
  -deriv (fun t => G (P, t)) T

-- Schreinemakers system. A $c$-component, $(c + 2)$-phase bundle with $c \ge 1$, $C^2$ molar
-- Gibbs energies, all phases coexisting at $(P_0, T_0)$, (N1) any $c$ compositions linearly
-- independent, and (N2) no nonzero reaction with $\Delta V = \Delta S = 0$ at $(P_0, T_0)$.
private structure SchreinemakersSystem (c : ℕ) where
  hc : 1 ≤ c
  comp : Fin (c + 2) → Fin c → ℝ
  gibbs : Fin (c + 2) → ℝ × ℝ → ℝ
  P₀ : ℝ
  T₀ : ℝ
  gibbs_smooth : ∀ k, ContDiff ℝ 2 (gibbs k)
  invariant_point : ∃ lam : Fin c → ℝ,
    ∀ k : Fin (c + 2), gibbs k (P₀, T₀) = ∑ m : Fin c, lam m * comp k m
  nondeg_comp : ∀ s : Finset (Fin (c + 2)), s.card = c →
    LinearIndependent ℝ (fun k : s => comp k.1)
  nondeg_thermo : ∀ ν ∈ reactionSpace comp,
    (∑ k : Fin (c + 2), ν k * molarVolume (gibbs k) P₀ T₀ = 0 ∧
     ∑ k : Fin (c + 2), ν k * molarEntropy (gibbs k) P₀ T₀ = 0) →
    ν = 0

-- Stable divariant assemblage. The $c$-phase assemblage omitting phases $i$ and $j$ is stable
-- at $p$: some $\mu$ has $G_k(p) = \mu \cdot x_k$ for $k \ne i, j$, while $G_i(p) > \mu \cdot x_i$
-- and $G_j(p) > \mu \cdot x_j$.
private def IsDivariantStable {c : ℕ} (sys : SchreinemakersSystem c)
    (i j : Fin (c + 2)) (p : ℝ × ℝ) : Prop :=
  ∃ μ : Fin c → ℝ,
    (∀ k : Fin (c + 2), k ≠ i → k ≠ j →
      sys.gibbs k p = ∑ m : Fin c, μ m * sys.comp k m) ∧
    sys.gibbs i p > ∑ m : Fin c, μ m * sys.comp i m ∧
    sys.gibbs j p > ∑ m : Fin c, μ m * sys.comp j m

/-- **Schreinemakers's metamorphic phase-diagram rule.**
Let $c \ge 1$, and consider $c + 2$ phases $k$ with compositions $x_k \in \mathbb{R}^c$ and molar
Gibbs energies $G_k : \mathbb{R}^2 \to \mathbb{R}$ of $(P, T)$, each $C^2$. Write
$V_k = \partial_P G_k$ and $S_k = -\partial_T G_k$, let
$\mathcal{R} = \{\nu \in \mathbb{R}^{c+2} : \sum_k \nu_k x_k = 0\}$ be the reaction space, and for
$\nu \in \mathcal{R}$ put $\Delta V(\nu) = \sum_k \nu_k V_k(P_0, T_0)$ and
$\Delta S(\nu) = \sum_k \nu_k S_k(P_0, T_0)$. Assume that all phases coexist at $(P_0, T_0)$, that
is, $G_k(P_0, T_0) = \lambda \cdot x_k$ for every $k$ and one $\lambda \in \mathbb{R}^c$; that (N1)
any $c$ of the $x_k$ are linearly independent; and that (N2) the only $\nu \in \mathcal{R}$ with
$\Delta V(\nu) = \Delta S(\nu) = 0$ is $\nu = 0$. For phases $i \ne j$ and $p \in \mathbb{R}^2$,
call the assemblage without $i$ and $j$ stable at $p$ if some $\mu \in \mathbb{R}^c$ has
$G_k(p) = \mu \cdot x_k$ for every $k \ne i, j$, $G_i(p) > \mu \cdot x_i$ and
$G_j(p) > \mu \cdot x_j$. Then:
1. $\mathcal{R}$ has dimension $2$. For each $i$ there is $\nu \in \mathcal{R}$ with $\nu_i = 0$ and
   $\nu_k \ne 0$ for every $k \ne i$, and every $\nu' \in \mathcal{R}$ with $\nu'_i = 0$ is a real
   multiple of $\nu$. For $i \ne j$ and nonzero $\nu^{(i)}, \nu^{(j)} \in \mathcal{R}$ with
   $\nu^{(i)}_i = 0$ and $\nu^{(j)}_j = 0$,
   $\Delta V(\nu^{(i)})\,\Delta S(\nu^{(j)}) - \Delta S(\nu^{(i)})\,\Delta V(\nu^{(j)}) \ne 0$.
2. There are $\varepsilon > 0$, curves $\gamma_k : \mathbb{R} \to \mathbb{R}^2$ and vectors
   $u_k \in \mathbb{R}^2$ such that, for every $i$: $\gamma_i$ is $C^2$ on
   $(-\varepsilon, \varepsilon)$; $\gamma_i(0) = (P_0, T_0)$; $u_i = \gamma_i'(0) \ne 0$; for
   $0 < t < \varepsilon$ some $\mu \in \mathbb{R}^c$ has $G_k(\gamma_i(t)) = \mu \cdot x_k$ for
   every $k \ne i$ and $G_i(\gamma_i(t)) > \mu \cdot x_i$; and for $-\varepsilon < t < 0$ some
   $\mu \in \mathbb{R}^c$ has $G_k(\gamma_i(t)) = \mu \cdot x_k$ for every $k \ne i$ and
   $G_i(\gamma_i(t)) < \mu \cdot x_i$.
3. The $\varepsilon$, $\gamma_k$ and $u_k$ of item 2 can be chosen so that, in addition, for all
   $i \ne j$: $u_i$ and $u_j$ are linearly independent; for all $a, b > 0$ there is $\delta > 0$
   such that the assemblage without $i$ and $j$ is stable at $(P_0, T_0) + t(a u_i + b u_j)$ for
   every $0 < t < \delta$; and for every $w \in \mathbb{R}^2$ that is not $a u_i + b u_j$ with
   $a, b \ge 0$ there is $\delta > 0$ such that it is not stable at $(P_0, T_0) + t w$ for any
   $0 < t < \delta$.

Sources:
- F. A. H. Schreinemakers, In-, mono- and divariant equilibria. I, *Proceedings of the Section of
  Sciences, Koninklijke Akademie van Wetenschappen te Amsterdam* 18 (1915), the paper beginning on
  p. 116, the first of the series (1915-1925), for the arrangement of the univariant curves and
  divariant fields about an invariant point of $c+2$ phases in items 1-3 (not read; unverified).
- E-an Zen, Construction of Pressure-Temperature Diagrams for Multicomponent Systems After the
  Method of Schreinemakers: A Geometric Approach, U.S. Geological Survey Bulletin 1225 (1966),
  [DOI:10.3133/b1225](https://doi.org/10.3133/b1225), at the statement of Schreinemakers's rules
  and of the Morey–Schreinemakers rule that no divariant field about an invariant point spans
  more than $180^\circ$, for items 1-3 (not read; unverified). -/
public theorem_wanted schreinemakers_metamorphic_phase_diagram_rule
    {c : ℕ} (sys : SchreinemakersSystem c) :
    Module.finrank ℝ (reactionSpace sys.comp) = 2 ∧
    (∀ i : Fin (c + 2),
      ∃ ν : Fin (c + 2) → ℝ,
        ν ∈ reactionSpace sys.comp ∧
        ν i = 0 ∧
        (∀ k : Fin (c + 2), k ≠ i → ν k ≠ 0) ∧
        (∀ μ ∈ reactionSpace sys.comp, μ i = 0 → ∃ a : ℝ, μ = a • ν)) ∧
    (∀ (i j : Fin (c + 2)) (νi νj : Fin (c + 2) → ℝ),
      i ≠ j →
      νi ∈ reactionSpace sys.comp → νi i = 0 → νi ≠ 0 →
      νj ∈ reactionSpace sys.comp → νj j = 0 → νj ≠ 0 →
      let dVi := ∑ k, νi k * molarVolume (sys.gibbs k) sys.P₀ sys.T₀
      let dSi := ∑ k, νi k * molarEntropy (sys.gibbs k) sys.P₀ sys.T₀
      let dVj := ∑ k, νj k * molarVolume (sys.gibbs k) sys.P₀ sys.T₀
      let dSj := ∑ k, νj k * molarEntropy (sys.gibbs k) sys.P₀ sys.T₀
      dVi * dSj - dSi * dVj ≠ 0) ∧
    (∃ (ε : ℝ) (_ : 0 < ε) (γ : Fin (c + 2) → ℝ → ℝ × ℝ) (u : Fin (c + 2) → ℝ × ℝ),
      (∀ i : Fin (c + 2),
        ContDiffOn ℝ 2 (γ i) (Ioo (-ε) ε) ∧
        γ i 0 = (sys.P₀, sys.T₀) ∧
        u i = (deriv (fun t => (γ i t).1) 0, deriv (fun t => (γ i t).2) 0) ∧
        u i ≠ 0 ∧
        (∀ t ∈ Ioo 0 ε,
          ∃ μ : Fin c → ℝ,
            (∀ k : Fin (c + 2), k ≠ i →
              sys.gibbs k (γ i t) = ∑ m : Fin c, μ m * sys.comp k m) ∧
            sys.gibbs i (γ i t) > ∑ m : Fin c, μ m * sys.comp i m) ∧
        (∀ t ∈ Ioo (-ε) 0,
          ∃ μ : Fin c → ℝ,
            (∀ k : Fin (c + 2), k ≠ i →
              sys.gibbs k (γ i t) = ∑ m : Fin c, μ m * sys.comp k m) ∧
            sys.gibbs i (γ i t) < ∑ m : Fin c, μ m * sys.comp i m)) ∧
      (∀ i j : Fin (c + 2), i ≠ j →
        (u i).1 * (u j).2 - (u i).2 * (u j).1 ≠ 0 ∧
        (∀ a b : ℝ, 0 < a → 0 < b →
          ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
            IsDivariantStable sys i j
              (sys.P₀ + t * (a * (u i).1 + b * (u j).1),
               sys.T₀ + t * (a * (u i).2 + b * (u j).2))) ∧
        (∀ w : ℝ × ℝ,
          (¬ ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧
            w = (a * (u i).1 + b * (u j).1, a * (u i).2 + b * (u j).2)) →
          ∃ δ > 0, ∀ t ∈ Ioo 0 δ,
            ¬ IsDivariantStable sys i j (sys.P₀ + t * w.1, sys.T₀ + t * w.2))))

/-- **Schreinemakers's local coexistence curves and divariant sectors.**
Let $c \ge 1$. The $c+2$ phases have fixed compositions $x_k \in \mathbb{R}^c$ and $C^2$ Gibbs
energies $G_k : \mathbb{R}^2 \to \mathbb{R}$ in coordinates $(P,T)$. Put $V_k = \partial_P G_k$,
$S_k = -\partial_T G_k$ and $\mathcal{R} = \{\nu : \sum_k \nu_k x_k = 0\}$. For any phase
quantity $A$ write $\Delta A = \sum_k \nu_k A_k$ for its change in reaction $\nu$.
Phases coexist at $p$ if one $\mu \in \mathbb{R}^c$ gives $G_k(p) = \mu \cdot x_k$ for each
of them. Assume all phases coexist at $p_0 = (P_0,T_0)$, any $c$ compositions are independent,
and $\nu \mapsto (\Delta V(p_0),\Delta S(p_0))$ is injective on $\mathcal{R}$.

Then $\dim \mathcal{R} = 2$. For each $i$ the reactions with $\nu_i = 0$ are the multiples of
a reaction $\nu^{(i)}$ whose other coefficients are all nonzero. There are an open neighborhood
$U$ of $p_0$, a number $\varepsilon > 0$ and curves $\gamma_i$ on $I = (-\varepsilon,\varepsilon)$
with the following properties.

1. In $U$ the $c+1$ phases other than $i$ coexist exactly where $\Delta G = 0$ for $\nu^{(i)}$.
   The locus is the image of the regular $C^2$ embedding $\gamma_i$, with $\gamma_i(0)=p_0$.
   Along it, writing $(P',T')=\gamma_i'$, the Clapeyron slope is $P'/T' = \Delta S/\Delta V$
   with $T' \ne 0$ when $\Delta V \ne 0$; otherwise $\Delta S \ne 0$ and $T'=0$. The tangent
   lines at $p_0$ are pairwise distinct.
2. At $\gamma_i(t)$ the excess $G_i-\mu \cdot x_i$ over the common potential of the other
   phases is positive exactly for $t>0$ (stable half) and negative exactly for $t<0$
   (metastable extension). Their tangent rays at $p_0$ point along $\pm\gamma_i'(0)$.
3. For $i \ne j$, stability means that the remaining phases coexist and both omitted phases
   have strictly positive excess for the same $\mu$. A $C^2$ diffeomorphism from an open square
   $(-\delta,\delta)^2$, $0<\delta<\varepsilon$, onto an open neighborhood of $p_0$ in $U$
   takes $(s,0)$ to $\gamma_i(s)$ and $(0,t)$ to $\gamma_j(t)$. Stability holds precisely on
   the image of the positive quadrant in the square, a nonempty open sector bounded by the
   stable half-curves. The Euclidean angle between their outgoing tangents is less than $\pi$.

Source: ATLAS roadmap, *Schreinemakers Phase-Diagram Rule*, preamble and items 1–3
(`af_12e244a0d1f996042e6ae89f` at `696b1189bef6`). The roadmap credits F. A. H. Schreinemakers,
*In-, mono- and divariant equilibria. I*, Proceedings of the Section of Sciences, Koninklijke
Akademie van Wetenschappen te Amsterdam 18 (1915), paper beginning on p. 116, for the arrangement
of the curves and fields (not read; unverified), and E-an Zen, *Construction of
Pressure-Temperature Diagrams for Multicomponent Systems After the Method of Schreinemakers:
A Geometric Approach*, USGS Bulletin 1225 (1966), pp. 10–11 for the half-curves and angle and
p. 17 for the slopes (not read; unverified). The square chart specifies the curvilinear
deformation in item 3. -/
public theorem_wanted schreinemakers_local_coexistence_and_sectors
    {c : ℕ} (sys : SchreinemakersSystem c) :
    let p₀ := (sys.P₀, sys.T₀)
    let excess (p : ℝ × ℝ) (μ : Fin c → ℝ) (k : Fin (c + 2)) :=
      sys.gibbs k p - ∑ m, μ m * sys.comp k m
    let common (i : Fin (c + 2)) (p : ℝ × ℝ) (μ : Fin c → ℝ) :=
      ∀ k, k ≠ i → excess p μ k = 0
    Module.finrank ℝ (reactionSpace sys.comp) = 2 ∧
    ∃ (ν : Fin (c + 2) → Fin (c + 2) → ℝ) (ε : ℝ) (U : Set (ℝ × ℝ))
        (γ : Fin (c + 2) → ℝ → ℝ × ℝ),
      let I := Ioo (-ε) ε
      let u (i : Fin (c + 2)) := deriv (γ i) 0
      let tangent (i : Fin (c + 2)) : EuclideanSpace ℝ (Fin 2) := !₂[(u i).1, (u i).2]
      0 < ε ∧ IsOpen U ∧ p₀ ∈ U ∧
      (∀ i : Fin (c + 2),
        ν i ∈ reactionSpace sys.comp ∧ ν i i = 0 ∧
        (∀ k, k ≠ i → ν i k ≠ 0) ∧
        (∀ w ∈ reactionSpace sys.comp, w i = 0 → ∃ a : ℝ, w = a • ν i) ∧
        (∀ p ∈ U, (∃ μ, common i p μ) ↔ ∑ k, ν i k * sys.gibbs k p = 0) ∧
        γ i 0 = p₀ ∧ ContDiffOn ℝ 2 (γ i) I ∧
        Topology.IsEmbedding (fun t : I => γ i t.val) ∧
        γ i '' I = {p ∈ U | ∃ μ, common i p μ} ∧
        ∀ t ∈ I,
          let p := γ i t
          let v := deriv (γ i) t
          let ΔV := ∑ k, ν i k * molarVolume (sys.gibbs k) p.1 p.2
          let ΔS := ∑ k, ν i k * molarEntropy (sys.gibbs k) p.1 p.2
          v ≠ 0 ∧
          (ΔV ≠ 0 → v.2 ≠ 0 ∧ v.1 / v.2 = ΔS / ΔV) ∧
          (ΔV = 0 → ΔS ≠ 0 ∧ v.2 = 0) ∧
          ∃ μ, common i p μ ∧ (0 < t ↔ 0 < excess p μ i) ∧ (t < 0 ↔ excess p μ i < 0)) ∧
      ∀ i j : Fin (c + 2), i ≠ j →
        (u i).1 * (u j).2 - (u i).2 * (u j).1 ≠ 0 ∧
        InnerProductGeometry.angle (tangent i) (tangent j) < Real.pi ∧
        ∃ δ ∈ Ioo 0 ε, ∃ Φ : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ),
          Φ.source = Ioo (-δ) δ ×ˢ Ioo (-δ) δ ∧ Φ.target ⊆ U ∧
          ContDiffOn ℝ 2 Φ Φ.source ∧ ContDiffOn ℝ 2 Φ.symm Φ.target ∧
          (∀ t ∈ Ioo (-δ) δ, Φ (t, 0) = γ i t ∧ Φ (0, t) = γ j t) ∧
          ∀ q ∈ Φ.source, IsDivariantStable sys i j (Φ q) ↔ 0 < q.1 ∧ 0 < q.2

end

end WantedExt.EarthScience.MagmaDynamicsMetamorphicPhaseRulesWanted
