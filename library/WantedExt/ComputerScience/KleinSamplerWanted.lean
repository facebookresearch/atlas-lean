/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Crypto.Lattice.SmoothingParameter
public import MathlibExt.ComputerScience.DiscreteGaussian
public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# The Klein–GPV discrete Gaussian sampler `SampleD`

Given an ordered basis $b = (b_1, \dots, b_n)$ of $\mathbb{R}^n$, a width $s$ and a center
$c$, the randomized nearest-plane algorithm $\mathsf{SampleD}(b, s, c)$ draws one integer
coefficient per basis vector, from the last to the first, each from a one-dimensional
discrete Gaussian whose width and center come from the Gram–Schmidt orthogonalization of $b$.
This module defines

* `integerLattice`: the integers $\mathbb{Z} \subset \mathbb{R}$ as a lattice;
* `discreteGaussianProb`: the discrete Gaussian $D_{L, s, c}$ on a lattice $L$, extended by
  zero to the ambient space;
* `sampleD`: the law of the output of $\mathsf{SampleD}(b, s, c)$;
* `sampleDDistance`: the statistical distance between that law and
  $D_{\mathcal{L}(b), s, c}$;

and states (`sampleD_statisticalDistance_le`) that for $0 < \varepsilon < 1/2$ and
$s \ge \|\widetilde{B}\| \cdot \eta_\varepsilon(\mathbb{Z})$ this distance is at most
$((1 + \varepsilon)/(1 - \varepsilon))^n - 1$, and that widths
$s \ge \|\widetilde{B}\| \cdot \omega(\sqrt{\log n})$ make it negligible.

Sources: C. Gentry, C. Peikert and V. Vaikuntanathan, "Trapdoors for Hard Lattices and New
Cryptographic Constructions", STOC 2008, Theorem 4.1, DOI 10.1145/1374376.1374407 (not read;
unverified); C. Peikert, "A Decade of Lattice Cryptography", Foundations and Trends in
Theoretical Computer Science 10(4), 2016, Section 2.4, DOI 10.1561/0400000074 (not read;
unverified).
-/

@[expose] public section

namespace Cslib.Crypto.Lattice.KleinSampler

set_option autoImplicit false

open Cslib.Crypto.DiscreteGaussian Cslib.Crypto.SmoothingParameter
open InnerProductSpace Filter Topology
open scoped ENNReal InnerProductSpace

/-- **The integer lattice $\mathbb{Z} \subset \mathbb{R}$.** The integer span of the
one-vector basis $(1)$ of the real line, that is, the set of integers
$\mathbb{Z} \subset \mathbb{R}$. -/
noncomputable abbrev integerLattice : Submodule ℤ ℝ :=
  Submodule.span ℤ (Set.range (Module.Basis.singleton Unit ℝ))

open Classical in
/-- **Discrete Gaussian on a lattice, extended by zero.** For an integer submodule $L$ of a
real normed space $E$, a width $s$ and a center $c \in E$, the value at $v \in E$ is
$\rho_{s,c}(v) / \rho_{s,c}(L)$ if $v \in L$ and $0$ otherwise. Here
$\rho_{s,c}(x) = e^{-\pi \|x - c\|^2 / s^2}$ is the Gaussian function and
$\rho_{s,c}(L) = \sum_{x \in L} \rho_{s,c}(x)$ is the Gaussian mass of $L$, an extended
nonnegative real; values are extended nonnegative reals. No hypothesis is imposed here: for a
full-rank lattice in a finite-dimensional real inner-product space and $s > 0$, these values
are those of the discrete Gaussian $D_{L, s, c}$ on $L$. -/
noncomputable def discreteGaussianProb {E : Type*} [NormedAddCommGroup E] (L : Submodule ℤ E)
    (s : ℝ) (c v : E) : ℝ≥0∞ :=
  if v ∈ L then ENNReal.ofReal (gaussianFunction s c v) / gaussianMass s c (L : Set E) else 0

open Classical in
/-- **Output law of the Klein–GPV sampler $\mathsf{SampleD}$.** Let $b = (b_1, \dots, b_n)$
be an ordered basis of Euclidean space $\mathbb{R}^n$ (indexed from $0$ in Lean, so $b_i$ is
the basis vector at index $i - 1$), let $\widetilde{b}_1, \dots, \widetilde{b}_n$ be its
Gram–Schmidt orthogonalization (unnormalized, in the order of the indices), and let $s$ be a
width and $c \in \mathbb{R}^n$ a center. The algorithm $\mathsf{SampleD}(b, s, c)$ sets
$c_n = c$ and $v_n = 0$ and, for $i = n, n - 1, \dots, 1$, computes
$c_i' = \langle c_i, \widetilde{b}_i \rangle / \|\widetilde{b}_i\|^2$ and
$s_i' = s / \|\widetilde{b}_i\|$, draws an integer $z_i$ from the discrete Gaussian
$D_{\mathbb{Z}, s_i', c_i'}$ on the integer lattice $\mathbb{Z} \subset \mathbb{R}$ (the value
$\rho_{s_i', c_i'}(z_i) / \rho_{s_i', c_i'}(\mathbb{Z})$), and sets $c_{i-1} = c_i - z_i b_i$
and $v_{i-1} = v_i + z_i b_i$; it outputs $v_0 = \sum_i z_i b_i$.

So $c_i = c - \sum_{j > i} z_j b_j$ is determined by the earlier draws, a run drawing
$z_n, \dots, z_1$ has probability $\prod_i D_{\mathbb{Z}, s_i', c_i'}(z_i)$, and the value at
$v \in \mathbb{R}^n$ is the total probability, an extended nonnegative real, of the runs whose
output is $v$. No condition on $s$ or $c$ is imposed here. -/
noncomputable def sampleD {n : ℕ} (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
    (s : ℝ) (c v : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  ∑' z : Fin n → ℤ,
    if ∑ i, (z i : ℝ) • b i = v then
      ∏ i, discreteGaussianProb integerLattice (s / ‖gramSchmidt ℝ b i‖)
        (⟪c - ∑ j ∈ Finset.Ioi i, (z j : ℝ) • b j, gramSchmidt ℝ b i⟫_ℝ /
          ‖gramSchmidt ℝ b i‖ ^ 2) (z i : ℝ)
    else 0

/-- **Statistical distance from $\mathsf{SampleD}$ to the discrete Gaussian.** For an ordered
basis $b$ of Euclidean space $\mathbb{R}^n$ spanning the lattice $\Lambda = \mathcal{L}(b)$
(its integer span), a width $s$ and a center $c$, the statistical distance
$\frac{1}{2} \sum_{v \in \mathbb{R}^n} |P(v) - D_{\Lambda, s, c}(v)|$ between the output law
$P$ of $\mathsf{SampleD}(b, s, c)$ and the discrete Gaussian $D_{\Lambda, s, c}$ extended by
zero off $\Lambda$. It is computed in the extended nonnegative reals, with $|x - y|$ written
as $(x - y) + (y - x)$ in truncated subtraction. -/
noncomputable def sampleDDistance {n : ℕ}
    (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (c : EuclideanSpace ℝ (Fin n)) : ℝ≥0∞ :=
  2⁻¹ * ∑' v : EuclideanSpace ℝ (Fin n),
    ((sampleD b s c v - discreteGaussianProb (Submodule.span ℤ (Set.range b)) s c v) +
      (discreteGaussianProb (Submodule.span ℤ (Set.range b)) s c v - sampleD b s c v))

/-- **Klein–GPV discrete Gaussian sampler (Gentry–Peikert–Vaikuntanathan).** For an ordered
basis $b = (b_1, \dots, b_n)$ of Euclidean space $\mathbb{R}^n$, let $\Lambda = \mathcal{L}(b)$
be the full-rank lattice it spans, $\widetilde{b}_1, \dots, \widetilde{b}_n$ its Gram–Schmidt
orthogonalization and $\|\widetilde{B}\| = \max_i \|\widetilde{b}_i\|$ (taken as $0$ when
$n = 0$). Write $\Delta(b, s, c)$ for the statistical distance between the output law of
$\mathsf{SampleD}(b, s, c)$ and the discrete Gaussian $D_{\Lambda, s, c}$.

1. For every $\varepsilon$ with $0 < \varepsilon < 1/2$, every center $c \in \mathbb{R}^n$
   and every width $s > 0$ with $s \ge \|\widetilde{B}\| \cdot \eta_\varepsilon(\mathbb{Z})$,
   where $\eta_\varepsilon(\mathbb{Z})$ is the smoothing parameter of the integer lattice
   $\mathbb{Z} \subset \mathbb{R}$,
   $\Delta(b, s, c) \le \left(\frac{1 + \varepsilon}{1 - \varepsilon}\right)^n - 1$.
2. Widths $s \ge \|\widetilde{B}\| \cdot \omega(\sqrt{\log n})$ give a negligible distance:
   given, in every dimension $n$, an ordered basis $b_n$ of $\mathbb{R}^n$, a center $c_n$
   and a width $s_n > 0$, and a real function $g$ on the naturals with
   $g(n) / \sqrt{\log n} \to \infty$ and $s_n \ge \|\widetilde{B}_n\| \, g(n)$ for every $n$,
   the distances $\delta_n = \Delta(b_n, s_n, c_n)$ satisfy $n^k \delta_n \to 0$ as
   $n \to \infty$ for every natural number $k$.

Item 2 states the page's parenthetical remarks together (such widths exceed
$\|\widetilde{B}\| \cdot \eta_\varepsilon(\mathbb{Z})$ for a negligible
$\varepsilon = n^{-\omega(1)}$, and the bound of item 1 is then negligible), without naming
$\varepsilon$. Distances and the bound are extended nonnegative reals; $\log$ is the natural
logarithm.

Sources: C. Gentry, C. Peikert and V. Vaikuntanathan, "Trapdoors for Hard Lattices and New
Cryptographic Constructions", STOC 2008, Theorem 4.1, DOI 10.1145/1374376.1374407 (not read;
unverified); C. Peikert, "A Decade of Lattice Cryptography", Foundations and Trends in
Theoretical Computer Science 10(4), 2016, Section 2.4, DOI 10.1561/0400000074 (not read;
unverified). -/
theorem_wanted sampleD_statisticalDistance_le :
    (∀ (n : ℕ) (b : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
        (c : EuclideanSpace ℝ (Fin n)) (s ε : ℝ), 0 < ε → ε < 1 / 2 → 0 < s →
        (⨆ i, ‖gramSchmidt ℝ b i‖) * smoothingParameter integerLattice ε ≤ s →
        sampleDDistance b s c ≤ ENNReal.ofReal (((1 + ε) / (1 - ε)) ^ n - 1)) ∧
    ∀ (b : (n : ℕ) → Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)))
      (c : (n : ℕ) → EuclideanSpace ℝ (Fin n)) (s g : ℕ → ℝ), (∀ n, 0 < s n) →
      Tendsto (fun n : ℕ => g n / Real.sqrt (Real.log n)) atTop atTop →
      (∀ n, (⨆ i, ‖gramSchmidt ℝ (b n) i‖) * g n ≤ s n) →
      ∀ k : ℕ, Tendsto (fun n : ℕ => (n : ℝ≥0∞) ^ k * sampleDDistance (b n) (s n) (c n))
        atTop (𝓝 0)

end Cslib.Crypto.Lattice.KleinSampler
