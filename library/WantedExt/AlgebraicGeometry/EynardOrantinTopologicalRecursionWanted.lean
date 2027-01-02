/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.CurveIntegral.Basic
public import MathlibExt.AlgebraicGeometry.EynardOrantinSpectralCurve
public import MathlibExt.Analysis.Complex.Residue

/-! # Eynard–Orantin topological recursion -/

@[expose] public noncomputable section

open Filter
open Matrix (vecCons vecTail)
open scoped Topology ContDiff

namespace WantedExt.AlgebraicGeometry.EynardOrantinTopologicalRecursion

open EynardOrantinSpectralCurve

universe u

-- Coefficients of `dz₁ ⋯ dzₙ`, one function of `n` coordinates for each `n`-tuple of charts: the
-- `n`-variable form of `Bidifferential`.
abbrev Multidifferential (S : Type u) [TopologicalSpace S] (n : ℕ) :=
  (Fin n → OpenPartialHomeomorph S ℂ) → (Fin n → ℂ) → ℂ

-- The coefficient of `ω₀,₁ = y dx` in the chart `c`.
def oneForm {S : Type u} [TopologicalSpace S] (x y : S → OnePoint ℂ)
    (c : OpenPartialHomeomorph S ℂ) (z : ℂ) : ℂ :=
  coordinateFunction y c z * deriv (coordinateFunction x c) z

-- The map `σ` read in the chart `c`.
def inChart {S : Type u} [TopologicalSpace S] (σ : S → S) (c : OpenPartialHomeomorph S ℂ)
    (z : ℂ) : ℂ :=
  c (σ (c.symm z))

-- The coefficient of `dz₀` in the numerator of the kernel, for `z₀` in the chart `e` and `z` in a
-- chart `c` at the ramification point. The path from `σ(z)` to `z` is the segment in the chart `c`.
def kernelNumerator {S : Type u} [TopologicalSpace S] (B : Bidifferential S) (σ : S → S)
    (c e : OpenPartialHomeomorph S ℂ) (z₀ z : ℂ) : ℂ :=
  1 / 2 * ∫ᶜ w in Path.segment (inChart σ c z) z, B e c (z₀, w) • ContinuousLinearMap.id ℂ ℂ

-- The coefficient of `dz` in the denominator `ω₀,₁(z) - ω₀,₁(σ(z))` of the kernel, where
-- `ω₀,₁(σ(z))` is the pullback of `ω₀,₁` by `σ`.
def kernelDenominator {S : Type u} [TopologicalSpace S] (x y : S → OnePoint ℂ) (σ : S → S)
    (c : OpenPartialHomeomorph S ℂ) (z : ℂ) : ℂ :=
  oneForm x y c z - oneForm x y c (inChart σ c z) * deriv (inChart σ c) z

-- The coefficient of `dz₀ / dz` in the kernel `K_a(z₀, z)`.
def recursionKernel {S : Type u} [TopologicalSpace S] (x y : S → OnePoint ℂ)
    (B : Bidifferential S) (σ : S → S) (c e : OpenPartialHomeomorph S ℂ) (z₀ z : ℂ) : ℂ :=
  kernelNumerator B σ c e z₀ z / kernelDenominator x y σ c z

-- The coefficient of `dz²` in the bracket of the recursion for `ω_{g,n+1}(z₀, I)`. Here `W h m` is
-- `ω_{h,m+1}`, and the points `I` have coordinates `w` in the charts `e`. The factor
-- `deriv (inChart σ c) z` comes from the pullback by `σ` in the variable `σ(z)`.
def recursionBracket {S : Type u} [TopologicalSpace S]
    (W : (h m : ℕ) → Multidifferential S (m + 1)) (σ : S → S) (c : OpenPartialHomeomorph S ℂ)
    (g n : ℕ) (e : Fin n → OpenPartialHomeomorph S ℂ) (w : Fin n → ℂ) (z : ℂ) : ℂ :=
  ((match g with
      | 0 => 0
      | h + 1 => W h (n + 1) (vecCons c (vecCons c e)) (vecCons z (vecCons (inChart σ c z) w))) +
    ∑ k ∈ Finset.antidiagonal g,
      ∑ J : Finset (Fin n) with (k.1, J.card) ≠ (0, 0) ∧ (k.2, Jᶜ.card) ≠ (0, 0),
        W k.1 J.card (vecCons c (e ∘ J.orderEmbOfFin rfl)) (vecCons z (w ∘ J.orderEmbOfFin rfl)) *
          W k.2 Jᶜ.card (vecCons c (e ∘ Jᶜ.orderEmbOfFin rfl))
            (vecCons (inChart σ c z) (w ∘ Jᶜ.orderEmbOfFin rfl))) *
    deriv (inChart σ c) z

-- `e` consists of charts of the atlas and `p` of points in their domains, none of them in `R`.
def ChartedOff {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] (R : Set S) {n : ℕ}
    (e : Fin n → OpenPartialHomeomorph S ℂ) (p : Fin n → S) : Prop :=
  ∀ i, e i ∈ atlas ℂ S ∧ p i ∈ (e i).source ∧ p i ∉ R

-- `c` is a chart of the atlas at `a`, and `σ` is a local Galois involution of `x` at `a`.
def IsLocalDatum {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] (x : S → OnePoint ℂ) (a : S)
    (c : OpenPartialHomeomorph S ℂ) (σ : S → S) : Prop :=
  c ∈ atlas ℂ S ∧ a ∈ c.source ∧ ∃ U, IsLocalGaloisInvolution x a U σ

-- The base data and the residue formula. `W g n` is `ω_{g,n+1}`, and `2 ≤ 2 * g + n` says that
-- `2g - 2 + (n + 1) > 0`.
def SatisfiesRecursion {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
    (x y : S → OnePoint ℂ) (B : Bidifferential S)
    (W : (g n : ℕ) → Multidifferential S (n + 1)) : Prop :=
  (∀ e p, ChartedOff ∅ e p → W 0 0 e (fun i ↦ e i (p i)) = oneForm x y (e 0) (e 0 (p 0))) ∧
  (∀ e p, ChartedOff ∅ e p →
    W 0 1 e (fun i ↦ e i (p i)) = B (e 0) (e 1) (e 0 (p 0), e 1 (p 1))) ∧
  ∀ g n, 2 ≤ 2 * g + n → ∀ e p, ChartedOff (ramificationLocus x) e p →
    ∀ (c : S → OpenPartialHomeomorph S ℂ) (σ : S → S → S),
      (∀ a ∈ ramificationLocus x, IsLocalDatum x a (c a) (σ a)) →
      W g n e (fun i ↦ e i (p i)) =
        ∑ᶠ a ∈ ramificationLocus x, Complex.residue
          (fun z ↦ recursionKernel x y B (σ a) (c a) (e 0) (e 0 (p 0)) z *
            recursionBracket W (σ a) (c a) g n (vecTail e) (vecTail fun i ↦ e i (p i)) z)
          (c a a)

-- Off `R` the coefficients transform as those of `dz₁ ⋯ dzₙ`, and near every point they are a
-- quotient of two functions holomorphic in all variables jointly.
def IsMeromorphicMultidifferential {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S]
    (R : Set S) {n : ℕ} (W : Multidifferential S n) : Prop :=
  (∀ e f p, ChartedOff R e p → ChartedOff R f p →
    W e (fun i ↦ e i (p i)) =
      W f (fun i ↦ f i (p i)) * ∏ i, deriv (fun z ↦ f i ((e i).symm z)) (e i (p i))) ∧
  ∀ e p, ChartedOff ∅ e p → ∃ F H : (Fin n → ℂ) → ℂ,
    AnalyticAt ℂ F (fun i ↦ e i (p i)) ∧ AnalyticAt ℂ H (fun i ↦ e i (p i)) ∧
      (∃ᶠ z in 𝓝 (fun i ↦ e i (p i)), H z ≠ 0) ∧
      ∀ᶠ z in 𝓝 (fun i ↦ e i (p i)), H z ≠ 0 → W e z = F z / H z

-- The kernel at `a`: its two formulas agree, the denominator has a double zero at `a`, and for
-- `z₀ ≠ a` the numerator vanishes at `a` and the kernel has at most a simple pole there. The last
-- two orders are exactly `1` and `-1` when `B(z₀, a) ≠ 0`.
def HasKernelOrders {S : Type u} [TopologicalSpace S] [ChartedSpace ℂ S] (x y : S → OnePoint ℂ)
    (B : Bidifferential S) (a : S) (c : OpenPartialHomeomorph S ℂ) (σ : S → S) : Prop :=
  (∀ᶠ z in 𝓝 (c a), kernelDenominator x y σ c z =
    (coordinateFunction y c z - coordinateFunction y c (inChart σ c z)) *
      deriv (coordinateFunction x c) z) ∧
  meromorphicOrderAt (kernelDenominator x y σ c) (c a) = (2 : ℤ) ∧
  ∀ e ∈ atlas ℂ S, ∀ p ∈ e.source, p ≠ a →
    MeromorphicAt (recursionKernel x y B σ c e (e p)) (c a) ∧
    (1 : ℤ) ≤ meromorphicOrderAt (kernelNumerator B σ c e (e p)) (c a) ∧
    (-1 : ℤ) ≤ meromorphicOrderAt (recursionKernel x y B σ c e (e p)) (c a) ∧
    (B e c (e p, c a) ≠ 0 →
      meromorphicOrderAt (kernelNumerator B σ c e (e p)) (c a) = (1 : ℤ) ∧
      meromorphicOrderAt (recursionKernel x y B σ c e (e p)) (c a) = (-1 : ℤ))

/-- **Eynard–Orantin topological recursion.** Let $(S,x,y,B)$ be a regular Eynard–Orantin spectral
curve: $S$ is a Hausdorff, second-countable Riemann surface, not necessarily compact or connected;
$x,y\colon S\to\mathbb P^1$ are meromorphic; the zero set $R$ of $dx$ is finite, and at each
$a\in R$ both $x$ and $y$ are finite, $dx$ has a simple zero and $dy(a)\ne0$; and $B$ is a symmetric
bidifferential, holomorphic off the diagonal, with expansion
$\bigl((z_1-z_2)^{-2}+O(1)\bigr)\,dz_1\,dz_2$ near it in a common chart. For $a\in R$ let $\sigma_a$
be a holomorphic involution of a neighbourhood of $a$ that fixes $a$, satisfies
$x\circ\sigma_a=x$ and is not the identity near $a$; its germ at $a$ is unique.

Construct multidifferentials $\omega_{g,n}(z_1,\dots,z_n)$ on $S$, for all $g\ge0$ and $n\ge1$, with
$\omega_{0,1}=y\,dx$ and $\omega_{0,2}=B$, such that whenever $2g-2+(n+1)>0$ and $z_0$ and
$I=(z_1,\dots,z_n)$ are points outside $R$,

$$\omega_{g,n+1}(z_0,I)=\sum_{a\in R}\operatorname{Res}_{z=a}K_a(z_0,z)\Bigl[
\omega_{g-1,n+2}(z,\sigma_a(z),I)+\sum_{\substack{g_1+g_2=g\\ J\sqcup K=I}}
\omega_{g_1,|J|+1}(z,J)\,\omega_{g_2,|K|+1}(\sigma_a(z),K)\Bigr].$$

Here $\omega_{-1,n+2}=0$, the inner sum omits the terms with $(g_1,|J|)=(0,0)$ or
$(g_2,|K|)=(0,0)$, and $J$ and $K$ keep the order of $I$. For $z$ near $a$ the recursion kernel is

$$K_a(z_0,z)=\frac{\frac12\int_{\sigma_a(z)}^{z}B(z_0,\cdot)}
{\omega_{0,1}(z)-\omega_{0,1}(\sigma_a(z))}
=\frac{\frac12\int_{\sigma_a(z)}^{z}B(z_0,\cdot)}{(y(z)-y(\sigma_a(z)))\,dx(z)},$$

a $1$-form in $z_0$ and an inverse $1$-form in $z$, where the integral runs along the segment from
$\sigma_a(z)$ to $z$ in a chart at $a$. A variable $\sigma_a(z)$ in a differential stands for the
pullback by $\sigma_a$ in that variable. The residue is taken in a chart at $a$ with $z_0$ and $I$
fixed. The recursion holds for every choice of these charts and of the maps $\sigma_a$.

The construction also has the following properties.

- For $2g-2+n>0$, $\omega_{g,n}$ is a meromorphic multidifferential: at points outside $R$ its
  coefficients in charts transform as those of $dz_1\cdots dz_n$, and near every point of $S^n$ they
  are a quotient of two holomorphic functions of $n$ variables, wherever the denominator, which
  does not vanish identically, is nonzero. Their values at points with a coordinate in $R$ are not
  prescribed.
- For $a\in R$, the denominator of $K_a$ has a zero of order $2$ at $z=a$. For each $z_0\ne a$, the
  numerator vanishes at $z=a$ to order at least $1$, and $K_a(z_0,\cdot)$ is meromorphic at $a$ with
  at most a simple pole. If $B(z_0,a)\ne0$, that order is exactly $1$ and the pole is simple.
- For $a\in R$, $2g-2+(n+1)>0$ and $I$ outside $R$, the bracket is meromorphic in $z$ at $a$.
- Every family with the same $\omega_{0,1}$ and $\omega_{0,2}$ that satisfies the recursion agrees
  with $\omega_{g,n}$ at all points outside $R$, for all $g\ge0$ and $n\ge1$.

The orders for a fixed $z_0$, with the condition $B(z_0,a)\ne0$, are not credited to the sources
below.

Source: [B. Eynard and N. Orantin, *Invariants of algebraic curves and topological expansion*
(Commun. Number Theory Phys. 1 (2007), §4.2, Definition 4.2, pp. 363–369)][eynard2007invariants]
(not read; unverified).

Source: [B. Eynard, *Counting Surfaces* (Chapter 5, §5.2, pp. 196–205)][eynard2016counting]
(not read; unverified). -/
public def_wanted topologicalRecursion
    (S : Type u) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
    [ChartedSpace ℂ S] [IsManifold (modelWithCornersSelf ℂ ℂ) ω S]
    (x y : S → OnePoint ℂ) (B : Bidifferential S) (h : (regularSpectralCurve S).1 x y B) :
    {W : (g n : ℕ) → Multidifferential S (n + 1) //
      SatisfiesRecursion x y B W ∧
      (∀ g n, 2 ≤ 2 * g + n → IsMeromorphicMultidifferential (ramificationLocus x) (W g n)) ∧
      (∀ a ∈ ramificationLocus x, ∀ c σ, IsLocalDatum x a c σ →
        HasKernelOrders x y B a c σ ∧
        ∀ g n, 2 ≤ 2 * g + n → ∀ (e : Fin n → OpenPartialHomeomorph S ℂ) (p : Fin n → S),
          ChartedOff (ramificationLocus x) e p →
            MeromorphicAt (recursionBracket W σ c g n e fun i ↦ e i (p i)) (c a)) ∧
      ∀ W' : (g n : ℕ) → Multidifferential S (n + 1), SatisfiesRecursion x y B W' →
        ∀ g n e p, ChartedOff (ramificationLocus x) e p →
          W' g n e (fun i ↦ e i (p i)) = W g n e (fun i ↦ e i (p i))}

end WantedExt.AlgebraicGeometry.EynardOrantinTopologicalRecursion
