/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PatternFormation.BilayerTuring
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Weak-coupling shift of the Turing threshold in bilayer systems

* `WantedExt.Biology.PatternFormation.BilayerTuringWanted.exists_criticalCurve`: when the
  uncoupled surface layer has a surface-driven Turing bifurcation with transversality, the critical
  point extends to a curve $\eta \mapsto (\xi_c(\eta), \delta_c(\eta))$ of the coupled layers, with
  $\delta_c'(0) = -(\operatorname{co}(P_0) \cdot A + u_S^{*\prime}(0) \cdot \nabla_u \lvert P_0
  \rvert) / \partial_\delta \lvert P_0 \rvert$.
* `WantedExt.Biology.PatternFormation.BilayerTuringWanted.exists_equilibriumCurve`: if both
  reaction Jacobians are invertible at an equilibrium of the uncoupled layers, it extends to a
  continuously differentiable curve of homogeneous equilibria for small coupling.
* `WantedExt.Biology.PatternFormation.BilayerTuringWanted.shift_mul_neg_of_shared`: with shared
  equilibria and $A = I$, at a Turing bifurcation from a stable state the shift and
  $\partial_\delta \lvert P_0 \rvert$ have opposite signs.
* `WantedExt.Biology.PatternFormation.BilayerTuringWanted.exists_diagonal_shift_mul_pos`: for a
  pure reaction–diffusion surface, some diagonal exchange matrix with nonnegative entries makes them
  have the same sign.
-/

@[expose] public section

namespace WantedExt.Biology.PatternFormation.BilayerTuringWanted

open Matrix Filter Topology Domains.Biology.PatternFormation.BilayerTuring

variable {n m : ℕ}

/-- **Critical curve of the coupled layers.** Let a surface layer with $n$ species, reaction terms
$f_S$ with Jacobian $J_S$ and diffusion matrix $D_S(\delta, u_S)$, depending on a diffusion
coefficient $\delta$, and a bulk layer with $m \ge n$ species, reaction terms $f_B$ with Jacobian
$J_B$ and diffusion matrix $D_B(u_B)$, exchange their first $n$ species with coupling strength
$\eta$ and exchange matrices $A$ and $\tilde B$; let $J_S$, $J_B$, $D_S$ and $D_B$ be
continuously differentiable, and let $\eta \mapsto w^*(\eta) = (u_S^*(\eta), u_B^*(\eta))$ be a
curve of homogeneous equilibria for $\eta$ near $0$, continuously differentiable on a neighbourhood
of $0$. Let
$P_0(\xi, \delta) = \xi D_S(\delta, u_S^*(0)) - J_S(u_S^*(0))$ and
$Q_0(\xi) = \xi D_B(u_B^*(0)) - J_B(u_B^*(0))$, and suppose the uncoupled surface layer undergoes a
Turing bifurcation at $(\xi_c(0), \delta_c(0))$: $\lvert P_0 \rvert = \partial_\xi \lvert P_0
\rvert = 0$ there, $\lvert Q_0 \rvert \ne 0$ at $\xi_c(0)$, and $\partial^2_{\xi \xi} \lvert P_0
\rvert \, \partial_\delta \lvert P_0 \rvert \ne 0$. Write $a_0(\eta, \xi, \delta)$ for the
determinant of the dispersion matrix of the coupled layers at $w^*(\eta)$. Then there are
$\varepsilon > 0$ and a curve $\eta \mapsto (\xi_c(\eta), \delta_c(\eta))$ through
$(\xi_c(0), \delta_c(0))$, with $\delta_c$ differentiable on $(-\varepsilon, \varepsilon)$, such
that $a_0 = \partial_\xi a_0 = 0$ at $(\eta, \xi_c(\eta), \delta_c(\eta))$ for every
$\eta \in (-\varepsilon, \varepsilon)$, and

$$\delta_c'(0) = -\frac{\operatorname{co}(P_0) \cdot A
  + u_S^{*\prime}(0) \cdot \nabla_u \lvert P_0 \rvert}{\partial_\delta \lvert P_0 \rvert}$$

at $(\xi_c(0), \delta_c(0))$, where $\operatorname{co}(P_0) \cdot A = \operatorname{Tr}(
\operatorname{co}(P_0)^{\top} A)$ with $\operatorname{co}(P_0)$ the cofactor matrix of $P_0$, and
$u_S^{*\prime}(0) \cdot \nabla_u \lvert P_0 \rvert$ is the derivative of
$u \mapsto \lvert \xi_c(0) D_S(\delta_c(0), u) - J_S(u) \rvert$ at $u_S^*(0)$ in the direction
$u_S^{*\prime}(0)$. To first order the shift involves the bulk layer only through the drift
$u_S^{*\prime}(0)$.

Source: as stated on the repository page [Weak-coupling shift of the Turing threshold in bilayer
systems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/turing-patterns-in-bilayer-domains/weak-coupling-shift-of-the-turing-threshold-in-bilayer-systems.md),
which credits [A. Diez, A. L. Krause, P. K. Maini, E. A. Gaffney and S. Seirin-Lee, *Turing
pattern formation in reaction-cross-diffusion systems with a bilayer geometry* (Sections 2–4
(Eqs. (10)–(14), (20)–(33), (37), Assumptions 1–2, Propositions 1–3 and 5))][diez2024turing]
(not read; unverified). -/
public theorem_wanted exists_criticalCurve (hnm : n ≤ m) (fS : (Fin n → ℝ) → Fin n → ℝ)
    (fB : (Fin m → ℝ) → Fin m → ℝ) (JS : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (JB : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (DS : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (DB : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (uS : ℝ → Fin n → ℝ) (uB : ℝ → Fin m → ℝ) (ξ₀ δ₀ : ℝ)
    (hJS : ∀ u, HasFDerivAt fS (LinearMap.toContinuousLinearMap (Matrix.toLin' (JS u))) u)
    (hJB : ∀ u, HasFDerivAt fB (LinearMap.toContinuousLinearMap (Matrix.toLin' (JB u))) u)
    (hJS₁ : ∀ i j, ContDiff ℝ 1 fun u => JS u i j) (hJB₁ : ∀ i j, ContDiff ℝ 1 fun u => JB u i j)
    (hDS : ∀ i j, ContDiff ℝ 1 fun p : ℝ × (Fin n → ℝ) => DS p.1 p.2 i j)
    (hDB : ∀ i j, ContDiff ℝ 1 fun u => DB u i j)
    (huS : ContDiffAt ℝ 1 uS 0) (huB : ContDiffAt ℝ 1 uB 0)
    (heq : ∀ᶠ η in 𝓝 0, IsEquilibrium hnm fS fB A B η (uS η) (uB η))
    (hP : (surfaceMatrix JS DS ξ₀ δ₀ (uS 0)).det = 0)
    (hPξ : HasDerivAt (fun ξ => (surfaceMatrix JS DS ξ δ₀ (uS 0)).det) 0 ξ₀)
    (hQ : (ξ₀ • DB (uB 0) - JB (uB 0)).det ≠ 0)
    (htrans : deriv (deriv fun ξ => (surfaceMatrix JS DS ξ δ₀ (uS 0)).det) ξ₀ *
      deriv (fun δ => (surfaceMatrix JS DS ξ₀ δ (uS 0)).det) δ₀ ≠ 0) :
    ∃ ε > 0, ∃ ξc δc : ℝ → ℝ, ξc 0 = ξ₀ ∧ δc 0 = δ₀ ∧
      DifferentiableOn ℝ δc (Set.Ioo (-ε) ε) ∧
      (∀ η ∈ Set.Ioo (-ε) ε,
        (dispersionMatrix hnm JS JB DS DB A B η (ξc η) (δc η) (uS η) (uB η)).det = 0 ∧
        HasDerivAt (fun ξ => (dispersionMatrix hnm JS JB DS DB A B η ξ (δc η) (uS η) (uB η)).det)
          0 (ξc η)) ∧
      HasDerivAt δc
        (-(((surfaceMatrix JS DS ξ₀ δ₀ (uS 0)).adjugate * A).trace +
            fderiv ℝ (fun v => (surfaceMatrix JS DS ξ₀ δ₀ v).det) (uS 0) (deriv uS 0)) /
          deriv (fun δ => (surfaceMatrix JS DS ξ₀ δ (uS 0)).det) δ₀) 0

/-- **Curve of homogeneous equilibria.** Let a surface layer with $n$ species and a bulk layer with
$m \ge n$ species have continuously differentiable reaction terms $f_S$ and $f_B$ with Jacobians
$J_S$ and $J_B$, and exchange their first $n$ species with coupling strength $\eta$ and exchange
matrices $A$ and $\tilde B$. Let $(u_S^0, u_B^0)$ be an equilibrium of the uncoupled layers,
$f_S(u_S^0) = 0$ and $f_B(u_B^0) = 0$, at which $J_S(u_S^0)$ and $J_B(u_B^0)$ are invertible. Then
there are $\varepsilon > 0$ and continuously differentiable curves $u_S^*$, $u_B^*$ on
$(-\varepsilon, \varepsilon)$ with $u_S^*(0) = u_S^0$ and $u_B^*(0) = u_B^0$ such that
$(u_S^*(\eta), u_B^*(\eta))$ is a homogeneous equilibrium of the coupled layers for every
$\eta \in (-\varepsilon, \varepsilon)$.

Source: as stated on the repository page [Weak-coupling shift of the Turing threshold in bilayer
systems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/turing-patterns-in-bilayer-domains/weak-coupling-shift-of-the-turing-threshold-in-bilayer-systems.md),
which credits [A. Diez, A. L. Krause, P. K. Maini, E. A. Gaffney and S. Seirin-Lee, *Turing
pattern formation in reaction-cross-diffusion systems with a bilayer geometry* (Sections 2–4
(Eqs. (10)–(14), (20)–(33), (37), Assumptions 1–2, Propositions 1–3 and 5))][diez2024turing]
(not read; unverified). -/
public theorem_wanted exists_equilibriumCurve (hnm : n ≤ m) (fS : (Fin n → ℝ) → Fin n → ℝ)
    (fB : (Fin m → ℝ) → Fin m → ℝ) (JS : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (JB : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (uS₀ : Fin n → ℝ) (uB₀ : Fin m → ℝ)
    (hJS : ∀ u, HasFDerivAt fS (LinearMap.toContinuousLinearMap (Matrix.toLin' (JS u))) u)
    (hJB : ∀ u, HasFDerivAt fB (LinearMap.toContinuousLinearMap (Matrix.toLin' (JB u))) u)
    (hJS₀ : ∀ i j, Continuous fun u => JS u i j) (hJB₀ : ∀ i j, Continuous fun u => JB u i j)
    (hS : fS uS₀ = 0) (hB : fB uB₀ = 0)
    (hJSinv : IsUnit (JS uS₀).det) (hJBinv : IsUnit (JB uB₀).det) :
    ∃ ε > 0, ∃ uS : ℝ → Fin n → ℝ, ∃ uB : ℝ → Fin m → ℝ, uS 0 = uS₀ ∧ uB 0 = uB₀ ∧
      ContDiffOn ℝ 1 uS (Set.Ioo (-ε) ε) ∧ ContDiffOn ℝ 1 uB (Set.Ioo (-ε) ε) ∧
      ∀ η ∈ Set.Ioo (-ε) ε, IsEquilibrium hnm fS fB A B η (uS η) (uB η)

/-- **Coupling with equal exchange makes patterning harder.** Let a surface layer with $n$ species
have reaction Jacobian $J_S$ and diffusion matrix $D_S(\delta, u)$, and let
$P_0(\xi, \delta) = \xi D_S(\delta, u_0) - J_S(u_0)$ at a homogeneous state $u_0$. Suppose the
layer undergoes a Turing bifurcation from a stable state at $(\xi_c, \delta_c)$:
$\partial_\xi \lvert P_0 \rvert = 0$ there, $\partial^2_{\xi \xi} \lvert P_0 \rvert \,
\partial_\delta \lvert P_0 \rvert \ne 0$, $0$ is a simple eigenvalue of $P_0$, and every other
complex eigenvalue of $P_0$ has positive real part. If the layers share their equilibrium, so that
the drift term vanishes, and all surface species exchange equally, $A = I$, then the first-order
shift $\delta_c'(0) = -\operatorname{co}(P_0) \cdot I / \partial_\delta \lvert P_0 \rvert$ and
$\partial_\delta \lvert P_0 \rvert$ have opposite signs: coupling makes patterning harder. Here
$\operatorname{co}(P_0) \cdot I$ is the trace of the cofactor matrix of $P_0$. The reading of the
Turing bifurcation as one from a stable state, with a simple critical eigenvalue, is introduced
here.

Source: as stated on the repository page [Weak-coupling shift of the Turing threshold in bilayer
systems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/turing-patterns-in-bilayer-domains/weak-coupling-shift-of-the-turing-threshold-in-bilayer-systems.md),
which credits [A. Diez, A. L. Krause, P. K. Maini, E. A. Gaffney and S. Seirin-Lee, *Turing
pattern formation in reaction-cross-diffusion systems with a bilayer geometry* (Sections 2–4
(Eqs. (10)–(14), (20)–(33), (37), Assumptions 1–2, Propositions 1–3 and 5))][diez2024turing]
(not read; unverified). -/
public theorem_wanted shift_mul_neg_of_shared (JS : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (DS : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ξ₀ δ₀ : ℝ) (u : Fin n → ℝ)
    (hPξ : HasDerivAt (fun ξ => (surfaceMatrix JS DS ξ δ₀ u).det) 0 ξ₀)
    (htrans : deriv (deriv fun ξ => (surfaceMatrix JS DS ξ δ₀ u).det) ξ₀ *
      deriv (fun δ => (surfaceMatrix JS DS ξ₀ δ u).det) δ₀ ≠ 0)
    (hroot : (surfaceMatrix JS DS ξ₀ δ₀ u).charpoly.rootMultiplicity 0 = 1)
    (hspec : ∀ μ ∈ spectrum ℂ ((surfaceMatrix JS DS ξ₀ δ₀ u).map (algebraMap ℝ ℂ)),
      μ ≠ 0 → 0 < μ.re) :
    -(((surfaceMatrix JS DS ξ₀ δ₀ u).adjugate * (1 : Matrix (Fin n) (Fin n) ℝ)).trace) /
        deriv (fun δ => (surfaceMatrix JS DS ξ₀ δ u).det) δ₀ *
      deriv (fun δ => (surfaceMatrix JS DS ξ₀ δ u).det) δ₀ < 0

/-- **Selective exchange can promote patterning.** Let a pure reaction–diffusion surface layer with
$n$ species have reaction Jacobian $J_S$ and constant diagonal diffusion matrix
$D_S(\delta) = \operatorname{diag}(d_1, \dots, d_n)$ with positive coefficients, whose $k$-th
coefficient is the diffusion coefficient $\delta > 0$, and let
$P_0(\xi, \delta) = \xi D_S(\delta) - J_S(u_0)$ at a homogeneous state $u_0$. Suppose the layer
undergoes a Turing bifurcation from a stable state at $(\xi_c, \delta_c)$, as in the case of equal
exchange, and the layers share their equilibrium. Then some diagonal exchange matrix
$A = \operatorname{diag}(a_1, \dots, a_n)$ with $a_i \ge 0$ makes the first-order shift
$\delta_c'(0) = -\operatorname{co}(P_0) \cdot A / \partial_\delta \lvert P_0 \rvert$ have the same
sign as $\partial_\delta \lvert P_0 \rvert$. The reading of the Turing bifurcation as one from a
stable state, with a simple critical eigenvalue, is introduced here.

Source: as stated on the repository page [Weak-coupling shift of the Turing threshold in bilayer
systems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/turing-patterns-in-bilayer-domains/weak-coupling-shift-of-the-turing-threshold-in-bilayer-systems.md),
which credits [A. Diez, A. L. Krause, P. K. Maini, E. A. Gaffney and S. Seirin-Lee, *Turing
pattern formation in reaction-cross-diffusion systems with a bilayer geometry* (Sections 2–4
(Eqs. (10)–(14), (20)–(33), (37), Assumptions 1–2, Propositions 1–3 and 5))][diez2024turing]
(not read; unverified). -/
public theorem_wanted exists_diagonal_shift_mul_pos (JS : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (d : Fin n → ℝ) (k : Fin n) (ξ₀ δ₀ : ℝ) (u : Fin n → ℝ) (hd : ∀ i, 0 < d i) (hδ : 0 < δ₀)
    (hPξ : HasDerivAt (fun ξ =>
      (surfaceMatrix JS (fun δ _ => Matrix.diagonal (Function.update d k δ)) ξ δ₀ u).det) 0 ξ₀)
    (htrans : deriv (deriv fun ξ =>
        (surfaceMatrix JS (fun δ _ => Matrix.diagonal (Function.update d k δ)) ξ δ₀ u).det) ξ₀ *
      deriv (fun δ =>
        (surfaceMatrix JS (fun δ _ => Matrix.diagonal (Function.update d k δ)) ξ₀ δ u).det) δ₀ ≠ 0)
    (hroot : (surfaceMatrix JS (fun δ _ => Matrix.diagonal (Function.update d k δ)) ξ₀ δ₀
      u).charpoly.rootMultiplicity 0 = 1)
    (hspec : ∀ μ ∈ spectrum ℂ ((surfaceMatrix JS
      (fun δ _ => Matrix.diagonal (Function.update d k δ)) ξ₀ δ₀ u).map (algebraMap ℝ ℂ)),
      μ ≠ 0 → 0 < μ.re) :
    ∃ a : Fin n → ℝ, (∀ i, 0 ≤ a i) ∧
      0 < -(((surfaceMatrix JS (fun δ _ => Matrix.diagonal (Function.update d k δ)) ξ₀ δ₀
            u).adjugate * Matrix.diagonal a).trace) /
          deriv (fun δ =>
            (surfaceMatrix JS (fun δ _ => Matrix.diagonal (Function.update d k δ)) ξ₀ δ u).det) δ₀ *
        deriv (fun δ =>
          (surfaceMatrix JS (fun δ _ => Matrix.diagonal (Function.update d k δ)) ξ₀ δ u).det) δ₀

end WantedExt.Biology.PatternFormation.BilayerTuringWanted
