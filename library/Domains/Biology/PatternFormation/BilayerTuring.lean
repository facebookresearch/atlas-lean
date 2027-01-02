/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.TuringPatterns
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# Turing instability of bilayer reaction–diffusion systems

* `Domains.Biology.PatternFormation.BilayerTuring.exchangeMatrix`,
  `Domains.Biology.PatternFormation.BilayerTuring.surfaceMatrix`,
  `Domains.Biology.PatternFormation.BilayerTuring.dispersionMatrix` and
  `Domains.Biology.PatternFormation.BilayerTuring.IsEquilibrium`: the exchange of the first $n$
  species between a surface layer with $n$ species and a bulk layer with $m \ge n$ species, the
  matrix $P = \xi D_S - J_S$ of the surface layer at a squared wavenumber $\xi$, the dispersion
  matrix of the coupled layers at coupling strength $\eta$, and their homogeneous equilibria.
* `Domains.Biology.PatternFormation.BilayerTuring.equilibrium_drift`: along a curve of homogeneous
  equilibria differentiable at $\eta = 0$, with $J_S$ invertible there, the surface equilibrium
  moves with velocity $J_S^{-1} A (u_S^*(0) - \tilde u_B^*(0))$ at $\eta = 0$, which vanishes
  when the uncoupled layers share their equilibrium.
* `Domains.Biology.PatternFormation.BilayerTuring.activatorInhibitor_shift`: for two surface
  species with diffusion coefficients $1$ and $\delta$, $f_u > 0$, $g_v < 0$ and exchange matrix
  $\operatorname{diag}(\alpha, \beta)$ with $\alpha > 0$, at a point where
  $\partial_\xi \lvert P \rvert = 0$ with $\xi, \delta > 0$: $\partial_\delta \lvert P \rvert < 0$,
  the first-order shift without drift is $\alpha \frac{\delta}{\xi}
  \bigl(1 - \frac{\beta / \alpha}{\delta}\bigr)$, and it is positive exactly when
  $\beta < \alpha \delta$.
-/

public section

namespace Domains.Biology.PatternFormation.BilayerTuring

open Matrix Filter Topology MathlibExt.Biology.Dynamics.TuringPatterns

variable {n m : ℕ}

/-- **Exchange matrix of a bilayer.** Let a surface layer carry $n$ species and a bulk layer
$m \ge n$ species, of which the first $n$ can cross the interface. The exchange matrix is the
$n \times m$ matrix $R$ with $R_{i j} = 1$ when $j = i$ and $R_{i j} = 0$ otherwise. For a vector
$u_B \in \mathbb R^m$ of bulk concentrations, $R u_B = \tilde u_B$ is the vector of its first $n$
entries, the concentrations that can cross; for a vector $u_S \in \mathbb R^n$ of surface
concentrations, $R^{\top} u_S = \tilde u_S$ is $u_S$ padded with $m - n$ zeros. When $m = n$,
$R$ is the identity matrix.

Source: as defined on the repository page [Weak-coupling shift of the Turing threshold in bilayer
systems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/turing-patterns-in-bilayer-domains/weak-coupling-shift-of-the-turing-threshold-in-bilayer-systems.md),
which credits [A. Diez, A. L. Krause, P. K. Maini, E. A. Gaffney and S. Seirin-Lee, *Turing
pattern formation in reaction-cross-diffusion systems with a bilayer geometry* (Sections 2–4
(Eqs. (10)–(14), (20)–(33), (37), Assumptions 1–2, Propositions 1–3 and 5))][diez2024turing]
(not read; unverified). -/
def exchangeMatrix (hnm : n ≤ m) : Matrix (Fin n) (Fin m) ℝ :=
  Matrix.of fun i j => if j = Fin.castLE hnm i then 1 else 0

theorem exchangeMatrix_apply (hnm : n ≤ m) (i : Fin n) (j : Fin m) :
    exchangeMatrix hnm i j = if j = Fin.castLE hnm i then 1 else 0 := by
  unfold exchangeMatrix
  rfl

/-- **Surface matrix of a bilayer.** Let a surface layer carry $n$ species with concentrations
$u \in \mathbb R^n$, reaction Jacobian $J_S(u)$, the $n \times n$ matrix of partial derivatives of
the reaction terms, and diffusion matrix $D_S(\delta, u)$, which may contain cross-diffusion terms
and depends on a diffusion coefficient $\delta$. For a squared wavenumber $\xi$, the surface matrix
is

$$P(\xi, \delta, u) = \xi \, D_S(\delta, u) - J_S(u);$$

at the equilibrium of the uncoupled surface layer it is the page's $P_0$.

Source: as defined on the repository page [Weak-coupling shift of the Turing threshold in bilayer
systems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/turing-patterns-in-bilayer-domains/weak-coupling-shift-of-the-turing-threshold-in-bilayer-systems.md),
which credits [A. Diez, A. L. Krause, P. K. Maini, E. A. Gaffney and S. Seirin-Lee, *Turing
pattern formation in reaction-cross-diffusion systems with a bilayer geometry* (Sections 2–4
(Eqs. (10)–(14), (20)–(33), (37), Assumptions 1–2, Propositions 1–3 and 5))][diez2024turing]
(not read; unverified). -/
def surfaceMatrix (JS : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (DS : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ξ δ : ℝ) (u : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  ξ • DS δ u - JS u

theorem surfaceMatrix_eq (JS : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (DS : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (ξ δ : ℝ) (u : Fin n → ℝ) :
    surfaceMatrix JS DS ξ δ u = ξ • DS δ u - JS u := by
  unfold surfaceMatrix
  rfl

/-- **Dispersion matrix of a bilayer.** Let a surface layer with $n$ species, reaction Jacobian
$J_S$ and diffusion matrix $D_S(\delta, \cdot)$, and a bulk layer with $m \ge n$ species, reaction
Jacobian $J_B$ and diffusion matrix $D_B$, exchange their first $n$ species through the
exchange matrix $R$ with coupling strength $\eta$ and exchange matrices $A$ ($n \times n$) and
$\tilde B$ ($m \times m$):
$\partial_t u_S = f_S(u_S) + \eta A (\tilde u_B - u_S) + \partial_x (D_S(u_S) \partial_x u_S)$ and
$\partial_t u_B = f_B(u_B) + \eta \tilde B (\tilde u_S - u_B) + \partial_x (D_B(u_B) \partial_x
u_B)$. At a homogeneous state $(u_S, u_B)$ and a squared wavenumber $\xi$, the dispersion matrix
is the block matrix

$$M = \begin{pmatrix} \xi D_S(\delta, u_S) - J_S(u_S) + \eta A & -\eta A R \\
  -\eta \tilde B R^{\top} & \xi D_B(u_B) - J_B(u_B) + \eta \tilde B \end{pmatrix},$$

with the sign convention of the surface matrix; its determinant is the page's $a_0$, the dispersion
determinant at growth rate $0$. At $\eta = 0$ it is block diagonal, with blocks $P_0$ and
$Q_0 = \xi D_B - J_B$.

Source: as defined on the repository page [Weak-coupling shift of the Turing threshold in bilayer
systems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/turing-patterns-in-bilayer-domains/weak-coupling-shift-of-the-turing-threshold-in-bilayer-systems.md),
which credits [A. Diez, A. L. Krause, P. K. Maini, E. A. Gaffney and S. Seirin-Lee, *Turing
pattern formation in reaction-cross-diffusion systems with a bilayer geometry* (Sections 2–4
(Eqs. (10)–(14), (20)–(33), (37), Assumptions 1–2, Propositions 1–3 and 5))][diez2024turing]
(not read; unverified). -/
def dispersionMatrix (hnm : n ≤ m) (JS : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (JB : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (DS : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (DB : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (η ξ δ : ℝ) (uS : Fin n → ℝ) (uB : Fin m → ℝ) :
    Matrix (Fin n ⊕ Fin m) (Fin n ⊕ Fin m) ℝ :=
  Matrix.fromBlocks (surfaceMatrix JS DS ξ δ uS + η • A) (-(η • (A * exchangeMatrix hnm)))
    (-(η • (B * (exchangeMatrix hnm).transpose))) (ξ • DB uB - JB uB + η • B)

theorem dispersionMatrix_eq (hnm : n ≤ m) (JS : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (JB : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ)
    (DS : ℝ → (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (DB : (Fin m → ℝ) → Matrix (Fin m) (Fin m) ℝ) (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin m) (Fin m) ℝ) (η ξ δ : ℝ) (uS : Fin n → ℝ) (uB : Fin m → ℝ) :
    dispersionMatrix hnm JS JB DS DB A B η ξ δ uS uB =
      Matrix.fromBlocks (surfaceMatrix JS DS ξ δ uS + η • A) (-(η • (A * exchangeMatrix hnm)))
        (-(η • (B * (exchangeMatrix hnm).transpose))) (ξ • DB uB - JB uB + η • B) := by
  unfold dispersionMatrix
  rfl

/-- **Homogeneous equilibrium of a bilayer.** Let a surface layer with $n$ species and reaction
terms $f_S$ and a bulk layer with $m \ge n$ species and reaction terms $f_B$ exchange their first
$n$ species with coupling strength $\eta$ and exchange matrices $A$ and $\tilde B$. A pair of
spatially constant concentrations $(u_S, u_B) \in \mathbb R^n \times \mathbb R^m$ is a homogeneous
equilibrium when

$$f_S(u_S) + \eta A (\tilde u_B - u_S) = 0, \qquad
  f_B(u_B) + \eta \tilde B (\tilde u_S - u_B) = 0,$$

where $\tilde u_B$ is the vector of the first $n$ entries of $u_B$ and $\tilde u_S$ is $u_S$
padded with zeros; the diffusion terms vanish on spatially constant states. At $\eta = 0$ these are
the equilibria of the two uncoupled layers.

Source: as defined on the repository page [Weak-coupling shift of the Turing threshold in bilayer
systems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/turing-patterns-in-bilayer-domains/weak-coupling-shift-of-the-turing-threshold-in-bilayer-systems.md),
which credits [A. Diez, A. L. Krause, P. K. Maini, E. A. Gaffney and S. Seirin-Lee, *Turing
pattern formation in reaction-cross-diffusion systems with a bilayer geometry* (Sections 2–4
(Eqs. (10)–(14), (20)–(33), (37), Assumptions 1–2, Propositions 1–3 and 5))][diez2024turing]
(not read; unverified). -/
def IsEquilibrium (hnm : n ≤ m) (fS : (Fin n → ℝ) → Fin n → ℝ) (fB : (Fin m → ℝ) → Fin m → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin m) ℝ) (η : ℝ) (uS : Fin n → ℝ)
    (uB : Fin m → ℝ) : Prop :=
  fS uS + η • (A *ᵥ (exchangeMatrix hnm *ᵥ uB - uS)) = 0 ∧
    fB uB + η • (B *ᵥ ((exchangeMatrix hnm).transpose *ᵥ uS - uB)) = 0

theorem isEquilibrium_iff (hnm : n ≤ m) (fS : (Fin n → ℝ) → Fin n → ℝ)
    (fB : (Fin m → ℝ) → Fin m → ℝ) (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (η : ℝ) (uS : Fin n → ℝ) (uB : Fin m → ℝ) :
    IsEquilibrium hnm fS fB A B η uS uB ↔
      fS uS + η • (A *ᵥ (exchangeMatrix hnm *ᵥ uB - uS)) = 0 ∧
        fB uB + η • (B *ᵥ ((exchangeMatrix hnm).transpose *ᵥ uS - uB)) = 0 := by
  unfold IsEquilibrium
  rfl

/-- **Equilibrium drift.** Let a surface layer with $n$ species, reaction terms $f_S$ and reaction
Jacobian $J_S$, and a bulk layer with $m \ge n$ species and reaction terms $f_B$, exchange their
first $n$ species with coupling strength $\eta$ and exchange matrices $A$ and $\tilde B$. Let
$\eta \mapsto (u_S^*(\eta), u_B^*(\eta))$ be homogeneous equilibria for every $\eta$ near $0$,
differentiable at $\eta = 0$ with derivatives $u_S^{*\prime}(0)$ and $u_B^{*\prime}(0)$, let $f_S$
be differentiable at $u_S^*(0)$ with Jacobian $J_S = J_S(u_S^*(0))$, and let $J_S$ be invertible.
Then

$$u_S^{*\prime}(0) = J_S^{-1} A \bigl(u_S^*(0) - \tilde u_B^*(0)\bigr),$$

with $\tilde u_B^*(0)$ the vector of the first $n$ entries of $u_B^*(0)$; in particular
$u_S^{*\prime}(0) = 0$ when the two uncoupled layers share their equilibrium,
$u_S^*(0) = \tilde u_B^*(0)$. The page also takes $J_B$ invertible, which the existence of the
equilibrium curve uses; the formula does not.

Source: as stated on the repository page [Weak-coupling shift of the Turing threshold in bilayer
systems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/turing-patterns-in-bilayer-domains/weak-coupling-shift-of-the-turing-threshold-in-bilayer-systems.md),
which credits [A. Diez, A. L. Krause, P. K. Maini, E. A. Gaffney and S. Seirin-Lee, *Turing
pattern formation in reaction-cross-diffusion systems with a bilayer geometry* (Sections 2–4
(Eqs. (10)–(14), (20)–(33), (37), Assumptions 1–2, Propositions 1–3 and 5))][diez2024turing]
(not read; unverified). -/
theorem equilibrium_drift (hnm : n ≤ m) (fS : (Fin n → ℝ) → Fin n → ℝ)
    (fB : (Fin m → ℝ) → Fin m → ℝ) (JS : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin m) ℝ) (uS : ℝ → Fin n → ℝ)
    (uB : ℝ → Fin m → ℝ) (uS' : Fin n → ℝ) (uB' : Fin m → ℝ)
    (heq : ∀ᶠ η in 𝓝 0, IsEquilibrium hnm fS fB A B η (uS η) (uB η))
    (hfS : HasFDerivAt fS (LinearMap.toContinuousLinearMap (Matrix.toLin' (JS (uS 0)))) (uS 0))
    (huS : HasDerivAt uS uS' 0) (huB : HasDerivAt uB uB' 0) (hJ : IsUnit (JS (uS 0)).det) :
    uS' = (JS (uS 0))⁻¹ *ᵥ (A *ᵥ (uS 0 - exchangeMatrix hnm *ᵥ uB 0)) ∧
      (uS 0 = exchangeMatrix hnm *ᵥ uB 0 → uS' = 0) := by
  set R := exchangeMatrix hnm
  set J := JS (uS 0)
  -- The surface equation `g η = 0` holds near `0`, so `g` has derivative `0` there.
  have hg0 : HasDerivAt (fun η => fS (uS η) + η • (A *ᵥ (R *ᵥ uB η - uS η))) 0 0 := by
    refine (hasDerivAt_const (0 : ℝ) (0 : Fin n → ℝ)).congr_of_eventuallyEq ?_
    filter_upwards [heq] with η hη
    exact hη.1
  set LA := LinearMap.toContinuousLinearMap (Matrix.mulVecLin A)
  set LR := LinearMap.toContinuousLinearMap (Matrix.mulVecLin R)
  have hv : HasDerivAt (fun η => R *ᵥ uB η - uS η) (R *ᵥ uB' - uS') 0 := by
    have h := (LR.hasFDerivAt.comp_hasDerivAt 0 huB).sub huS
    convert h using 1 <;> funext η <;> simp [LR]
  have hw : HasDerivAt (fun η => A *ᵥ (R *ᵥ uB η - uS η)) (A *ᵥ (R *ᵥ uB' - uS')) 0 := by
    have h := LA.hasFDerivAt.comp_hasDerivAt 0 hv
    convert h using 1 <;> funext η <;> simp [LA]
  have hf : HasDerivAt (fun η => fS (uS η)) (J *ᵥ uS') 0 := by
    have h := hfS.comp_hasDerivAt 0 huS
    convert h using 1 <;> rfl
  have hg := hf.add ((hasDerivAt_id (0 : ℝ)).smul hw)
  have hzero : J *ᵥ uS' + A *ᵥ (R *ᵥ uB 0 - uS 0) = 0 := by
    have h := hg.unique hg0
    simpa using h
  have hsol : uS' = J⁻¹ *ᵥ (A *ᵥ (uS 0 - R *ᵥ uB 0)) := by
    have h1 : J *ᵥ uS' = A *ᵥ (uS 0 - R *ᵥ uB 0) := by
      rw [← neg_sub, Matrix.mulVec_neg]
      exact eq_neg_of_add_eq_zero_left hzero
    rw [← h1, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul J hJ, Matrix.one_mulVec]
  refine ⟨hsol, fun hsh => ?_⟩
  rw [hsol, hsh, sub_self, Matrix.mulVec_zero, Matrix.mulVec_zero]

/-- **First-order shift in the activator–inhibitor case.** Let a surface layer carry two species, an
activator with diffusion coefficient $1$ and an inhibitor with diffusion coefficient
$\delta = d_v$, so that $D_S = \operatorname{diag}(1, \delta)$, and let the reaction Jacobian
$J = J_S(u)$ at a homogeneous state $u$ have $f_u = J_{0 0} > 0$ and $g_v = J_{1 1} < 0$, the
classical Turing conditions. Let $P(\xi, \delta) = \xi \operatorname{diag}(1, \delta) - J$, let
$\xi_c, \delta_c > 0$ with $\partial_\xi \lvert P \rvert (\xi_c, \delta_c) = 0$, as at the
critical point of the Turing bifurcation, and let the exchange matrix be
$A = \operatorname{diag}(\alpha, \beta)$ with $\alpha > 0$. Then, at $(\xi_c, \delta_c)$,
$\partial_\delta \lvert P \rvert < 0$ and

$$-\frac{\operatorname{co}(P) \cdot A}{\partial_\delta \lvert P \rvert}
  = \alpha \frac{\delta_c}{\xi_c} \Bigl(1 - \frac{\beta / \alpha}{\delta_c}\Bigr),$$

where $\operatorname{co}(P) \cdot A = \operatorname{Tr}(\operatorname{co}(P)^{\top} A)$ with
$\operatorname{co}(P)$ the cofactor matrix of $P$; this quantity is positive exactly when
$\beta < \alpha \delta_c$. When the layers share their equilibria, the drift term vanishes and this
quantity is the value of the first-order shift formula for $\delta_c'(0)$ in the statement of the
critical curve; by that formula, the coupling raises the inhibitor-diffusion threshold exactly when
$\beta < \alpha \delta_c$.

Source: as stated on the repository page [Weak-coupling shift of the Turing threshold in bilayer
systems](https://github.com/facebookresearch/atlas-lean/blob/696b1189bef69016b9ea711fa068979f635f58c8/graph/roadmap/Biology/pattern-formation/turing-patterns-and-diffusion-driven-instability/turing-patterns-in-bilayer-domains/weak-coupling-shift-of-the-turing-threshold-in-bilayer-systems.md),
which credits [A. Diez, A. L. Krause, P. K. Maini, E. A. Gaffney and S. Seirin-Lee, *Turing
pattern formation in reaction-cross-diffusion systems with a bilayer geometry* (Sections 2–4
(Eqs. (10)–(14), (20)–(33), (37), Assumptions 1–2, Propositions 1–3 and 5))][diez2024turing]
(not read; unverified). -/
theorem activatorInhibitor_shift (JS : (Fin 2 → ℝ) → Matrix (Fin 2) (Fin 2) ℝ) (u : Fin 2 → ℝ)
    (ξc δc α β : ℝ) (hfu : 0 < JS u 0 0) (hgv : JS u 1 1 < 0) (hξ : 0 < ξc) (hδ : 0 < δc)
    (hα : 0 < α)
    (hcrit : HasDerivAt
      (fun ξ => (surfaceMatrix JS (fun δ _ => diffusionMatrix 1 δ) ξ δc u).det) 0 ξc) :
    deriv (fun δ => (surfaceMatrix JS (fun δ _ => diffusionMatrix 1 δ) ξc δ u).det) δc < 0 ∧
      -(((surfaceMatrix JS (fun δ _ => diffusionMatrix 1 δ) ξc δc u).adjugate *
          Matrix.diagonal ![α, β]).trace) /
        deriv (fun δ => (surfaceMatrix JS (fun δ _ => diffusionMatrix 1 δ) ξc δ u).det) δc =
        α * (δc / ξc) * (1 - β / α / δc) ∧
      (0 < α * (δc / ξc) * (1 - β / α / δc) ↔ β < α * δc) := by
  have hfu₀ : 0 < JS u 0 0 := hfu
  have hgv₀ : JS u 1 1 < 0 := hgv
  set J := JS u
  -- The determinant of `P(ξ, δ) = ξ diag(1, δ) - J`, written out.
  have hdet : ∀ ξ δ, (surfaceMatrix JS (fun δ _ => diffusionMatrix 1 δ) ξ δ u).det =
      (ξ - J 0 0) * (ξ * δ - J 1 1) - J 0 1 * J 1 0 := by
    intro ξ δ
    simp [surfaceMatrix, diffusionMatrix, Matrix.det_fin_two, J]
  -- `∂_ξ |P| = 2 δ ξ - δ f_u - g_v`, so the critical relation is `2 δ_c ξ_c = δ_c f_u + g_v`.
  have hξd : HasDerivAt (fun ξ => (surfaceMatrix JS (fun δ _ => diffusionMatrix 1 δ) ξ δc u).det)
      (2 * δc * ξc - δc * J 0 0 - J 1 1) ξc := by
    simp_rw [hdet]
    have h := (((hasDerivAt_id' ξc).sub_const (J 0 0)).mul
      (((hasDerivAt_id' ξc).mul_const δc).sub_const (J 1 1))).sub_const (J 0 1 * J 1 0)
    convert h using 1
    ring
  have hrel : 2 * δc * ξc = δc * J 0 0 + J 1 1 := by
    have := hξd.unique hcrit
    linarith
  -- `∂_δ |P| = ξ_c (ξ_c - f_u)`.
  have hδd : deriv (fun δ => (surfaceMatrix JS (fun δ _ => diffusionMatrix 1 δ) ξc δ u).det) δc =
      ξc * (ξc - J 0 0) := by
    simp_rw [hdet]
    have h := (((hasDerivAt_id' δc).const_mul ξc).sub_const (J 1 1)).const_mul (ξc - J 0 0)
    have h' := h.sub_const (J 0 1 * J 1 0)
    rw [h'.deriv]
    ring
  have hlt : ξc - J 0 0 < 0 := by nlinarith [hfu₀, hgv₀, hrel, mul_pos hδ hfu₀]
  have hneg : ξc * (ξc - J 0 0) < 0 := mul_neg_of_pos_of_neg hξ hlt
  -- `co(P) · diag(α, β) = α (ξ δ - g_v) + β (ξ - f_u)`.
  have htr : ((surfaceMatrix JS (fun δ _ => diffusionMatrix 1 δ) ξc δc u).adjugate *
      Matrix.diagonal ![α, β]).trace = α * (ξc * δc - J 1 1) + β * (ξc - J 0 0) := by
    simp [Matrix.adjugate_fin_two, Matrix.trace_fin_two, surfaceMatrix, diffusionMatrix, J,
      Matrix.vecMul_diagonal]
    ring
  have hval : α * (δc / ξc) * (1 - β / α / δc) = (α * δc - β) / ξc := by
    field_simp
  refine ⟨hδd ▸ hneg, ?_, ?_⟩
  · rw [hδd, htr, hval]
    rw [div_eq_div_iff hneg.ne hξ.ne']
    have h2 : α * (ξc * δc - J 1 1) = -(α * δc * (ξc - J 0 0)) := by nlinarith
    rw [h2]
    ring
  · rw [hval, div_pos_iff_of_pos_right hξ]
    constructor <;> intro h <;> linarith

end Domains.Biology.PatternFormation.BilayerTuring
