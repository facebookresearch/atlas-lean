/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.FixedPointStability
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The fundamental bifurcation theorem for nonlinear matrix models

For a nonlinear matrix model `x' = r P(x) x` of a structured population, normalized so that the
spectral radius of `P(0)` is `1`, an unbounded continuum of positive equilibrium pairs bifurcates
from `(r, x) = (1, 0)`. Its direction near the bifurcation point, and the stability of the
bifurcating equilibria, follow the sign of a coefficient `κ`; extinction loses stability as `r`
crosses `1`, and so does the inherent net reproductive number `R₀`.
-/

@[expose] public section

open Filter MathlibExt.Dynamics.FixedPointStability
open scoped Matrix Topology

namespace WantedExt.Biology.MatrixModelBifurcationWanted

-- The map `x ↦ r P(x) x` of the nonlinear matrix model `x' = r P(x) x`.
@[nolint docBlame]
def modelMap {n : ℕ} (P : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (r : ℝ) (x : Fin n → ℝ) :
    Fin n → ℝ :=
  (r • P x) *ᵥ x

-- A positive equilibrium pair `(r, x)`: `x = r P(x) x` with `x` nonnegative and nonzero.
@[nolint docBlame]
def IsPositiveEquilibriumPair {n : ℕ} (P : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (p : ℝ × (Fin n → ℝ)) : Prop :=
  p.2 ∈ Set.Ici 0 \ {0} ∧ p.2 = modelMap P p.1 p.2

-- The direction coefficient `κ = -∑_{i,j} w_i v_j (∇p_{ij}(0) · v)`.
@[nolint docBlame]
noncomputable def kappa {n : ℕ} (P : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ)
    (v w : Fin n → ℝ) : ℝ :=
  -∑ i, ∑ j, w i * v j * fderiv ℝ (fun x => P x i j) 0 v

/-- **Fundamental bifurcation theorem for nonlinear matrix models.** A population distribution
$x \in \mathbb R^n_+$ evolves by $x' = r\,P(x)\,x$. Assume (A1): there is an open set
$U \supseteq \mathbb R^n_+$ on which every entry $p_{ij}$ of $P$ is non-negative and twice
continuously differentiable, $P(x)$ is primitive for every $x \in \mathbb R^n_+$, and
$\rho[P(0)] = 1$, where $\rho$ is the spectral radius (the largest modulus of a complex
eigenvalue). An equilibrium pair $(r, x)$ solves $x = r\,P(x)\,x$; it is positive if
$x \in \mathbb R^n_+ \setminus \{0\}$. Then:

0. for $r \ge 0$ the linearization of $x \mapsto r\,P(x)\,x$ at extinction is $r\,P(0)$, whose
   spectral radius is $r$;
1. there is an unbounded closed connected set $\mathcal C^+ \subseteq \mathbb R \times \mathbb R^n$
   containing $(1, 0)$ whose other points are all positive equilibrium pairs;
2. for every right and left eigenvectors $v > 0$ and $w > 0$ of $P(0)$ for the eigenvalue $1$,
   with $\kappa = -\sum_{i,j} w_i v_j (\nabla_x p_{ij}(0) \cdot v)$: if $\kappa < 0$, every
   neighborhood of $(1, 0)$ contains positive equilibrium pairs with $r < 1$, and on some
   neighborhood every positive equilibrium pair has $r < 1$ and is unstable; if $\kappa > 0$, the
   same holds with $r > 1$ and local asymptotic stability. The extinction equilibrium is stable
   for $0 \le r < 1$ and unstable for $r > 1$;
3. if $r\,P(x) = F(x) + T(x)$ for $x \in \mathbb R^n_+$, with $F(x) \ge 0$ and $T(x) \ge 0$
   entrywise and $\rho[T(0)] < 1$, then $R_0 = \rho[F(0)(I - T(0))^{-1}]$ satisfies
   $r < 1 \iff R_0 < 1$, $r = 1 \iff R_0 = 1$ and $r > 1 \iff R_0 > 1$.

Stability is that of a fixed point of $x \mapsto r\,P(x)\,x$ relative to the state space
$\mathbb R^n_+$; unstable means not Lyapunov stable.

Where the page leaves the reading open, the statement takes these readings. The range of $r$ is
not stated: the map keeps $\mathbb R^n_+$ for $r \ge 0$, so $r \ge 0$ is assumed where it
matters, in item 0 and for the stability of extinction below $1$ (for $r < -1$ extinction is
unstable, and the spectral radius of $r\,P(0)$ is $|r|$). Non-negativity is read on the open set
of (A1), primitivity on $\mathbb R^n_+$, a continuum as a closed connected set, and "near
$(1, 0)$" as on a neighborhood of $(1, 0)$. The page's closing remark of item 3, that $R_0$ may
replace $r$ as the bifurcation parameter in items 1 and 2, is not stated: it gives no hypotheses
on the fixed matrices $\hat F$ and $T$ of the new family and no coefficient in place of
$\kappa$.

Implementation notes: the page's prerequisite, the Perron–Frobenius theorem for primitive
nonnegative matrices (`Matrix.IsPrimitive.exists_perron_projection`), is a theorem and enters only
through a proof; the statement uses Mathlib's `Matrix.IsPrimitive` and the spectral radius
`spectralRadius ℂ (A.map (algebraMap ℝ ℂ))` of that theorem. Stability uses
`MathlibExt.Dynamics.FixedPointStability` with the set `Set.Ici 0` of initial states.

Source: J. M. Cushing, "Backward bifurcations and strong Allee effects in matrix models for the
dynamics of structured populations", Journal of Biological Dynamics 8(1) (2014) 57–73,
Section 2, assumption A1, Theorems 1–2, Notes 1 and 5 (not read; unverified),
https://doi.org/10.1080/17513758.2014.899638. -/
theorem_wanted nonlinearMatrixModel_bifurcation {n : ℕ}
    (P : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ) (U : Set (Fin n → ℝ)) (hU : IsOpen U)
    (hSU : Set.Ici 0 ⊆ U)
    (hP : ∀ i j, ContDiffOn ℝ 2 (fun x => P x i j) U ∧ ∀ x ∈ U, 0 ≤ P x i j)
    (hprim : ∀ x ∈ Set.Ici (0 : Fin n → ℝ), (P x).IsPrimitive)
    (hρ : spectralRadius ℂ ((P 0).map (algebraMap ℝ ℂ)) = 1) :
    (∀ r : ℝ, 0 ≤ r →
      HasFDerivAt (modelMap P r) (LinearMap.toContinuousLinearMap (r • P 0).mulVecLin) 0 ∧
        spectralRadius ℂ ((r • P 0).map (algebraMap ℝ ℂ)) = ENNReal.ofReal r) ∧
    (∃ C : Set (ℝ × (Fin n → ℝ)), IsClosed C ∧ IsConnected C ∧ ¬ Bornology.IsBounded C ∧
      ((1 : ℝ), (0 : Fin n → ℝ)) ∈ C ∧
      ∀ p ∈ C, p ≠ ((1 : ℝ), (0 : Fin n → ℝ)) → IsPositiveEquilibriumPair P p) ∧
    (∀ v w : Fin n → ℝ, (∀ i, 0 < v i) → (∀ i, 0 < w i) → P 0 *ᵥ v = v → w ᵥ* P 0 = w →
      (kappa P v w < 0 →
        (∀ N ∈ 𝓝 ((1 : ℝ), (0 : Fin n → ℝ)), ∃ p ∈ N, IsPositiveEquilibriumPair P p ∧ p.1 < 1) ∧
        ∃ N ∈ 𝓝 ((1 : ℝ), (0 : Fin n → ℝ)), ∀ p ∈ N, IsPositiveEquilibriumPair P p →
          p.1 < 1 ∧ ¬ IsLyapunovStableOn (modelMap P p.1) (Set.Ici 0) p.2) ∧
      (0 < kappa P v w →
        (∀ N ∈ 𝓝 ((1 : ℝ), (0 : Fin n → ℝ)), ∃ p ∈ N, IsPositiveEquilibriumPair P p ∧ 1 < p.1) ∧
        ∃ N ∈ 𝓝 ((1 : ℝ), (0 : Fin n → ℝ)), ∀ p ∈ N, IsPositiveEquilibriumPair P p →
          1 < p.1 ∧ IsLocallyAsymptoticallyStableOn (modelMap P p.1) (Set.Ici 0) p.2)) ∧
    (∀ r : ℝ, 0 ≤ r → r < 1 → IsLyapunovStableOn (modelMap P r) (Set.Ici 0) 0) ∧
    (∀ r : ℝ, 1 < r → ¬ IsLyapunovStableOn (modelMap P r) (Set.Ici 0) 0) ∧
    ∀ (r : ℝ) (F T : (Fin n → ℝ) → Matrix (Fin n) (Fin n) ℝ),
      (∀ x ∈ Set.Ici (0 : Fin n → ℝ),
        r • P x = F x + T x ∧ (∀ i j, 0 ≤ F x i j) ∧ ∀ i j, 0 ≤ T x i j) →
      spectralRadius ℂ ((T 0).map (algebraMap ℝ ℂ)) < 1 →
      (r < 1 ↔ spectralRadius ℂ ((F 0 * (1 - T 0)⁻¹).map (algebraMap ℝ ℂ)) < 1) ∧
      (r = 1 ↔ spectralRadius ℂ ((F 0 * (1 - T 0)⁻¹).map (algebraMap ℝ ℂ)) = 1) ∧
      (1 < r ↔ 1 < spectralRadius ℂ ((F 0 * (1 - T 0)⁻¹).map (algebraMap ℝ ℂ)))

end WantedExt.Biology.MatrixModelBifurcationWanted

end
