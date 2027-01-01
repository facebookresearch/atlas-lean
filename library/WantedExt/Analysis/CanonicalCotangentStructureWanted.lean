/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Geometry.LiouvilleArnold
public import WantedExt.Geometry.DarbouxWanted
public import WantedExt.Geometry.WeinsteinConjecture3DWanted

/-!
# Canonical symplectic structure on a cotangent bundle

The target is the tautological form, its exterior derivative and the Hamilton vector fields
on the dual of the tangent bundle, with their canonical coordinate and flow identities.
-/

public section

namespace MathlibExt.Geometry.CotangentBundle

open scoped Manifold ContDiff
open MathlibExt.Geometry.DarbouxWanted.Geometry.Darboux (IsSymplecticOn)
open MathlibExt.Geometry.LiouvilleArnoldWanted.Geometry.LiouvilleArnold
  (E idxP idxQ poissonBracket)
open MathlibExt.Geometry.WeinsteinConjecture3DWanted.Geometry.WeinsteinConjecture3DProblem
  (OneForm TwoForm SmoothVectorField IsExteriorDerivative)

local notation "V" k:arg => EuclideanSpace ℝ (Fin k)
local notation "Cot" k:arg A:arg =>
  Bundle.TotalSpace (V k →L[ℝ] ℝ) (fun x : A => TangentSpace (𝓡 k) x →L[ℝ] ℝ)
local notation "J" k:arg => ModelWithCorners.prod (𝓡 k) 𝓘(ℝ, V k →L[ℝ] ℝ)
local notation "Observable" k:arg A:arg => C^∞⟮J k, Cot k A; 𝓘(ℝ, ℝ), ℝ⟯

/-- **Canonical symplectic structure and Hamilton vector fields on $T^*X$.** For a smooth
$n$-manifold $X$ without boundary, $n \ge 1$, write $\pi:T^*X\to X$ for the projection.
The construction gives the smooth one-form $\alpha_\rho(v)=\rho(d\pi_\rho v)$, the exact
symplectic form $\omega=d\alpha$ and, for each smooth real function $f$ on $T^*X$, the
smooth field $H_f$ determined uniquely at each point by $\omega(H_f,-)=-df$.

In any smooth chart with base coordinates $x_j$ and covector coefficients $\xi_j$ relative
to $dx_j$, one has $\alpha=\sum_j\xi_j\,dx_j$, $\omega=\sum_j d\xi_j\wedge dx_j$;
the latter is smooth, closed and nondegenerate. The $x_j,\xi_j$ components of $H_f$ are
$\partial_{\xi_j}f,-\partial_{x_j}f$. For smooth real $f,g$ the Poisson bracket
$H_f(g)=\omega(H_f,H_g)$ equals the standard bracket in the order $(p,q)=(\xi,x)$,
namely $\sum_j(\partial_{\xi_j}f\,\partial_{x_j}g-\partial_{x_j}f\,\partial_{\xi_j}g)$.

An integral curve $(x(t),\xi(t))$ of $H_f$ on a time interval $T$ has these coordinate
velocities and conserves $f$ on $T$. Derivatives are taken within $T$, so they are one-sided
at included endpoints. If $f(x,r\xi)=rf(x,\xi)$ for every $r>0$, then $(x(t),r\xi(t))$
is also an integral curve of $H_f$ on the same interval for each $r>0$.

Preservation of $\omega$ concerns the smooth local flow: if $0\in T$ and $\Phi_t$ follows
$H_f$ from the identity on an open set $U$ at time zero, then $\Phi_t^*\omega=\omega$
on $U$ for every $t\in T$.

Source: [Lars Hörmander, *The Analysis of Linear Partial Differential Operators III:
Pseudo-Differential Operators*, Classics in Mathematics, Springer, 2007
(Section 21.1)][hormander2007analysisIII] (not read; unverified).

Source: [Alain Grigis and Johannes Sjöstrand, *Microlocal Analysis for Differential Operators:
An Introduction*, LMS Lecture Note Series 196, Cambridge University Press, 1994
(Chapter 9)][grigisSjostrand1994microlocal] (not read; unverified). -/
public def_wanted canonicalCotangentStructure (n : ℕ) (_hn : 1 ≤ n) (X : Type*)
    [TopologicalSpace X] [ChartedSpace (V n) X] [IsManifold (𝓡 n) ∞ X] :
    { data : OneForm (J n) (M := Cot n X) × TwoForm (J n) (M := Cot n X) ×
        (Observable n X → SmoothVectorField (J n) (M := Cot n X)) //
      let α := data.1
      let dα := data.2.1
      let H := data.2.2
      let dilate (r : ℝ) (ρ : Cot n X) : Cot n X := ⟨ρ.1, r • ρ.2⟩
      (∀ (ρ : Cot n X) v, α ρ v = ρ.2 (mfderiv (J n) (𝓡 n) (fun σ : Cot n X => σ.1) ρ v)) ∧
      IsExteriorDerivative (J n) α dα ∧
      (∀ (f : Observable n X) (ρ : Cot n X) (u : TangentSpace (J n) ρ),
        u = H f ρ ↔ ∀ v, dα ρ u v = -mvfderiv (J n) f ρ v) ∧
      (∀ (f g : Observable n X) (ρ : Cot n X),
        mvfderiv (J n) g ρ (H f ρ) = dα ρ (H f ρ) (H g ρ)) ∧
      (∀ e ∈ IsManifold.maximalAtlas (𝓡 n) ∞ X,
        let base (z : E n) : V n := WithLp.toLp 2 (fun i => z (idxQ i))
        let U := base ⁻¹' e.target
        -- Inverse canonical chart, with momentum in the first block.
        let s (z : E n) : Cot n X :=
          ⟨e.symm (base z), ∑ i : Fin n, z (idxP i) •
            (EuclideanSpace.proj i).comp (mvfderiv (𝓡 n) e (e.symm (base z)))⟩
        let ds := mfderiv (𝓡 (2 * n)) (J n) s
        let x (i : Fin n) (ρ : Cot n X) := e ρ.1 i
        let ξ (i : Fin n) (ρ : Cot n X) : ℝ :=
          ρ.2 (mfderiv (𝓡 n) (𝓡 n) e.symm (e ρ.1) (EuclideanSpace.single i (1 : ℝ)))
        (∃ Ω : E n → E n [⋀^Fin 2]→L[ℝ] ℝ, IsSymplecticOn Ω U ∧
          ∀ z ∈ U, ∀ v w : E n,
            Ω z ![v, w] = dα (s z) (ds z v) (ds z w) ∧
            Ω z ![v, w] = ∑ i : Fin n, (v (idxP i) * w (idxQ i) - v (idxQ i) * w (idxP i))) ∧
        ∀ z ∈ U,
          (∀ v : E n, α (s z) (ds z v) = ∑ i : Fin n, z (idxP i) * v (idxQ i)) ∧
          ∀ f : Observable n X,
            let D (j : Fin (2 * n)) := fderiv ℝ (f ∘ s) z (EuclideanSpace.single j (1 : ℝ))
            (∀ g : Observable n X,
              mvfderiv (J n) g (s z) (H f (s z)) = poissonBracket (f ∘ s) (g ∘ s) z) ∧
            ∀ i : Fin n,
              mvfderiv (J n) (x i) (s z) (H f (s z)) = D (idxP i) ∧
              mvfderiv (J n) (ξ i) (s z) (H f (s z)) = -D (idxQ i) ∧
              ∀ (γ : ℝ → Cot n X) (T : Set ℝ), Set.OrdConnected T →
                IsMIntegralCurveOn γ (H f) T → ∀ t ∈ T, γ t = s z →
                  HasDerivWithinAt (x i ∘ γ) (D (idxP i)) T t ∧
                  HasDerivWithinAt (ξ i ∘ γ) (-D (idxQ i)) T t) ∧
      ∀ (f : Observable n X) (T : Set ℝ), Set.OrdConnected T →
        (∀ γ : ℝ → Cot n X, IsMIntegralCurveOn γ (H f) T →
          (∀ a ∈ T, ∀ b ∈ T, f (γ a) = f (γ b)) ∧
          ((∀ r : ℝ, 0 < r → ∀ ρ, f (dilate r ρ) = r * f ρ) →
            ∀ r : ℝ, 0 < r → IsMIntegralCurveOn (dilate r ∘ γ) (H f) T)) ∧
        (0 ∈ T → ∀ (U : Set (Cot n X)), IsOpen U → ∀ Φ : ℝ → Cot n X → Cot n X,
          (∀ ρ ∈ U, Φ 0 ρ = ρ ∧ IsMIntegralCurveOn (fun t => Φ t ρ) (H f) T) →
          ContMDiffOn (𝓘(ℝ, ℝ).prod (J n)) (J n) ∞ (Function.uncurry Φ) (T ×ˢ U) →
          ∀ t ∈ T, ∀ ρ ∈ U, ∀ v w,
            dα (Φ t ρ) (mfderiv (J n) (J n) (Φ t) ρ v) (mfderiv (J n) (J n) (Φ t) ρ w) =
              dα ρ v w) }

end MathlibExt.Geometry.CotangentBundle
