/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Dynamics.LaplaceTwoCycle
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import MathlibExt.Analysis.ODE.TimeReversal

/-!
# ODE reduction of spatial two-cycles with Laplace dispersal

The target combines the second-order reduction with the passage from connecting orbits to
spatial two-cycles. Its general time-reversal clause is proved separately in
`MathlibExt.Analysis.ODE.equilibrium_and_unstableSet_eq_image`.
-/

public section

namespace WantedExt.Biology.Dynamics.LaplaceTwoCycleWanted

open Domains.Biology.Dynamics.LaplaceTwoCycle Filter Set Topology

/-- **ODE reduction of Laplace-kernel integrodifference two-cycles.** In a real normed space,
let a continuous linear automorphism $R$ with continuous inverse satisfy $Rf(x)=-f(Rx)$ for
an autonomous field $f$. For any zero $p$ of $f$, $Rp$ is a zero and $W^u(Rp)=R(W^s(p))$.
These sets use initial values of solutions on the negative and positive closed half-lines,
respectively, converging to the indicated point at the infinite end.

For the population model, let $σ>0$ and let a twice continuously differentiable real map $F$
exchange $a<b$ with $0<F'(a)F'(b)<1$. Write $Q$ for growth by $F$ followed by convolution
with $(σ/2)e^{-σ|x|}$ on the real line.

* For bounded continuous $N,M$, the equations $N=QM$, $M=QN$ are equivalent to both profiles
  being twice continuously differentiable with $N''=σ^2(N-F(M))$ and $M''=σ^2(M-F(N))$.
* The points $p=(a,0,b,0)$ and $q=(b,0,a,0)$ are equilibria of the first-order system in
  coordinates $(N,u,M,v)$, where $N'=u$, $M'=v$ and $u',v'$ are the two right-hand sides
  above. If a solution on the whole line tends to $p$ at negative infinity and to $q$ at
  positive infinity, then $N,M$ form a spatial two-cycle: they update to each other and
  have respective pairs of limits $(a,b)$ and $(b,a)$ at the two ends.

Source: [K. Church, K. Constantineau and J.-P. Lessard, *Spatially inhomogeneous two-cycles in
an integrodifference equation* (§2, Theorems 2.1, 2.2 and 2.5)
(not read; unverified)][church2026spatial]. -/
theorem_wanted odeReduction :
    (∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (f : E → E) (R : E ≃L[ℝ] E),
      (∀ x, R (f x) = -f (R x)) → ∀ p, f p = 0 →
        f (R p) = 0 ∧
          {z | ∃ γ : ℝ → E, γ 0 = z ∧ IsIntegralCurveOn γ (fun _ => f) (Iic 0) ∧
            Tendsto γ atBot (𝓝 (R p))} =
          R '' {z | ∃ γ : ℝ → E, γ 0 = z ∧ IsIntegralCurveOn γ (fun _ => f) (Ici 0) ∧
            Tendsto γ atTop (𝓝 p)}) ∧
    ∀ (F : ℝ → ℝ) (σ a b : ℝ), ContDiff ℝ 2 F → 0 < σ → a < b → F a = b → F b = a →
      deriv F a * deriv F b ∈ Ioo 0 1 →
      let p := ((a, (0 : ℝ)), (b, (0 : ℝ)))
      let q := ((b, (0 : ℝ)), (a, (0 : ℝ)))
      (∀ N M : ℝ → ℝ, Bornology.IsBounded (range N) → Bornology.IsBounded (range M) →
        Continuous N → Continuous M →
        (IsUpdate F σ M N ∧ IsUpdate F σ N M ↔
          ContDiff ℝ 2 N ∧ ContDiff ℝ 2 M ∧ ∀ x,
            iteratedDeriv 2 N x = σ ^ 2 * (N x - F (M x)) ∧
            iteratedDeriv 2 M x = σ ^ 2 * (M x - F (N x)))) ∧
      field F σ p = 0 ∧ field F σ q = 0 ∧
      ∀ N u M v : ℝ → ℝ,
        let γ := fun t => ((N t, u t), (M t, v t))
        IsIntegralCurve γ (fun _ => field F σ) →
          Tendsto γ atBot (𝓝 p) → Tendsto γ atTop (𝓝 q) → IsSpatialCycle F σ a b N M

end WantedExt.Biology.Dynamics.LaplaceTwoCycleWanted
