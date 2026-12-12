/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace WantedExt.Economics.ShallowLakeWanted

/-- **Drift, paths and welfare in a shallow lake specification.**
For $n$ communities, total loading is $A=\sum_i a_i$. At nonnegative stock and loading,
normalized drift is $D(b,x,A)=A-bx+x^2/(1+x^2)$ for $b>0$, and dimensional drift is
$F(s,r,m,P,L)=L-sP+rP^2/(P^2+m^2)$ for $s,r,m>0$. If $P'(t)=F(s,r,m,P(t),L(t))$,
then $y(\tau)=P(m\tau/r)/m$ satisfies
$y'(rt/m)=F(s,r,m,P(t),L(t))/r=D(sm/r,P(t)/m,L(t)/r)$.
Time and derivatives are on $[0,\infty)$, with a right derivative at zero.

For $b>0$, a dynamic path starts at $x(0)=x_0\ge0$, has nonnegative stock and individual
loadings, and satisfies $x'(t)=D(b,x(t),A(t))$ at every $t\ge0$. A static state has
nonnegative stock and individual loadings and satisfies $D(b,x,A)=0$. Neither predicate
holds for $b\le0$.

For $c>0$, $x\ge0$ and $a_i>0$, community $i$'s welfare flow is $\log a_i-cx^2$.
Its discounted welfare is defined for $c,\rho>0$, nonnegative stock and loadings and
strictly positive own loading throughout $[0,\infty)$, when the discounted flow is
Lebesgue-integrable there. Its value is
$W_i=\int_0^\infty e^{-\rho t}(\log a_i(t)-cx(t)^2)\,dt$. -/
structure ShallowLakeModel (n : ℕ) where
  drift : ℝ → ℝ → ℝ → ℝ
  physicalDrift : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ
  totalLoading : (Fin n → ℝ) → ℝ
  welfareFlow : ℝ → ℝ → ℝ → ℝ
  IsDynamicPath : ℝ → ℝ → (Fin n → ℝ → ℝ) → (ℝ → ℝ) → Prop
  IsStaticState : ℝ → (Fin n → ℝ) → ℝ → Prop
  HasWelfare : ℝ → ℝ → (Fin n → ℝ → ℝ) → (ℝ → ℝ) → Fin n → ℝ → Prop
  drift_eq : ∀ (b x a : ℝ), 0 < b → 0 ≤ x → 0 ≤ a →
    drift b x a = a - b * x + x ^ 2 / (x ^ 2 + 1)
  physicalDrift_eq : ∀ (s r m P L : ℝ), 0 < s → 0 < r → 0 < m →
    0 ≤ P → 0 ≤ L →
    physicalDrift s r m P L = L - s * P + r * P ^ 2 / (P ^ 2 + m ^ 2)
  totalLoading_eq : ∀ (a : Fin n → ℝ), totalLoading a = ∑ i, a i
  welfareFlow_eq : ∀ (c x a : ℝ), 0 < c → 0 ≤ x → 0 < a →
    welfareFlow c x a = Real.log a - c * x ^ 2
  dynamicPath_iff : ∀ (b x₀ : ℝ) (a : Fin n → ℝ → ℝ) (x : ℝ → ℝ),
    IsDynamicPath b x₀ a x ↔
      0 < b ∧ 0 ≤ x₀ ∧ x 0 = x₀ ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ x t) ∧
      (∀ (i : Fin n) (t : ℝ), 0 ≤ t → 0 ≤ a i t) ∧
      ∀ t : ℝ, 0 ≤ t →
        HasDerivWithinAt x (drift b (x t) (totalLoading (fun i => a i t)))
          (Set.Ici 0) t
  staticState_iff : ∀ (b : ℝ) (a : Fin n → ℝ) (x : ℝ),
    IsStaticState b a x ↔
      0 < b ∧ 0 ≤ x ∧ (∀ i : Fin n, 0 ≤ a i) ∧
      drift b x (totalLoading a) = 0
  welfare_iff : ∀ (c ρ : ℝ) (a : Fin n → ℝ → ℝ) (x : ℝ → ℝ)
      (i : Fin n) (W : ℝ),
    HasWelfare c ρ a x i W ↔
      0 < c ∧ 0 < ρ ∧
      (∀ t : ℝ, 0 ≤ t → 0 ≤ x t) ∧
      (∀ (j : Fin n) (t : ℝ), 0 ≤ t → 0 ≤ a j t) ∧
      (∀ t : ℝ, 0 ≤ t → 0 < a i t) ∧
      IntegrableOn (fun t => Real.exp (-ρ * t) * welfareFlow c (x t) (a i t))
        (Set.Ici 0) ∧
      W = ∫ t in Set.Ici (0 : ℝ), Real.exp (-ρ * t) * welfareFlow c (x t) (a i t)
  rescaling : ∀ (s r m t : ℝ) (P L : ℝ → ℝ),
    0 < s → 0 < r → 0 < m → 0 ≤ t → 0 ≤ P t → 0 ≤ L t →
    HasDerivWithinAt P (physicalDrift s r m (P t) (L t)) (Set.Ici 0) t →
    HasDerivWithinAt (fun τ => P (m * τ / r) / m)
        (physicalDrift s r m (P t) (L t) / r) (Set.Ici 0) (r * t / m) ∧
      physicalDrift s r m (P t) (L t) / r =
        drift (s * m / r) (P t / m) (L t / r)

/-- **The shallow lake model of Mäler, Xepapadeas and de Zeeuw.** Supply its normalized
phosphorus drift, dimensional drift and change of units, the sum of community loadings,
logarithmic welfare flow, static steady-state condition, and discounted dynamic welfare.
The coefficient `b > 0` combines phosphorus loss and internal recycling; the logarithmic
benefit values the waste sink and the quadratic cost represents lost ecological services.

Communities are indexed by `Fin n`, with `n ≥ 1`. Trajectories are considered on `[0, ∞)`;
`HasDerivWithinAt` gives the right derivative at zero. The physical scales `s`, `r`, and `m`
are positive, and the rescaled trajectory is `τ ↦ P (m * τ / r) / m`.
Loadings may be zero in the state equations. Real-valued welfare is specified only for
strictly positive own loading and a Lebesgue-integrable discounted flow on `[0, ∞)`.
These domain conditions avoid assigning a finite logarithmic benefit at zero or a value
to a divergent integral. No trajectory existence or optimization result is asserted.

Source: K.-G. Mäler, A. Xepapadeas and A. de Zeeuw, "The economics of shallow lakes",
Environmental and Resource Economics 26(4):603–624 (2003), Section 2, equations (1)–(2);
Section 3, the welfare function and problems (3) and (5); Section 4, equation (7).
https://doi.org/10.1023/B:EARE.0000007351.99227.42
-/
public def_wanted shallowLakeModel (n : ℕ) (_hn : 1 ≤ n) : ShallowLakeModel n

end WantedExt.Economics.ShallowLakeWanted
