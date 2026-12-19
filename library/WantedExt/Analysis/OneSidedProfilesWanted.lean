/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.Calculus.HigherPartials
public import MathlibExt.Analysis.PDE.ScalarConservationLaw

@[expose] public section

namespace WantedExt.Analysis.OneSidedProfilesWanted

open MetaMathlibExt (partialDeriv)
open MathlibExt.Analysis.ScalarConservationLawWanted (spacetimePoint)

/-- **One-sided profiles at a stationary wave interface.** Let $c_1,c_2,k>0$.
A triple of real profiles $F,G,H:\mathbb R\to\mathbb R$ is admissible when the profiles
are $C^2$ and their continuous extensions
$u_+(x,t)=F(t+x/c_1)+G(t-x/c_1)$ and $u_-(x,t)=H(t+x/c_2)$ satisfy
$\partial_t^2u_+=c_1^2\partial_x^2u_+$ for $x>0$ and
$\partial_t^2u_-=c_2^2\partial_x^2u_-$ for $x<0$, for every real time $t$.
At every real time they satisfy $u_+(0,t)=u_-(0,t)$ and
$\partial_xu_+(0,t)=k\partial_xu_-(0,t)$.
The displacement is $u_+$ on $x>0$ and $u_-$ on $x<0$.
The $C^2$ requirement specifies the classical regularity used for these equations
and traces.

Source: Victor Ivrii, _Partial Differential Equations_, University of Toronto
APM346, snapshot of 7 June 2021, §2.6.1, Example 2.6.5, p. 71, representations
(a)–(b) and the two interface equations; compare (2.4.5), p. 54
(https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=81). -/
public def_wanted oneSidedProfiles (c₁ c₂ k : ℝ)
    (_hc₁ : 0 < c₁) (_hc₂ : 0 < c₂) (_hk : 0 < k) (F G H : ℝ → ℝ) :
    { P : Prop //
      let point (x t : ℝ) : Fin 2 → ℝ :=
        (EuclideanSpace.equiv (Fin 2) ℝ)
          (spacetimePoint ((EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ => x)) t)
      let uPlus : (Fin 2 → ℝ) → ℝ := fun z => F (z 0 + z 1 / c₁) + G (z 0 - z 1 / c₁)
      let uMinus : (Fin 2 → ℝ) → ℝ := fun z => H (z 0 + z 1 / c₂)
      P ↔ ContDiff ℝ 2 F ∧ ContDiff ℝ 2 G ∧ ContDiff ℝ 2 H ∧
        Continuous uPlus ∧ Continuous uMinus ∧
        (∀ x t : ℝ, 0 < x →
          partialDeriv (partialDeriv uPlus 0) 0 (point x t) =
            c₁ ^ 2 * partialDeriv (partialDeriv uPlus 1) 1 (point x t)) ∧
        (∀ x t : ℝ, x < 0 →
          partialDeriv (partialDeriv uMinus 0) 0 (point x t) =
            c₂ ^ 2 * partialDeriv (partialDeriv uMinus 1) 1 (point x t)) ∧
        (∀ t : ℝ, uPlus (point 0 t) = uMinus (point 0 t)) ∧
        (∀ t : ℝ, partialDeriv uPlus 1 (point 0 t) =
          k * partialDeriv uMinus 1 (point 0 t)) }

end WantedExt.Analysis.OneSidedProfilesWanted
