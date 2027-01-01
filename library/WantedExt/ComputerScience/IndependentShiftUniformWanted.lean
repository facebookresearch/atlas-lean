/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.UniformOn

/-!
# An independent shift of a uniform group element

`Cslib.Crypto.PublicKey.Assumptions.hasLaw_add_uniformOn_and_indepFun` states that, on a finite
probability space in which every subset is an event, shifting a uniform element of a finite
abelian group by a function of an independent random variable with values in a nonempty finite
set gives a uniform element that is independent of that variable.
-/

@[expose] public section

namespace Cslib.Crypto.PublicKey.Assumptions

open MeasureTheory ProbabilityTheory

/-- **An independent shift of a uniform group element.** Let $G$ be a finite abelian group
written additively and $S$ a nonempty finite set. On a finite probability space $(\Omega, P)$ in
which every subset of $\Omega$ is an event, let $X$ and $Z$ be independent random variables with
values in $G$ and $S$, respectively, and suppose that $X$ is uniform on $G$. Then for every
function $u : S \to G$, the sum $X + u(Z)$ is uniform on $G$ and independent of $Z$.

Source: V. Shoup, *A Computational Introduction to Number Theory and Algebra*, second edition,
Cambridge University Press, §8.3, Theorem 8.13 (not read; unverified). -/
public theorem_wanted hasLaw_add_uniformOn_and_indepFun {Ω G S : Type*} [Finite Ω]
    [MeasurableSpace Ω] [DiscreteMeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    [AddCommGroup G] [Finite G] [MeasurableSpace G] [MeasurableSingletonClass G]
    [Finite S] [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S]
    {X : Ω → G} {Z : Ω → S} (hX : HasLaw X (uniformOn Set.univ) P) (hXZ : IndepFun X Z P)
    (u : S → G) :
    HasLaw (fun ω => X ω + u (Z ω)) (uniformOn Set.univ) P ∧
      IndepFun (fun ω => X ω + u (Z ω)) Z P

end Cslib.Crypto.PublicKey.Assumptions
