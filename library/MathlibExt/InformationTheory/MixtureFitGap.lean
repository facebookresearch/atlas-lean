/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import MathlibExt.InformationTheory.MixtureLikelihoodGap

namespace InformationTheory

open Finset Real Set

/-- **A component score bounds the remaining error in a mixture fit.**
On finite nonempty observation and component spaces, let $p$ be a positive target law and
let each component $K_j$ be a positive law. Given any current mixture $m$ with probability
weights $w$, compute $s_j=\sum_x p(x)K_j(x)/m(x)$. The best KL divergence over all mixing
weights lies between $D(p\Vert m)-\log(\max_j s_j)$ and $D(p\Vert m)$, in nats, and the
current weights average the scores to one. Components may have zero mixing weight. This is a
corollary of `mixture_likelihood_gap`, which proves it under the weaker hypothesis
$0\le p(x)$.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, §5, (5.31)–(5.32), pp. 103–104. The book gives a sandwich estimate for a
mixture-fitting iterate using the logarithm of an essential supremum. The finite
positive-component version in nats for any current mixing weights and the score-averaging
identity are proved here. <https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem mixture_fit_gap {X J : Type*} [Fintype X] [Fintype J] [Nonempty J]
    (p : X → ℝ) (K : J → X → ℝ) (hp : ∀ x, 0 < p x) (pn : ∑ x, p x = 1)
    (hk : ∀ j x, 0 < K j x) (kn : ∀ j, ∑ x, K j x = 1) (w : J → ℝ)
    (hw : ∀ j, 0 ≤ w j) (wn : ∑ j, w j = 1) :
    let m := fun (u : J → ℝ) x => ∑ j, u j * K j x
    let D := fun u => ∑ x, p x * log (p x / m u x)
    let score := fun j => ∑ x, p x * (K j x / m w x)
    let top := univ.sup' univ_nonempty score
    let costs := {v | ∃ u : J → ℝ, (∀ j, 0 ≤ u j) ∧ (∑ j, u j) = 1 ∧ v = D u}
    (∑ x, m w x) = 1 ∧ (∑ j, w j * score j) = 1 ∧
      D w - log top ≤ sInf costs ∧ sInf costs ≤ D w := by
  intro m D score top costs
  have h := mixture_likelihood_gap p K (fun x => (hp x).le) pn hk kn w hw wn
  exact ⟨h.1, h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

end InformationTheory
