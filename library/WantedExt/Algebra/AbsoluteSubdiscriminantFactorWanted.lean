/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Real.Sqrt
public import MathlibExt.Analysis.Meromorphic.RiemannSphere

public section

namespace WantedExt.Algebra.AbsoluteSubdiscriminantFactorWanted

open scoped BigOperators NNReal

/-- **Absolute subdiscriminant factor.** Let $P\in\mathbb C[X]$ have degree $d\ge 1$
and leading coefficient $a_d$. For any listing $v_1,\ldots,v_r$ of its distinct roots,
let $m_j$ be the multiplicity of $v_j$, so that $d=\sum_{j=1}^{r}m_j$. The nonnegative
square root of the absolute value of the subdiscriminant of index $d-r$ is defined by
$$
|\operatorname{sDisc}_{d-r}(P)|^{1/2}
= |a_d|^{r-1}\left(\prod_{j=1}^{r}m_j\right)^{1/2}
  \prod_{1\le i<j\le r}|v_i-v_j|.
$$
For $r=1$ the product over pairs is empty and equals $1$.

Source: P. Escorcielo and D. Perrucci, *On the Davenport–Mahler bound*,
arXiv:1606.06572v1, equation (1), p. 4. -/
def_wanted absoluteSubdiscriminantFactor (P : Polynomial ℂ) (_hdeg : 1 ≤ P.natDegree) :
    { A : ℝ≥0 // ∀ (r : ℕ) (v : Fin r → ℂ),
      Function.Injective v →
      (∀ z : ℂ, P.IsRoot z ↔ ∃ j : Fin r, v j = z) →
      (A : ℝ) = ‖P.leadingCoeff‖ ^ (r - 1) *
        Real.sqrt (∏ j : Fin r, (P.rootMultiplicity (v j) : ℝ)) *
        (∏ j : Fin r, ∏ i ∈ Finset.univ.filter (fun i : Fin r ↦ i < j), ‖v i - v j‖) }

end WantedExt.Algebra.AbsoluteSubdiscriminantFactorWanted
