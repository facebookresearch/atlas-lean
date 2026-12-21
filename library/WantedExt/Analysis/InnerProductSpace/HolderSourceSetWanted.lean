/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.InnerProductSpace.HolderSourceSet

/-!
# Range equivalence for Hölder source sets of order one half

For a bounded linear operator `T` between complex Hilbert spaces, the range of `(T† ∘L T) ^ (1 / 2)`
is the range of `T†`, and the Hölder source set of order `1 / 2` and radius `E` is the image under
`T†` of the closed ball of radius `E`.

## References

* H. W. Engl, M. Hanke and A. Neubauer, *Regularization of Inverse Problems*, Kluwer Academic
  Publishers, 1996, Sections 2.3 (pp. 42–48) and 3.2 (pp. 55–62) (not read; unverified),
  <https://doi.org/10.1007/978-94-009-1740-8>.
-/

@[expose] public section

namespace ContinuousLinearMap

open scoped InnerProduct

variable {H₁ H₂ : Type*} [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
  [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]

/-- **Range equivalence at $\nu = 1/2$.** Let $T : H_1 \to H_2$ be a bounded linear operator
between complex Hilbert spaces, with adjoint $T^*$. The range of $(T^* T)^{1/2}$ is the range of
$T^*$:

$$\operatorname{range}\bigl((T^* T)^{1/2}\bigr) = \operatorname{range}(T^*).$$

Here $(T^* T)^{1/2}$ is the operator that the continuous functional calculus of the positive
operator $T^* T$ assigns to $t \mapsto t^{1/2}$ on $[0, \infty)$, the positive square root of
$T^* T$.

Source: H. W. Engl, M. Hanke and A. Neubauer,
[*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Kluwer
Academic Publishers, 1996, Sections 2.3 (pp. 42–48) and 3.2 (pp. 55–62) (not read; unverified). -/
public theorem_wanted range_adjoint_comp_self_rpow_one_half_eq_range_adjoint (T : H₁ →L[ℂ] H₂) :
    ((T† ∘L T) ^ (1 / 2 : ℝ)).range = (T†).range

/-- **Hölder source sets of order $1/2$.** Let $T : H_1 \to H_2$ be a bounded linear operator
between complex Hilbert spaces, with adjoint $T^*$, and let $E$ be a real number. The Hölder source
set of order $1/2$ and radius $E$ is the image under $T^*$ of the closed ball of radius $E$ of
$H_2$:

$$\{ (T^* T)^{1/2} w : w \in (\ker T)^\perp,\ \|w\| \le E \}
= \{ T^* v : v \in H_2,\ \|v\| \le E \}.$$

Here $(T^* T)^{1/2}$ is the operator that the continuous functional calculus of the positive
operator $T^* T$ assigns to $t \mapsto t^{1/2}$ on $[0, \infty)$. For $E < 0$ both sides are
empty, and for $E = 0$ both are $\{0\}$.

Source: H. W. Engl, M. Hanke and A. Neubauer,
[*Regularization of Inverse Problems*](https://doi.org/10.1007/978-94-009-1740-8), Kluwer
Academic Publishers, 1996, Sections 2.3 (pp. 42–48) and 3.2 (pp. 55–62) (not read; unverified). -/
public theorem_wanted holderSourceSet_one_half (T : H₁ →L[ℂ] H₂) (E : ℝ) :
    T.holderSourceSet (1 / 2) E = T† '' Metric.closedBall 0 E

end ContinuousLinearMap
