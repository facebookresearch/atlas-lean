/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.DirectSum.Module
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.RingTheory.HopfAlgebra.Basic

/-!
# Connected gradings of Hopf algebras

A connected grading on a Hopf algebra `H` over a commutative ring `k` is a decomposition of `H`
as the internal direct sum of `k`-submodules `H_0, H_1, …` indexed by the natural numbers that is
compatible with the unit, the product, the coproduct and the counit, with `H_0` the image of the
unit map.

## Main definitions

* `HopfAlgebra.IsConnectedGrading 𝒜`: the family `𝒜 : ℕ → Submodule k H` is a connected grading
  of `H`.

## Conventions

The grading is a family `𝒜 : ℕ → Submodule k H`, with `𝒜 i` the piece `H_i`; multiplicativity
of the grading is Mathlib's `SetLike.GradedMul 𝒜`. The image of `H_i ⊗_k H_j` in `H ⊗_k H` is the
range of the tensor product of the two inclusions. The repository page's title names the pair: a
connected graded Hopf algebra is `H` together with a connected grading. The tensor product
`H ⊗_k H` carries the ordinary multiplication `(a ⊗ b)(c ⊗ d) = ac ⊗ bd`, without a sign, as on
the page; the definition uses only its module structure.

## References

* [D. Grinberg, *On the square of the antipode in a connected filtered Hopf algebra* (§1,
  pp. 304–305; §2.4, p. 312; proof of (60), p. 328)][grinberg2023antipode] (not read; unverified)
-/

public section

open TensorProduct

namespace HopfAlgebra

/-- **Connected grading of a Hopf algebra.** Let $H$ be a Hopf algebra over a commutative ring $k$
with identity. A connected grading on $H$ is a family $(H_i)_{i \ge 0}$ of $k$-submodules of $H$
indexed by the nonnegative integers such that $H$ is their internal direct sum
$H = \bigoplus_{i \ge 0} H_i$ and the following hold. The unit map $k \to H$ is injective with
image $H_0$, so that it identifies $k$ with $H_0$, and $ab \in H_{i+j}$ for $a \in H_i$ and
$b \in H_j$. For every $n \ge 0$ the coproduct $\Delta$ sends $H_n$ into the sum, over $i + j = n$,
of the images of $H_i \otimes_k H_j$ in $H \otimes_k H$ under the maps induced by the inclusions.
The counit $\varepsilon : H \to k$ vanishes on $H_n$ for $n > 0$.

Source: as defined on the repository page *Connected graded Hopf algebra*
(`unipotence-from-commuting-degree-one-elements/connected-graded-hopf-algebra.md` under
`graph/roadmap/Algebra/associative-algebras/antipode-of-a-hopf-algebra`), which credits
[D. Grinberg, *On the square of the antipode in a connected filtered Hopf algebra* (§1,
pp. 304–305; §2.4, p. 312; proof of (60), p. 328)][grinberg2023antipode] (not read; unverified). -/
@[expose] def IsConnectedGrading {k H : Type*} [CommRing k] [Semiring H] [HopfAlgebra k H]
    (𝒜 : ℕ → Submodule k H) : Prop :=
  DirectSum.IsInternal 𝒜 ∧
    Function.Injective (Algebra.linearMap k H) ∧ LinearMap.range (Algebra.linearMap k H) = 𝒜 0 ∧
    SetLike.GradedMul 𝒜 ∧
    (∀ n, ∀ a ∈ 𝒜 n, Coalgebra.comul (R := k) a ∈
      ⨆ p ∈ Finset.antidiagonal n,
        LinearMap.range (TensorProduct.map (𝒜 p.1).subtype (𝒜 p.2).subtype)) ∧
    ∀ n, 0 < n → ∀ a ∈ 𝒜 n, Coalgebra.counit (R := k) a = 0

end HopfAlgebra
