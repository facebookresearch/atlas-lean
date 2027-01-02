/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.PDE.CylinderSobolev

/-!
# The Sobolev unit ball on the cube

For integers $n$ and $d$, `sobolevUnitBall n d` is the closed unit ball $F_{n,d}$ of the Sobolev
space $W^{n,\infty}(Q)$ on the cube $Q = [0, 1]^d$: the real functions on $\mathbb R^d$ that are
essentially bounded on the interior of $Q$ together with all weak derivatives of order at most
$n$ there, each of these derivatives $D^\alpha f$, $|\alpha| \le n$ (including $D^0 f = f$), having
essential supremum at most $1$ on the interior of $Q$ for Lebesgue measure
(`mem_sobolevUnitBall`).

## Implementation notes

The definition uses the repository's weak derivatives (`IsWeakDerivOn`), their norms
(`weakDerivNorm`), the Sobolev class (`MemSobolevOn`) and the multi-indices of order at most $n$
(`multiIndices`), on the open set $\operatorname{int} Q$ of the Euclidean space
`EuclideanSpace ℝ (Fin d)`. `weakDerivNorm U ⊤ α f` is the infimum of the essential suprema of
the weak derivatives of order $\alpha$ of $f$ on $U$, so the bound $\le 1$ for every $\alpha$ is
the bound on the norm $\max_{|\alpha| \le n} \operatorname{ess\,sup} |D^\alpha f|$.

Membership depends only on the values of $f$ almost everywhere on $\operatorname{int} Q$, so the
set contains every representative of an element of $F_{n,d}$. The ATLAS page takes pointwise
values from a representative in $C^{n-1}(Q)$ whose $(n-1)$-th order derivatives are Lipschitz;
the source describes $W^{n,\infty}([0, 1]^d)$ equivalently through such functions. The existence
of that representative, for $n \ge 1$, is the wanted theorem
`Cslib.MachineLearning.SobolevUnitBall.exists_lipschitz_representative`. The source takes $d$ and
$n$ positive; the definition makes sense for all $d$ and $n$, so it does not assume this.

## References

Source: D. Yarotsky, "Error bounds for approximations with deep ReLU networks", Neural Networks 94
(2017), 103–114 (not read; unverified); read in arXiv:1610.01145v3, whose numbering and pages are
used: Section 3.2, the space $W^{n,\infty}([0, 1]^d)$, its norm and its unit ball $F_{n,d}$ before
Theorem 1, p. 9.
-/

public section

set_option autoImplicit false

namespace Cslib.MachineLearning

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.PDE.CylinderSobolev

/-- **Sobolev unit ball on the cube.** For integers $n$ and $d$, let
$Q = [0, 1]^d = \{x \in \mathbb R^d : 0 \le x_i \le 1 \text{ for every } i\}$ in the Euclidean
space `EuclideanSpace ℝ (Fin d)`. The set $F_{n,d}$ consists of the functions
$f : \mathbb R^d \to \mathbb R$ in the Sobolev class $W^{n,\infty}$ on the interior of $Q$
(`MemSobolevOn`: $f$ and its weak derivatives of order at most $n$ there are essentially
bounded) such that, for every multi-index $\alpha$ of order $|\alpha| \le n$ (`multiIndices`), the
weak derivative $D^\alpha f$ on the interior of $Q$ has essential supremum at most $1$ for Lebesgue
measure (`weakDerivNorm` with $p = \infty$), where $D^0 f = f$.

Source: D. Yarotsky, "Error bounds for approximations with deep ReLU networks", Neural Networks 94
(2017), 103–114 (not read; unverified); read in arXiv:1610.01145v3, whose numbering and pages are
used: Section 3.2, the space $W^{n,\infty}([0, 1]^d)$, its norm and its unit ball $F_{n,d}$,
p. 9. -/
def sobolevUnitBall (n d : ℕ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | MemSobolevOn n ⊤ (interior {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc 0 1}) f ∧
    ∀ α ∈ multiIndices d n,
      weakDerivNorm (interior {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc 0 1}) ⊤ α f ≤ 1}

/-- **Membership in the Sobolev unit ball on the cube.** A function $f : \mathbb R^d \to \mathbb R$
lies in $F_{n,d}$ (`sobolevUnitBall n d`) exactly when it is in the Sobolev class $W^{n,\infty}$ on
the interior of $Q = [0, 1]^d$ (`MemSobolevOn`) and, for every multi-index $\alpha$ of order at
most $n$ (`multiIndices`), its weak derivative $D^\alpha f$ on the interior of $Q$ has essential
supremum at most $1$ (`weakDerivNorm` with $p = \infty$).

Source: D. Yarotsky, "Error bounds for approximations with deep ReLU networks", Neural Networks 94
(2017) (not read; unverified); read in arXiv:1610.01145v3, whose numbering and pages are used:
Section 3.2, p. 9. -/
theorem mem_sobolevUnitBall {n d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ sobolevUnitBall n d ↔
      MemSobolevOn n ⊤ (interior {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc 0 1}) f ∧
        ∀ α ∈ multiIndices d n,
          weakDerivNorm (interior {x : EuclideanSpace ℝ (Fin d) | ∀ i, x i ∈ Set.Icc 0 1}) ⊤ α f ≤
            1 :=
  Iff.rfl

end Cslib.MachineLearning
