/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.SymplecticGroup
public import Mathlib.LinearAlgebra.UnitaryGroup
public import MathlibExt.LinearAlgebra.CompatibleAlmostComplexStructure

/-!
# Spaces of compatible complex structures and the polar construction

For a finite-dimensional real vector space $V$ with a bilinear form $\omega$, this module defines
the spaces $\mathcal J(V, \omega)$ and $\mathcal J_\tau(V, \omega)$ of $\omega$-compatible and
$\omega$-tame almost complex structures, as subsets of $\mathrm{End}(V)$ with its operator-norm
topology (as in `AlmostComplexStructure.isCompatible_inner_hermitian_isOpen_isTame`), the cone
$\operatorname{Inner}(V)$ of inner products on $V$, the polar construction $g \mapsto J_g$, the
bilinear form $g_J$ of an endomorphism $J$, and the unitary part
$\operatorname{Sp}(2n, \mathbb R) \cap O(2n)$ of the symplectic group.

## Main definitions

* `AlmostComplexStructure.compatibleSet ω`, `AlmostComplexStructure.tameSet ω`: the spaces
  $\mathcal J(V, \omega)$ and $\mathcal J_\tau(V, \omega)$.
* `AlmostComplexStructure.innerProductCone V`: the cone $\operatorname{Inner}(V)$.
* `AlmostComplexStructure.skewOperator ω g`, `AlmostComplexStructure.polarFactor ω g`,
  `AlmostComplexStructure.polarStructure ω g`: the operators $A$, $P = (-A^2)^{1/2}$ and
  $J_g = P^{-1} A$ of the polar construction.
* `AlmostComplexStructure.compatibleMetric ω J`: the bilinear form $g_J(u, v) = \omega(u, Jv)$.
* `Matrix.symplecticUnitary n`: the symplectic matrices that are orthogonal.
-/

@[expose] public section

namespace AlmostComplexStructure

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The space of compatible complex structures.** Let $(V, \omega)$ be a finite-dimensional real
symplectic vector space: $\omega$ is a nondegenerate alternating bilinear form on $V$, and $V$ has
dimension $2n$ with $n \ge 1$. The space $\mathcal J(V, \omega)$ of $\omega$-compatible complex
structures on $V$ (`AlmostComplexStructure.IsCompatible`) consists of the real-linear maps
$J : V \to V$ with $J^2 = -\mathrm{id}_V$ that are $\omega$-tame, $\omega(v, Jv) > 0$ for every
nonzero $v \in V$, and preserve $\omega$, $\omega(Ju, Jv) = \omega(u, v)$ for all $u, v \in V$. It
carries the subspace topology from $\operatorname{End}_{\mathbb R}(V)$, which here is the
operator-norm topology for a norm on $V$; in finite dimension every norm on $V$ gives the same
topology. The definition takes the setting, that $\omega$ is alternating and nondegenerate and
that $V$ has dimension $2n$ with $n \ge 1$, as hypotheses, which it does not use.

Source: as defined on the repository page
`graph/roadmap/Geometry/differential-geometry/differentiable-manifolds/`
`symplectic-and-contact-geometry/symplectic-and-contact-topology/`
`linear-and-local-symplectic-geometry/compatible-almost-complex-structure.md`, which credits
[D. McDuff and D. Salamon, *Introduction to Symplectic Topology* (§2.5 (Compatible almost complex
structures, pp. 62–66))][mcduff2017introduction] (not read; unverified) and [A. Cannas da Silva,
*Lectures on Symplectic Geometry* (§12.3 and §13.2 (Compatible triples on a symplectic vector
space))][cannasDaSilva2001lectures] (not read; unverified). -/
noncomputable def compatibleSet (ω : LinearMap.BilinForm ℝ V) (_hω : ω.IsAlt ∧ ω.Nondegenerate)
    (_hV : ∃ m, 1 ≤ m ∧ Module.finrank ℝ V = 2 * m) : Set (V →L[ℝ] V) :=
  {T | ∃ J : AlmostComplexStructure V, J.IsCompatible ω ∧
    LinearMap.toContinuousLinearMap J.toLinearMap = T}

/-- **The space of tame complex structures.** Let $(V, \omega)$ be a finite-dimensional real
symplectic vector space: $\omega$ is a nondegenerate alternating bilinear form on $V$, and $V$ has
dimension $2n$ with $n \ge 1$. The space $\mathcal J_\tau(V, \omega)$ of $\omega$-tame complex
structures on $V$ (`AlmostComplexStructure.IsTame`) consists of the real-linear maps
$J : V \to V$ with $J^2 = -\mathrm{id}_V$ and $\omega(v, Jv) > 0$ for every nonzero $v \in V$. It
carries the subspace topology from $\operatorname{End}_{\mathbb R}(V)$, which here is the
operator-norm topology for a norm on $V$. The definition takes the setting, that $\omega$ is
alternating and nondegenerate and that $V$ has dimension $2n$ with $n \ge 1$, as hypotheses,
which it does not use.

Source: as defined on the repository page
`graph/roadmap/Geometry/differential-geometry/differentiable-manifolds/`
`symplectic-and-contact-geometry/symplectic-and-contact-topology/`
`linear-and-local-symplectic-geometry/compatible-almost-complex-structure.md`, which credits
[D. McDuff and D. Salamon, *Introduction to Symplectic Topology* (§2.5 (Compatible almost complex
structures, pp. 62–66))][mcduff2017introduction] (not read; unverified) and [A. Cannas da Silva,
*Lectures on Symplectic Geometry* (§12.3 and §13.2 (Compatible triples on a symplectic vector
space))][cannasDaSilva2001lectures] (not read; unverified). -/
noncomputable def tameSet (ω : LinearMap.BilinForm ℝ V) (_hω : ω.IsAlt ∧ ω.Nondegenerate)
    (_hV : ∃ m, 1 ≤ m ∧ Module.finrank ℝ V = 2 * m) : Set (V →L[ℝ] V) :=
  {T | ∃ J : AlmostComplexStructure V, J.IsTame ω ∧
    LinearMap.toContinuousLinearMap J.toLinearMap = T}

variable (V) in
/-- **The cone of inner products.** For a real normed space $V$ of dimension $2n$ with $n \ge 1$,
the set $\operatorname{Inner}(V)$ of inner products on $V$: the continuous bilinear forms $g$ on
$V$ that are symmetric, $g(u, v) = g(v, u)$, and positive definite, $g(v, v) > 0$ for every
nonzero $v$. Giving $\operatorname{Inner}(V)$ the operator-norm topology of the space of continuous
bilinear forms on $V$ is introduced here. The definition takes the dimension of $V$ as a
hypothesis, which it does not use.

Source: as defined on the repository page
`graph/roadmap/Geometry/differential-geometry/differentiable-manifolds/`
`symplectic-and-contact-geometry/symplectic-and-contact-topology/`
`linear-and-local-symplectic-geometry/contractibility-of-compatible-almost-complex-structures.md`,
which credits [D. McDuff and D. Salamon, *Introduction to Symplectic Topology* (§2.2 and
§2.5)][mcduff2017introduction] (not read; unverified) and [A. Cannas da Silva, *Lectures on
Symplectic Geometry* (Proposition 12.3 and §12.3)][cannasDaSilva2001lectures] (not read;
unverified). -/
def innerProductCone (_hV : ∃ m, 1 ≤ m ∧ Module.finrank ℝ V = 2 * m) :
    Set (V →L[ℝ] V →L[ℝ] ℝ) :=
  {g | (∀ u v, g u v = g v u) ∧ ∀ v, v ≠ 0 → 0 < g v v}

/-- **The operator of $\omega$ with respect to an inner product.** Let $(V, \omega)$ be a real
symplectic vector space of dimension $2n$ with $n \ge 1$, and let $g$ be an inner product on $V$
(`AlmostComplexStructure.innerProductCone`). This is the operator $A : V \to V$ with
$\omega(u, v) = g(Au, v)$ for all $u, v \in V$. Its selection by Hilbert's choice operator is
introduced here. The definition takes the setting, that $\omega$ is alternating and nondegenerate,
that $V$ has dimension $2n$ with $n \ge 1$ and that $g$ is an inner product, as hypotheses, which
it does not use.

Source: as defined on the repository page
`graph/roadmap/Geometry/differential-geometry/differentiable-manifolds/`
`symplectic-and-contact-geometry/symplectic-and-contact-topology/`
`linear-and-local-symplectic-geometry/contractibility-of-compatible-almost-complex-structures.md`,
which credits [D. McDuff and D. Salamon, *Introduction to Symplectic Topology* (§2.2 and
§2.5)][mcduff2017introduction] (not read; unverified) and [A. Cannas da Silva, *Lectures on
Symplectic Geometry* (Proposition 12.3 and §12.3)][cannasDaSilva2001lectures] (not read;
unverified). -/
noncomputable def skewOperator (ω : LinearMap.BilinForm ℝ V) (_hω : ω.IsAlt ∧ ω.Nondegenerate)
    (_hV : ∃ m, 1 ≤ m ∧ Module.finrank ℝ V = 2 * m) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (_hg : g ∈ innerProductCone V _hV) : V →L[ℝ] V :=
  Classical.epsilon fun A : V →L[ℝ] V => ∀ u v, ω u v = g (A u) v

/-- **The polar factor.** Let $(V, \omega)$ be a real symplectic vector space of dimension $2n$
with $n \ge 1$, let $g$ be an inner product on $V$, and let $A$ be the operator with
$\omega(u, v) = g(Au, v)$ (`AlmostComplexStructure.skewOperator`). This is an operator $P$ that is
$g$-symmetric, $g(Pu, v) = g(u, Pv)$, positive definite, $g(Pv, v) > 0$ for every nonzero $v$, and
a square root of $-A^2$: the positive square root $P = (-A^2)^{1/2}$. Its selection by Hilbert's
choice operator is introduced here. The hypotheses of the setting serve only to form $A$; the
value does not depend on them.

Source: as defined on the repository page
`graph/roadmap/Geometry/differential-geometry/differentiable-manifolds/`
`symplectic-and-contact-geometry/symplectic-and-contact-topology/`
`linear-and-local-symplectic-geometry/contractibility-of-compatible-almost-complex-structures.md`,
which credits [D. McDuff and D. Salamon, *Introduction to Symplectic Topology* (§2.2 and
§2.5)][mcduff2017introduction] (not read; unverified) and [A. Cannas da Silva, *Lectures on
Symplectic Geometry* (Proposition 12.3 and §12.3)][cannasDaSilva2001lectures] (not read;
unverified). -/
noncomputable def polarFactor (ω : LinearMap.BilinForm ℝ V) (hω : ω.IsAlt ∧ ω.Nondegenerate)
    (hV : ∃ m, 1 ≤ m ∧ Module.finrank ℝ V = 2 * m) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hg : g ∈ innerProductCone V hV) : V →L[ℝ] V :=
  Classical.epsilon fun P : V →L[ℝ] V =>
    (∀ u v, g (P u) v = g u (P v)) ∧ (∀ v, v ≠ 0 → 0 < g (P v) v) ∧
      P * P = -(skewOperator ω hω hV g hg * skewOperator ω hω hV g hg)

/-- **The polar complex structure of an inner product.** Let $(V, \omega)$ be a real symplectic
vector space of dimension $2n$ with $n \ge 1$, and let $g$ be an inner product on $V$. This is the
operator $J_g = P^{-1} A$, where $A$ is the operator with $\omega(u, v) = g(Au, v)$
(`AlmostComplexStructure.skewOperator`) and $P = (-A^2)^{1/2}$ is its polar factor
(`AlmostComplexStructure.polarFactor`). Taking $P^{-1}$ to be $0$ when $P$ is not invertible is
introduced here. The hypotheses of the setting serve only to form $A$ and $P$; the value does not
depend on them.

Source: as defined on the repository page
`graph/roadmap/Geometry/differential-geometry/differentiable-manifolds/`
`symplectic-and-contact-geometry/symplectic-and-contact-topology/`
`linear-and-local-symplectic-geometry/contractibility-of-compatible-almost-complex-structures.md`,
which credits [D. McDuff and D. Salamon, *Introduction to Symplectic Topology* (§2.2 and
§2.5)][mcduff2017introduction] (not read; unverified) and [A. Cannas da Silva, *Lectures on
Symplectic Geometry* (Proposition 12.3 and §12.3)][cannasDaSilva2001lectures] (not read;
unverified). -/
noncomputable def polarStructure (ω : LinearMap.BilinForm ℝ V) (hω : ω.IsAlt ∧ ω.Nondegenerate)
    (hV : ∃ m, 1 ≤ m ∧ Module.finrank ℝ V = 2 * m) (g : V →L[ℝ] V →L[ℝ] ℝ)
    (hg : g ∈ innerProductCone V hV) : V →L[ℝ] V :=
  Ring.inverse (polarFactor ω hω hV g hg) * skewOperator ω hω hV g hg

/-- **The bilinear form of a compatible complex structure.** Let $(V, \omega)$ be a
finite-dimensional real symplectic vector space of dimension $2n$ with $n \ge 1$, and let $J$ be
an $\omega$-compatible complex structure on $V$ (`AlmostComplexStructure.compatibleSet`). This is
the bilinear form $g_J(u, v) = \omega(u, Jv)$ on $V$. The definition takes the hypothesis that $J$
is $\omega$-compatible, which it does not use.

Source: as defined on the repository page
`graph/roadmap/Geometry/differential-geometry/differentiable-manifolds/`
`symplectic-and-contact-geometry/symplectic-and-contact-topology/`
`linear-and-local-symplectic-geometry/compatible-almost-complex-structure.md`, which credits
[D. McDuff and D. Salamon, *Introduction to Symplectic Topology* (§2.5 (Compatible almost complex
structures, pp. 62–66))][mcduff2017introduction] (not read; unverified) and [A. Cannas da Silva,
*Lectures on Symplectic Geometry* (§12.3 and §13.2 (Compatible triples on a symplectic vector
space))][cannasDaSilva2001lectures] (not read; unverified). -/
noncomputable def compatibleMetric (ω : LinearMap.BilinForm ℝ V) (hω : ω.IsAlt ∧ ω.Nondegenerate)
    (hV : ∃ m, 1 ≤ m ∧ Module.finrank ℝ V = 2 * m) (J : V →L[ℝ] V)
    (_hJ : J ∈ compatibleSet ω hω hV) : V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (V →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (V →L[ℝ] ℝ)).toLinearMap ∘ₗ
      ω.compl₂ J.toLinearMap)

end AlmostComplexStructure

namespace Matrix

variable (n : ℕ)

/-- **The unitary part of the symplectic group.** For $n \ge 1$, the subset
$U(n) = \operatorname{Sp}(2n, \mathbb R) \cap O(2n)$ of the real symplectic group
$\operatorname{Sp}(2n, \mathbb R)$ (`Matrix.symplecticGroup`), the $2n \times 2n$ real matrices $M$
with $M J M^\top = J$ for the standard matrix $J = \begin{pmatrix} 0 & -I \\ I & 0 \end{pmatrix}$
(`Matrix.J`): the symplectic matrices $M$ that are orthogonal, $M^\top M = 1$. Taking $U(n)$ as a
subset of Mathlib's symplectic group is introduced here. The definition takes $n \ge 1$ as a
hypothesis, which it does not use.

Source: as defined on the repository page
`graph/roadmap/Geometry/differential-geometry/differentiable-manifolds/`
`symplectic-and-contact-geometry/symplectic-and-contact-topology/`
`linear-and-local-symplectic-geometry/contractibility-of-compatible-almost-complex-structures.md`,
which credits [D. McDuff and D. Salamon, *Introduction to Symplectic Topology* (§2.2 and
§2.5)][mcduff2017introduction] (not read; unverified) and [A. Cannas da Silva, *Lectures on
Symplectic Geometry* (Proposition 12.3 and §12.3)][cannasDaSilva2001lectures] (not read;
unverified). -/
def symplecticUnitary (_hn : 1 ≤ n) : Set (symplecticGroup (Fin n) ℝ) :=
  {M | (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ * M = 1}

end Matrix
