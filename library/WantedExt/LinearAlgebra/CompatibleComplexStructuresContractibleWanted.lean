/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.UnitInterval
public import MathlibExt.LinearAlgebra.PolarComplexStructure

/-!
# Contractibility of compatible almost complex structures

The polar construction of compatible complex structures on a finite-dimensional real symplectic
vector space, the contractibility of the spaces of compatible and of tame complex structures, and
the polar deformation retraction of $\operatorname{Sp}(2n, \mathbb R)$ onto $U(n)$, registered as
a `theorem_wanted` over the definitions of `MathlibExt.LinearAlgebra.PolarComplexStructure`.

* `AlmostComplexStructure.contractibleSpace_compatibleSet_and_polar_retraction`: for a
  $2n$-dimensional real symplectic vector space $(V, \omega)$ with $n \ge 1$ ($\omega$ alternating
  and nondegenerate, $V$ normed), the polar construction $g \mapsto J_g$ is a continuous
  retraction of the inner products onto $\mathcal J(V, \omega)$, $\mathcal J(V, \omega)$ and
  $\mathcal J_\tau(V, \omega)$ are nonempty and contractible, and
  $M \mapsto M (M^\top M)^{-t/2}$ is a strong deformation retraction of
  $\operatorname{Sp}(2n, \mathbb R)$ onto $U(n)$.
-/

public section

namespace AlmostComplexStructure

open scoped Matrix

/-- **Contractibility of compatible almost complex structures.** Let $(V, \omega)$ be a
$2n$-dimensional real symplectic vector space ($n \ge 1$).

1. Given any symmetric positive-definite inner product $g$ on $V$, let $A : V \to V$ be the
   unique invertible $g$-skew-adjoint operator satisfying $\omega(u, v) = g(Au, v)$ for all
   $u, v \in V$. Then $-A^2 = A^\top A$ is $g$-symmetric and strictly positive definite, its
   unique positive-definite square root $P = (-A^2)^{1/2}$ commutes with $A$, and $J_g = P^{-1} A$
   belongs to $\mathcal J(V, \omega)$.
2. The polar-decomposition retraction $r : \operatorname{Inner}(V) \to \mathcal J(V, \omega)$,
   $g \mapsto J_g$, is continuous and satisfies $r(g_J) = J$ for every
   $J \in \mathcal J(V, \omega)$.
3. Because the cone $\operatorname{Inner}(V)$ of inner products on $V$ is convex and nonempty,
   $\mathcal J(V, \omega)$ is nonempty and contractible. The same holds for the space
   $\mathcal J_\tau(V, \omega)$ of $\omega$-tame complex structures.
4. For the standard symplectic form $\omega_0$ on $\mathbb R^{2n}$, polar decomposition yields a
   strong deformation retraction of $\operatorname{Sp}(2n, \mathbb R)$ onto the unitary subgroup
   $U(n) = \operatorname{Sp}(2n, \mathbb R) \cap O(2n)$.

Here the symplectic form is an alternating nondegenerate bilinear form, and $V$ carries a norm,
which only fixes the topology. $\mathcal J(V, \omega)$ and $\mathcal J_\tau(V, \omega)$ are
`compatibleSet` and `tameSet` in $\mathrm{End}(V)$, $\operatorname{Inner}(V)$ is
`innerProductCone`, the operators $A$, $P$ and $J_g$ are `skewOperator`, `polarFactor` and
`polarStructure`, and $g_J(u, v) = \omega(u, Jv)$ is `compatibleMetric`. Each of these definitions
takes the page's setting as hypotheses: $\omega$ alternating and nondegenerate, $V$ of dimension
$2n$ with $n \ge 1$, and, where it applies, $g \in \operatorname{Inner}(V)$ or
$J \in \mathcal J(V, \omega)$. So the retraction $r$ is a map on $\operatorname{Inner}(V)$, and its
continuity is for the subspace topology of $\operatorname{Inner}(V)$; the identity
$-A^2 = A^\top A$ is written as $g(-A^2 u, v) = g(Au, Av)$. In item 4,
$\operatorname{Sp}(2n, \mathbb R)$ is `Matrix.symplecticGroup (Fin n) ℝ`, whose standard form is
given by `Matrix.J`, $U(n)$ is `Matrix.symplecticUnitary`, and the polar deformation is
$H(t, M) = M (M^\top M)^{-t/2}$ for $t \in [0, 1]$, which starts at the identity, ends in $U(n)$
and fixes $U(n)$; this reading of the polar decomposition is introduced here.

Source: as stated on the repository page
`graph/roadmap/Geometry/differential-geometry/differentiable-manifolds/`
`symplectic-and-contact-geometry/symplectic-and-contact-topology/`
`linear-and-local-symplectic-geometry/contractibility-of-compatible-almost-complex-structures.md`,
which credits [D. McDuff and D. Salamon, *Introduction to Symplectic Topology* (§2.2 and
§2.5)][mcduff2017introduction] (not read; unverified) and [A. Cannas da Silva, *Lectures on
Symplectic Geometry* (Proposition 12.3 and §12.3)][cannasDaSilva2001lectures] (not read;
unverified). -/
public theorem_wanted contractibleSpace_compatibleSet_and_polar_retraction {V : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] {n : ℕ} (hn : 1 ≤ n)
    (hV : Module.finrank ℝ V = 2 * n) {ω : LinearMap.BilinForm ℝ V} (hω : ω.IsAlt)
    (hω' : ω.Nondegenerate) :
    (∀ g (hg : g ∈ innerProductCone V ⟨n, hn, hV⟩),
      let A := skewOperator ω ⟨hω, hω'⟩ ⟨n, hn, hV⟩ g hg
      (∃! A' : V →L[ℝ] V, ∀ u v, ω u v = g (A' u) v) ∧ IsUnit A ∧
      (∀ u v, g (A u) v = -g u (A v)) ∧ (∀ u v, g (-(A * A) u) v = g (A u) (A v)) ∧
      (∀ u v, g (-(A * A) u) v = g u (-(A * A) v)) ∧ (∀ v, v ≠ 0 → 0 < g (-(A * A) v) v) ∧
      (∃! P : V →L[ℝ] V, (∀ u v, g (P u) v = g u (P v)) ∧ (∀ v, v ≠ 0 → 0 < g (P v) v) ∧
        P * P = -(A * A)) ∧
      Commute (polarFactor ω ⟨hω, hω'⟩ ⟨n, hn, hV⟩ g hg) A ∧
      polarStructure ω ⟨hω, hω'⟩ ⟨n, hn, hV⟩ g hg ∈ compatibleSet ω ⟨hω, hω'⟩ ⟨n, hn, hV⟩) ∧
    (Continuous (fun g : innerProductCone V ⟨n, hn, hV⟩ =>
        polarStructure ω ⟨hω, hω'⟩ ⟨n, hn, hV⟩ g g.2) ∧
      ∀ J (hJ : J ∈ compatibleSet ω ⟨hω, hω'⟩ ⟨n, hn, hV⟩),
        ∃ hgJ : compatibleMetric ω ⟨hω, hω'⟩ ⟨n, hn, hV⟩ J hJ ∈ innerProductCone V ⟨n, hn, hV⟩,
          polarStructure ω ⟨hω, hω'⟩ ⟨n, hn, hV⟩
            (compatibleMetric ω ⟨hω, hω'⟩ ⟨n, hn, hV⟩ J hJ) hgJ = J) ∧
    (Convex ℝ (innerProductCone V ⟨n, hn, hV⟩) ∧ (innerProductCone V ⟨n, hn, hV⟩).Nonempty ∧
      (compatibleSet ω ⟨hω, hω'⟩ ⟨n, hn, hV⟩).Nonempty ∧
      ContractibleSpace (compatibleSet ω ⟨hω, hω'⟩ ⟨n, hn, hV⟩) ∧
      (tameSet ω ⟨hω, hω'⟩ ⟨n, hn, hV⟩).Nonempty ∧
      ContractibleSpace (tameSet ω ⟨hω, hω'⟩ ⟨n, hn, hV⟩)) ∧
    ∃ H : C(unitInterval × Matrix.symplecticGroup (Fin n) ℝ, Matrix.symplecticGroup (Fin n) ℝ),
      (∀ t M, (H (t, M) : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) =
        (M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) *
          cfc (fun x : ℝ => x ^ (-(t : ℝ) / 2))
            ((M : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)ᵀ * M)) ∧
      (∀ M, H (0, M) = M) ∧ (∀ M, H (1, M) ∈ Matrix.symplecticUnitary n hn) ∧
      ∀ t, ∀ M ∈ Matrix.symplecticUnitary n hn, H (t, M) = M

end AlmostComplexStructure
