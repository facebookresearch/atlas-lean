/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
public import MathlibExt.LinearAlgebra.Alternating.Wedge
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.Immersion
public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

import MathlibExt.LinearAlgebra.Alternating.WedgeKernel
import MathlibExt.LinearAlgebra.Dual.EvaluationMaps

/-!
# Restricting holomorphic forms to a transverse zero set

Let `Q 0, …, Q (k - 1)` be holomorphic functions on a complex manifold `X` of dimension `d` whose
differentials are linearly independent at every point, and let `S` be their common zero set. A
holomorphic `(d - k)`-form `η` on `X` pulls back to zero on `S` exactly when the top form
`dQ 0 ∧ ⋯ ∧ dQ (k - 1) ∧ η` vanishes at every point of `S`.

Holomorphic forms are the smooth forms over `ℂ` of `ManifoldDifferentialForms`, that is, forms whose
pullback to every chart is infinitely complex differentiable, and the wedge product is
`AlternatingMap.wedgeFin`.

## Main results

* `TransverseZeroSet.restrict_eq_zero_iff_wedge_eq_zero`: the equivalence, with the pullback to `S`
  tested on the common kernels `T_z S = ⋂ j, ker dQ_j(z)`.
* `TransverseZeroSet.range_mfderiv_subtypeVal`: for every complex submanifold structure on `S`, the
  tangent space of `S` at `z` is this common kernel.
* `TransverseZeroSet.pullback_subtypeVal_eq_zero_iff`: the equivalence for the pullback along the
  inclusion of `S` with such a structure.

## References

* [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
  (Appendix A, Exercises A.17–A.18, p. 480; Appendix C, proof of Theorem C.17(i), p. 512) (not
  read; unverified)][pemantle2024acsv]
-/

public section

open AlternatingMap Module
open MathlibExt.AlgebraicGeometry.ManifoldDifferentialForms
open scoped Manifold ContDiff

namespace TransverseZeroSet

local notation "Coords " n => EuclideanSpace ℂ (Fin n)

variable {d k : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Coords d) X] {Q : Fin k → X → ℂ}

private theorem linearIndependent_toLinearMap {z : X}
    (h : LinearIndependent ℂ fun j ↦ mvfderiv 𝓘(ℂ, Coords d) (Q j) z) :
    LinearIndependent ℂ fun j ↦ (mvfderiv 𝓘(ℂ, Coords d) (Q j) z).toLinearMap :=
  h.map' (ContinuousLinearMap.coeLM ℂ)
    (LinearMap.ker_eq_bot.mpr ContinuousLinearMap.coe_injective)

/-- **Testing restriction to a transverse zero set by wedging with the normal differentials.** Let
$X$ be a complex manifold of dimension $d$ and let $1 \le k \le d$. Let
$Q_1, \dots, Q_k : X \to \mathbb{C}$ be holomorphic functions whose differentials are linearly
independent over $\mathbb{C}$ at every point of $X$. Put $S = \{Q_1 = \cdots = Q_k = 0\}$, with
inclusion $\iota : S \hookrightarrow X$, and let $\eta$ be a holomorphic $(d-k)$-form on $X$. Then

$$
\iota^*\eta = 0 \quad\Longleftrightarrow\quad
(dQ_1 \wedge \cdots \wedge dQ_k \wedge \eta)_z = 0 \ \text{ for every } z \in S.
$$

Here $\iota^*\eta = 0$ means that, for every $z \in S$, the form $\eta_z$ vanishes on all
$(d-k)$-tuples of vectors in the common kernel $T_zS = \bigcap_{j=1}^k \ker dQ_j(z)$. That this
kernel is the tangent space of $S$, and the same equivalence for the pullback along the inclusion of
$S$ as a complex submanifold, are `TransverseZeroSet.range_mfderiv_subtypeVal` and
`TransverseZeroSet.pullback_subtypeVal_eq_zero_iff`. On the right, the top form is tested on all
$d$-tuples of vectors in the whole tangent space $T_zX$, at the points of $S$ only. For $k = d$ the
form $\eta$ is a function, and $\iota^*\eta = 0$ says that it vanishes on $S$.

Both sides are conditions at the points of $S$, and their equivalence at a point only needs the
differentials to be independent there. The compatibility of the charts of $X$ (`_hX`), the bounds
$1 \le k$ (`_hk`) and $k \le d$ (`_hkd`) and the holomorphy of the $Q_j$ (`_hQ`) belong to the
setting, but the proof does not use them, nor does it use that $\eta$ is holomorphic.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(Appendix A, Exercises A.17–A.18, p. 480; Appendix C, proof of Theorem C.17(i), p. 512) (not read;
unverified)][pemantle2024acsv]. -/
theorem restrict_eq_zero_iff_wedge_eq_zero [_hX : IsManifold 𝓘(ℂ, Coords d) ∞ X]
    (_hk : 1 ≤ k) (_hkd : k ≤ d)
    (_hQ : ∀ j, ContMDiff 𝓘(ℂ, Coords d) 𝓘(ℂ) ∞ (Q j))
    (hdQ : ∀ z, LinearIndependent ℂ fun j ↦ mvfderiv 𝓘(ℂ, Coords d) (Q j) z)
    (η : GlobalForms ℂ (Coords d) X (d - k)) :
    (∀ z, (∀ j, Q j z = 0) →
      (η.1 ⟨z, trivial⟩).compContinuousLinearMap
        (⨅ j, (mvfderiv 𝓘(ℂ, Coords d) (Q j) z).ker).subtypeL = 0) ↔
    ∀ z, (∀ j, Q j z = 0) →
      (wedgeProd fun j ↦ (mvfderiv 𝓘(ℂ, Coords d) (Q j) z).toLinearMap).wedgeFin
        (η.1 ⟨z, trivial⟩).toAlternatingMap = 0 := by
  refine forall₂_congr fun z _ ↦ ?_
  rw [wedgeProd_wedgeFin_eq_zero_iff (linearIndependent_toLinearMap (hdQ z)),
    ← ContinuousAlternatingMap.toAlternatingMap_injective.eq_iff]
  rfl

variable [ChartedSpace (Coords (d - k)) {z | ∀ j, Q j z = 0}]

/-- **The tangent space of a transverse zero set is the common kernel of the differentials.** Let
$X$ be a topological space with charts in $\mathbb{C}^d$, such as a complex manifold of dimension
$d$. Let $Q_1, \dots, Q_k : X \to \mathbb{C}$ be holomorphic functions whose differentials are
linearly independent over $\mathbb{C}$ at every point of $X$, and put
$S = \{Q_1 = \cdots = Q_k = 0\}$, with the subspace topology. Suppose that $S$ has charts in
$\mathbb{C}^{d-k}$ for which the inclusion $\iota : S \hookrightarrow X$ is a holomorphic immersion.
Then for every $z \in S$ the image of the derivative $d\iota(z) : T_zS \to T_zX$ is
$\bigcap_{j=1}^k \ker dQ_j(z)$. If $X$ is nonempty, independence gives $k \le d$. The case $k = 0$
is allowed.

Source: derived here. The convention $T_zS = \bigcap_{j=1}^k \ker dQ_j(z)$ is the one of
`TransverseZeroSet.restrict_eq_zero_iff_wedge_eq_zero`. -/
theorem range_mfderiv_subtypeVal
    (hQ : ∀ j, ContMDiff 𝓘(ℂ, Coords d) 𝓘(ℂ) ∞ (Q j))
    (hdQ : ∀ z, LinearIndependent ℂ fun j ↦ mvfderiv 𝓘(ℂ, Coords d) (Q j) z)
    (hι : Manifold.IsImmersion 𝓘(ℂ, Coords (d - k)) 𝓘(ℂ, Coords d) ∞
      (Subtype.val : {z | ∀ j, Q j z = 0} → X)) (z : {z | ∀ j, Q j z = 0}) :
    (mfderiv 𝓘(ℂ, Coords (d - k)) 𝓘(ℂ, Coords d) Subtype.val z).range =
      ⨅ j, (mvfderiv 𝓘(ℂ, Coords d) (Q j) z.1).ker := by
  have hle : (mfderiv 𝓘(ℂ, Coords (d - k)) 𝓘(ℂ, Coords d) Subtype.val z).range ≤
      ⨅ j, (mvfderiv 𝓘(ℂ, Coords d) (Q j) z.1).ker := by
    rintro _ ⟨v, rfl⟩
    refine (Submodule.mem_iInf _).mpr fun j ↦ ?_
    -- `Q j ∘ ι` is constant, so the chain rule kills `dQ j ∘ dι`
    have hcomp := mfderiv_comp z ((hQ j).mdifferentiableAt (by simp))
      ((hι.contMDiff z).mdifferentiableAt (by simp))
    have hconst : Q j ∘ (Subtype.val : {z | ∀ j, Q j z = 0} → X) = fun _ ↦ 0 :=
      funext fun w ↦ w.2 j
    rw [hconst, mfderiv_const] at hcomp
    exact congr($hcomp v).symm
  -- both spaces have dimension `d - k`
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  have hker := finrank_iInf_ker_of_linearIndependent (linearIndependent_toLinearMap (hdQ z.1))
  refine (LinearMap.finrank_range_of_inj (hι.mfderiv_injective (by simp) z)).trans
    (Eq.trans ?_ hker.symm)
  change finrank ℂ (Coords (d - k)) = finrank ℂ (Coords d) - k
  simp

/-- **Pullback to a transverse zero set and the normal wedge.** Let $X$ be a complex manifold of
dimension $d$ and let $1 \le k \le d$. Let $Q_1, \dots, Q_k : X \to \mathbb{C}$ be holomorphic
functions whose differentials are linearly independent over $\mathbb{C}$ at every point of $X$, and
put $S = \{Q_1 = \cdots = Q_k = 0\}$, with the subspace topology. Suppose that $S$ has charts in
$\mathbb{C}^{d-k}$ for which the inclusion $\iota : S \hookrightarrow X$ is a holomorphic immersion.
Let $\eta$ be a holomorphic $(d-k)$-form on $X$. Then the pullback $\iota^*\eta$, whose value at
$z \in S$ is $\eta_z$ precomposed in every argument with the derivative $d\iota(z) : T_zS \to T_zX$,
is zero if and only if $(dQ_1 \wedge \cdots \wedge dQ_k \wedge \eta)_z = 0$ for every $z \in S$.

The compatibility of the charts of $X$ (`_hX`) and the bounds $1 \le k$ (`_hk`) and $k \le d$
(`_hkd`) belong to the setting, but the proof does not use them, nor does it use that $\eta$ is
holomorphic.

Source: [R. Pemantle, M. C. Wilson and S. Melczer, *Analytic Combinatorics in Several Variables*
(Appendix A, Exercises A.17–A.18, p. 480; Appendix C, proof of Theorem C.17(i), p. 512) (not read;
unverified)][pemantle2024acsv]. -/
theorem pullback_subtypeVal_eq_zero_iff [_hX : IsManifold 𝓘(ℂ, Coords d) ∞ X]
    (_hk : 1 ≤ k) (_hkd : k ≤ d)
    (hQ : ∀ j, ContMDiff 𝓘(ℂ, Coords d) 𝓘(ℂ) ∞ (Q j))
    (hdQ : ∀ z, LinearIndependent ℂ fun j ↦ mvfderiv 𝓘(ℂ, Coords d) (Q j) z)
    (hι : Manifold.IsImmersion 𝓘(ℂ, Coords (d - k)) 𝓘(ℂ, Coords d) ∞
      (Subtype.val : {z | ∀ j, Q j z = 0} → X))
    (η : GlobalForms ℂ (Coords d) X (d - k)) :
    pullback ℂ (Coords (d - k)) {z | ∀ j, Q j z = 0} (Coords d) X Subtype.val η.1 = 0 ↔
    ∀ z, (∀ j, Q j z = 0) →
      (wedgeProd fun j ↦ (mvfderiv 𝓘(ℂ, Coords d) (Q j) z).toLinearMap).wedgeFin
        (η.1 ⟨z, trivial⟩).toAlternatingMap = 0 := by
  rw [← restrict_eq_zero_iff_wedge_eq_zero _hk _hkd hQ hdQ η, funext_iff]
  constructor
  · intro h z hz
    ext v
    -- each vector of the common kernel is the image of a tangent vector of `S`
    have hv (i) := (range_mfderiv_subtypeVal hQ hdQ hι ⟨z, hz⟩).ge (v i).2
    choose w hw using hv
    have := congr($(h ⟨⟨z, hz⟩, trivial⟩) w)
    rw [pullback, ContinuousAlternatingMap.compContinuousLinearMap_apply] at this
    have hw' : (fun i ↦ (v i : TangentSpace 𝓘(ℂ, Coords d) z)) = _ ∘ w := (funext hw).symm
    exact (congrArg (η.1 ⟨z, trivial⟩) hw').trans this
  · intro h z
    ext v
    have hv (i) := (range_mfderiv_subtypeVal hQ hdQ hι z.1).le ⟨v i, rfl⟩
    exact congr($(h z.1.1 z.1.2) fun i ↦ ⟨_, hv i⟩)

end TransverseZeroSet
