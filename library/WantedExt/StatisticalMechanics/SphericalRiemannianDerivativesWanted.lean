/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section

namespace MathlibExt.StatisticalMechanics.SphericalRiemannianDerivativesWanted

/-- **Projecting the gradient and correcting the Hessian on a sphere.**
Let $N \ge 2$, $r > 0$, and let
$F : \mathbb{R}^N \to \mathbb{R}$ be $C^2$ on an open neighbourhood $U$ of
$S^{N-1}(r)$. At $\|\sigma\|=r$, put
$T=(\mathbb{R}\sigma)^\perp=\{\tau:\langle\tau,\sigma\rangle=0\}$,
let $i:T\hookrightarrow\mathbb{R}^N$ be inclusion, let $Q:\mathbb{R}^N\to T$
be orthogonal projection, and put $P=iQ$.

For the induced round metric, realize the spherical derivatives using the radially constant
extension $G(x)=F((r/\|x\|)x)$ for $x\ne0$, with $G(0)=F(0)$:
$g=Q\nabla G(\sigma)$ and $H_{\mathbb S}=Q D(\nabla G)(\sigma)i$.
Write $H=D(\nabla F)(\sigma)$ for the ambient Hessian and $A=QHPi$ for its
restriction after tangential projection. Then
$P=I-r^{-2}\sigma\sigma^\top$,
$ig=P\nabla F(\sigma)=\nabla F(\sigma)-\mu\sigma$, and
$H_{\mathbb S}=A-\mu I_T$, where
$\mu=r^{-2}\langle\sigma,\nabla F(\sigma)\rangle$.
Moreover, $g=0$ iff $\nabla F(\sigma)=\lambda\sigma$ for some real $\lambda$,
and iff $\nabla F(\sigma)=\mu\sigma$.

For real $p\ge1$, homogeneity means $F(tx)=t^pF(x)$ for every $t>0$ and $x$.
Then $\langle\sigma,\nabla F(\sigma)\rangle=pF(\sigma)$ and
$H_{\mathbb S}=A-(pF(\sigma)/r^2)I_T$.
If $r^2=N$ (equivalently $r=\sqrt N$), this is
$H_{\mathbb S}=A-(pF(\sigma)/N)I_T$; if also $F(\sigma)=Nu$, it is
$H_{\mathbb S}=A-puI_T$. This includes homogeneous polynomials of integer degree.

Source: A. Auffinger, G. Ben Arous, and J. Černý, *Random Matrices and Complexity of Spin Glasses*,
CPAM 66 (2013), 165–201. In arXiv:1003.1129v2, (3.8)–(3.9) give the conditional Hessian shift
for the pure spherical spin model. https://doi.org/10.1002/cpa.21422

Source: G. Ben Arous, S. Mei, A. Montanari, and M. Nica, *The Landscape of the Spiked Tensor
Model*, CPAM 72 (2019), 2282–2330. In arXiv:1711.05424v2, §4.3, (66)–(67) give the projected
gradient and Hessian of the spiked tensor objective on the unit sphere.
https://doi.org/10.1002/cpa.21861

These passages do not prove the full statement here for arbitrary radius and real homogeneity
degree. -/
public theorem_wanted spherical_riemannian_derivatives
    (N : ℕ) (_hN : 2 ≤ N) (r : ℝ) (_hr : 0 < r)
    (F : EuclideanSpace ℝ (Fin N) → ℝ)
    (U : Set (EuclideanSpace ℝ (Fin N))) (_hU : IsOpen U)
    (_hSphere : {x : EuclideanSpace ℝ (Fin N) | ‖x‖ = r} ⊆ U)
    (_hF : ContDiffOn ℝ 2 F U)
    (σ : EuclideanSpace ℝ (Fin N)) (_hσ : ‖σ‖ = r) :
    let T : Submodule ℝ (EuclideanSpace ℝ (Fin N)) := (ℝ ∙ σ)ᗮ
    let P := T.starProjection
    let Q := T.orthogonalProjectionOnto
    let G := fun x : EuclideanSpace ℝ (Fin N) => F ((r / ‖x‖) • x)
    let g := Q (gradient G σ)
    let H := fderiv ℝ (gradient F) σ
    let A := (Q.comp (H.comp P)).comp T.subtypeL
    let H𝕊 := Q.comp ((fderiv ℝ (gradient G) σ).comp T.subtypeL)
    let μ := inner ℝ σ (gradient F σ) / r ^ 2
    (∀ τ : EuclideanSpace ℝ (Fin N), τ ∈ T ↔ inner ℝ τ σ = 0) ∧
    P = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N)) -
      (r ^ 2)⁻¹ • (innerSL ℝ σ).smulRight σ ∧
    ((g : EuclideanSpace ℝ (Fin N)) = P (gradient F σ) ∧
      P (gradient F σ) = gradient F σ - μ • σ) ∧
    H𝕊 = A - μ • ContinuousLinearMap.id ℝ T ∧
    (g = 0 ↔ ∃ c : ℝ, gradient F σ = c • σ) ∧
    (g = 0 ↔ gradient F σ = μ • σ) ∧
    (∀ (p : ℝ) (_hp : 1 ≤ p)
        (_hhom : ∀ (t : ℝ), 0 < t → ∀ x : EuclideanSpace ℝ (Fin N),
          F (t • x) = t ^ p * F x),
      inner ℝ σ (gradient F σ) = p * F σ ∧
      H𝕊 = A - (p * F σ / r ^ 2) • ContinuousLinearMap.id ℝ T ∧
      (r ^ 2 = (N : ℝ) →
        H𝕊 = A - (p / (N : ℝ) * F σ) • ContinuousLinearMap.id ℝ T ∧
        ∀ (u : ℝ), F σ = (N : ℝ) * u →
          H𝕊 = A - (p * u) • ContinuousLinearMap.id ℝ T))

end MathlibExt.StatisticalMechanics.SphericalRiemannianDerivativesWanted
