/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import MathlibExt.AlgebraicGeometry.EllipticCurve.ProjectiveSchemeChartAtInfinity
import MathlibExt.AlgebraicGeometry.EllipticCurve.Supersingular

/-!
# The homogeneous Hasse coefficient of a smooth plane cubic

This file states a vanishing criterion for supersingularity using the defining equation in
arbitrary homogeneous coordinates.
-/

namespace AlgebraicGeometry

open CategoryTheory MvPolynomial
open MathlibExt.AlgebraicGeometry.ProjectiveSpace (projectiveSpace)

attribute [local instance] MvPolynomial.gradedAlgebra

private noncomputable def planeCubic {k : Type*} [Field k] (F : MvPolynomial (Fin 3) k)
    (hF : F.IsHomogeneous 3) : Over (Spec (.of k)) := by
  let A := homogeneousSubmodule (Fin 3) k
  let I : Ideal (MvPolynomial (Fin 3) k) := Ideal.span {F}
  let B := Ideal.quotientGrading A I
  have hI : I.IsHomogeneous A := Ideal.homogeneous_span _ _ fun f hf => by
    obtain rfl := Set.mem_singleton_iff.mp hf
    exact ⟨3, hF⟩
  letI : GradedAlgebra B := hI.gradedAlgebra
  let q : A →+*ᵍ B := ⟨Ideal.Quotient.mk I, fun h => Submodule.mem_map_of_mem h⟩
  have hq : HomogeneousIdeal.irrelevant B ≤ (HomogeneousIdeal.irrelevant A).map q := by
    apply (HomogeneousIdeal.toIdeal_irrelevant_le B).mpr
    rintro n hn _ ⟨f, hf, rfl⟩
    exact Ideal.mem_map_of_mem q.toRingHom (HomogeneousIdeal.mem_irrelevant_of_mem _ hn hf)
  let i : Proj B ⟶ (projectiveSpace k 2).left := Proj.map q hq
  exact Over.mk (i ≫ (projectiveSpace k 2).hom)

/-- **The homogeneous Hasse coefficient of a smooth plane cubic.** The criterion of Kudo and
Harashita, specialized to a smooth plane cubic, asserts the following. Let $p \ge 5$ be prime and
let $F(w,x,y)$ be a nonzero homogeneous cubic over $k=\overline{\mathbb{F}}_p$ defining a smooth
scheme $C=V(F)$ in $\mathbb{P}^2_k$. Choose any $k$-point $O$ of $C$ as origin. The pointed curve
$(C,O)$ is supersingular exactly when the coefficient of $(wxy)^{p-1}$ in $F^{p-1}$ is zero.

Here supersingularity is expressed by the existence of an isomorphism over $k$ from a nonsingular
Weierstrass curve to $C$ taking its point at infinity to $O$, where the Weierstrass curve has no
nonidentity geometric point killed by $p$. Thus the vanishing is a property of the curve, although
the coefficient is computed in the chosen equation and coordinates.

Source: [M. Kudo and S. Harashita, *Superspecial curves of genus 4 in small characteristic*
(§1 and Proposition B.2.2)][kudo2017superspecial] (not read; unverified). -/
theorem_wanted planeCubic_isSupersingular_iff_hasseCoefficient_eq_zero {p : ℕ} [Fact p.Prime]
    (hp : 5 ≤ p) (F : MvPolynomial (Fin 3) (AlgebraicClosure (ZMod p)))
    (hF : F.IsHomogeneous 3) (hF0 : F ≠ 0) (hC : Smooth (planeCubic F hF).hom)
    (O : Over.mk (𝟙 (Spec (.of (AlgebraicClosure (ZMod p))))) ⟶ planeCubic F hF) :
    (∃ (W : WeierstrassCurve (AlgebraicClosure (ZMod p))) (_ : W.IsElliptic)
        (e : Over.mk W.projectiveSchemeToSpec ≅ planeCubic F hF),
      W.zeroSection ≫ e.hom.left = O.left ∧ W.toAffine.IsSupersingular) ↔
      (F ^ (p - 1)).coeff (Finsupp.equivFunOnFinite.symm fun _ => p - 1) = 0

end AlgebraicGeometry
