/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Pow
import MathlibExt.StatisticalMechanics.SphericalRiemannianDerivatives

/-!
# Equatorial vanishing of a rank-one spike

At a zero of the overlap, a spike of degree at least three has vanishing value, spherical
gradient and spherical Hessian, even when the spike direction is not a unit vector.
-/

public section

open MathlibExt.StatisticalMechanics.SphericalRiemannianDerivativesWanted

namespace WantedExt.StatisticalMechanics.SphericalSpike

/-- **Equatorial vanishing obstruction for degree-$p$ rank-one spikes.** Let $p\ge3$ be an
integer, let $\lambda>0$ be a fixed scalar, and let $u$ be the spike direction. On the unit
sphere, put $s(\sigma)=\lambda\langle\sigma,u\rangle^p$ and $m=\langle\sigma,u\rangle$.
At an equatorial point ($m=0$), the value $s(\sigma)$, the spherical gradient
$\lambda p m^{p-1}Qu$, and the spherical Hessian
$\lambda p(p-1)m^{p-2}(Qu)(Qu)^\top-p\lambda m^p I_T$ are all zero. Here
$T=(\mathbb R\sigma)^\perp$ and $Q$ projects orthogonally onto $T$.

As in `spherical_riemannian_derivatives`, the spherical gradient and Hessian are computed
from $G(x)=s((1/\|x\|)x)$ as $Q\nabla G(\sigma)$ and $QD(\nabla G)(\sigma)i$, where
$i:T\hookrightarrow\mathbb R^N$ is inclusion. Lean's division convention gives $G(0)=s(0)$;
the derivatives are evaluated on the unit sphere. The premise `_hAmplitude` records positive
signal amplitude in the landscape model; the equatorial equalities do not use its sign.

Source: G. Ben Arous, S. Mei, A. Montanari, and M. Nica, *The Landscape of the Spiked Tensor
Model*, CPAM 72 (2019), 2282–2330, [published edition](https://par.nsf.gov/servlets/purl/10122318),
§1, p. 2284, Eq. (1.4) defines the spike, and the following paragraph states the equatorial
vanishing of its spherical gradient and Hessian for $p\ge3$ and a unit signal direction.
Section 4.3, Eqs. (4.24), (4.30)–(4.31), gives the spike and projected derivative terms. The
source does not prove this statement in the radially constant extension encoding or state it
for a possibly non-unit signal direction. -/
theorem rankOneSpike_equatorial_vanishing (N p : ℕ) (hp : 3 ≤ p)
    (amplitude : ℝ) (_hAmplitude : 0 < amplitude)
    (u σ : EuclideanSpace ℝ (Fin N)) (hσ : ‖σ‖ = 1) (heq : inner ℝ σ u = 0) :
    let E := EuclideanSpace ℝ (Fin N)
    let s := fun x : E => amplitude * (inner ℝ x u) ^ p
    let T : Submodule ℝ E := (ℝ ∙ σ)ᗮ
    let Q := T.orthogonalProjectionOnto
    let G := fun x : E => s ((1 / ‖x‖) • x)
    let g := Q (gradient G σ)
    let H𝕊 := Q.comp ((fderiv ℝ (gradient G) σ).comp T.subtypeL)
    let m := inner ℝ σ u
    let uT := Q u
    s σ = 0 ∧
      (g = (amplitude * (p : ℝ) * m ^ (p - 1)) • uT ∧ g = 0) ∧
      (H𝕊 = (amplitude * (p : ℝ) * ((p : ℝ) - 1) * m ^ (p - 2)) •
          (innerSL ℝ uT).smulRight uT -
        ((p : ℝ) * amplitude * m ^ p) • ContinuousLinearMap.id ℝ T ∧ H𝕊 = 0) := by
  intro E s T Q G g H𝕊 m uT
  have hp₀ : p ≠ 0 := by omega
  have hp₁ : p - 1 ≠ 0 := by omega
  have hp₂ : p - 2 ≠ 0 := by omega
  have vanish : g = 0 ∧ H𝕊 = 0 := by
    by_cases hN : 2 ≤ N
    · -- Write the overlap as a continuous linear functional to differentiate the ambient spike.
      let L : E →L[ℝ] ℝ := InnerProductSpace.toDual ℝ E u
      have hL : L σ = 0 := (real_inner_comm σ u).trans heq
      have hs : s = fun x : E => amplitude * L x ^ p := by
        funext x
        rw [show L x = inner ℝ x u from real_inner_comm x u]
      have hsmooth : ContDiff ℝ 2 s := by
        rw [hs]
        exact contDiff_const.mul (L.contDiff.pow p)
      have hgrad : gradient s = fun x => (amplitude * (p : ℝ) * L x ^ (p - 1)) • u := by
        funext x
        rw [hs, gradient, ((L.hasFDerivAt.pow p).const_mul amplitude).fderiv]
        simp [L, nsmul_eq_mul, mul_smul]
      have hg : gradient s σ = 0 := by simp [hgrad, hL, zero_pow hp₁]
      have hH : fderiv ℝ (gradient s) σ = 0 := by
        have hd := (L.hasFDerivAt (x := σ)).pow (p - 1) |>.const_mul (amplitude * (p : ℝ))
        rw [hgrad, (hd.smul_const u).fderiv]
        simp [hL, Nat.sub_sub, zero_pow hp₂]
      obtain ⟨_, _, _, hH𝕊, hstat, _⟩ := spherical_riemannian_derivatives N hN 1 zero_lt_one s
        Set.univ isOpen_univ (Set.subset_univ _) hsmooth.contDiffOn σ hσ
      refine ⟨hstat.mpr ⟨0, by rw [hg, zero_smul]⟩, hH𝕊.trans ?_⟩
      ext1 v
      simp [hH, hg]
    · -- In dimension at most one the unit vector spans the ambient space.
      have hσ₀ : σ ≠ 0 := norm_ne_zero_iff.mp (by rw [hσ]; exact one_ne_zero)
      have hdim := (ℝ ∙ σ).finrank_add_finrank_orthogonal
      rw [finrank_span_singleton hσ₀, finrank_euclideanSpace_fin] at hdim
      change 1 + Module.finrank ℝ T = N at hdim
      have hT : Subsingleton T := (Module.finrank_zero_iff (R := ℝ)).mp (by omega)
      exact ⟨Subsingleton.elim _ _, Subsingleton.elim _ _⟩
  refine ⟨?_, ⟨?_, vanish.1⟩, ⟨?_, vanish.2⟩⟩
  · simp [s, heq, zero_pow hp₀]
  · simp [vanish.1, m, heq, zero_pow hp₁]
  · rw [vanish.2]
    ext1 v
    simp [m, heq, zero_pow hp₀, zero_pow hp₂]

end WantedExt.StatisticalMechanics.SphericalSpike
