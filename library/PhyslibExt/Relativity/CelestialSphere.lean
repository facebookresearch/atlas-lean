/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import PhyslibExt.Relativity.CelestialSphere.Conformal
public import PhyslibExt.Relativity.CelestialSphere.Cover
public import PhyslibExt.Relativity.CelestialSphere.Isometries
public import PhyslibExt.Relativity.CelestialSphere.Spinors
public import Mathlib.LinearAlgebra.Projectivization.Action

/-!
# The celestial sphere and the restricted Lorentz group

Restricted Lorentz transformations act by orientation-preserving Möbius maps on future rays.

## i. Overview

Represent future null rays by their time-one section. The spinor chart identifies these
directions with complex lines, including the line at infinity. The matrix identity for the
spin cover transports a spinor factor without any division by an affine coordinate. The
resulting action agrees with time normalization of the Lorentz image on every ray.

The conformality assertion concerns the ambient derivative restricted to each tangent plane.
The witnessing proper rotation also takes the source normal to the target normal. For positive
definite spin matrices, preservation of every dot product forces the identity.

## ii. Key results

- `LorentzGroup.celestialSphere_mobius` combines the spinor correspondence, the group
  isomorphism, equivariance, oriented conformality and the two isometry tests.

## iii. Table of contents

- A. Conjugation transports the spinor line
- B. The action on the whole celestial sphere

## iv. References

- [R. Penrose and W. Rindler, *Spinors and Space-Time*, vol. 1
  (Chapter 1, pp. 8–10, (1.2.2)–(1.2.3) and (1.2.6))][penroseRindler1984spinors1].
  These pages of the published excerpt give the time sections and north-pole chart.
  The note on p. 10 cautions that this chart reverses the outward orientation.
  We compare the orientations of the two tangent planes directly.
- [B. Oblak, *From the Lorentz group to the celestial sphere*
  (v3, §2.3.2 (2.22)–(2.27), §3 (3.23)–(3.25),
  §4.2.3 (4.8), §4.3.1 (4.9))][oblak1508celestialv3].
  The leading angular term in (4.8) uses incoming rays and a south-pole chart.
  We derive the formulas below for future rays and upper entry `x + iy`.
- [R. Penrose, *The apparent shape of a relativistically moving sphere*
  (p. 138, spinor argument)][penrose1959apparent] relates past null directions to
  spinor lines with coordinate `-b/a`. The original declaration below retains its
  source annotations. The passages checked for this proof are listed here.
-/

open Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization ComplexOrder

namespace LorentzGroup

open CelestialSphere

/-! ## A. Conjugation transports the spinor line -/

private lemma mapped_ray (A : SL(2, ℂ)) (L : restricted 3)
    (hx : ∀ k : Event, X (L.1.1 *ᵥ k) = A.1 * X k * A.1ᴴ) (p : Sky) :
    ∃ r : ℝ, 0 < r ∧ L.1.1 *ᵥ ray p.val = r • ray (chart.symm (A • chart p)).val := by
  obtain ⟨ξ, hξ, he, _⟩ := factor_ray p 1 one_pos
  rw [chart_of_factor p 1 one_pos hξ he, Projectivization.smul_mk]
  rw [one_smul] at he
  obtain ⟨r, hr, hy⟩ := factor_of_chart (A • ξ) ((smul_ne_zero_iff_ne A).mpr hξ)
  refine ⟨r, hr, X_injective ?_⟩
  rw [hx, he, mul_vecMulVec, vecMulVec_mul, ← star_mulVec]
  exact hy.symm

/-! ## B. The action on the whole celestial sphere -/

local notation "S²" => {p : Fin 3 → ℝ // p ⬝ᵥ p = 1}
local notation "Event" => (Fin 1 ⊕ Fin 3 → ℝ)

/-- Write a future null vector as $k=t(1,p)$ with $t>0$ and $p$ a spatial unit vector.
The direction $p$ represents the ray modulo positive scaling. The Hermitian matrix $X(k)$
with diagonal $t+z,t-z$ and upper entry $x+iy$ has determinant $t^2-x^2-y^2-z^2$.
On the future cone it factors as $ξξ^†$ for a nonzero spinor unique up to unit phase.
Taking its line gives a homeomorphism to the complex projective line. The coordinate
$ξ^0/ξ^1=(x+iy)/(t-z)$ is stereographic projection from the north pole, sent to infinity.

Conjugation $X ↦ AXA^†$ gives a surjective homomorphism from $SL(2,ℂ)$ to the restricted
Lorentz group with kernel $±I$. The induced action on directions, in the above coordinates,
is the projective action $[u:v] ↦ [au+bv:cu+dv]$ of $A$, including poles. It identifies the
restricted Lorentz group with $PSL(2,ℂ)$. The differential on the tangent plane is a positive
multiple of a rotation taking the outward normal to the new outward normal, i.e. the action
is conformal and orientation preserving. Unitary matrices act by rotations; positive definite
Hermitian matrices other than the identity change some pair's dot product and hence are not
isometries of the round sphere.

Source: [R. Penrose and W. Rindler, *Spinors and Space-Time, Volume 1: Two-Spinor Calculus
and Relativistic Fields* (Chapter 1)][penroseRindler1984spinors1] (not read; unverified).

Source: [R. Penrose, *The apparent shape of a relativistically moving sphere*
(pp. 137–139)][penrose1959apparent] (not read; unverified).

Source: [B. Oblak, *From the Lorentz group to the celestial sphere* (v3, §2.3.2 (2.22),
§3 (3.23)–(3.24), §4.2.3 (4.8) and the following remark; different sign and projection
conventions)][oblak1508celestialv3] (not read; unverified). -/
public theorem celestialSphere_mobius :
    let ray (p : Fin 3 → ℝ) : Event := Sum.elim (fun _ => 1) p
    let X (k : Event) : Matrix (Fin 2) (Fin 2) ℂ :=
      let t := k (.inl 0)
      let x := k (.inr 0)
      let y := k (.inr 1)
      let z := k (.inr 2)
      !![↑(t + z), ⟨x, y⟩; ⟨x, -y⟩, ↑(t - z)]
    let direction (L : restricted 3) (p : Fin 3 → ℝ) : Fin 3 → ℝ :=
      let w := L.1.1 *ᵥ ray p
      fun i => w (.inr i) / w (.inl 0)
    (∀ k : Event, (X k).det = ↑(k (.inl 0) ^ 2 - ∑ i : Fin 3, k (.inr i) ^ 2)) ∧
    ∃ (h : S² ≃ₜ ℙ ℂ (Fin 2 → ℂ)) (Λ : SL(2, ℂ) →* restricted 3)
      (φ : restricted 3 ≃* PSL(2, ℂ)),
      let act (L : restricted 3) (p : S²) := h.symm (φ L • h p)
      (∀ (p : S²) (t : ℝ), 0 < t →
        let k := t • ray p.val
        ∃ (ξ : Fin 2 → ℂ) (hξ : ξ ≠ 0),
          X k = vecMulVec ξ (star ξ) ∧ h p = Projectivization.mk ℂ ξ hξ ∧
          (∀ η : Fin 2 → ℂ, X k = vecMulVec η (star η) →
            ∃ u : ℂ, ‖u‖ = 1 ∧ η = u • ξ) ∧
          (ξ 1 = 0 ↔ k (.inl 0) = k (.inr 2)) ∧
          (ξ 1 ≠ 0 → ξ 0 / ξ 1 =
            (⟨k (.inr 0), k (.inr 1)⟩ : ℂ) / ↑(k (.inl 0) - k (.inr 2)))) ∧
      Function.Surjective Λ ∧
      (∀ A : SL(2, ℂ), Λ A = 1 ↔ A = 1 ∨ A = -1) ∧
      (∀ (A : SL(2, ℂ)) (k : Event), X ((Λ A).1.1 *ᵥ k) = A.1 * X k * A.1ᴴ) ∧
      (∀ A : SL(2, ℂ), φ (Λ A) = (A : PSL(2, ℂ))) ∧
      (∀ (L : restricted 3) (p : S²),
        (∃ r : ℝ, 0 < r ∧ L.1.1 *ᵥ ray p.val = r • ray (act L p).val) ∧
        ∃ (D : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) (c : ℝ) (R : specialOrthogonalGroup (Fin 3) ℝ),
          HasFDerivAt (direction L) D p.val ∧ 0 < c ∧ R.1 *ᵥ p.val = (act L p).val ∧
          ∀ v : Fin 3 → ℝ, p.val ⬝ᵥ v = 0 → D v = c • (R.1 *ᵥ v)) ∧
      (∀ A : SL(2, ℂ), A.1 ∈ unitaryGroup (Fin 2) ℂ →
        ∃ R : specialOrthogonalGroup (Fin 3) ℝ, ∀ p : S², (act (Λ A) p).val = R.1 *ᵥ p.val) ∧
      (∀ A : SL(2, ℂ), A.1.PosDef → A ≠ 1 → ∃ p q : S²,
        (act (Λ A) p).val ⬝ᵥ (act (Λ A) q).val ≠ p.val ⬝ᵥ q.val) := by
  intro ray' X' direction'
  obtain ⟨Λ, φ, hsurj, hker, hX, hφ⟩ := exists_cover
  refine ⟨det_X, chart, Λ, φ, ?_⟩
  intro act
  have horbit (L : restricted 3) (p : Sky) :
      ∃ r : ℝ, 0 < r ∧ L.1.1 *ᵥ ray p.val = r • ray (act L p).val := by
    obtain ⟨A, rfl⟩ := hsurj L
    unfold act
    rw [hφ, Matrix.ProjectiveSpecialLinearGroup.smul_proj_mk]
    exact mapped_ray A (Λ A) (hX A) p
  refine ⟨?_, hsurj, hker, hX, hφ, ?_, ?_, ?_⟩
  · intro p t ht
    obtain ⟨ξ, hξ, hx, hu, hp, hc⟩ := factor_ray p t ht
    exact ⟨ξ, hξ, hx, chart_of_factor p t ht hξ hx, hu, hp, hc⟩
  · intro L p
    obtain ⟨r, hr, he⟩ := horbit L p
    exact ⟨⟨r, hr, he⟩, conformal L p (act L p) r hr he⟩
  · intro A
    exact unitary_action A (Λ A) (act (Λ A)) (hX A) (horbit (Λ A))
  · intro A
    exact posDef_changes_dot A (Λ A) (act (Λ A)) (hX A) (horbit (Λ A))

end LorentzGroup
