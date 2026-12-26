/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.ChemotacticAdjoint.Equations

/-!
# Cylinder representatives of the adjoint equations

Write the L² identities for space and time derivatives in integral form.
For the outer equations the Laplacian is the scaled backward rate minus
the force. In both directions the identities only require representatives
that agree almost everywhere.
-/

open MeasureTheory Set Filter
open scoped RealInnerProductSpace
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.NeumannCylinder Neumann

namespace Domains.Biology.CancerGenomics.ChemotacticAdjoint

noncomputable section

variable {Ω : Set (E 3)} {T : ℝ} {S : Set (E 3 × ℝ)} {ψ : E 3 × ℝ → ℝ}
  {u v F : SpaceTimeL2 Ω T} {g : Fin 3 → SpaceTimeL2 Ω T}
  {f d L : E 3 × ℝ → ℝ} {D : Fin 3 → E 3 × ℝ → ℝ}

local notation "μ" => Measure.prod (Measure.restrict volume Ω) (Measure.restrict volume (Ioo 0 T))

/-- Restricting product volume to the cylinder restricts the two factors independently,
by `Measure.prod_restrict`. -/
public theorem cylinder_volume (Ω : Set (E 3)) (T : ℝ) :
    volume.restrict (cylinder Ω T) = (volume.restrict Ω).prod (volume.restrict (Ioo 0 T)) := by
  rw [cylinder, Measure.volume_eq_prod, Measure.prod_restrict]

/-- Pairing a vector of fields against a spatial test gradient gives the integral of
the sum of the component products. -/
public theorem gradPair_eq (hg : ∀ j, ⇑(g j) =ᵐ[μ] D j) (h : IsSpaceTimeTestFunction S ψ) :
    gradPair g h =
      ∫ z in cylinder Ω T, ∑ j, D j z * fderiv ℝ ψ z (EuclideanSpace.single j 1, 0) := by
  rw [cylinder_volume, integral_finsetSum]
  · exact Finset.sum_congr rfl fun j _ => pairing (hg j) (jointD_ae Ω T h _)
  intro j _
  exact (MemLp.ae_eq (hg j) (Lp.memLp _)).integrable_mul
    (MemLp.ae_eq (jointD_ae Ω T h _) (Lp.memLp _))

/-- For L² representatives, the weak gradient condition is equivalent to
`HasWeakSpatialPartials` on the cylinder. -/
public theorem weakGrad_iff (hu : ⇑u =ᵐ[μ] f) (hg : ∀ j, ⇑(g j) =ᵐ[μ] D j) :
    WeakGrad u g ↔ HasWeakSpatialPartials Ω T f D := by
  unfold HasWeakSpatialPartials
  rw [cylinder_volume, and_iff_right (MemLp.ae_eq hu (Lp.memLp _)),
    and_iff_right (show ∀ j, MemLp (D j) 2 μ from fun j => MemLp.ae_eq (hg j) (Lp.memLp _))]
  apply forall_congr'
  intro ψ
  apply forall_congr'
  intro h
  apply forall_congr'
  intro j
  rw [pairing hu (jointD_ae Ω T h _), pairing (hg j) (joint_ae Ω T h)]

/-- For L² representatives, the backward rate identity is equivalent to a weak
time derivative with the opposite sign and zero terminal value. -/
public theorem backward_iff (hu : ⇑u =ᵐ[μ] f) (hv : ⇑(-v) =ᵐ[μ] d) :
    Backward u v ↔ HasWeakTimeDerivTerminal Ω T f d 0 := by
  unfold HasWeakTimeDerivTerminal
  rw [cylinder_volume, and_iff_right (MemLp.ae_eq hu (Lp.memLp _)),
    and_iff_right (MemLp.ae_eq hv (Lp.memLp _)),
    and_iff_right (show MemLp (0 : E 3 → ℝ) 2 (volume.restrict Ω) from MemLp.zero)]
  apply forall_congr'
  intro ψ
  apply forall_congr'
  intro h
  rw [← pairing hu (jointD_ae Ω T h _), ← pairing hv (joint_ae Ω T h), inner_neg_left]
  simp [← sub_eq_add_neg, sub_eq_zero]

/-- For L² representatives with a positive time coefficient, the gradient and
Neumann identities are equivalent to the model's Neumann Laplacian condition
with Laplacian equal to the scaled backward rate minus the force. -/
public theorem elliptic_iff {c : ℝ} (hc : 0 < c) (hu : ⇑u =ᵐ[μ] f)
    (hg : ∀ j, ⇑(g j) =ᵐ[μ] D j) (hl : ⇑(c • v - F) =ᵐ[μ] L) :
    WeakGrad u g ∧ Elliptic c⁻¹ v g F ↔ HasNeumannLaplacian Ω T f D L := by
  have hm : MemLp L 2 (volume.restrict (cylinder Ω T)) := by
    rw [cylinder_volume]
    exact MemLp.ae_eq hl (Lp.memLp _)
  rw [HasNeumannLaplacian, and_iff_right hm, ← weakGrad_iff hu hg]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro ψ
  apply forall_congr'
  intro h
  rw [← gradPair_eq hg h, cylinder_volume, ← pairing hl (joint_ae Ω T h),
    inner_sub_left, real_inner_smul_left]
  field_simp
  constructor <;> intro H <;> linarith

/-- An elliptic identity for arbitrary compactly supported tests in particular holds
for tests with any specified support restriction. -/
public theorem Elliptic.restrict {a : ℝ} (he : Elliptic a v g F)
    (h : IsSpaceTimeTestFunction S ψ) :
    ⟪v, joint Ω T h⟫ + a * gradPair g h = a * ⟪F, joint Ω T h⟫ := by
  have h' : IsSpaceTimeTestFunction univ ψ := ⟨h.1, h.2.1, subset_univ _⟩
  have hj : joint Ω T h = joint Ω T h' :=
    Lp.ext ((joint_ae Ω T h).trans (joint_ae Ω T h').symm)
  have hd (z : E 3 × ℝ) : jointD Ω T h z = jointD Ω T h' z :=
    Lp.ext ((jointD_ae Ω T h z).trans (jointD_ae Ω T h' z).symm)
  simp only [hj, gradPair, hd]
  exact he ψ h'

end

end Domains.Biology.CancerGenomics.ChemotacticAdjoint
