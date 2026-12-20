/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorDiagonalIntersection
public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorBasisSplit
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# Scalar extension of signed and diagonal tensor submodules

For coefficients in which two is zero, scalar extension sends the signed
image into the scalar extension of the diagonal span. A signed tensor and
its symmetrized tensor then have the same coefficient image. Separately,
an ordered basis retraction remains a left inverse after every scalar
extension, so the signed inclusion stays injective without a flatness
assumption.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS uM uI

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  (S : Type uS) [CommRing S] [Algebra R S]
  (M : Type uM) [AddCommGroup M] [Module R M]

private theorem coefficient_two_smul_eq_zero (h2 : (2 : S) = 0) (s : S) :
    (2 : R) • s = 0 := by
  rw [Algebra.smul_def]
  simp [h2]

/-- A coefficient pure tensor does not distinguish subtraction from addition when two is zero.

\(s\otimes(t-u)=s\otimes(t+u)\quad(2=0\text{ in }S)\).

Source: derived here. -/
theorem coefficient_tmul_sub_eq_add (h2 : (2 : S) = 0)
    (s : S) (t u : M ⊗[R] M) :
    s ⊗ₜ[R] (t - u) = s ⊗ₜ[R] (t + u) := by
  have hz : s ⊗ₜ[R] ((2 : R) • u) = 0 := by
    rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul',
      coefficient_two_smul_eq_zero R S h2 s, TensorProduct.zero_tmul]
  have ha : s ⊗ₜ[R] u + s ⊗ₜ[R] u = 0 := by
    simpa only [two_smul, TensorProduct.tmul_add] using hz
  have hn : -(s ⊗ₜ[R] u) = s ⊗ₜ[R] u := by
    calc
      -(s ⊗ₜ[R] u) = (s ⊗ₜ[R] u + s ⊗ₜ[R] u) - s ⊗ₜ[R] u := by
        rw [ha, zero_sub]
      _ = s ⊗ₜ[R] u := add_sub_cancel_right _ _
  rw [TensorProduct.tmul_sub, TensorProduct.tmul_add, sub_eq_add_neg, hn]

/-- A signed tensor and its symmetrized tensor have the same scalar-extension value
in characteristic two.

\(s\otimes\delta(\mu t)=s\otimes(t+\tau t)\quad(2=0\text{ in }S)\).

Source: derived here. -/
theorem coefficient_tmul_unshuffle_wedge (h2 : (2 : S) = 0)
    (s : S) (t : M ⊗[R] M) :
    s ⊗ₜ[R] twoTensorUnshuffle R M (twoTensorWedge R M t) =
      s ⊗ₜ[R] (t + TensorProduct.comm R M M t) := by
  have h := LinearMap.congr_fun (twoTensorUnshuffle_comp_wedge R M) t
  change twoTensorUnshuffle R M (twoTensorWedge R M t) =
    t - TensorProduct.comm R M M t at h
  rw [h, coefficient_tmul_sub_eq_add R S M h2]

/-- Scalar extension in characteristic two carries the signed image into the
extended diagonal span.

\(S\otimes\operatorname{im}\delta_M\subseteq S\otimes D_M\quad(2=0\text{ in }S)\).

Source: derived here. -/
theorem baseChange_range_unshuffle_le_diagonal (h2 : (2 : S) = 0) :
    (LinearMap.range (twoTensorUnshuffle R M)).baseChange S ≤
      (twoTensorDiagonalSpan R M).baseChange S := by
  apply Submodule.baseChange_le_iff_le_comap.mpr
  rintro t ⟨a, rfl⟩
  change (1 : S) ⊗ₜ[R] twoTensorUnshuffle R M a ∈
    (twoTensorDiagonalSpan R M).baseChange S
  obtain ⟨u, hu⟩ := twoTensorWedge_surjective R M a
  have hm := Submodule.tmul_mem_baseChange_of_mem (1 : S)
    (add_comm_mem_twoTensorDiagonalSpan R M u)
  have he : (1 : S) ⊗ₜ[R] twoTensorUnshuffle R M a =
      (1 : S) ⊗ₜ[R] (u + TensorProduct.comm R M M u) := by
    rw [← hu]
    exact coefficient_tmul_unshuffle_wedge R S M h2 1 u
  rwa [← he] at hm

/-- The extended signed image is its intersection with the extended diagonal span
in characteristic two.

\((S\otimes\operatorname{im}\delta_M)\cap(S\otimes D_M)
=S\otimes\operatorname{im}\delta_M\quad(2=0\text{ in }S)\).

Source: derived here. -/
theorem baseChange_range_unshuffle_inf_diagonal (h2 : (2 : S) = 0) :
    (LinearMap.range (twoTensorUnshuffle R M)).baseChange S ⊓
      (twoTensorDiagonalSpan R M).baseChange S =
        (LinearMap.range (twoTensorUnshuffle R M)).baseChange S :=
  inf_eq_left.mpr (baseChange_range_unshuffle_le_diagonal R S M h2)

/-- The ordered retraction remains a left inverse after every scalar extension.

\((S\otimes P_b)(S\otimes\delta_M)=1\).

Source: derived here. -/
theorem retraction_baseChange_comp_unshuffle
    {I : Type uI} [LinearOrder I] (b : Module.Basis I R M) :
    ((twoTensorRetraction R b).baseChange S).comp ((twoTensorUnshuffle R M).baseChange S) =
      LinearMap.id := by
  apply LinearMap.ext
  intro a
  change (twoTensorRetraction R b).baseChange S
      ((twoTensorUnshuffle R M).baseChange S a) = a
  refine TensorProduct.inductionOn a ?_ ?_
  · intro s a
    rw [LinearMap.baseChange_tmul, LinearMap.baseChange_tmul,
      twoTensorRetraction_unshuffle]
  · intro a c ha hc
    simp only [map_add, ha, hc]

/-- A based module's signed inclusion remains injective after arbitrary scalar extension.

\(\operatorname{Injective}(S\otimes\delta_M)\quad(M\text{ based})\).

Source: derived here. -/
theorem twoTensorUnshuffle_baseChange_injective
    {I : Type uI} [LinearOrder I] (b : Module.Basis I R M) :
    Function.Injective ((twoTensorUnshuffle R M).baseChange S) := by
  intro a c h
  have hp := retraction_baseChange_comp_unshuffle R S M b
  calc
    a = (twoTensorRetraction R b).baseChange S
        ((twoTensorUnshuffle R M).baseChange S a) := (LinearMap.congr_fun hp a).symm
    _ = (twoTensorRetraction R b).baseChange S
        ((twoTensorUnshuffle R M).baseChange S c) := congrArg _ h
    _ = c := LinearMap.congr_fun hp c

end exteriorPower
