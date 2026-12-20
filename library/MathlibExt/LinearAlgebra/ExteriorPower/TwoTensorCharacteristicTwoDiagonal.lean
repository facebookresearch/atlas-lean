/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorSymmetricQuotient
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.LinearAlgebra.Span.Basic

/-!
# The characteristic-two diagonal and alternating quotient

In characteristic two the diagonal class in the symmetric tensor quotient
is additive and Frobenius-semilinear. Wedge multiplication descends from
the symmetric quotient to the exterior square. Its kernel is the span of
these diagonal classes. The kernel statement uses their module span and
does not require Frobenius to be surjective.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R] [CharP R 2]
  (M : Type uM) [AddCommGroup M] [Module R M]

/-- In characteristic two, the signed image lies in the diagonal span.

\(\operatorname{im}\delta_M\subseteq D_M\quad(2=0)\).

Source: derived here. -/
theorem range_unshuffle_le_diagonal_of_char_two :
    LinearMap.range (twoTensorUnshuffle R M) ≤ twoTensorDiagonalSpan R M := by
  rintro t ⟨a, rfl⟩
  apply (twoTensorWedge_eq_zero_iff_diagonal R M _).mp
  have h := LinearMap.congr_fun (twoTensorWedge_comp_unshuffle R M) a
  change twoTensorWedge R M (twoTensorUnshuffle R M a) = (2 : R) • a at h
  rw [show (2 : R) = 0 from CharP.cast_eq_zero R 2, zero_smul] at h
  exact h

/-- The characteristic-two diagonal class is Frobenius-semilinear.

\(d_M(x)=[x\otimes x],\quad d_M(rx)=r^2d_M(x)\).

Source: derived here. -/
def twoTensorSymmetricDiagonal :
    M →ₛₗ[frobenius R 2] ((M ⊗[R] M) ⧸ LinearMap.range (twoTensorUnshuffle R M)) where
  toFun x := (LinearMap.range (twoTensorUnshuffle R M)).mkQ (x ⊗ₜ[R] x)
  map_add' x y := by
    rw [symmetricQuotient_diagonal_add,
      show (2 : R) = 0 from CharP.cast_eq_zero R 2, zero_smul, add_zero]
  map_smul' r x := by
    rw [symmetricQuotient_diagonal_smul, frobenius_def]

/-- The diagonal map has the repeated pure-tensor class as its value.

\(d_M(x)=[x\otimes x]\).

Source: derived here. -/
theorem twoTensorSymmetricDiagonal_apply (x : M) :
    twoTensorSymmetricDiagonal R M x =
      (LinearMap.range (twoTensorUnshuffle R M)).mkQ (x ⊗ₜ[R] x) := rfl

/-- Wedge multiplication descends from the symmetric tensor quotient in characteristic two.

\(\mu_{\mathrm{sym}}:(M\otimes M)/\operatorname{im}\delta_M\to\wedge_R^2 M\).

Source: derived here. -/
def twoTensorSymmetricWedgeDesc :
    ((M ⊗[R] M) ⧸ LinearMap.range (twoTensorUnshuffle R M)) →ₗ[R] ⋀[R]^2 M :=
  (LinearMap.range (twoTensorUnshuffle R M)).liftQ (twoTensorWedge R M)
    ((range_unshuffle_le_diagonal_of_char_two R M).trans
      (twoTensorDiagonalSpan_le_ker_wedge R M))

/-- The symmetric wedge map evaluates a tensor class by wedge multiplication.

\(\mu_{\mathrm{sym}}([t])=\mu_M(t)\).

Source: derived here. -/
theorem twoTensorSymmetricWedgeDesc_mkQ (t : M ⊗[R] M) :
    twoTensorSymmetricWedgeDesc R M
      ((LinearMap.range (twoTensorUnshuffle R M)).mkQ t) = twoTensorWedge R M t := rfl

/-- The characteristic-two symmetric wedge map is surjective.

\(\operatorname{Surjective}(\mu_{\mathrm{sym}})\).

Source: derived here. -/
theorem twoTensorSymmetricWedgeDesc_surjective :
    Function.Surjective (twoTensorSymmetricWedgeDesc R M) := by
  intro a
  obtain ⟨t, ht⟩ := twoTensorWedge_surjective R M a
  exact ⟨(LinearMap.range (twoTensorUnshuffle R M)).mkQ t, ht⟩

/-- Every Frobenius-diagonal class is annihilated by the symmetric wedge map.

\(\mu_{\mathrm{sym}}(d_M(x))=0\).

Source: derived here. -/
theorem symmetricWedgeDesc_diagonal (x : M) :
    twoTensorSymmetricWedgeDesc R M (twoTensorSymmetricDiagonal R M x) = 0 := by
  change twoTensorWedge R M (x ⊗ₜ[R] x) = 0
  exact twoTensorWedge_self R M x

/-- The kernel of the symmetric wedge map is the image of the diagonal span.

\(\ker\mu_{\mathrm{sym}}=q_{\mathrm{sym}}(D_M)\).

Source: derived here. -/
theorem ker_twoTensorSymmetricWedgeDesc :
    LinearMap.ker (twoTensorSymmetricWedgeDesc R M) =
      (twoTensorDiagonalSpan R M).map (LinearMap.range (twoTensorUnshuffle R M)).mkQ := by
  ext y
  refine Submodule.Quotient.induction_on (LinearMap.range (twoTensorUnshuffle R M)) y ?_
  intro t
  change twoTensorWedge R M t = 0 ↔
    (LinearMap.range (twoTensorUnshuffle R M)).mkQ t ∈
      (twoTensorDiagonalSpan R M).map (LinearMap.range (twoTensorUnshuffle R M)).mkQ
  constructor
  · intro h
    exact ⟨t, (twoTensorWedge_eq_zero_iff_diagonal R M t).mp h, rfl⟩
  · rintro ⟨u, hu, h⟩
    have he := congrArg (twoTensorSymmetricWedgeDesc R M) h
    change twoTensorWedge R M u = twoTensorWedge R M t at he
    rw [(twoTensorWedge_eq_zero_iff_diagonal R M u).mpr hu] at he
    exact he.symm

/-- The characteristic-two kernel is the module span of the Frobenius-diagonal classes.

\(\ker\mu_{\mathrm{sym}}=\operatorname{span}_R\{d_M(x):x\in M\}\).

Source: derived here. -/
theorem ker_symmetricWedgeDesc_eq_span_diagonal :
    LinearMap.ker (twoTensorSymmetricWedgeDesc R M) =
      Submodule.span R (Set.range (twoTensorSymmetricDiagonal R M)) := by
  rw [ker_twoTensorSymmetricWedgeDesc]
  unfold twoTensorDiagonalSpan
  rw [Submodule.map_span, Set.image_range]
  rfl

/-- A tensor class maps to zero exactly when it belongs to the diagonal-generated span.

\(\mu_{\mathrm{sym}}(y)=0\iff y\in\operatorname{span}_R(d_M(M))\).

Source: derived here. -/
theorem symmetricWedgeDesc_eq_zero_iff_span_diagonal
    (y : (M ⊗[R] M) ⧸ LinearMap.range (twoTensorUnshuffle R M)) :
    twoTensorSymmetricWedgeDesc R M y = 0 ↔
      y ∈ Submodule.span R (Set.range (twoTensorSymmetricDiagonal R M)) := by
  change y ∈ LinearMap.ker (twoTensorSymmetricWedgeDesc R M) ↔ _
  rw [ker_symmetricWedgeDesc_eq_span_diagonal]

end exteriorPower
