/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorLaws
public import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# An ordered tensor-basis splitting of the degree-two inclusion

An ordered basis of the module gives a linear retraction of signed
degree-two unshuffle. On a tensor basis vector `b_i⊗b_j`, retain its wedge
when `i<j`, and send it to zero otherwise. The two order cases and the
zero diagonal give a left inverse on all wedge generators. Surjectivity
of wedge multiplication extends this to the full exterior power.

The resulting splitting and projection depend on the chosen ordered
basis. No finite-rank or characteristic assumption is used.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uI

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {I : Type uI} [LinearOrder I] (b : Module.Basis I R M)

/-- Tensor-basis extension retains only strictly ascending basis wedges.

\(P_b(b_i\otimes b_j)=b_i\wedge b_j\text{ if }i<j,\quad0\text{ otherwise}\).

Source: derived here. -/
def twoTensorRetraction : M ⊗[R] M →ₗ[R] ⋀[R]^2 M :=
  (b.tensorProduct b).constr R fun ij =>
    if ij.1 < ij.2 then twoTensorWedge R M (b ij.1 ⊗ₜ[R] b ij.2) else 0

/-- The retraction has its prescribed value on every tensor basis vector.

\(P_b(b_i\otimes b_j)=\mathbf1_{i<j}\,(b_i\wedge b_j)\).

Source: derived here. -/
theorem twoTensorRetraction_basis (i j : I) :
    twoTensorRetraction R b (b i ⊗ₜ[R] b j) =
      if i < j then twoTensorWedge R M (b i ⊗ₜ[R] b j) else 0 := by
  unfold twoTensorRetraction
  rw [← Module.Basis.tensorProduct_apply, Module.Basis.constr_basis]

/-- Applying retraction after signed unshuffle and wedge recovers wedge multiplication.

\(P_b\circ\delta\circ\mu=\mu\).

Source: derived here. -/
theorem twoTensorRetraction_comp_unshuffle_comp_wedge :
    (twoTensorRetraction R b).comp
        ((twoTensorUnshuffle R M).comp (twoTensorWedge R M)) = twoTensorWedge R M := by
  apply (b.tensorProduct b).ext
  rintro ⟨i, j⟩
  rw [Module.Basis.tensorProduct_apply]
  change twoTensorRetraction R b
      (twoTensorUnshuffle R M (twoTensorWedge R M (b i ⊗ₜ[R] b j))) =
    twoTensorWedge R M (b i ⊗ₜ[R] b j)
  rw [twoTensorWedge_tmul, twoTensorUnshuffle_ιMulti, map_sub]
  change twoTensorRetraction R b (b i ⊗ₜ[R] b j) -
      twoTensorRetraction R b (b j ⊗ₜ[R] b i) = twoTensorWedge R M (b i ⊗ₜ[R] b j)
  rw [twoTensorRetraction_basis, twoTensorRetraction_basis]
  by_cases hij : i < j
  · have hji : ¬ j < i := not_lt_of_ge (le_of_lt hij)
    simp only [hij, hji, if_true, if_false, sub_zero]
  · by_cases hji : j < i
    · simp only [hij, hji, if_false, if_true, zero_sub]
      rw [twoTensorWedge_swap, neg_neg]
    · have h : i = j := le_antisymm (le_of_not_gt hji) (le_of_not_gt hij)
      subst j
      simp only [lt_self_iff_false, if_false, sub_self, twoTensorWedge_self]

/-- The ordered retraction is a left inverse of signed degree-two unshuffle.

\(P_b\circ\delta=1_{\wedge^2M}\).

Source: derived here. -/
theorem twoTensorRetraction_comp_unshuffle :
    (twoTensorRetraction R b).comp (twoTensorUnshuffle R M) = LinearMap.id := by
  apply LinearMap.ext
  intro a
  obtain ⟨t, rfl⟩ := twoTensorWedge_surjective R M a
  exact LinearMap.congr_fun (twoTensorRetraction_comp_unshuffle_comp_wedge R b) t

/-- Retraction after signed unshuffle recovers every exterior element.

\(P_b(\delta(a))=a\).

Source: derived here. -/
theorem twoTensorRetraction_unshuffle (a : ⋀[R]^2 M) :
    twoTensorRetraction R b (twoTensorUnshuffle R M a) = a :=
  LinearMap.congr_fun (twoTensorRetraction_comp_unshuffle R b) a

include b in
/-- Signed degree-two unshuffle is injective for a module with a basis.

\(\operatorname{Injective}(\delta)\).

Source: derived here. -/
theorem twoTensorUnshuffle_injective : Function.Injective (twoTensorUnshuffle R M) := by
  intro a c h
  have e := congrArg (twoTensorRetraction R b) h
  simpa only [twoTensorRetraction_unshuffle] using e

/-- Signed inclusion after the ordered retraction is a tensor-square projection.

\(Q_b=\delta\circ P_b\).

Source: derived here. -/
def twoTensorProjection : M ⊗[R] M →ₗ[R] M ⊗[R] M :=
  (twoTensorUnshuffle R M).comp (twoTensorRetraction R b)

/-- The ordered projection fixes every signed exterior tensor.

\(Q_b\circ\delta=\delta\).

Source: derived here. -/
theorem twoTensorProjection_comp_unshuffle :
    (twoTensorProjection R b).comp (twoTensorUnshuffle R M) = twoTensorUnshuffle R M := by
  apply LinearMap.ext
  intro a
  change twoTensorUnshuffle R M (twoTensorRetraction R b (twoTensorUnshuffle R M a)) = _
  rw [twoTensorRetraction_unshuffle]

/-- The ordered projection is idempotent.

\(Q_b^2=Q_b\).

Source: derived here. -/
theorem twoTensorProjection_idempotent :
    (twoTensorProjection R b).comp (twoTensorProjection R b) = twoTensorProjection R b := by
  apply LinearMap.ext
  intro t
  change twoTensorUnshuffle R M
      (twoTensorRetraction R b (twoTensorUnshuffle R M (twoTensorRetraction R b t))) =
    twoTensorUnshuffle R M (twoTensorRetraction R b t)
  rw [twoTensorRetraction_unshuffle]

/-- The image of the ordered projection is exactly the signed exterior image.

\(\operatorname{im}Q_b=\operatorname{im}\delta\).

Source: derived here. -/
theorem range_twoTensorProjection :
    LinearMap.range (twoTensorProjection R b) = LinearMap.range (twoTensorUnshuffle R M) := by
  ext t
  constructor
  · rintro ⟨u, rfl⟩
    exact ⟨twoTensorRetraction R b u, rfl⟩
  · rintro ⟨a, rfl⟩
    refine ⟨twoTensorUnshuffle R M a, ?_⟩
    exact LinearMap.congr_fun (twoTensorProjection_comp_unshuffle R b) a

end exteriorPower
