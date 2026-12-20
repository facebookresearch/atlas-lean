/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorDiagonalKernel

/-!
# The alternating tensor quotient and its natural wedge map

The tensor quotient by diagonal pure tensors carries the map induced by
wedge multiplication. The kernel calculation makes this map bijective,
giving the canonical degree-two exterior quotient. Arbitrary module maps
preserve diagonal generators and induce quotient maps. Their squares with
the wedge maps commute over a commutative ring.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uP

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  (M : Type uM) [AddCommGroup M] [Module R M]

/-- Wedge multiplication descends to the quotient by diagonal tensors.

\(\overline\mu_M:(M\otimes_R M)/D_M\to\wedge_R^2 M\).

Source: derived here. -/
def twoTensorWedgeDesc : ((M ⊗[R] M) ⧸ twoTensorDiagonalSpan R M) →ₗ[R] ⋀[R]^2 M :=
  (twoTensorDiagonalSpan R M).liftQ (twoTensorWedge R M)
    (twoTensorDiagonalSpan_le_ker_wedge R M)

/-- The descended map has the value of wedge multiplication on a quotient representative.

\(\overline\mu_M([t])=\mu_M(t)\).

Source: derived here. -/
theorem twoTensorWedgeDesc_mkQ (t : M ⊗[R] M) :
    twoTensorWedgeDesc R M ((twoTensorDiagonalSpan R M).mkQ t) =
      twoTensorWedge R M t := rfl

/-- The descended wedge map is injective because its defining diagonal span is the full kernel.

\(\operatorname{Injective}(\overline\mu_M)\).

Source: derived here. -/
theorem twoTensorWedgeDesc_injective : Function.Injective (twoTensorWedgeDesc R M) := by
  intro a
  refine Submodule.Quotient.induction_on (twoTensorDiagonalSpan R M) a ?_
  intro t b
  refine Submodule.Quotient.induction_on (twoTensorDiagonalSpan R M) b ?_
  intro u h
  change twoTensorWedge R M t = twoTensorWedge R M u at h
  apply Submodule.Quotient.eq.mpr
  apply (twoTensorWedge_eq_zero_iff_diagonal R M (t - u)).mp
  rw [map_sub, h, sub_self]

/-- Every exterior element has a representative in the alternating tensor quotient.

\(\operatorname{Surjective}(\overline\mu_M)\).

Source: derived here. -/
theorem twoTensorWedgeDesc_surjective : Function.Surjective (twoTensorWedgeDesc R M) := by
  intro a
  obtain ⟨t, ht⟩ := twoTensorWedge_surjective R M a
  exact ⟨(twoTensorDiagonalSpan R M).mkQ t, ht⟩

/-- The canonical alternating tensor quotient is the degree-two exterior power.

\((M\otimes_R M)/D_M\simeq_R\wedge_R^2 M\).

Source: derived here. -/
def twoTensorWedgeQuotientEquiv :
    ((M ⊗[R] M) ⧸ twoTensorDiagonalSpan R M) ≃ₗ[R] ⋀[R]^2 M :=
  LinearEquiv.ofBijective (twoTensorWedgeDesc R M)
    ⟨twoTensorWedgeDesc_injective R M, twoTensorWedgeDesc_surjective R M⟩

/-- The quotient equivalence sends the class of a pure tensor to its ordered wedge.

\(\overline\mu_M([x\otimes y])=x\wedge y\).

Source: derived here. -/
theorem twoTensorWedgeQuotientEquiv_tmul (x y : M) :
    twoTensorWedgeQuotientEquiv R M ((twoTensorDiagonalSpan R M).mkQ (x ⊗ₜ[R] y)) =
      ιMulti R 2 ![x, y] := by
  change twoTensorWedge R M (x ⊗ₜ[R] y) = _
  exact twoTensorWedge_tmul R M x y

variable {M}
  {N : Type uN} [AddCommGroup N] [Module R N]
  {P : Type uP} [AddCommGroup P] [Module R P]

/-- Tensoring a module map with itself preserves the diagonal span.

\((f\otimes f)(D_M)\subseteq D_N\).

Source: derived here. -/
theorem twoTensorDiagonalSpan_le_comap (f : M →ₗ[R] N) :
    twoTensorDiagonalSpan R M ≤
      (twoTensorDiagonalSpan R N).comap (TensorProduct.map f f) := by
  apply Submodule.span_le.mpr
  rintro t ⟨x, rfl⟩
  change TensorProduct.map f f (x ⊗ₜ[R] x) ∈ twoTensorDiagonalSpan R N
  rw [TensorProduct.map_tmul]
  exact tmul_self_mem_twoTensorDiagonalSpan R N (f x)

/-- A module map induces the map of alternating tensor quotients.

\(\overline{f\otimes f}:(M\otimes M)/D_M\to(N\otimes N)/D_N\).

Source: derived here. -/
def twoTensorDiagonalQuotientMap (f : M →ₗ[R] N) :
    ((M ⊗[R] M) ⧸ twoTensorDiagonalSpan R M) →ₗ[R]
      ((N ⊗[R] N) ⧸ twoTensorDiagonalSpan R N) :=
  (twoTensorDiagonalSpan R M).mapQ (twoTensorDiagonalSpan R N)
    (TensorProduct.map f f) (twoTensorDiagonalSpan_le_comap R f)

/-- The quotient map sends a tensor class to the class of its tensor image.

\(\overline{f\otimes f}([t])=[(f\otimes f)t]\).

Source: derived here. -/
theorem twoTensorDiagonalQuotientMap_mkQ (f : M →ₗ[R] N) (t : M ⊗[R] M) :
    twoTensorDiagonalQuotientMap R f ((twoTensorDiagonalSpan R M).mkQ t) =
      (twoTensorDiagonalSpan R N).mkQ (TensorProduct.map f f t) := rfl

/-- The alternating tensor quotient map of an identity is the identity.

\(\overline{1\otimes1}=1\).

Source: derived here. -/
theorem twoTensorDiagonalQuotientMap_id :
    twoTensorDiagonalQuotientMap R (LinearMap.id : M →ₗ[R] M) = LinearMap.id := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro t
  change (twoTensorDiagonalSpan R M).mkQ
    (TensorProduct.map (LinearMap.id : M →ₗ[R] M) LinearMap.id t) =
      (twoTensorDiagonalSpan R M).mkQ t
  rw [TensorProduct.map_id]
  rfl

/-- Alternating tensor quotient maps preserve composition in its given order.

\(\overline{(g f)\otimes(g f)}=\overline{g\otimes g}\,\overline{f\otimes f}\).

Source: derived here. -/
theorem twoTensorDiagonalQuotientMap_comp (f : M →ₗ[R] N) (g : N →ₗ[R] P) :
    twoTensorDiagonalQuotientMap R (g.comp f) =
      (twoTensorDiagonalQuotientMap R g).comp (twoTensorDiagonalQuotientMap R f) := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro t
  change (twoTensorDiagonalSpan R P).mkQ (TensorProduct.map (g.comp f) (g.comp f) t) =
    (twoTensorDiagonalSpan R P).mkQ (TensorProduct.map g g (TensorProduct.map f f t))
  rw [TensorProduct.map_comp]
  rfl

/-- The descended wedge map commutes with every induced alternating quotient map.

\(\overline\mu_N\,\overline{f\otimes f}=(\wedge^2 f)\overline\mu_M\).

Source: derived here. -/
theorem twoTensorWedgeDesc_naturality (f : M →ₗ[R] N) :
    (twoTensorWedgeDesc R N).comp (twoTensorDiagonalQuotientMap R f) =
      (map 2 f).comp (twoTensorWedgeDesc R M) := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro t
  change twoTensorWedge R N (TensorProduct.map f f t) = map 2 f (twoTensorWedge R M t)
  exact (LinearMap.congr_fun (twoTensorWedge_naturality R M f) t).symm

end exteriorPower
