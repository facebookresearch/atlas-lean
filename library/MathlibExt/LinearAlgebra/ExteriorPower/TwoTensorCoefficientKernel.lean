/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.LinearAlgebra.ExteriorPower.TwoTensorCoefficientDiagonal
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness

/-!
# The wedge kernel after arbitrary scalar extension

Wedge multiplication is surjective, so native tensor right-exactness
identifies the kernel of its scalar extension with the extended diagonal
span. This holds for every coefficient algebra. The resulting quotient
map is bijective and its module-map squares commute. The kernel statement
is distinct from preserving intersections of two extended submodules.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uS uM uN

namespace exteriorPower

open scoped TensorProduct

variable (R : Type uR) [CommRing R]
  (S : Type uS) [CommRing S] [Algebra R S]
  (M : Type uM) [AddCommGroup M] [Module R M]

/-- The kernel of the extended wedge map is the native scalar extension of the diagonal span.

\(\ker(S\otimes\mu_M)=S\otimes D_M\).

Source: derived here. -/
theorem ker_twoTensorWedge_baseChange :
    LinearMap.ker ((twoTensorWedge R M).baseChange S) =
      (twoTensorDiagonalSpan R M).baseChange S := by
  rw [← Submodule.restrictScalars_inj R]
  change LinearMap.ker ((twoTensorWedge R M).lTensor S) =
    LinearMap.range ((twoTensorDiagonalSpan R M).subtype.lTensor S)
  rw [← ker_twoTensorWedge]
  exact (TensorProduct.lTensor_exact S (twoTensorWedge R M).exact_subtype_ker_map
    (twoTensorWedge_surjective R M)).linearMap_ker_eq

/-- Every coefficient exterior tensor has a representative under the extended wedge map.

\(\operatorname{Surjective}(S\otimes\mu_M)\).

Source: derived here. -/
theorem twoTensorWedge_baseChange_surjective :
    Function.Surjective ((twoTensorWedge R M).baseChange S) :=
  LinearMap.baseChange_surjective S (twoTensorWedge_surjective R M)

/-- Extended wedge multiplication descends to the quotient by the extended diagonal span.

\(\mu_S:(S\otimes(M\otimes M))/(S\otimes D_M)\to S\otimes\wedge_R^2M\).

Source: derived here. -/
def twoTensorCoefficientWedgeDesc :
    ((S ⊗[R] (M ⊗[R] M)) ⧸ (twoTensorDiagonalSpan R M).baseChange S) →ₗ[S]
      S ⊗[R] (⋀[R]^2 M) :=
  ((twoTensorDiagonalSpan R M).baseChange S).liftQ ((twoTensorWedge R M).baseChange S)
    (by simpa only [ker_twoTensorWedge_baseChange] using
      le_refl ((twoTensorDiagonalSpan R M).baseChange S))

/-- The coefficient quotient map is evaluated by the actual extended wedge map.

\(\mu_S([t])=(S\otimes\mu_M)(t)\).

Source: derived here. -/
theorem twoTensorCoefficientWedgeDesc_mkQ (t : S ⊗[R] (M ⊗[R] M)) :
    twoTensorCoefficientWedgeDesc R S M
      (((twoTensorDiagonalSpan R M).baseChange S).mkQ t) =
        (twoTensorWedge R M).baseChange S t := rfl

/-- The coefficient quotient map is injective by the extended-kernel identity.

\(\operatorname{Injective}(\mu_S)\).

Source: derived here. -/
theorem twoTensorCoefficientWedgeDesc_injective :
    Function.Injective (twoTensorCoefficientWedgeDesc R S M) := by
  intro a
  refine Submodule.Quotient.induction_on ((twoTensorDiagonalSpan R M).baseChange S) a ?_
  intro t c
  refine Submodule.Quotient.induction_on ((twoTensorDiagonalSpan R M).baseChange S) c ?_
  intro u h
  change (twoTensorWedge R M).baseChange S t = (twoTensorWedge R M).baseChange S u at h
  apply Submodule.Quotient.eq.mpr
  rw [← ker_twoTensorWedge_baseChange]
  change (twoTensorWedge R M).baseChange S (t - u) = 0
  rw [map_sub, h, sub_self]

/-- The coefficient quotient map is surjective.

\(\operatorname{Surjective}(\mu_S)\).

Source: derived here. -/
theorem twoTensorCoefficientWedgeDesc_surjective :
    Function.Surjective (twoTensorCoefficientWedgeDesc R S M) := by
  intro a
  obtain ⟨t, ht⟩ := twoTensorWedge_baseChange_surjective R S M a
  exact ⟨((twoTensorDiagonalSpan R M).baseChange S).mkQ t, ht⟩

/-- The quotient by extended diagonals identifies with the extended exterior square.

\((S\otimes(M\otimes M))/(S\otimes D_M)\simeq_S S\otimes\wedge_R^2M\).

Source: derived here. -/
def twoTensorCoefficientWedgeEquiv :
    ((S ⊗[R] (M ⊗[R] M)) ⧸ (twoTensorDiagonalSpan R M).baseChange S) ≃ₗ[S]
      S ⊗[R] (⋀[R]^2 M) :=
  LinearEquiv.ofBijective (twoTensorCoefficientWedgeDesc R S M)
    ⟨twoTensorCoefficientWedgeDesc_injective R S M,
      twoTensorCoefficientWedgeDesc_surjective R S M⟩

variable {M} {N : Type uN} [AddCommGroup N] [Module R N]

/-- Scalar extension preserves the arbitrary-module-map wedge square.

\((S\otimes\mu_N)(S\otimes(f\otimes f))
=(S\otimes\wedge^2f)(S\otimes\mu_M)\).

Source: derived here. -/
theorem twoTensorWedge_baseChange_naturality (f : M →ₗ[R] N) :
    ((twoTensorWedge R N).baseChange S).comp ((TensorProduct.map f f).baseChange S) =
      ((map 2 f).baseChange S).comp ((twoTensorWedge R M).baseChange S) := by
  have h := congrArg (fun g => g.baseChange S) (twoTensorWedge_naturality R M f)
  simpa only [LinearMap.baseChange_comp] using h.symm

/-- The extended tensor map carries the extended diagonal span into its target span.

\((S\otimes(f\otimes f))(S\otimes D_M)\subseteq S\otimes D_N\).

Source: derived here. -/
theorem diagonal_baseChange_le_comap_tensorMap (f : M →ₗ[R] N) :
    (twoTensorDiagonalSpan R M).baseChange S ≤
      ((twoTensorDiagonalSpan R N).baseChange S).comap ((TensorProduct.map f f).baseChange S) := by
  intro t ht
  rw [← ker_twoTensorWedge_baseChange R S N]
  change (twoTensorWedge R N).baseChange S ((TensorProduct.map f f).baseChange S t) = 0
  have hm : (twoTensorWedge R M).baseChange S t = 0 := by
    simpa only [← ker_twoTensorWedge_baseChange R S M, LinearMap.mem_ker] using ht
  have h := LinearMap.congr_fun (twoTensorWedge_baseChange_naturality R S f) t
  change (twoTensorWedge R N).baseChange S ((TensorProduct.map f f).baseChange S t) =
    (map 2 f).baseChange S ((twoTensorWedge R M).baseChange S t) at h
  rw [h, hm, map_zero]

/-- A module map induces the quotient map by extended diagonal tensors.

\(\overline{S\otimes(f\otimes f)}:(S\otimes(M\otimes M))/(S\otimes D_M)
\to(S\otimes(N\otimes N))/(S\otimes D_N)\).

Source: derived here. -/
def twoTensorCoefficientQuotientMap (f : M →ₗ[R] N) :
    ((S ⊗[R] (M ⊗[R] M)) ⧸ (twoTensorDiagonalSpan R M).baseChange S) →ₗ[S]
      ((S ⊗[R] (N ⊗[R] N)) ⧸ (twoTensorDiagonalSpan R N).baseChange S) :=
  ((twoTensorDiagonalSpan R M).baseChange S).mapQ
    ((twoTensorDiagonalSpan R N).baseChange S) ((TensorProduct.map f f).baseChange S)
    (diagonal_baseChange_le_comap_tensorMap R S f)

/-- The coefficient quotient map has the value of the extended tensor map on representatives.

\(\overline{S\otimes(f\otimes f)}([t])=[(S\otimes(f\otimes f))t]\).

Source: derived here. -/
theorem twoTensorCoefficientQuotientMap_mkQ (f : M →ₗ[R] N)
    (t : S ⊗[R] (M ⊗[R] M)) :
    twoTensorCoefficientQuotientMap R S f (((twoTensorDiagonalSpan R M).baseChange S).mkQ t) =
      ((twoTensorDiagonalSpan R N).baseChange S).mkQ ((TensorProduct.map f f).baseChange S t) :=
  rfl

/-- The coefficient quotient wedge map is natural under arbitrary module maps.

\(\mu_{S,N}\overline{S\otimes(f\otimes f)}=(S\otimes\wedge^2f)\mu_{S,M}\).

Source: derived here. -/
theorem twoTensorCoefficientWedgeDesc_naturality (f : M →ₗ[R] N) :
    (twoTensorCoefficientWedgeDesc R S N).comp (twoTensorCoefficientQuotientMap R S f) =
      ((map 2 f).baseChange S).comp (twoTensorCoefficientWedgeDesc R S M) := by
  apply Submodule.linearMap_qext
  apply LinearMap.ext
  intro t
  change (twoTensorWedge R N).baseChange S ((TensorProduct.map f f).baseChange S t) =
    (map 2 f).baseChange S ((twoTensorWedge R M).baseChange S t)
  exact LinearMap.congr_fun (twoTensorWedge_baseChange_naturality R S f) t

end exteriorPower
