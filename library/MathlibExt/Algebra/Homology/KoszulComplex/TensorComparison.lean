/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.KoszulComplex.Finsupp
public import MathlibExt.LinearAlgebra.TensorPower.ContractAlternating
public import MathlibExt.LinearAlgebra.ExteriorPowerSemilinear
public import Mathlib.LinearAlgebra.ExteriorPower.Basis

/-!
# Comparing Koszul and tensor differentials over a ring map

Send the free generators to a basis with linearly ordered indices over the
second ring, take exterior powers, and antisymmetrize. If the Koszul
coefficients map to the values of a linear form on that basis, the resulting
maps intertwine the Koszul differential with contraction. Projecting to
exterior powers multiplies the corresponding basis elements by the factorial
of the degree.
-/

@[expose] public noncomputable section

namespace KoszulComplex

open Module TensorPower exteriorPower Set.powersetCard

variable {A D L ι : Type*} [CommRing A] [CommRing D] [AddCommGroup L] [Module D L]
  (p : A →+* D) (b : Basis ι D L) (n : ℕ)

/-- Extend the images of the generators semilinearly via
`Finsupp.mapRange.linearMap`, take the exterior power, and
antisymmetrize in the target. -/
def tensorComparison : (⋀[A]^n (ι →₀ A)) →ₛₗ[p] TensorPower D n L :=
  let g := b.repr.symm.toLinearMap.comp (Finsupp.mapRange.linearMap p.toSemilinearMap)
  (toTensorPower D L n).comp (ExteriorAlgebra.powMapₛₗ n p g)

/-- On a wedge of unit coordinates the comparison gives the
antisymmetrized wedge of the corresponding basis vectors, by
`ExteriorAlgebra.powMapₛₗ_ιMulti`. -/
theorem tensorComparison_single (e : Fin n → ι) :
    tensorComparison p b n (ιMulti A n (fun j => Finsupp.single (e j) 1)) =
      toTensorPower D L n (ιMulti D n (fun j => b (e j))) := by
  simp only [tensorComparison, LinearMap.comp_apply, ExteriorAlgebra.powMapₛₗ_ιMulti,
    Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_single, LinearEquiv.coe_coe]
  change toTensorPower D L n (ιMulti D n (fun i => b.repr.symm
    (Finsupp.single (e i) (p 1)))) = _
  simp only [map_one, Basis.repr_symm_single, one_smul]

/-- For linearly ordered basis indices the comparison followed by
exterior projection takes exterior basis elements to the corresponding
ones multiplied by the factorial, by `TensorPower.exteriorProjection_toTensorPower`. -/
theorem tensorComparison_projection [LinearOrder ι] (s : Set.powersetCard ι n) :
    exteriorProjection D L n
        (tensorComparison p b n ((Finsupp.basisSingleOne : Basis ι A (ι →₀ A)).exteriorPower n s)) =
      (n.factorial : D) • b.exteriorPower n s := by
  rw [basis_apply, basis_apply, Nat.cast_smul_eq_nsmul]
  exact (congrArg (exteriorProjection D L n)
    (tensorComparison_single p b n (ofFinEmbEquiv.symm s))).trans
      (exteriorProjection_toTensorPower D L n _)

/-- For linearly ordered indices, if the Koszul coefficients map to the
values of a linear form on the chosen basis, comparison intertwines the two
differentials. On exterior basis vectors use
`finsuppDifferential_apply_basis` and
`TensorPower.contract_toTensorPower_ιMulti`. -/
theorem tensorComparison_differential [LinearOrder ι] (v : ι → A) (l : L →ₗ[D] D)
    (h : ∀ i, p (v i) = l (b i)) :
    (tensorComparison p b n).comp (differential A (ι →₀ A) (finsuppFunctional A v) n) =
      (contract l n).comp (tensorComparison p b (n + 1)) := by
  apply ((Finsupp.basisSingleOne : Basis ι A (ι →₀ A)).exteriorPower (n + 1)).ext
  intro s
  let e := ofFinEmbEquiv.symm s
  rw [basis_apply, LinearMap.comp_apply, LinearMap.comp_apply]
  change tensorComparison p b n (differential A _ _ n
    (ιMulti A (n + 1) (fun j => Finsupp.single (e j) 1))) =
      contract l n (tensorComparison p b (n + 1)
        (ιMulti A (n + 1) (fun j => Finsupp.single (e j) 1)))
  rw [finsuppDifferential_apply_basis, map_sum, tensorComparison_single,
    contract_toTensorPower_ιMulti]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smulₛₗ, map_mul, map_pow, map_neg, map_one, h,
    tensorComparison_single p b n (fun j => e (i.succAbove j))]

/-- In degree zero the boundaries of the Koszul complex of unit
coordinates are the multiples by the ideal of coefficients. Apply
`differential_zero_equiv` and `finsuppIdeal_eq_span`. -/
theorem range_finsuppComplex_d_zero (v : ι → A) :
    LinearMap.range ((finsuppComplex A v).d 1 0).hom = Ideal.span (Set.range v) • ⊤ := by
  let e := exteriorPower.zeroEquiv A (ι →₀ A)
  apply Submodule.map_injective_of_injective e.injective
  erw [Submodule.map_smul'', Submodule.map_top, LinearEquiv.range, Ideal.smul_eq_mul, Ideal.mul_top]
  unfold finsuppComplex
  erw [complex_d_succ A _ _ 0]
  change Submodule.map e.toLinearMap (LinearMap.range
    (differential A (ι →₀ A) (finsuppFunctional A v) 0)) = _
  erw [← LinearMap.range_comp, differential_zero_equiv, LinearMap.range_comp, LinearEquiv.range,
    Submodule.map_top]
  exact finsuppIdeal_eq_span A v

end KoszulComplex
