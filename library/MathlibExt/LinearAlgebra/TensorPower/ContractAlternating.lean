/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.TensorPower.Contraction
public import MathlibExt.LinearAlgebra.TensorPower.Antisymmetrization
public import MathlibExt.LinearAlgebra.Alternating.HeadAntisymmetrization

/-!
# Contraction of an antisymmetrized tensor

Contraction on the first factor of the signed sum over all
permutations is the signed deletion sum, with the remaining
factors antisymmetrized.
-/

@[expose] public noncomputable section

namespace TensorPower

open PiTensorProduct exteriorPower

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- On an antisymmetrized wedge of vectors, contraction is the sum
over positions of the value of the form times the antisymmetrized
remaining factors, with alternating signs. Apply
`MultilinearMap.alternatization_uncurryLeft` and
`AlternatingMap.alternatizeUncurryFin_apply`. -/
theorem contract_toTensorPower_ιMulti (l : M →ₗ[R] R) (n : ℕ) (a : Fin (n + 1) → M) :
    contract l n (toTensorPower R M (n + 1) (ιMulti R (n + 1) a)) =
      ∑ i : Fin (n + 1), ((-1 : R) ^ i.val * l (a i)) •
        toTensorPower R M n (ιMulti R n (fun j => a (i.succAbove j))) := by
  let t : MultilinearMap (RingHom.id R) (fun _ : Fin n => M) (TensorPower R n M) := tprod R
  let f := l.smulRight t
  have e : (contract l n).compMultilinearMap (tprod R) = f.uncurryLeft := by
    ext v
    exact contract_tprod l n v
  have h := LinearMap.compMultilinearMap_alternatization (contract l n) (tprod R)
  rw [e, MultilinearMap.alternatization_uncurryLeft] at h
  rw [toTensorPower, alternatingMapLinearEquiv_apply_ιMulti]
  refine (DFunLike.congr_fun h a).symm.trans ?_
  rw [AlternatingMap.alternatizeUncurryFin_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (-1 : ℤ) ^ i.val • (f (a i)).alternatization (i.removeNth a) = _
  rw [toTensorPower, alternatingMapLinearEquiv_apply_ιMulti, mul_smul]
  simp only [f, LinearMap.smulRight_apply, MultilinearMap.alternatization_apply,
    MultilinearMap.domDomCongr_apply, smul_apply]
  rw [← Int.cast_smul_eq_zsmul R, Int.cast_pow, Int.cast_neg, Int.cast_one]
  congr 1
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro σ _
  exact smul_comm _ _ _

end TensorPower
