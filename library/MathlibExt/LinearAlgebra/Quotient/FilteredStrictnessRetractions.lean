/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredStrictnessNaturality

/-!
# Retractions of filtered squares

Source and target retractions of commuting filtered squares induce
retractions of their obstruction and quotient-kernel maps. Strictness
reflects along the induced obstruction injection. Two-sided filtered
inverse squares give equivalent strictness criteria and a constructed
obstruction isomorphism; no obstruction isomorphism is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN uM' uN'

namespace LinearMap.StrictnessSquare

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  {M' : Type uM'} [AddCommGroup M'] [Module R M']
  {N' : Type uN'} [AddCommGroup N'] [Module R N']
  {f : M →ₗ[R] N} {F : Submodule R M} {G : Submodule R N}
  {f' : M' →ₗ[R] N'} {F' : Submodule R M'} {G' : Submodule R N'}
  (S : StrictnessSquare f F G f' F' G')
  (T : StrictnessSquare f' F' G' f F G)

/-- Left inverses of both square components induce a left
inverse of the obstruction map. -/
theorem obstructionMap_leftInverse
    (hu : T.source.comp S.source = LinearMap.id)
    (hv : T.target.comp S.target = LinearMap.id) :
    T.obstructionMap.comp S.obstructionMap = LinearMap.id := by
  have he : S.comp T = identity f F G := by
    apply StrictnessSquare.ext
    · exact hu
    · exact hv
  rw [← S.obstructionMap_comp T, he, obstructionMap_identity]

/-- A filtered source/target retraction makes its obstruction map
injective, with no separate kernel or strictness hypothesis. -/
theorem obstructionMap_injective_of_leftInverse
    (hu : T.source.comp S.source = LinearMap.id)
    (hv : T.target.comp S.target = LinearMap.id) :
    Function.Injective S.obstructionMap := by
  intro x y hxy
  have he := S.obstructionMap_leftInverse T hu hv
  have hx := congrArg (fun a => a x) he
  have hy := congrArg (fun a => a y) he
  have h := congrArg T.obstructionMap hxy
  exact hx.symm.trans (h.trans hy)

/-- Right inverses of both square components induce a right
inverse of the obstruction map. -/
theorem obstructionMap_rightInverse
    (hu : S.source.comp T.source = LinearMap.id)
    (hv : S.target.comp T.target = LinearMap.id) :
    S.obstructionMap.comp T.obstructionMap = LinearMap.id :=
  T.obstructionMap_leftInverse S hu hv

/-- A filtered source/target section makes its obstruction map
surjective, by applying the induced inverse square. -/
theorem obstructionMap_surjective_of_rightInverse
    (hu : S.source.comp T.source = LinearMap.id)
    (hv : S.target.comp T.target = LinearMap.id) :
    Function.Surjective S.obstructionMap := by
  intro y
  refine ⟨T.obstructionMap y, ?_⟩
  exact congrArg (fun a => a y) (S.obstructionMap_rightInverse T hu hv)

/-- The same retractions induce a left inverse of the map
between the kernels of the two quotient maps. -/
theorem quotientKernelMap_leftInverse
    (h : F ≤ G.comap f) (h' : F' ≤ G'.comap f')
    (hu : T.source.comp S.source = LinearMap.id)
    (hv : T.target.comp S.target = LinearMap.id) :
    (T.quotientKernelMap h' h).comp (S.quotientKernelMap h h') = LinearMap.id := by
  have he : S.comp T = identity f F G := by
    apply StrictnessSquare.ext
    · exact hu
    · exact hv
  rw [← S.quotientKernelMap_comp T h h' h, he, quotientKernelMap_identity]

/-- Strictness reflects along a filtered retraction when both linear
maps preserve their respective source and target submodules. -/
theorem strictness_of_target_and_leftInverse
    (h : F ≤ G.comap f) (h' : F' ≤ G'.comap f')
    (hu : T.source.comp S.source = LinearMap.id)
    (hv : T.target.comp S.target = LinearMap.id)
    (hf' : f'.IsStrictAt F' G') : f.IsStrictAt F G := by
  apply (f.isStrictAt_iff_subsingleton_obstruction F G h).mpr
  letI := (f'.isStrictAt_iff_subsingleton_obstruction F' G' h').mp hf'
  refine ⟨?_⟩
  intro x y
  apply S.obstructionMap_injective_of_leftInverse T hu hv
  exact Subsingleton.elim _ _

/-- Two-sided filtered inverse squares give an equivalence of the
two strictness conditions. The inverse identities concern the source
and target linear maps, rather than the desired obstruction result. -/
theorem strictness_iff_of_twoSidedInverse
    (h : F ≤ G.comap f) (h' : F' ≤ G'.comap f')
    (hu : T.source.comp S.source = LinearMap.id)
    (hv : T.target.comp S.target = LinearMap.id)
    (hu' : S.source.comp T.source = LinearMap.id)
    (hv' : S.target.comp T.target = LinearMap.id) :
    f.IsStrictAt F G ↔ f'.IsStrictAt F' G' :=
  ⟨T.strictness_of_target_and_leftInverse S h' h hu' hv',
    S.strictness_of_target_and_leftInverse T h h' hu hv⟩

/-- The obstruction isomorphism is constructed from the two induced
maps and their proved two-sided inverse identities. -/
def obstructionEquivOfTwoSidedInverse
    (hu : T.source.comp S.source = LinearMap.id)
    (hv : T.target.comp S.target = LinearMap.id)
    (hu' : S.source.comp T.source = LinearMap.id)
    (hv' : S.target.comp T.target = LinearMap.id) :
    f.StrictnessObstruction F G ≃ₗ[R] f'.StrictnessObstruction F' G' :=
  LinearEquiv.ofLinearMap S.obstructionMap T.obstructionMap
    (S.obstructionMap_leftInverse T hu hv)
    (S.obstructionMap_rightInverse T hu' hv')

end LinearMap.StrictnessSquare
