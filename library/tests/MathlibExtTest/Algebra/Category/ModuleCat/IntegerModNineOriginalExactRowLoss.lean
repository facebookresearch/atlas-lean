/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.Algebra.Category.ModuleCat.IntegerToModNineKernelComparisonLoss
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-!
# Original exact-row failure under integer-to-Mod9 scalar extension

The original row ℤ --3→ ℤ → coker(3) is short exact. Its actual
scalar extension along ℤ → ZMod9 fails short exactness because the
original first map acquires the nonzero kernel class 3 ⊗ 1. This
distinguishes preservation of cokernels by a left adjoint from
preservation of the whole original short exact row.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace IntegerModNineOriginalExactRowLoss

open CategoryTheory CategoryTheory.Limits
open IntegerToModNineKernelComparisonLoss

/-- The original row has first map f=3 on ℤ and second map the native
cokernel projection. Its zero composition is the native cokernel condition. -/
abbrev row : ShortComplex (ModuleCat ℤ) := ShortComplex.cokernelSequence f

/-- The original row is short exact: f is the original monic integer
map and its native cokernel projection is epic. Exactness follows from
the actual native cokernel universal property, not an assumed row model. -/
lemma row_shortExact : row.ShortExact := by
  refine ⟨?_, ?_, ?_⟩
  · exact ShortComplex.cokernelSequence_exact f
  · exact IntegerToModNineKernelComparisonLoss.original_mono
  · infer_instance

/-- The scalar-extension functor preserves zero morphisms by its
actual tensor maps. This local datum permits formation of the original
mapped row and does not assert that it is exact. -/
local instance : (ModuleCat.extendScalars σ).PreservesZeroMorphisms where
  map_zero X Y := by
    apply ModuleCat.ExtendScalars.hom_ext
    intro x
    simp only [ModuleCat.ExtendScalars.map_tmul, ModuleCat.hom_zero,
      LinearMap.zero_apply, TensorProduct.tmul_zero]

/-- The actual mapped row fails short exactness. Its first map is
precisely the scalar extension of the original f, which kills the
nonzero tensor class k from the native kernel comparison client. -/
lemma mapped_row_not_shortExact : ¬ (row.map (ModuleCat.extendScalars σ)).ShortExact := by
  intro h
  apply IntegerToModNineKernelComparisonLoss.extended_f_not_mono
  exact h.mono_f

/-- The original mapped cokernel projection remains epic under scalar
extension, since extension is a native left adjoint and preserves the
actual cokernel. The failure of the whole row is therefore at its
original first map, as the nonzero kernel witness explicitly proves. -/
lemma mapped_last_map_epi : Epi ((ModuleCat.extendScalars σ).map row.g) := by
  exact Cofork.IsColimit.epi
    (isColimitOfHasCokernelOfPreservesColimit (ModuleCat.extendScalars σ) f)

end IntegerModNineOriginalExactRowLoss
