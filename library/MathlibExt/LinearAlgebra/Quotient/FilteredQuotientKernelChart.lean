/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.LinearAlgebra.Quotient.FilteredStrictness

/-!
# The kernel chart of a filtered quotient map

For a linear map preserving `F,G`, the kernel of `M/F → N/G` is
`f⁻¹(G)/F`. The chart below is constructed from the restriction of the
source quotient map to `f⁻¹(G)`. Its kernel and surjectivity are proved
before applying the first isomorphism theorem.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN

namespace LinearMap

variable {R : Type uR} [Ring R]
  {M : Type uM} [AddCommGroup M] [Module R M]
  {N : Type uN} [AddCommGroup N] [Module R N]
  (f : M →ₗ[R] N) (F : Submodule R M) (G : Submodule R N)
  (h : F ≤ G.comap f)

/-- Restrict the source quotient map to `f⁻¹(G)` and record that its
values lie in the kernel of the induced quotient map. -/
def preimageToQuotientKernel :
    (G.comap f) →ₗ[R] (F.mapQ G f h).ker where
  toFun x := ⟨F.mkQ (x : M), by
    change G.mkQ (f (x : M)) = 0
    exact Submodule.Quotient.mk_eq_zero.mpr x.property⟩
  map_add' x y := by
    apply Subtype.ext
    exact F.mkQ.map_add _ _
  map_smul' r x := by
    apply Subtype.ext
    exact F.mkQ.map_smul _ _

/-- The preimage-to-kernel map retains the source representative in
`M/F`. -/
theorem preimageToQuotientKernel_coe (x : G.comap f) :
    (f.preimageToQuotientKernel F G h x : M ⧸ F) = F.mkQ (x : M) := rfl

/-- Every kernel class of `M/F → N/G` has a representative in the
preimage of `G`. -/
theorem preimageToQuotientKernel_surjective :
    Function.Surjective (f.preimageToQuotientKernel F G h) := by
  intro y
  obtain ⟨x, hx⟩ := F.mkQ_surjective (y : M ⧸ F)
  have hzero : G.mkQ (f x) = 0 := by
    have hy := y.property
    rw [← hx] at hy
    exact hy
  have hg : x ∈ G.comap f := Submodule.Quotient.mk_eq_zero.mp hzero
  refine ⟨⟨x, hg⟩, ?_⟩
  apply Subtype.ext
  exact hx

/-- The kernel of the preimage-to-kernel map is `F` restricted to
`f⁻¹(G)`. -/
theorem preimageToQuotientKernel_ker :
    (f.preimageToQuotientKernel F G h).ker = F.comap (G.comap f).subtype := by
  apply Submodule.ext
  intro x
  constructor
  · intro hx
    have hz := congrArg Subtype.val hx
    exact Submodule.Quotient.mk_eq_zero.mp hz
  · intro hx
    change f.preimageToQuotientKernel F G h x = 0
    apply Subtype.ext
    exact Submodule.Quotient.mk_eq_zero.mpr hx

/-- The kernel chart is the first isomorphism theorem for the proved
surjective preimage-to-kernel map. Its domain is `f⁻¹(G)/F`. -/
def quotientKernelChart :
    ((G.comap f) ⧸ F.comap (G.comap f).subtype) ≃ₗ[R] (F.mapQ G f h).ker :=
  (Submodule.Quotient.equiv _ _ (LinearEquiv.refl R (G.comap f)) (by
      simpa using (f.preimageToQuotientKernel_ker F G h).symm)).trans
    ((f.preimageToQuotientKernel F G h).quotKerEquivOfSurjective
      (f.preimageToQuotientKernel_surjective F G h))

/-- The kernel chart sends a represented preimage class to the same
represented class in the quotient-map kernel. -/
theorem quotientKernelChart_mk (x : G.comap f) :
    f.quotientKernelChart F G h ((F.comap (G.comap f).subtype).mkQ x) =
      f.preimageToQuotientKernel F G h x := by
  simp only [quotientKernelChart, LinearEquiv.trans_apply,
    Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    LinearEquiv.refl_apply, LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- The inverse chart sends a kernel class represented by `x` back to
the class of `x` in `f⁻¹(G)/F`. -/
theorem quotientKernelChart_symm_preimage (x : G.comap f) :
    (f.quotientKernelChart F G h).symm
        (f.preimageToQuotientKernel F G h x) =
      (F.comap (G.comap f).subtype).mkQ x := by
  rw [← f.quotientKernelChart_mk F G h x]
  exact (f.quotientKernelChart F G h).symm_apply_apply _

/-- The quotient-map kernel is zero precisely when the preimage of
`G` is `F`. This is stronger than strictness when `ker f` is nonzero. -/
theorem quotientKernel_subsingleton_iff :
    Subsingleton (F.mapQ G f h).ker ↔ G.comap f = F := by
  constructor
  · intro hs
    refine le_antisymm ?_ h
    intro x hx
    letI := hs
    have hz : f.preimageToQuotientKernel F G h ⟨x, hx⟩ = 0 :=
      Subsingleton.elim _ _
    have hz' := congrArg Subtype.val hz
    exact Submodule.Quotient.mk_eq_zero.mp hz'
  · intro heq
    refine ⟨?_⟩
    intro x y
    have zero : ∀ z : (F.mapQ G f h).ker, z = 0 := by
      intro z
      obtain ⟨a, rfl⟩ := f.preimageToQuotientKernel_surjective F G h z
      apply Subtype.ext
      apply Submodule.Quotient.mk_eq_zero.mpr
      exact heq ▸ a.property
    exact (zero x).trans (zero y).symm

/-- Strictness together with a kernel contained in `F` makes the
quotient-map kernel zero. -/
theorem quotientKernel_subsingleton_of_strict (hs : f.IsStrictAt F G)
    (hk : f.ker ≤ F) : Subsingleton (F.mapQ G f h).ker := by
  apply (f.quotientKernel_subsingleton_iff F G h).mpr
  exact (f.isStrictAt_iff_preimage_eq F G h hk).mp hs

/-- Strictness and containment of the original kernel in `F` imply
injectivity of the quotient map itself. -/
theorem quotientMap_injective_of_strict (hs : f.IsStrictAt F G)
    (hk : f.ker ≤ F) : Function.Injective (F.mapQ G f h) := by
  letI := f.quotientKernel_subsingleton_of_strict F G h hs hk
  apply LinearMap.ker_eq_bot.mp
  apply Submodule.eq_bot_iff.mpr
  intro x hx
  have he : (⟨x, hx⟩ : (F.mapQ G f h).ker) = 0 := Subsingleton.elim _ _
  exact congrArg Subtype.val he

end LinearMap
