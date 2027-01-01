/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.TotalPrefixZeroTerms
public import MathlibExt.Algebra.Homology.TensorSignsDownInt
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public meta import Lean.Elab.Tactic.Omega

/-!
# Vanishing of high product-prefix tails in a fixed degree

If all omitted cells in a total degree are zero, the prefix projector in that
term is the identity. The actual product-prefix projection is therefore an
isomorphism at that degree, and its kernel and the kernel's homology vanish
there. An integer lower bound on the first coordinates gives this condition
on every diagonal at the corresponding prefix cut.
-/

@[expose] public noncomputable section

namespace HomologicalComplex₂

open CategoryTheory CategoryTheory.Limits

section

variable {D : Type*} [Category* D] [Abelian D]
  {I₁ I₁₂ : Type*} {c₁ : ComplexShape I₁}
  (K : HomologicalComplex₂ Dᵒᵖ c₁ (ComplexShape.down ℤ))
  (c₁₂ : ComplexShape I₁₂) [TotalComplexShape c₁ (ComplexShape.down ℤ) c₁₂]
  [DecidableEq I₁₂] [K.HasTotal c₁₂]

/-- In a degree where the omitted cells vanish, the actual prefix projector is the identity. -/
lemma totalPrefixProjector_eq_id_of_discarded_isZero (N : ℤ) (n : I₁₂)
    (hz : ∀ (i : I₁) (j : ℤ), ComplexShape.π c₁ (ComplexShape.down ℤ) c₁₂ (i, j) = n →
      N < j → IsZero ((K.X i).X j)) :
    K.totalTermProjector c₁₂ (fun j : ℤ => j ≤ N) n = 𝟙 ((K.total c₁₂).X n) := by
  apply HomologicalComplex₂.total.hom_ext (K := K) (c₁₂ := c₁₂)
  intro i j hij
  let ι : (K.X i).X j ⟶ (K.total c₁₂).X n := K.ιTotal c₁₂ i j n hij
  change ι ≫ K.totalTermProjector c₁₂ (fun t : ℤ => t ≤ N) n = ι ≫ 𝟙 _
  by_cases hj : j ≤ N
  · exact Eq.trans (K.ι_totalTermProjector_of_keep c₁₂ (fun t : ℤ => t ≤ N) n i j hij hj)
      (Category.comp_id ι).symm
  · have hι : ι = 0 := (hz i j hij (lt_of_not_ge hj)).eq_of_src ι 0
    exact Eq.trans (K.ι_totalTermProjector_of_not_keep c₁₂ (fun t : ℤ => t ≤ N) n i j hij hj)
      (Eq.trans (Category.comp_id ι) hι).symm

/-- The actual tail term is zero when the omitted cells of its diagonal are zero. -/
theorem productPrefixTail_X_isZero_of_discarded_isZero (N : ℤ) (n : I₁₂)
    (hz : ∀ (i : I₁) (j : ℤ), ComplexShape.π c₁ (ComplexShape.down ℤ) c₁₂ (i, j) = n →
      N < j → IsZero ((K.X i).X j)) :
    IsZero ((K.productPrefixTail c₁₂ N).X n) := by
  let e : (K.totalPrefixComplex c₁₂ N).X n ≅ (K.total c₁₂).X n :=
    { hom := (K.totalPrefixInclusion c₁₂ N).f n
      inv := K.totalPrefixTermRetraction c₁₂ N n
      hom_inv_id := K.totalPrefixInclusion_retraction c₁₂ N n
      inv_hom_id := Eq.trans (K.totalPrefixRetraction_inclusion c₁₂ N n)
        (K.totalPrefixProjector_eq_id_of_discarded_isZero c₁₂ N n hz) }
  let T := K.productPrefixTail c₁₂ N
  let L := K.productTotalComplex c₁₂
  let P := K.productPrefixComplex c₁₂ N
  let f : L ⟶ P := K.productPrefixProjection c₁₂ N
  let g : T ⟶ L := K.productPrefixTailInclusion c₁₂ N
  let fn : L.X n ⟶ P.X n := f.f n
  let gn : T.X n ⟶ L.X n := g.f n
  letI : IsIso fn := by
    change IsIso e.unop.hom
    infer_instance
  letI : Mono g := inferInstanceAs (Mono (kernel.ι f))
  letI : Mono gn := inferInstanceAs (Mono (g.f n))
  have hgf : g ≫ f = 0 := kernel.condition f
  have h : gn ≫ fn = 0 := congrArg (fun a : T ⟶ P => a.f n) hgf
  have hzero : (0 : T.X n ⟶ L.X n) ≫ fn = 0 := Limits.zero_comp
  have hg : gn = 0 := (cancel_mono fn).1 (Eq.trans h hzero.symm)
  refine (IsZero.iff_id_eq_zero (T.X n)).2 ((cancel_mono gn).1 ?_)
  have hzero' : (0 : T.X n ⟶ T.X n) ≫ gn = 0 := Limits.zero_comp
  exact Eq.trans (Category.id_comp gn) (Eq.trans hg hzero'.symm)

/-- A vanished tail term also has zero homology at that degree. -/
theorem productPrefixTail_homology_isZero_of_discarded_isZero (N : ℤ) (n : I₁₂)
    (hz : ∀ (i : I₁) (j : ℤ), ComplexShape.π c₁ (ComplexShape.down ℤ) c₁₂ (i, j) = n →
      N < j → IsZero ((K.X i).X j)) :
    IsZero ((K.productPrefixTail c₁₂ N).homology n) :=
  ShortComplex.isZero_homology_of_isZero_X₂ ((K.productPrefixTail c₁₂ N).sc n)
    (K.productPrefixTail_X_isZero_of_discarded_isZero c₁₂ N n hz)

end

/-- A lower bound `b` on the first coordinates makes the tail at cut `N`
vanish in homology degree `n` once `n - b ≤ N`. -/
theorem productPrefixTail_homology_isZero_of_horizontal_lower_bound
    {D : Type*} [Category* D] [Abelian D]
    (K : HomologicalComplex₂ Dᵒᵖ (ComplexShape.down ℤ) (ComplexShape.down ℤ))
    [K.HasTotal (ComplexShape.down ℤ)] {b N n : ℤ}
    (hz : ∀ i j : ℤ, i < b → IsZero ((K.X i).X j)) (hN : n - b ≤ N) :
    IsZero ((K.productPrefixTail (ComplexShape.down ℤ) N).homology n) := by
  apply K.productPrefixTail_homology_isZero_of_discarded_isZero (ComplexShape.down ℤ) N n
  intro i j hij hj
  have hdiagonal : i + j = n := hij
  exact hz i j (by omega)

end HomologicalComplex₂
