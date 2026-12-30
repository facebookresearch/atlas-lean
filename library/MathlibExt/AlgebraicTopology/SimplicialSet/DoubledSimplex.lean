/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.Algebra.Homology.SingleHomology
public import MathlibExt.AlgebraicTopology.SimplicialSet.StdSimplexHomology
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.CategoryTheory.Limits.Types.Pushouts
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

/-!
# Two simplices with a common boundary

The two top simplices have identical ordered faces. Their difference gives an extra
single-term summand of the normalized chain complex, in addition to a standard simplex.

## References

* Allen Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), §2.1,
  Example 2.5, p. 107. Page numbers refer to that edition.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex Opposite AlgebraicTopology Simplicial
open scoped Simplicial BigOperators

namespace SSet.DoubledSimplex

universe u v w

private abbrev X (n : ℕ) : SSet.{u} := Δ[n]
private abbrev inc (n : ℕ) := (boundary.{u} n).ι

/-- **Two simplices glued along their entire boundary.** Take two copies of the standard
simplicial $n$-simplex and form the pushout of the boundary inclusion with itself, identifying
corresponding boundary simplices and keeping the two interiors separate.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.5, p. 107, for the two-simplex model of the sphere. -/
@[expose]
def obj (n : ℕ) : SSet.{u} := pushout.codiagonalObj (boundary.{u} n).ι

abbrev upper (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ obj n := pushout.inl _ _
abbrev lower (n : ℕ) : (Δ[n] : SSet.{u}) ⟶ obj n := pushout.inr _ _

/-- **The fold of the doubled simplex.** The map back to the standard simplex is the
identity on both copies, so it retains the underlying simplex but forgets its side.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.5, p. 107, for the common-boundary identification. The fold
map is derived here. -/
def fold (n : ℕ) : obj.{u} n ⟶ Δ[n] := pushout.codiagonal (inc n)

/-- **Swapping the two halves of a doubled simplex.** The simplicial involution takes each
copy of the standard simplex to the other with the same vertex order and fixes each simplex
of the common boundary.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.5, p. 107, for the two copies. The involution is derived here. -/
def swap (n : ℕ) : obj.{u} n ⟶ obj n := (pushoutSymmetry (inc n) (inc n)).hom

@[reassoc (attr := simp)] lemma upper_fold (n : ℕ) : upper.{u} n ≫ fold n = 𝟙 _ :=
  pushout.inl_codiagonal _
@[reassoc (attr := simp)] lemma lower_fold (n : ℕ) : lower.{u} n ≫ fold n = 𝟙 _ :=
  pushout.inr_codiagonal _
@[reassoc (attr := simp)] lemma upper_swap (n : ℕ) : upper.{u} n ≫ swap n = lower n :=
  inl_comp_pushoutSymmetry_hom _ _
@[reassoc (attr := simp)] lemma lower_swap (n : ℕ) : lower.{u} n ≫ swap n = upper n :=
  inr_comp_pushoutSymmetry_hom _ _

private abbrev topCell (n : ℕ) : (X.{u} n) _⦋n⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)

private lemma cases_simplex {n k : ℕ} (z : (obj.{u} n) _⦋k⦌) :
    (∃ x, (upper n).app _ x = z) ∨ ∃ x, (lower n).app _ x = z :=
  Types.eq_or_eq_of_isPushout ((IsPushout.of_hasPushout (inc.{u} n) (inc.{u} n)).map
    ((evaluation _ (Type u)).obj (op ⦋k⦌))) z

private lemma glued {n k : ℕ} (x : (X.{u} n) _⦋k⦌) (hx : x ∈ (boundary n).obj _) :
    (upper n).app _ x = (lower n).app _ x :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (pushout.condition (f := inc.{u} n) (g := inc n)) (op ⦋k⦌))
    (⟨x, hx⟩ : (∂Δ[n] : SSet.{u}) _⦋k⦌)

private lemma top_distinct (n : ℕ) :
    (upper.{u} n).app _ (topCell n) ≠ (lower n).app _ (topCell n) := by
  let h := (IsPushout.of_hasPushout (inc.{u} n) (inc.{u} n)).map
    ((evaluation _ (Type u)).obj (op ⦋n⦌))
  intro e
  obtain ⟨a, ha, _⟩ := (Types.pushoutCocone_inl_eq_inr_iff_of_isColimit h.isColimit
    Subtype.val_injective (topCell n) (topCell n)).mp e
  change a.val = topCell n at ha
  have hm := a.property
  rw [ha] at hm
  exact stdSimplex.notMem_boundary n hm

private lemma nondeg_cases {n k : ℕ} (z : (obj.{u} n).nonDegenerate k) :
    (∃ x : (X n).nonDegenerate k, (lower n).app _ x.val = z.val) ∨
      (∃ x : (X n).nonDegenerate k, (upper n).app _ x.val = z.val ∧ k = n) := by
  rcases cases_simplex z.val with ⟨x, hx⟩ | ⟨x, hx⟩
  · have hy := nonDegenerate_of_app_apply (upper n) (hx.symm ▸ z.property)
    by_cases h : k = n
    · exact Or.inr ⟨⟨x, hy⟩, hx, h⟩
    · have hle := (X n).dim_lt_of_nonDegenerate ⟨x, hy⟩ (n+1)
      have hk : k < n := by omega
      exact Or.inl ⟨⟨x, hy⟩, (glued x (by rw [boundary_obj_eq_univ k n hk]; trivial)).symm.trans hx⟩
  · exact Or.inl ⟨⟨x, nonDegenerate_of_app_apply (lower n) (hx.symm ▸ z.property)⟩, hx⟩

instance (n : ℕ) : (obj.{u} n).HasDimensionLE n := by
  apply hasDimensionLT_of_isColimit (pushoutIsPushout (inc n) (inc n))
  rintro (_ | (_ | _)) <;> dsimp [inc, X] <;> infer_instance

variable {C : Type w} [Category.{v} C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

private abbrev N (n : ℕ) := (obj.{u} n).normalizedChainComplex R
private abbrev K (n : ℕ) := (X.{u} n).normalizedChainComplex R
private abbrev cell (n : ℕ) (side : X.{u} n ⟶ obj n) :=
  (obj n).ιNormalizedChainComplex (R := R) (side.app _ (topCell n))

/-- **The difference of the two top simplices.** In the normalized chains of a doubled
$n$-simplex, take the upper identity simplex with coefficient $+1$ and the lower identity
simplex with coefficient $-1$, using the same vertex order on each copy.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.5, p. 107, for the integral difference cycle. The formulation
with an arbitrary coefficient object is derived here. -/
def difference (n : ℕ) : R ⟶ ((obj.{u} n).normalizedChainComplex R).X n :=
  cell R n (upper n) - cell R n (lower n)

lemma difference_eq (n : ℕ) : difference.{u} R n =
    (obj n).ιNormalizedChainComplex ((upper n).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) -
    (obj n).ιNormalizedChainComplex ((lower n).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋n⦌))) := by
  unfold difference; rfl

private lemma delta_eq (n : ℕ) (i : Fin (n + 2)) :
    (obj.{u} (n + 1)).δ i ((upper (n + 1)).app _ (topCell _)) =
      (obj (n + 1)).δ i ((lower (n + 1)).app _ (topCell _)) := by
  change (obj (n+1)).map _ ((upper _).app _ _) = (obj _).map _ ((lower _).app _ _)
  rw [← NatTrans.naturality_apply, ← NatTrans.naturality_apply]
  apply glued
  rw [boundary_obj_eq_univ n (n+1)]; trivial

lemma difference_d (n k : ℕ) :
    difference.{u} R n ≫ ((obj n).normalizedChainComplex R).d n k = 0 := by
  by_cases h : k + 1 = n
  · subst n
    unfold difference cell
    rw [Preadditive.sub_comp, ιNormalizedChainComplex_d, ιNormalizedChainComplex_d]
    simp_rw [delta_eq]; simp
  · rw [shape _ _ _ h, comp_zero]

private abbrev T (n : ℕ) [HasZeroObject C] := (single C (.down ℕ) n).obj R

variable [HasZeroObject C]

-- The chain map carrying the single generator to the signed difference.
omit [HasZeroObject C] in
def fundamentalChain (n : ℕ) :
    haveI : HasZeroObject C :=
      (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C; hasZeroObject_of_hasInitial_object)
    (single C (.down ℕ) n).obj R ⟶ (obj.{u} n).normalizedChainComplex R :=
  haveI : HasZeroObject C :=
    (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C; hasZeroObject_of_hasInitial_object)
  mkHomFromSingle (difference R n) (fun k _ => difference_d R n k)

private def readUpper (n : ℕ) : (N.{u} R n).X n ⟶ R := by
  classical
  exact ((obj n).isColimitCofanNormalizedChainComplex R n).desc
    (Cofan.mk R (fun z => if z.val = (upper n).app _ (topCell n) then 𝟙 R else 0))

omit [HasZeroObject C] in
open scoped Classical in
private lemma readUpper_cell (n : ℕ) (z : (obj.{u} n).nonDegenerate n) :
    (obj n).ιNormalizedChainComplex z.val ≫ readUpper R n =
      if z.val = (upper n).app _ (topCell n) then 𝟙 R else 0 := by
  classical
  exact ((obj n).isColimitCofanNormalizedChainComplex R n).fac _ ⟨z⟩

private lemma nd_top (n : ℕ) (side : X.{u} n ⟶ obj n) [Mono side] :
    side.app _ (topCell n) ∈ (obj n).nonDegenerate n :=
  (nonDegenerate_iff_of_mono side _).mpr (stdSimplex.objEquiv_symm_id_mem_nonDegenerate n)

private instance (n : ℕ) : Mono (upper.{u} n) :=
  mono_of_mono_fac (upper_fold n)
private instance (n : ℕ) : Mono (lower.{u} n) :=
  mono_of_mono_fac (lower_fold n)

omit [HasZeroObject C] in
private lemma upper_read (n : ℕ) : cell.{u} R n (upper n) ≫ readUpper R n = 𝟙 R := by
  classical
  simpa [cell] using readUpper_cell R n ⟨_, nd_top n (upper n)⟩

omit [HasZeroObject C] in
private lemma lower_read (n : ℕ) : cell.{u} R n (lower n) ≫ readUpper R n = 0 := by
  classical
  simpa [cell, Ne.symm (top_distinct n)] using readUpper_cell R n ⟨_, nd_top n (lower n)⟩

private def extract (n : ℕ) : N.{u} R n ⟶ T R n :=
  mkHomToSingle (readUpper R n) fun i hi =>
    ((obj n).isZero_normalizedChainComplex_X_of_hasDimensionLT R i (n+1) (by
      change n + 1 = i at hi; omega)).eq_of_src _ _

private abbrev loMap (n : ℕ) := normalizedChainComplexMap (lower.{u} n) R
private abbrev foldMap (n : ℕ) := normalizedChainComplexMap (fold.{u} n) R

omit [HasZeroObject C] in
private lemma lo_fold (n : ℕ) : loMap.{u} R n ≫ foldMap R n = 𝟙 _ := by
  change (normalizedChainComplexFunctorObj R).map _ ≫ (normalizedChainComplexFunctorObj R).map _ = _
  rw [← Functor.map_comp, lower_fold]
  exact (normalizedChainComplexFunctorObj R).map_id _

private lemma fundamental_self (n : ℕ) :
    fundamentalChain.{u} R n ≫ extract R n = 𝟙 _ := by
  apply from_single_hom_ext
  simp only [comp_f, fundamentalChain, extract, mkHomFromSingle_f, mkHomToSingle_f,
    Category.assoc]
  rw [← Category.assoc (difference R n), difference, Preadditive.sub_comp, upper_read,
    lower_read, sub_zero, Category.id_comp, Iso.hom_inv_id]; rfl

omit [HasZeroObject C] in
private lemma fundamental_fold (n : ℕ) : fundamentalChain.{u} R n ≫ foldMap R n = 0 := by
  have : HasZeroObject C :=
    (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C; hasZeroObject_of_hasInitial_object)
  apply from_single_hom_ext
  simp only [comp_f, fundamentalChain, mkHomFromSingle_f, Category.assoc, difference, cell,
    Preadditive.sub_comp, foldMap, ι_normalizedChainComplexMap_f]
  have hu := ConcreteCategory.congr_hom (NatTrans.congr_app (upper_fold.{u} n) _) (topCell n)
  have hl := ConcreteCategory.congr_hom (NatTrans.congr_app (lower_fold.{u} n) _) (topCell n)
  change (fold n).app _ ((upper n).app _ (topCell n)) = topCell n at hu
  change (fold n).app _ ((lower n).app _ (topCell n)) = topCell n at hl
  rw [hu, hl, sub_self, comp_zero]; rfl

private lemma lower_extract (n : ℕ) : loMap.{u} R n ≫ extract R n = 0 := by
  apply to_single_hom_ext
  apply (X n).normalizedChainComplex_hom_ext; intro x hx
  rw [stdSimplex.nonDegenerate_top_dim] at hx
  obtain rfl : x = topCell n := hx
  simp only [comp_f, extract, mkHomToSingle_f, loMap, ι_normalizedChainComplexMap_f_assoc]
  change cell R n (lower n) ≫ readUpper R n ≫ _ = _
  rw [← Category.assoc, lower_read, zero_comp]; simp

private lemma complementary (n : ℕ) : foldMap.{u} R n ≫ loMap R n +
    extract R n ≫ fundamentalChain R n = 𝟙 _ := by
  let b := foldMap.{u} R n ≫ loMap R n + extract R n ≫ fundamentalChain R n
  have hl : loMap R n ≫ b = loMap R n := by
    simp only [b, Preadditive.comp_add, ← Category.assoc, lo_fold, lower_extract,
      Category.id_comp, zero_comp, add_zero]
  apply HomologicalComplex.hom_ext; intro k
  apply (obj n).normalizedChainComplex_hom_ext; intro z hz
  rcases nondeg_cases ⟨z, hz⟩ with ⟨x, rfl⟩ | ⟨⟨x, hx⟩, h, hk⟩
  · change (obj n).ιNormalizedChainComplex ((lower n).app _ x.val) ≫ b.f k = _
    rw [← ι_normalizedChainComplexMap_f (lower n) R x.val, Category.assoc]
    change (X n).ιNormalizedChainComplex x.val ≫ (loMap R n ≫ b).f k = _
    rw [hl]; simp [loMap]
  · subst k
    rw [stdSimplex.nonDegenerate_top_dim] at hx
    have he : x = topCell n := hx
    change (upper n).app _ x = z at h
    rw [he] at h
    subst z
    have hf := ConcreteCategory.congr_hom (NatTrans.congr_app (upper_fold.{u} n) _) (topCell n)
    change (fold n).app _ ((upper n).app _ (topCell n)) = topCell n at hf
    simp only [add_f_apply, comp_f, Preadditive.comp_add, foldMap, loMap,
      ι_normalizedChainComplexMap_f_assoc, hf, ι_normalizedChainComplexMap_f, extract,
      fundamentalChain, mkHomToSingle_f, mkHomFromSingle_f, Category.assoc, Iso.inv_hom_id_assoc,
      id_f, Category.comp_id]
    change cell R n (lower n) + cell R n (upper n) ≫ readUpper R n ≫ difference R n = _
    rw [← Category.assoc, upper_read, Category.id_comp, difference]; abel

omit [HasZeroObject C] in
/-- **The normalized chains of a doubled simplex split off its difference cell.** In a
preadditive category with coproducts, which already supply the zero object and the binary
biproducts used here, the normalized chains of the double of an $n$-simplex with
coefficients $R$ are isomorphic to the direct sum of the normalized chains of one simplex
and $R$ in degree $n$. The forward maps from the two summands are inclusion of the lower
copy and the upper-minus-lower difference.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.5, p. 107, identifies the integral top cycle with the
difference of the two cells. The full chain splitting with these coefficients is derived here. -/
def chainSplitting (n : ℕ) :
    haveI : HasZeroObject C :=
      (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C; hasZeroObject_of_hasInitial_object)
    haveI : HasBinaryBiproducts (ChainComplex C ℕ) :=
      (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C;
       HasBinaryBiproducts.of_hasBinaryCoproducts)
    ((Δ[n] : SSet.{u}).normalizedChainComplex R ⊞ (single C (.down ℕ) n).obj R) ≅
      (obj n).normalizedChainComplex R :=
  haveI : HasZeroObject C :=
    (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C; hasZeroObject_of_hasInitial_object)
  haveI : HasBinaryBiproducts (ChainComplex C ℕ) :=
    (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C;
     HasBinaryBiproducts.of_hasBinaryCoproducts)
  { hom := biprod.desc (loMap R n) (fundamentalChain R n)
    inv := biprod.lift (foldMap R n) (extract R n)
    hom_inv_id := by
      apply biprod.hom_ext <;> apply biprod.hom_ext' <;>
        simp [Category.assoc, lo_fold, lower_extract, fundamental_fold, fundamental_self]
    inv_hom_id := by rw [biprod.lift_desc, complementary] }

@[simp] lemma swap_squared (n : ℕ) : swap.{u} n ≫ swap n = 𝟙 _ := by
  apply pushout.hom_ext
  · change upper n ≫ (swap n ≫ swap n) = upper n ≫ 𝟙 _
    rw [← Category.assoc, upper_swap, lower_swap, Category.comp_id]
  · change lower n ≫ (swap n ≫ swap n) = lower n ≫ 𝟙 _
    rw [← Category.assoc, lower_swap, upper_swap, Category.comp_id]

/-- **The two nondegenerate top simplices of the double.** In the double of the standard
$n$-simplex the nondegenerate $n$-simplices are exactly the distinct upper and lower images
of the identity simplex. This includes the two vertices when $n=0$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.5, p. 107, for the two top simplices. -/
theorem top_simplices (n : ℕ) : let t := stdSimplex.objEquiv.{u}.symm (𝟙 ⦋n⦌)
    (upper n).app _ t ≠ (lower n).app _ t ∧
      (obj n).nonDegenerate n = {(upper n).app _ t, (lower n).app _ t} := by
  dsimp only
  refine ⟨top_distinct n, Set.ext (fun z => ?_)⟩
  constructor
  · intro hz
    rcases nondeg_cases ⟨z, hz⟩ with ⟨⟨x, hx⟩, h⟩ | ⟨⟨x, hx⟩, h, _⟩
    · rw [stdSimplex.nonDegenerate_top_dim] at hx
      obtain rfl : x = topCell n := hx
      exact Or.inr h.symm
    · rw [stdSimplex.nonDegenerate_top_dim] at hx
      obtain rfl : x = topCell n := hx
      exact Or.inl h.symm
  · rintro (rfl | h)
    · exact nd_top n (upper n)
    · obtain rfl : z = (lower n).app _ (topCell n) := h
      exact nd_top n (lower n)

omit [HasZeroObject C] in
@[reassoc (attr := simp)] lemma lower_splitting (n : ℕ) :
    haveI : HasZeroObject C :=
      (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C; hasZeroObject_of_hasInitial_object)
    haveI : HasBinaryBiproducts (ChainComplex C ℕ) :=
      (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C;
       HasBinaryBiproducts.of_hasBinaryCoproducts)
    biprod.inl ≫ (chainSplitting.{u} R n).hom = normalizedChainComplexMap (lower n) R := by
  have : HasZeroObject C :=
    (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C; hasZeroObject_of_hasInitial_object)
  have : HasBinaryBiproducts (ChainComplex C ℕ) :=
    (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C;
     HasBinaryBiproducts.of_hasBinaryCoproducts)
  unfold chainSplitting; apply biprod.inl_desc

omit [HasZeroObject C] in
@[reassoc (attr := simp)]
lemma difference_splitting (n : ℕ) :
    haveI : HasZeroObject C :=
      (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C; hasZeroObject_of_hasInitial_object)
    haveI : HasBinaryBiproducts (ChainComplex C ℕ) :=
      (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C;
       HasBinaryBiproducts.of_hasBinaryCoproducts)
    biprod.inr ≫ (chainSplitting.{u} R n).hom = fundamentalChain R n := by
  have : HasZeroObject C :=
    (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C; hasZeroObject_of_hasInitial_object)
  have : HasBinaryBiproducts (ChainComplex C ℕ) :=
    (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C;
     HasBinaryBiproducts.of_hasBinaryCoproducts)
  unfold chainSplitting; apply biprod.inr_desc

private abbrev ordCell (n : ℕ) (side : X.{u} n ⟶ obj n) :=
  (obj n).ιChainComplex (R := R) (side.app _ (topCell n))

omit [HasZeroObject C] in
private lemma ordinary_cycle (n k : ℕ) :
    (ordCell.{u} R n (upper n) - ordCell R n (lower n)) ≫ ((obj n).chainComplex R).d n k = 0 := by
  by_cases h : k + 1 = n
  · subst n
    simp only [ordCell, Preadditive.sub_comp, ιChainComplex_d, delta_eq, sub_self]
  · rw [shape _ _ _ h, comp_zero]

private def ordinaryChain (n : ℕ) : T R n ⟶ (obj.{u} n).chainComplex R :=
  mkHomFromSingle (ordCell R n (upper n) - ordCell R n (lower n)) (fun k _ => ordinary_cycle R n k)

private lemma ordinaryChain_toNormal (n : ℕ) : ordinaryChain.{u} R n ≫
    (obj n).toNormalizedChainComplex R = fundamentalChain R n := by
  apply from_single_hom_ext
  simp only [comp_f, ordinaryChain, fundamentalChain, mkHomFromSingle_f, Category.assoc,
    Preadditive.sub_comp, ordCell, ιChainComplex_toNormalizedChainComplex_f]; rfl

variable [CategoryWithHomology C]

private abbrev normIso (Y : SSet.{u}) (k : ℕ) :
    Y.homology R k ≅ (Y.normalizedChainComplex R).homology k :=
  asIso (HomologicalComplex.homologyMap (Y.toNormalizedChainComplex R) k)

omit [HasZeroObject C] in
private lemma norm_naturality {Y Z : SSet.{u}} (f : Y ⟶ Z) (k : ℕ) :
    SSet.homologyMap f R k ≫ (normIso R Z k).hom = (normIso R Y k).hom ≫
      HomologicalComplex.homologyMap (normalizedChainComplexMap f R) k := by
  change HomologicalComplex.homologyMap _ _ ≫ HomologicalComplex.homologyMap _ _ =
    HomologicalComplex.homologyMap _ _ ≫ HomologicalComplex.homologyMap _ _
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    toNormalizedChainComplex_normalizedChainComplexMap]

omit [HasZeroObject C] in
private lemma simplex_acyclic (n k : ℕ) : IsZero ((K.{u} R n).homology (k + 1)) := by
  apply IsZero.of_iso _ (normIso R (X n) _).symm
  exact stdSimplex.isZero_homology_succ R n k

private lemma decomposition_homology (n k : ℕ) :
    HomologicalComplex.homologyMap (foldMap.{u} R n) k ≫
      HomologicalComplex.homologyMap (loMap R n) k +
      HomologicalComplex.homologyMap (extract R n) k ≫
      HomologicalComplex.homologyMap (fundamentalChain R n) k = 𝟙 _ := by
  rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
    ← homologyMap_add, complementary, HomologicalComplex.homologyMap_id]

private instance top_iso (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (fundamentalChain.{u} R (n+1)) (n+1)) := by
  refine ⟨⟨HomologicalComplex.homologyMap (extract R (n+1)) (n+1), ?_, ?_⟩⟩
  · rw [← HomologicalComplex.homologyMap_comp, fundamental_self, HomologicalComplex.homologyMap_id]
  · have h := decomposition_homology.{u} R (n+1) (n+1)
    rwa [(simplex_acyclic R (n+1) n).eq_zero_of_tgt (HomologicalComplex.homologyMap _ _),
      zero_comp, zero_add] at h

private def topCycle (n : ℕ) : R ⟶ (N.{u} R (n + 1)).cycles (n + 1) :=
  (singleObjCyclesSelfIso (.down ℕ) (n + 1) R).inv ≫ cyclesMap (fundamentalChain R (n + 1)) _

private instance topCycle_isIso (n : ℕ) : IsIso (topCycle.{u} R n) := by
  let j := n + 1
  let K := N.{u} R j
  have : IsIso (K.homologyπ j) := K.isIso_homologyπ (j + 1) j (by simp) <|
    ((obj j).isZero_normalizedChainComplex_X_of_hasDimensionLT R (j+1) (j+1)).eq_of_src _ _
  apply IsIso.of_isIso_fac_right (f := K.homologyπ j)
    (h := (singleObjHomologySelfIso (.down ℕ) j R).inv ≫
      HomologicalComplex.homologyMap (fundamentalChain R j) j)
  change (_ ≫ cyclesMap _ _) ≫ _ = _
  rw [Category.assoc, ← homologyπ_naturality, ← Category.assoc,
    singleObjCyclesSelfIso_inv_homologyπ]

omit [HasZeroObject C] in
/-- **The kernel of the top normalized boundary of the doubled simplex.** In positive
dimension the cycles in the top normalized chain group are exactly one copy of the
coefficients: the isomorphism into cycles followed by their inclusion is the upper cell
minus the lower cell, with the same order on both sets of vertices.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.5, p. 107, identifies the kernel of the integral boundary.
The statement with a coefficient object is derived here. -/
def topCyclesIso (n : ℕ) : R ≅ ((obj.{u} (n + 1)).normalizedChainComplex R).cycles (n + 1) :=
  haveI : HasZeroObject C :=
    (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C; hasZeroObject_of_hasInitial_object)
  asIso (topCycle R n)

omit [HasZeroObject C] in
@[reassoc] lemma topCyclesIso_hom_i (n : ℕ) : (topCyclesIso.{u} R n).hom ≫
    ((obj (n + 1)).normalizedChainComplex R).iCycles (n + 1) = difference R (n + 1) := by
  have : HasZeroObject C :=
    (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C; hasZeroObject_of_hasInitial_object)
  simp [topCyclesIso, topCycle, cyclesMap_i, fundamentalChain]

private instance ordinary_top_iso (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap (ordinaryChain.{u} R (n + 1)) (n + 1)) := by
  apply IsIso.of_isIso_fac_right (f := (normIso R (obj (n + 1)) (n + 1)).hom)
    (h := HomologicalComplex.homologyMap (fundamentalChain R (n + 1)) (n + 1))
  change HomologicalComplex.homologyMap _ _ ≫ HomologicalComplex.homologyMap _ _ = _
  rw [← HomologicalComplex.homologyMap_comp, ordinaryChain_toNormal]

omit [HasZeroObject C] in
/-- **The upper-minus-lower class generates the top homology of the doubled simplex.** For
$n>0$ the simplicial homology in degree $n$ of two standard $n$-simplices glued along
their common boundary is isomorphic to the coefficient object $R$. In the direction from
$R$ to homology the generator is the upper simplex minus the lower simplex in the common
vertex order.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.5, p. 107, for integral coefficients. The formulation for
coefficient objects of preadditive categories with homology and coproducts is derived here. -/
def topClassIso (n : ℕ) : R ≅ (obj.{u} (n + 1)).homology R (n + 1) :=
  haveI : HasZeroObject C :=
    (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C; hasZeroObject_of_hasInitial_object)
  (singleObjHomologySelfIso (.down ℕ) (n+1) R).symm ≪≫
    asIso (HomologicalComplex.homologyMap (ordinaryChain R (n + 1)) (n + 1))

omit [HasZeroObject C] in
/-- **Images of the difference generator are represented by the two image simplices.**
For a simplicial map from the double of a positive-dimensional simplex to any simplicial
set, the image of the top class is the homology class of the image upper simplex minus the
image lower simplex, in ordinary simplicial chains. Neither image need be nondegenerate.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.5, p. 107, for the integral difference representative, and
Proposition 2.9, p. 111, for maps on homology. The coefficient-object formula is derived here. -/
theorem map_topClass {Y : SSet.{u}} (n : ℕ) (f : obj (n + 1) ⟶ Y) :
    ∃ c : R ⟶ (Y.chainComplex R).cycles (n + 1),
      c ≫ (Y.chainComplex R).iCycles (n + 1) =
        Y.ιChainComplex (f.app _ ((upper _).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋n+1⦌)))) -
        Y.ιChainComplex (f.app _ ((lower _).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋n+1⦌)))) ∧
      (topClassIso R n).hom ≫ SSet.homologyMap f R (n + 1) =
        c ≫ (Y.chainComplex R).homologyπ (n + 1) := by
  have : HasZeroObject C :=
    (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C; hasZeroObject_of_hasInitial_object)
  let g := ordinaryChain R (n + 1) ≫ chainComplexMap f R
  let j := (singleObjCyclesSelfIso (.down ℕ) (n+1) R).inv
  refine ⟨j ≫ cyclesMap g (n + 1), ?_, ?_⟩
  · rw [Category.assoc, cyclesMap_i]
    simp only [j, g, comp_f, ordinaryChain, mkHomFromSingle_f, Category.assoc,
      singleObjCyclesSelfIso_inv_iCycles_assoc, Iso.inv_hom_id_assoc,
      Preadditive.sub_comp, ordCell, ι_chainComplexMap_f]
  · change ((singleObjHomologySelfIso (.down ℕ) (n+1) R).inv ≫
        HomologicalComplex.homologyMap (ordinaryChain R (n+1)) _) ≫
        HomologicalComplex.homologyMap (chainComplexMap f R) _ = _
    rw [Category.assoc, ← HomologicalComplex.homologyMap_comp]
    rw [← singleObjCyclesSelfIso_inv_homologyπ, Category.assoc, homologyπ_naturality]
    simp [g, j]

omit [CategoryWithHomology C] [HasZeroObject C] in
private lemma fundamental_swap (n : ℕ) : fundamentalChain.{u} R n ≫
    normalizedChainComplexMap (swap n) R = -fundamentalChain R n := by
  have : HasZeroObject C :=
    (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C; hasZeroObject_of_hasInitial_object)
  apply from_single_hom_ext
  have hu := ConcreteCategory.congr_hom (NatTrans.congr_app (upper_swap.{u} n) _) (topCell n)
  have hl := ConcreteCategory.congr_hom (NatTrans.congr_app (lower_swap.{u} n) _) (topCell n)
  change (swap n).app _ ((upper n).app _ (topCell n)) = (lower n).app _ (topCell n) at hu
  change (swap n).app _ ((lower n).app _ (topCell n)) = (upper n).app _ (topCell n) at hl
  simp only [comp_f, neg_f_apply, fundamentalChain, mkHomFromSingle_f, Category.assoc, difference,
    cell, Preadditive.sub_comp, ι_normalizedChainComplexMap_f, hu, hl, ← Preadditive.comp_neg,
    neg_sub]

omit [HasZeroObject C] in
/-- **Interchanging the two top simplices reverses the top homology class.** In every
positive dimension the simplicial involution swapping the upper and lower copies and
fixing their common boundary acts by minus the identity on top simplicial homology.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.5, p. 107, identifies the integral difference generator.
The action of the swap with arbitrary coefficients is derived here. -/
theorem homologyMap_swap (n : ℕ) : SSet.homologyMap (swap.{u} (n+1)) R (n+1) = -𝟙 _ := by
  have : HasZeroObject C :=
    (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C; hasZeroObject_of_hasInitial_object)
  let e := normIso R (obj.{u} (n+1)) (n+1)
  apply (cancel_mono e.hom).mp
  rw [norm_naturality, Preadditive.neg_comp, Category.id_comp]
  have hn : HomologicalComplex.homologyMap (normalizedChainComplexMap (swap.{u} (n+1)) R) (n+1) =
      -𝟙 _ := by
    apply (cancel_epi (HomologicalComplex.homologyMap (fundamentalChain R (n+1)) (n+1))).mp
    rw [← HomologicalComplex.homologyMap_comp, fundamental_swap, homologyMap_neg,
      Preadditive.comp_neg, Category.comp_id]
  simp [hn, e]

private def offDegreeIso {n k : ℕ} (h : k ≠ n) :
    (N.{u} R n).homology k ≅ (K R n).homology k where
  hom := HomologicalComplex.homologyMap (foldMap R n) k
  inv := HomologicalComplex.homologyMap (loMap R n) k
  hom_inv_id := by
    have e := decomposition_homology.{u} R n k
    rwa [(isZero_single_obj_homology (.down ℕ) n R k h).eq_zero_of_tgt
      (HomologicalComplex.homologyMap (extract R n) k), zero_comp, add_zero] at e
  inv_hom_id := by
    rw [← HomologicalComplex.homologyMap_comp, lo_fold, HomologicalComplex.homologyMap_id]

omit [HasZeroObject C] in
/-- **Folding the doubled simplex preserves homology away from its top degree.** If $k\ne n$,
identifying the two copies of the doubled $n$-simplex induces an isomorphism on degree-$k$
simplicial homology, with inverse induced by including the lower copy.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.5, p. 107, for the model and the top cycle. The off-degree
fold isomorphism is derived here. -/
def foldHomologyIso {n k : ℕ} (h : k ≠ n) :
    (obj.{u} n).homology R k ≅ (Δ[n] : SSet.{u}).homology R k :=
  haveI : HasZeroObject C :=
    (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C; hasZeroObject_of_hasInitial_object)
  normIso R _ k ≪≫ offDegreeIso R h ≪≫ (normIso R _ k).symm

omit [HasZeroObject C] in
lemma foldHomologyIso_hom {n k : ℕ} (h : k ≠ n) :
    (foldHomologyIso.{u} R h).hom = SSet.homologyMap (fold n) R k := by
  have : HasZeroObject C :=
    (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C; hasZeroObject_of_hasInitial_object)
  apply (cancel_mono (normIso R (X n) k).hom).mp
  rw [norm_naturality]
  simp [foldHomologyIso, offDegreeIso, foldMap]

omit [HasZeroObject C] in
lemma foldHomologyIso_inv {n k : ℕ} (h : k ≠ n) :
    (foldHomologyIso.{u} R h).inv = SSet.homologyMap (lower n) R k := by
  apply (cancel_mono (foldHomologyIso R h).hom).mp
  rw [Iso.inv_hom_id, foldHomologyIso_hom, ← SSet.homologyMap_comp, lower_fold, SSet.homologyMap_id]

omit [HasZeroObject C] in
/-- **The remaining homology groups of a positive-dimensional doubled simplex.** Its
ordinary zeroth simplicial homology is isomorphic to the coefficients. In every positive
degree other than the simplex dimension the homology object is zero.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.5, p. 107, for the two top simplices glued along their boundary
and the integral top-degree calculation. The remaining simplicial homology is derived here. -/
theorem remainingHomology (n : ℕ) : Nonempty ((obj.{u} (n + 1)).homology R 0 ≅ R) ∧
    ∀ k, k + 1 ≠ n + 1 → IsZero ((obj.{u} (n + 1)).homology R (k + 1)) := by
  refine ⟨⟨foldHomologyIso R (Nat.succ_ne_zero n).symm ≪≫ asIso ((X (n+1)).homology₀ε R)⟩,
    fun k hk => ?_⟩
  exact (simplex_acyclic R (n+1) k).of_iso (foldHomologyIso R hk ≪≫ normIso R _ _)

omit [HasZeroObject C] in
/-- **In dimension zero the double has two ordinary homology summands.** Gluing two
zero-simplices along their empty boundary gives ordinary zeroth simplicial homology
$R\oplus R$, not just the one coefficient summand generated by the difference.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.5, p. 107, for the gluing, and Proposition 2.7, p. 109,
for ordinary zeroth singular homology. The simplicial zero-dimensional case is derived here. -/
def zeroDoubleHomologyIso :
    haveI : HasBinaryBiproducts C :=
      (haveI := hasFiniteCoproducts_of_hasCoproducts.{u} C;
       HasBinaryBiproducts.of_hasBinaryCoproducts)
    (obj.{u} 0).homology R 0 ≅ R ⊞ R := by
  have : HasFiniteCoproducts C := hasFiniteCoproducts_of_hasCoproducts.{u} C
  have : HasBinaryBiproducts C := HasBinaryBiproducts.of_hasBinaryCoproducts
  have : HasZeroObject C := hasZeroObject_of_hasInitial_object
  have : HasBinaryBiproducts (ChainComplex C ℕ) := HasBinaryBiproducts.of_hasBinaryCoproducts
  let F := HomologicalComplex.homologyFunctor C (.down ℕ) 0
  letI : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  let e : (K.{u} R 0).homology 0 ≅ R := (normIso R (X 0) 0).symm ≪≫ asIso ((X 0).homology₀ε R)
  exact normIso R _ _ ≪≫ F.mapIso (chainSplitting R 0).symm ≪≫ F.mapBiprod _ _ ≪≫
    biprod.mapIso e (singleObjHomologySelfIso _ _ _)

end SSet.DoubledSimplex
