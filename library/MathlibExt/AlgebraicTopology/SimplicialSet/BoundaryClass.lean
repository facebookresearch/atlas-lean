/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Relative
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Nondegenerate
import Mathlib.CategoryTheory.Limits.Preserves.SigmaConst
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import MathlibExt.AlgebraicTopology.SimplicialSet.StdSimplexContraction
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance

/-!
# The relative fundamental class of a simplicial cell

In the standard simplicial set and its boundary, the identity simplex determines the top
relative class. Its connecting image is represented by the alternating sum of the actual
facets. We use the ordinary (unnormalized) relative chain complex; degrees above the cell
can still contain degenerate chains.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  Example 2.23, p. 125 (the geometric simplex relative to its boundary); p. 105 (signs of
  faces). Page numbers here are those of that edition. We derive the simplicial-set version.
-/

public noncomputable section

open CategoryTheory Limits HomologicalComplex Opposite Preadditive
open scoped Simplicial

universe u v w

namespace SSet.stdSimplex

section Chains

variable {C : Type w} [Category.{v} C] [Preadditive C] [HasCoproducts.{u} C] (R : C)

private abbrev X (n : ℕ) : SSet.{u} := Δ[n]
private abbrev B (n : ℕ) : SSet.{u} := boundary n
private abbrev P (n : ℕ) := (boundary.{u} n).pair
private abbrev K (n : ℕ) := (P.{u} n).chainComplex R
private abbrev π (n : ℕ) : (X.{u} n).chainComplex R ⟶ K R n := (P n).chainComplexπ R
private instance epi_π (n k : ℕ) : Epi ((π R n).f k) :=
  inferInstanceAs (Epi (((boundary n).pair.chainComplexπ R).f k))

private abbrev topCell (n : ℕ) : Δ[n] _⦋n⦌ := objEquiv.{u}.symm (𝟙 ⦋n⦌)

private abbrev inc (n k : ℕ) := (boundary.{u} n).ι.app (op ⦋k⦌)
private abbrev idx (n k : ℕ) := (Set.range (inc.{u} n k))ᶜ

private def coords (n k : ℕ) :
    ((boundary.{u} n).pair.chainComplex R).X k ≅ ∐ fun _ : idx n k ↦ R :=
  ((boundary n).pair.isColimitCokernelCoforkChainComplexX R k).coconePointUniqueUpToIso
    (isColimitSigmaConstCokernelCofork R (inc n k))

private lemma quot_coords (n k : ℕ) :
    ((boundary.{u} n).pair.chainComplexπ R).f k ≫ (coords R n k).hom =
      (sigmaConstCokernelCofork R (inc n k)).π :=
  ((boundary n).pair.isColimitCokernelCoforkChainComplexX R k).comp_coconePointUniqueUpToIso_hom
    (isColimitSigmaConstCokernelCofork R (inc n k)) WalkingParallelPair.one

private abbrev uniqueTop (n : ℕ) : Unique (idx.{u} n n) := by
  refine { default := ⟨topCell n, ?_⟩, uniq := fun x ↦ ?_ }
  · rintro ⟨y, hy⟩; apply notMem_boundary n; change topCell n ∈ _; rw [← hy]; exact y.property
  · apply Subtype.ext
    by_contra hn
    have h : ¬ Function.Surjective (objEquiv x.val).toOrderHom := by
      intro hs
      have : Epi (objEquiv x.val) := SimplexCategory.epi_iff_surjective.mpr hs
      exact hn (objEquiv.injective ((SimplexCategory.eq_id_of_epi _).trans
        (objEquiv.{u}.apply_symm_apply _).symm))
    exact x.property ⟨⟨x.val, h⟩, rfl⟩

/-- **The top relative chain of a simplicial cell is the identity simplex.** For the standard
simplicial $n$-simplex and its boundary, let $R$ be an object of a preadditive category with
the coproducts needed for simplicial chains. In degree $n$ the inclusion of the summand of
the identity simplex followed by passage to relative chains is an isomorphism from $R$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.23, p. 125, for the identity singular simplex in the geometric
pair with integer coefficients. The chain isomorphism for the simplicial-set pair is derived
here. -/
def boundaryPairTopChainIso (n : ℕ) : R ≅ ((boundary.{u} n).pair.chainComplex R).X n := by
  let _ := uniqueTop.{u} n
  let c := (X n).ιChainComplex (R := R) (topCell n) ≫ (π R n).f n
  let e := coproductUniqueIso (fun _ : idx n n => R)
  have h : c ≫ (coords R n n).hom = e.inv := by
    erw [Category.assoc, quot_coords]
    exact ι_sigmaConstCokernelCofork_π R (inc n n) (topCell n) (default : idx n n).property
  have : IsIso c := by
    have : IsIso (c ≫ (coords R n n).hom) := h ▸ inferInstanceAs (IsIso e.inv)
    exact IsIso.of_isIso_comp_right c (coords R n n).hom
  exact asIso c

theorem boundaryPairTopChainIso_hom (n : ℕ) : (boundaryPairTopChainIso R n).hom =
    (Δ[n] : SSet.{u}).ιChainComplex (objEquiv.symm (𝟙 ⦋n⦌)) ≫
      ((boundary n).pair.chainComplexπ R).f n := by unfold boundaryPairTopChainIso; rfl

private theorem term_zero_lt {k n : ℕ} (hk : k < n) : IsZero ((K R n).X k) := by
  let _ : IsEmpty (idx.{u} n k) := ⟨fun x => x.property ⟨⟨x.val, by
    rw [boundary_obj_eq_univ k n hk]; trivial⟩, rfl⟩⟩
  have hz : IsZero (∐ fun _ : idx n k => R) := by
    rw [IsZero.iff_id_eq_zero]
    apply Sigma.hom_ext; intro i; exact isEmptyElim i
  exact hz.of_iso (coords R n k)

private abbrev normalizedTrace (n : ℕ) : ((X.{u} n).normalizedChainComplex R).X n ⟶ R :=
  Cofan.IsColimit.desc ((X n).isColimitCofanNormalizedChainComplex R n) fun _ => 𝟙 R

private abbrev coeff (n : ℕ) := ((X.{u} n).toNormalizedChainComplex R).f n ≫ normalizedTrace R n

private theorem top_coeff (n : ℕ) : (X n).ιChainComplex (topCell n) ≫ coeff R n = 𝟙 R := by
  erw [← Category.assoc, ιChainComplex_toNormalizedChainComplex_f]
  exact Cofan.IsColimit.fac ((X n).isColimitCofanNormalizedChainComplex R n) _
    ⟨_, objEquiv_symm_id_mem_nonDegenerate n⟩

private theorem other_coeff {n : ℕ} (x : (X.{u} n) _⦋n⦌) (hx : x ≠ topCell n) :
    (X n).ιChainComplex x ≫ coeff R n = 0 := by
  have hd := ((X n).mem_degenerate_iff_notMem_nonDegenerate x).mpr
    (by rwa [nonDegenerate_top_dim, Set.mem_singleton_iff])
  erw [← Category.assoc, ιChainComplex_toNormalizedChainComplex_f,
    ιNormalizedChainComplex_eq_zero _ x hd, zero_comp]

private lemma quot_inv (n : ℕ) : (π R n).f n ≫ (boundaryPairTopChainIso R n).inv = coeff R n := by
  apply (X n).chainComplex_hom_ext
  intro x
  by_cases hx : x = topCell n
  · subst x
    erw [← Category.assoc, ← boundaryPairTopChainIso_hom, Iso.hom_inv_id, top_coeff]
  · have hb : x ∈ (boundary n).obj _ := by
      by_contra h
      let z : idx n n := ⟨x, fun ⟨a,ha⟩ => h (ha ▸ a.property)⟩
      exact hx (congrArg Subtype.val ((uniqueTop n).uniq z))
    obtain ⟨y, rfl⟩ : ∃ y : (B n) _⦋n⦌, (inc n n) y = x := ⟨⟨x,hb⟩,rfl⟩
    rw [other_coeff R _ hx]
    erw [← ι_chainComplexMap_f, Category.assoc, ← Category.assoc _ ((π R n).f n),
      (P n).chainComplex_condition_f R n, zero_comp, comp_zero]

private lemma incoming_zero (n : ℕ) : (K R n).d (n + 1) n = 0 := by
  apply (cancel_mono (boundaryPairTopChainIso R n).inv).mp
  apply (cancel_epi ((π R n).f (n + 1))).mp
  rw [zero_comp, comp_zero, ← Category.assoc, (π R n).comm, Category.assoc]
  change ((X n).chainComplex R).d _ n ≫ (π R n).f n ≫ (boundaryPairTopChainIso R n).inv = _
  rw [quot_inv, ← Category.assoc, ← ((X n).toNormalizedChainComplex R).comm]
  rw [((X n).isZero_normalizedChainComplex_X_of_hasDimensionLT R (n + 1) (n + 1)).eq_zero_of_src
    (((X n).normalizedChainComplex R).d (n + 1) n), comp_zero, zero_comp]

private lemma outgoing_zero (n : ℕ) : (K R n).d n ((ComplexShape.down ℕ).next n) = 0 := by
  cases n with
  | zero => exact (K R 0).shape _ _ (by simp [ComplexShape.down])
  | succ n =>
    rw [show (ComplexShape.down ℕ).next (n + 1) = n by simp]
    exact (term_zero_lt R (Nat.lt_succ_self n)).eq_zero_of_tgt _

-- Mathlib's ordered face inclusion, evaluated at the universal simplex.
abbrev orientedBoundaryFacet {n : ℕ} (i : Fin (n + 2)) : (∂Δ[n + 1] : SSet.{u}) _⦋n⦌ :=
  yonedaEquiv (boundary.ι i)

private abbrev facets (n : ℕ) : R ⟶ ((B.{u} (n + 1)).chainComplex R).X n :=
  ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val • (B (n + 1)).ιChainComplex (orientedBoundaryFacet i)

private abbrev incl (n : ℕ) : (B.{u} n).chainComplex R ⟶ (X n).chainComplex R :=
  SSet.chainComplexMap (boundary n).ι R

private lemma facets_incl (n : ℕ) : facets R n ≫ (incl R (n + 1)).f n =
    (X (n + 1)).ιChainComplex (topCell (n + 1)) ≫ ((X (n + 1)).chainComplex R).d (n + 1) n := by
  rw [ιChainComplex_d, sum_comp]
  apply Finset.sum_congr rfl
  intro i _
  rw [zsmul_comp, ι_chainComplexMap_f]
  rfl

private lemma facets_d (n : ℕ) :
    facets R n ≫ ((B (n + 1)).chainComplex R).d n ((ComplexShape.down ℕ).next n) = 0 := by
  let f := incl R (n + 1)
  let j := (ComplexShape.down ℕ).next n
  have : Mono (f.f j) := inferInstanceAs (Mono ((SSet.chainComplexMap (P (n + 1)).hom R).f j))
  apply (cancel_mono (f.f j)).mp
  erw [zero_comp, Category.assoc, ← f.comm, ← Category.assoc, facets_incl, Category.assoc,
    d_comp_d, comp_zero]

variable [CategoryWithHomology C]

/-- **The identity simplex represents the relative fundamental class of a simplicial cell.**
For $n\ge0$, the top simplicial homology of the standard simplex relative to its boundary is
isomorphic to the coefficient object $R$ in any preadditive category with homology and the
required coproducts; abelian categories with these coproducts are a special case. The map
from $R$ is represented by the identity simplex with its boundary taken relatively.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Example 2.23, p. 125, for the integral singular class of the geometric
simplex. The simplicial-set identification with general coefficient objects is derived here. -/
def boundaryPairClassIso (n : ℕ) : R ≅ (boundary.{u} n).pair.homology R n :=
  boundaryPairTopChainIso R n ≪≫ ((K R n).iCyclesIso n _ rfl (outgoing_zero R n)).symm ≪≫
    (K R n).isoHomologyπ (n + 1) n (by simp) (incoming_zero R n)

theorem boundaryPairClassIso_hom (n : ℕ) :
    let K := (boundary.{u} n).pair.chainComplex R
    let c := (boundaryPairTopChainIso R n).hom
    ∃ h : c ≫ K.d n ((ComplexShape.down ℕ).next n) = 0,
      (boundaryPairClassIso R n).hom = K.liftCycles c _ rfl h ≫ K.homologyπ n := by
  intro A c
  refine ⟨by rw [outgoing_zero R n, comp_zero], ?_⟩
  let e := (K R n).iCyclesIso n _ rfl (outgoing_zero R n)
  change c ≫ e.inv ≫ _ = _
  rw [isoHomologyπ_hom, ← Category.assoc]
  congr 1
  apply (cancel_mono ((K R n).iCycles n)).mp
  rw [liftCycles_i, Category.assoc, show e.inv ≫ (K R n).iCycles n = 𝟙 _ from e.inv_hom_id,
    Category.comp_id]

/-- **The alternating sum of the oriented facets is a cycle on the boundary.** For $n\ge0$
and an object $R$ of a preadditive category with homology admitting the coproducts for
simplicial chains (for example an abelian category with these coproducts), the signed sum of
the facet inclusions defines a morphism from $R$ to the degree-$n$ cycles of the boundary of
the standard simplicial $(n+1)$-simplex. Facet $i$ has sign $(-1)^i$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 105, for the ordered integral boundary formula. The cycle in the
simplicial boundary subcomplex with a coefficient object is derived here. -/
def orientedBoundaryCycle (n : ℕ) :
    R ⟶ ((∂Δ[n + 1] : SSet.{u}).chainComplex R).cycles n :=
  ((B (n + 1)).chainComplex R).liftCycles (facets R n) _ rfl (facets_d R n)

theorem orientedBoundaryCycle_chain (n : ℕ) :
    orientedBoundaryCycle R n ≫ ((∂Δ[n + 1] : SSet.{u}).chainComplex R).iCycles n =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.val •
        (∂Δ[n + 1] : SSet.{u}).ιChainComplex (R := R) (orientedBoundaryFacet i) :=
  HomologicalComplex.liftCycles_i ..

private lemma isZero_simplex_positive (n k : ℕ) : IsZero ((X.{u} n).homology R (k + 1)) := by
  let v : (X n) _⦋0⦌ := obj₀Equiv.symm (Fin.last n)
  let a : X n ⟶ X 0 := SSet.const (topCell 0)
  let b : X 0 ⟶ X n := SSet.const v
  have hz := (X 0).isZero_homology_of_hasDimensionLT R (k + 1) 1 (by omega)
  rw [IsZero.iff_id_eq_zero, ← SSet.homologyMap_id]
  rw [(homotopyIdConstLast n).congr_homologyMap R (k + 1),
    show SSet.const (X := X n) v = a ≫ b from (SSet.comp_const a v).symm,
    SSet.homologyMap_comp, hz.eq_zero_of_tgt (SSet.homologyMap a R (k + 1)), zero_comp]

/-- **A map of simplicial pairs sends the cell class to its characteristic simplex.**
Let $f:(\Delta[n],\partial\Delta[n])\to(Y,A)$ be a map of simplicial pairs, and let $R$
be an object of a preadditive category with homology and the required coproducts, for
example an abelian category with these coproducts. The image of the relative cell class in
$H_n(Y,A;R)$ is represented by the image of the identity $n$-simplex under $f$, projected to
the relative chains of $(Y,A)$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, pp. 118 and 125, for induced relative singular maps and the integral
geometric simplex class. The formula for simplicial pairs with coefficient objects is derived
here. -/
theorem boundaryPairClassIso_map {n : ℕ} {Q : SSetPair.{u}} (f : (boundary n).pair ⟶ Q) :
    ∃ z : R ⟶ (Q.chainComplex R).cycles n,
      z ≫ (Q.chainComplex R).iCycles n =
        Q.right.ιChainComplex (f.hom.right.app _ (objEquiv.symm (𝟙 ⦋n⦌))) ≫
          (Q.chainComplexπ R).f n ∧
      z ≫ (Q.chainComplex R).homologyπ n =
        (boundaryPairClassIso R n).hom ≫ SSetPair.homologyMap f R n := by
  let φ := SSetPair.chainComplexMap f R
  obtain ⟨h, eq⟩ := boundaryPairClassIso_hom R n
  let c := (K R n).liftCycles (boundaryPairTopChainIso R n).hom _ rfl h
  have w : SSet.chainComplexMap f.hom.right R ≫ Q.chainComplexπ R = π R n ≫ φ :=
    ((SSetPair.chainComplexFunctorπ C).app R).naturality f
  refine ⟨c ≫ cyclesMap φ n, ?_, ?_⟩
  · erw [Category.assoc, cyclesMap_i, ← Category.assoc, liftCycles_i,
      boundaryPairTopChainIso_hom, Category.assoc]
    have w' := (eval C (ComplexShape.down ℕ) n).congr_map w
    change (SSet.chainComplexMap f.hom.right R).f n ≫ (Q.chainComplexπ R).f n =
      (π R n).f n ≫ φ.f n at w'
    erw [← w', ← Category.assoc, ι_chainComplexMap_f]
    rfl
  · change (c ≫ cyclesMap φ n) ≫ _ = _ ≫ homologyMap φ n
    erw [eq, Category.assoc, Category.assoc, homologyπ_naturality]

end Chains

variable {C : Type w} [Category.{v} C] [Abelian C] [HasCoproducts.{u} C] (R : C)

/-- **The relative simplicial homology of a simplex vanishes away from its dimension.**
Let $n,k\ge0$ with $k\ne n$. For the pair formed by the standard simplicial $n$-simplex and
its boundary, the degree-$k$ homology is zero for any coefficient object $R$ in an abelian
category admitting the coproducts needed for simplicial chains.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Examples 2.17 and 2.23, pp. 118 and 125, for the geometric disk pair
and the integral simplex class. The simplicial-set statement is derived here. -/
theorem isZero_boundaryPairHomology {n k : ℕ} (h : k ≠ n) :
    IsZero ((boundary.{u} n).pair.homology R k) := by
  rcases lt_or_gt_of_ne h with hk | hk
  · exact (exactAt_iff_isZero_homology ..).mp (.of_isZero (term_zero_lt R hk))
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact ((P n).homology_exact₃ R (j + 1) j).isZero_of_both_isZero
      ((X n).isZero_homology_of_hasDimensionLT R (j + 1) (n + 1) (by omega))
      ((B n).isZero_homology_of_hasDimensionLT R j n (by omega))

/-- **The connecting map takes the relative cell class to the signed facet cycle.**
Let $n\ge0$ and take coefficients in an object $R$ of an abelian category with the coproducts
for simplicial chains. For the standard simplicial $(n+1)$-simplex relative to its boundary,
the connecting map sends the identity-simplex morphism from $R$ to the homology class of the
alternating sum of all facets. For an edge the resulting chain is the last vertex minus the first.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, pp. 105, 117 and 125, for the ordered boundary signs, the description of
the singular connecting map and the integral geometric simplex class. The formula on the
simplicial-set pair for coefficient objects is derived here. -/
theorem boundaryPairClassIso_hom_δ (n : ℕ) :
    (boundaryPairClassIso R (n + 1)).hom ≫ (boundary.{u} (n + 1)).pair.homologyδ R (n + 1) n =
      orientedBoundaryCycle R n ≫ ((∂Δ[n + 1] : SSet.{u}).chainComplex R).homologyπ n := by
  let y : R ⟶ ((X.{u} (n + 1)).chainComplex R).X (n + 1) :=
    (X (n + 1)).ιChainComplex (topCell (n + 1))
  let c := (boundaryPairTopChainIso R (n + 1)).hom
  have next : (ComplexShape.down ℕ).next (n + 1) = n := by simp
  obtain ⟨h, eq⟩ := boundaryPairClassIso_hom R (n + 1)
  rw [eq, Category.assoc]
  have hz : c ≫ (K R (n + 1)).d (n + 1) n = 0 := by
    rw [(term_zero_lt R (Nat.lt_succ_self n)).eq_zero_of_tgt ((K R (n + 1)).d (n + 1) n), comp_zero]
  have z := ((P (n + 1)).shortExact_chainComplexShortComplex R).δ_eq
    (n + 1) n rfl c hz y rfl (facets R n) (facets_incl R n) _ rfl
  exact z

/-- **The signed facet cycle identifies positive top boundary homology with the coefficients.**
For the boundary of the standard simplicial $(n+2)$-simplex, the class of the alternating
facet cycle gives an isomorphism from the coefficient object $R$ to degree-$(n+1)$ simplicial
homology. Here $R$ lies in an abelian category with the required coproducts.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Examples 2.17 and 2.23, pp. 118 and 125, for the integral geometric
pair and its boundary isomorphism in reduced homology. The simplicial positive-degree
statement for coefficient objects is derived here. -/
theorem isIso_orientedBoundaryClass (n : ℕ) :
    IsIso (orientedBoundaryCycle R (n + 1) ≫
      ((∂Δ[n + 2] : SSet.{u}).chainComplex R).homologyπ (n + 1)) := by
  rw [← boundaryPairClassIso_hom_δ]
  have : IsIso ((P (n + 2)).homologyδ R (n + 2) (n + 1)) :=
    ((P (n + 2)).shortExact_chainComplexShortComplex R).isIso_δ _ _ rfl
      (isZero_simplex_positive R (n + 2) (n + 1)) (isZero_simplex_positive R (n + 2) n)
  exact @IsIso.comp_isIso _ _ _ _ _ (boundaryPairClassIso R (n + 2)).hom
    ((P (n + 2)).homologyδ R (n + 2) (n + 1)) inferInstance this

end SSet.stdSimplex
