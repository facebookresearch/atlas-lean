/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.GroupTheory.Finiteness
public import MathlibExt.Algebra.Homology.ExactColimits
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.CategoryTheory.Limits.ConcreteCategory.Filtered
import Mathlib.CategoryTheory.Limits.Types.CardinalFiltered
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Finitely generated subgroups at one stage of a filtered colimit

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §3.3,
  Exercises 17 and 18, p. 259. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Function HomologicalComplex

universe u

namespace AddCommGrpCat.FilteredColimits

variable {J : Type u} [SmallCategory J] [IsFiltered J] (F : J ⥤ AddCommGrpCat.{u})
variable {c : Cocone F} (hc : IsColimit c)
include hc
attribute [local instance] Cardinal.fact_isRegular_aleph0

private lemma lift_finite {ι : Type*} [Finite ι] (x : ι → c.pt) :
    ∃ (j : J) (y : ι → F.obj j), ∀ i, c.ι.app j (y i) = x i := by
  have := (isCardinalFiltered_aleph0_iff.{u} J).2 inferInstance
  exact Types.FilteredColimit.jointly_surjective_of_isColimit_of_hasCardinalLT Cardinal.aleph0.{u}
    (isColimitOfPreserves (forget AddCommGrpCat) hc) ((hasCardinalLT_aleph0_iff _).mpr ‹Finite ι›) x

private lemma kill_finite {ι : Type*} [Finite ι] {j : J} (y : ι → F.obj j)
    (hy : ∀ i, c.ι.app j (y i) = 0) :
    ∃ (k : J) (a : j ⟶ k), ∀ i, F.map a (y i) = 0 := by
  have := (isCardinalFiltered_aleph0_iff.{u} J).2 inferInstance
  let z : Option ι → F.obj j := Option.elim' 0 y
  have hz (i : Option ι) : c.ι.app j (z i) = 0 := by
    cases i with
    | none => exact map_zero (c.ι.app j).hom
    | some i => exact hy i
  obtain ⟨k, a, ha⟩ := (Types.FilteredColimit.isColimit_eq_iff'_of_hasCardinalLT
    Cardinal.aleph0.{u} (isColimitOfPreserves (forget AddCommGrpCat) hc)
    (hasCardinalLT_aleph0_iff _ |>.mpr (inferInstance : Finite (Option ι))) z).mp
    (fun i i' => (hz i).trans (hz i').symm)
  exact ⟨k, a, fun i => (ha (some i) none).trans (map_zero (F.map a).hom)⟩

-- A finite integral presentation separates the two jobs: lift generators together,
-- then kill the finitely many relations by a single transition.
private lemma lift_hom {P : Type u} [AddCommGroup P] [Module.Finite ℤ P] (f : P →+ c.pt) :
    ∃ (j : J) (g : P →+ F.obj j), (c.ι.app j).hom.comp g = f := by
  classical
  have := Module.finitePresentation_of_finite ℤ P
  obtain ⟨n, K, e, hK⟩ := Module.FinitePresentation.exists_fin ℤ P
  let b := Pi.basisFun ℤ (Fin n)
  let q := f.toIntLinearMap.comp (e.symm.toLinearMap.comp K.mkQ)
  obtain ⟨j, y, hy⟩ := lift_finite F hc (fun i => q (b i))
  let l := b.constr ℤ y
  have hq : (c.ι.app j).hom.toIntLinearMap.comp l = q := by
    apply b.ext; intro i
    rw [LinearMap.comp_apply, b.constr_basis]; exact hy i
  obtain ⟨s, hs⟩ := hK
  obtain ⟨k, a, ha⟩ := kill_finite F hc (fun i : s => l i.val) (fun i => by
    change ((c.ι.app j).hom.toIntLinearMap.comp l) i.val = 0
    rw [hq]; have hmem : i.val ∈ K := hs ▸ Submodule.subset_span i.property
    simp [q, (Submodule.Quotient.mk_eq_zero K).mpr hmem])
  let l' := (F.map a).hom.toIntLinearMap.comp l
  have hker : K ≤ LinearMap.ker l' := by
    rw [← hs, Submodule.span_le]; exact fun i hi => ha ⟨i, hi⟩
  let g := (K.liftQ l' hker).comp e.toLinearMap
  refine ⟨k, g.toAddMonoidHom, AddMonoidHom.ext fun p => ?_⟩
  obtain ⟨v, hv⟩ := K.mkQ_surjective (e p)
  change (c.ι.app k) ((K.liftQ l' hker) (e p)) = f p
  rw [← hv]
  change c.ι.app k (F.map a (l v)) = f p
  have hfac := ConcreteCategory.congr_hom (c.w a) (l v)
  change c.ι.app k (F.map a (l v)) = c.ι.app j (l v) at hfac
  refine hfac.trans ?_
  change ((c.ι.app j).hom.toIntLinearMap.comp l) v = f p
  rw [hq]; change f (e.symm (K.mkQ v)) = f p; rw [hv, e.symm_apply_apply]

/-- **Realization of a finitely generated subgroup at one stage.**
Let $A$ be the colimit of a filtered diagram of abelian groups $A_j$, and let $B\le A$ be
finitely generated. There is an injective homomorphism $s:B\to A_j$ at one stage such that
$B\to A_j\to A$ is the original subgroup inclusion. The maps of the diagram need not be
injective.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Exercise 18, p. 259, where realization for directed systems is posed as
an exercise. The filtered-category form and explicit compatibility are derived here. -/
theorem realize_fg_subgroup (B : AddSubgroup c.pt) (hB : B.FG) :
    ∃ (j : J) (s : B →+ F.obj j), Injective s ∧ (c.ι.app j).hom.comp s = B.subtype := by
  have : Module.Finite ℤ B := Module.Finite.iff_addGroup_fg.mpr
    ((AddGroup.fg_iff_addSubgroup_fg B).mpr hB)
  obtain ⟨j, s, h⟩ := lift_hom F hc B.subtype
  have hcomp : Injective ((c.ι.app j).hom.comp s) := h.symm ▸ B.subtype_injective
  exact ⟨j, s, fun _ _ he => hcomp (congrArg (c.ι.app j) he), h⟩

/-- **Filtered colimits of torsion-free abelian groups are torsion-free.**
If each group in a filtered diagram of abelian groups is torsion-free, its colimit is
torsion-free. No transition map is required to be injective.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Exercise 18, p. 259, where the assertion for directed systems is posed
as an exercise. The filtered-category form is derived here. -/
theorem isAddTorsionFree_of_stages [∀ j, IsAddTorsionFree (F.obj j)] : IsAddTorsionFree c.pt := by
  constructor
  intro n hn x y _ h
  have hx : n • (x - y) = 0 := by rw [nsmul_sub, h, sub_self]
  obtain ⟨j, a, ha⟩ := Concrete.isColimit_exists_rep F hc (x - y)
  have hr : c.ι.app j (n • a) = c.ι.app j 0 := by
    change (c.ι.app j).hom (n • a) = (c.ι.app j).hom 0
    rw [map_nsmul, map_zero]; exact ha ▸ hx
  obtain ⟨k, f, hf⟩ := (hc.eq_iff' (n • a) 0).mp hr
  change (F.map f).hom (n • a) = (F.map f).hom 0 at hf
  rw [map_nsmul, map_zero, nsmul_eq_zero_iff_right hn] at hf
  apply sub_eq_zero.mp
  rw [← ha, ← c.w f]; change c.ι.app k (F.map f a) = 0
  rw [hf]; exact map_zero (c.ι.app k).hom

end AddCommGrpCat.FilteredColimits

namespace HomologicalComplex

variable {J : Type u} [SmallCategory J] [IsFiltered J] {ι : Type*} {c : ComplexShape ι}

/-- **Finite-stage realization of subgroups of homology.**
For a filtered diagram of complexes of abelian groups, every finitely generated subgroup of the
homology of its colimit lifts injectively to the same homology group of one stage. The lift
followed by homology of the canonical map from that stage is the given subgroup inclusion.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, Exercises 17 and 18, p. 259, where commutation of homology with direct
limits and finite-stage realization of subgroups are posed as exercises. Their combination
for filtered diagrams of complexes is derived here. -/
theorem exists_stage_homology_subgroup (D : J ⥤ HomologicalComplex AddCommGrpCat.{u} c)
    {t : Cocone D} (ht : IsColimit t) (n : ι) (B : AddSubgroup (t.pt.homology n)) (hB : B.FG) :
    ∃ (j : J) (s : B →+ (D.obj j).homology n), Injective s ∧
      (homologyMap (t.ι.app j) n).hom.comp s = B.subtype :=
  AddCommGrpCat.FilteredColimits.realize_fg_subgroup (D ⋙ homologyFunctor _ _ n)
    (isColimitOfPreserves (homologyFunctor _ _ n) ht) B hB

end HomologicalComplex
