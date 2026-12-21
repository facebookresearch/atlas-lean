/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Topology.Homotopy.CompactStageClasses
public import MathlibExt.Topology.Category.TopCat.Subspace
public import MathlibExt.AlgebraicTopology.SingularHomology.DirectedUnion
public import MathlibExt.Topology.Category.TopCat.ZerothHomotopy
public import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Tactic

/-! # Canonical direct limits of homotopy groups

The path-component system is `TopCat.subspaceDiagram` followed by `zerothHomotopyFunctor`, with
legs from `TopCat.subspaceCocone` (both in `AlgebraicTopology/SingularHomology/DirectedUnion.lean`).
-/
noncomputable section
universe u v
open CategoryTheory Limits Set Function Topology TopCat HomotopyGroup

namespace HomotopyUnion
variable {X : Type (max u v)} [TopologicalSpace X] {ι : Type v} [Preorder ι] (S : ι →o Set X)
/-- **The path-component diagram of an increasing family of subspaces.**
Its objects are sets of path components and its transitions are induced by the given inclusions.

Source: Derived here for the degree-zero case of J. P. May, *A Concise Course in Algebraic Topology*
([author’s PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf)), University of
Chicago Press (1999); page numbers of the author's undated revised online edition, Chapter 9, §4,
final lemma on p. 67. -/
@[expose]
public def componentDiagram : ι ⥤ Type (max u v) :=
  TopCat.subspaceDiagram (X := TopCat.of X) S ⋙ zerothHomotopyFunctor

private def componentLeg : Cocone (componentDiagram S) where
  pt := ZerothHomotopy X
  ι := {app := fun i ↦ TypeCat.ofHom
          (zerothHomotopyMap ((TopCat.subspaceCocone (X := TopCat.of X) S).ι.app i)),
        naturality := by intro i j f; ext a; induction a using ZerothHomotopy.rec; rfl}
variable (x : X) (hx : ∀ i, x ∈ S i)

/-- **The based subspace diagram with its specified common basepoint.**
Regard each subspace as pointed at the given point of the ambient space. Order relations
act by inclusions preserving precisely that point.

Source: Follows the based sequence in J. P. May, *A Concise Course in Algebraic Topology*
([author’s PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf)), University of
Chicago Press (1999); page numbers of the author's undated revised online edition, Chapter 9, §4,
final lemma on p. 67; directed index sets are treated here. -/
@[expose]
public def basedStages : ι ⥤ PointedTopCat.{max u v} where
  obj i := Under.mk (TopCat.ofHom (ContinuousMap.const PUnit (⟨x, hx i⟩ : S i)))
  map h := Under.homMk (subspaceInclOfSubset (X := TopCat.of X) (S.monotone (leOfHom h))) rfl
  map_id _ := rfl
  map_comp _ _ := rfl

private def basedLeg : Cocone (basedStages S x hx) where
  pt := Under.mk (TopCat.ofHom (ContinuousMap.const PUnit x))
  ι := {app := fun i ↦ Under.homMk (subspaceIncl (X := TopCat.of X) (S i)) rfl}

variable [IsDirectedOrder ι] (cap : ∀ K : Set X, IsCompact K → ∃ i, K ⊆ S i)

private def zeroColimit : IsColimit (componentLeg S) := by
  apply Types.FilteredColimit.isColimitOf
  · intro c; obtain ⟨z, rfl⟩ := ZerothHomotopy.mk_surjective c
    obtain ⟨i, hi⟩ := cap {z} (isCompact_singleton)
    exact ⟨i, .mk (⟨z, hi (mem_singleton _)⟩ : S i), rfl⟩
  · intro i j a b eq; obtain ⟨v, rfl⟩ := ZerothHomotopy.mk_surjective a
    obtain ⟨w, rfl⟩ := ZerothHomotopy.mk_surjective b
    obtain ⟨p⟩ : Joined (v.val : X) w.val := Quotient.exact eq
    obtain ⟨l, hl⟩ := cap (range p) (isCompact_range p.continuous)
    obtain ⟨k, hi, hj, hk⟩ := directed_of₃ (· ≤ ·) i j l
    refine ⟨k, homOfLE hi, homOfLE hj, ZerothHomotopy.sound ?_⟩
    exact {toFun := fun t ↦ ⟨p t, S.monotone hk (hl ⟨t, rfl⟩)⟩,
           continuous_toFun := p.continuous.subtype_mk _,
           source' := Subtype.ext p.source, target' := Subtype.ext p.target}

/-- **Path components of a compact-capturing directed union.**
For an increasing directed family of subspaces capturing every compact subset, the
canonical map from the direct limit of the sets of path components to the path components
of the ambient space is an isomorphism. No common basepoint or separation hypothesis is needed.

Source: Derived from the compact tests in J. P. May, *A Concise Course in Algebraic Topology*
([author’s PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf)), University of
Chicago Press (1999); page numbers of the author's undated revised online edition, Chapter 9, §4,
final lemma on p. 67. -/
public def components : colimit (componentDiagram S) ≅ ZerothHomotopy X :=
  (colimit.isColimit _).coconePointUniqueUpToIso (zeroColimit S cap)

public theorem components_leg (i : ι) (a : ZerothHomotopy (S i)) :
    (components S cap).hom (colimit.ι (componentDiagram S) i a) =
      zerothHomotopyMap (subspaceIncl (X := TopCat.of X) (S i)) a :=
  ConcreteCategory.congr_hom ((colimit.isColimit _).comp_coconePointUniqueUpToIso_hom
    (zeroColimit S cap) i) a

variable [Nonempty ι]

private def groupColimit (k : ℕ) :
    IsColimit ((PointedTopCat.homotopyGroupFunctor k).mapCocone (basedLeg S x hx)) := by
  let D := basedStages S x hx ⋙ PointedTopCat.homotopyGroupFunctor k
  let F := forget GrpCat.{max u v}
  let : HasColimit D := ⟨⟨_, GrpCat.FilteredColimits.colimitCoconeIsColimit.{v, u} D⟩⟩
  have : PreservesFilteredColimitsOfSize.{v, v} F :=
    preservesFilteredColimitsOfSize_of_univLE.{max u v, max u v} (forget GrpCat.{max u v})
  have : ReflectsColimit D F := reflectsColimit_of_reflectsIsomorphisms D F
  apply isColimitOfReflects F
  apply Types.FilteredColimit.isColimitOf
  · intro a; obtain ⟨i, b, hi⟩ := represented S x hx (Fin (k + 1)) cap a
    exact ⟨i, b, hi.symm⟩
  · intro i j a b eq
    obtain ⟨l, hi, hj, he⟩ := (eventually_eq S x hx (Fin (k + 1)) cap a b).mp eq
    exact ⟨l, homOfLE hi, homOfLE hj, he⟩

/-- **Positive homotopy groups of a compact-capturing directed union.**
If every compact subset of the ambient space lies in one stage of an increasing directed
family of based subspaces, the inclusions induce a group isomorphism from the direct
limit of their homotopy groups to the ambient homotopy group in every positive degree.
This includes the generally nonabelian first homotopy group.

Source: Derived from the sequential comparison in J. P. May, *A Concise Course in Algebraic
Topology* ([author’s PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf)),
University of Chicago Press (1999); page numbers of the author's undated revised online edition,
Chapter 9, §4, final lemma on p. 67. -/
public def groups (k : ℕ) : GrpCat.FilteredColimits.colimit.{v, u}
    (basedStages S x hx ⋙ PointedTopCat.homotopyGroupFunctor k) ≅
    GrpCat.of (π_ (k + 1) X x) :=
  (GrpCat.FilteredColimits.colimitCoconeIsColimit.{v, u} _).coconePointUniqueUpToIso
    (groupColimit S x hx cap k)

public theorem groups_leg (k : ℕ) (i : ι) (a : π_ (k + 1) (S i) ⟨x, hx i⟩) :
    (groups S x hx cap k).hom ((GrpCat.FilteredColimits.colimitCocone.{v, u}
      (basedStages S x hx ⋙ PointedTopCat.homotopyGroupFunctor k)).ι.app i a) =
      mapOfEq (ContinuousMap.subtypeVal (S i)) rfl a :=
  ConcreteCategory.congr_hom ((GrpCat.FilteredColimits.colimitCoconeIsColimit.{v,
    u} _).comp_coconePointUniqueUpToIso_hom
    (groupColimit S x hx cap k) i) a
/-- **Homotopy groups commute with sequential unions of based spaces in the weak topology.**
For an increasing sequence of subspaces of a $T_1$ space, suppose their union is the whole
space, they have a common basepoint, and they induce the weak topology on the union. The
canonical comparison is an isomorphism of sets for path components and of groups in every
positive degree. On each stage it is induced by the actual inclusion.

Source: Follows J. P. May, *A Concise Course in Algebraic Topology*, University of Chicago Press
(1999); page numbers of the author's undated revised online edition, Chapter 9, §4, final lemma on
p. 67 ([PDF](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf)). -/
public theorem sequential {Z : Type u} [TopologicalSpace Z] [T1Space Z] (S : ℕ →o Set Z)
    (cover : ⋃ i, S i = univ) (weak : IsCoherentWith (range S)) (z : Z) (hz : ∀ i, z ∈ S i) :
    (∃ e : colimit (componentDiagram S) ≅ ZerothHomotopy Z, ∀ i a,
      e.hom (colimit.ι (componentDiagram S) i a) =
        zerothHomotopyMap (subspaceIncl (X := TopCat.of Z) (S i)) a) ∧
    ∀ k : ℕ, ∃ e : GrpCat.FilteredColimits.colimit.{0, u}
        (basedStages S z hz ⋙ PointedTopCat.homotopyGroupFunctor k) ≅ GrpCat.of (π_ (k + 1) Z z),
      ∀ i (a : π_ (k + 1) (S i) ⟨z, hz i⟩),
        e.hom ((GrpCat.FilteredColimits.colimitCocone.{0, u}
          (basedStages S z hz ⋙ PointedTopCat.homotopyGroupFunctor k)).ι.app i a) =
          mapOfEq (ContinuousMap.subtypeVal (S i)) rfl a := by
  have bounded := capture S cover weak
  exact ⟨⟨components S bounded, components_leg S bounded⟩,
    fun k ↦ ⟨groups S z hz bounded k, groups_leg S z hz bounded k⟩⟩

end HomotopyUnion
end
