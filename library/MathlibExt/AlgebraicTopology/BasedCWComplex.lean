/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Quotient
public import Mathlib.Topology.Homotopy.Basic
public import MathlibExt.Topology.Category.PointedTopCat
public import MathlibExt.Topology.Category.TopCat.SpherePointed
public import MathlibExt.Topology.CWComplex.CircleProduct
public import MathlibExt.Topology.CWComplex.CompactGeneration
public import MathlibExt.Topology.CWComplex.Normal
public import MathlibExt.Topology.CWComplex.QuotientSubcomplex
public import MathlibExt.Topology.CWComplex.Sigma
public import MathlibExt.Topology.CWComplex.Subspace
public import MathlibExt.Topology.Homotopy.SmashProduct

/-!
# Based CW complexes and their homotopy category

A based CW complex is a Hausdorff space with a classical CW structure and a basepoint that is a
$0$-cell. With basepoint-preserving continuous maps they form a category, and identifying based
maps that are homotopic relative to the basepoint gives the based homotopy category.

The usual constructions stay inside based CW complexes, with their canonical spaces and maps:
the one-point space; a subcomplex $A$ containing the basepoint, with its inclusion into $X$;
the quotient $X/A$, with the quotient map; the wedge $\bigvee_i X_i$ of any family, with the
summand inclusions; and the reduced suspension $S^1\wedge X$, with the suspensions
$S^1\wedge f$ of based maps. In each case the CW structure is constructed here.

## References

* [A. Hatcher, *Algebraic Topology* (Chapter 0, pp. 7–12)][hatcher2022online]: subcomplexes
  (p. 7), “Quotients” (p. 8), “Wedge Sum” and “Smash Product” (p. 10), and Example 0.10, the
  reduced suspension as $X\wedge S^1$ (p. 12).
* [A. Hatcher, *Algebraic Topology* (§4.E, p. 448)][hatcher2022online]: CW complexes with a
  basepoint $0$-cell and basepoint-preserving maps.
-/

@[expose] public section

noncomputable section

open CategoryTheory Set Topology

universe u

/-- **Collapsing a closed set in a normal space gives a Hausdorff space.** Let $X$ be a normal
$T_1$ space, $A\subseteq X$ a closed set and $q:X\to Y$ a quotient map whose only
identifications collapse $A$, so that $q(x)=q(z)$ exactly when $x=z$ or $x,z\in A$. Then $Y$ is
Hausdorff.

Source: derived here, by separating a point outside $A$ from $A$ together with a second point.
-/
theorem Topology.IsQuotientMap.t2Space_of_collapse {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] [NormalSpace X] [T1Space X] {q : X → Y} (hq : IsQuotientMap q)
    {A : Set X} (hA : IsClosed A) (hk : ∀ x z, q x = q z ↔ x = z ∨ x ∈ A ∧ z ∈ A) :
    T2Space Y := by
  have hsat : ∀ U : Set X, IsOpen U → (A ⊆ U ∨ Disjoint U A) → IsOpen (q '' U) := by
    intro U hU hAU
    rw [← hq.isOpen_preimage]
    convert hU using 1
    refine subset_antisymm ?_ (subset_preimage_image q U)
    rintro x ⟨u, hu, hux⟩
    rcases (hk u x).mp hux with rfl | ⟨huA, hxA⟩
    · exact hu
    · rcases hAU with hAU | hAU
      · exact hAU hxA
      · exact absurd huA (Set.disjoint_left.mp hAU hu)
  have key : ∀ x₁ x₂, x₁ ∉ A → x₁ ≠ x₂ →
      ∃ U V : Set Y, IsOpen U ∧ IsOpen V ∧ q x₁ ∈ U ∧ q x₂ ∈ V ∧ Disjoint U V := by
    intro x₁ x₂ h₁ hne
    have hd : Disjoint ({x₁} : Set X) (A ∪ {x₂}) := by
      rw [Set.disjoint_singleton_left, mem_union, not_or]
      exact ⟨h₁, hne⟩
    obtain ⟨U, V, hU, hV, hxU, hAV, hUV⟩ :=
      normal_separation isClosed_singleton (hA.union isClosed_singleton) hd
    have hUA : Disjoint U A := hUV.mono_right (subset_union_left.trans hAV)
    refine ⟨q '' U, q '' V, hsat U hU (Or.inr hUA),
      hsat V hV (Or.inl (subset_union_left.trans hAV)), mem_image_of_mem q (hxU rfl),
      mem_image_of_mem q (hAV (Or.inr rfl)), ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, hvu⟩
    rcases (hk v u).mp hvu with rfl | ⟨-, huA⟩
    · exact Set.disjoint_left.mp hUV hu hv
    · exact Set.disjoint_left.mp hUA hu huA
  rw [t2Space_iff]
  intro y₁ y₂ hne
  obtain ⟨x₁, rfl⟩ := hq.surjective y₁
  obtain ⟨x₂, rfl⟩ := hq.surjective y₂
  have hx : x₁ ≠ x₂ := fun h => hne (h ▸ rfl)
  by_cases h₁ : x₁ ∈ A
  · have h₂ : x₂ ∉ A := fun h₂ => hne ((hk _ _).mpr (Or.inr ⟨h₁, h₂⟩))
    obtain ⟨U, V, hU, hV, hxU, hxV, hUV⟩ := key x₂ x₁ h₂ hx.symm
    exact ⟨V, U, hV, hU, hxV, hxU, hUV.symm⟩
  · exact key x₁ x₂ h₁ hx

namespace Topology.CWComplex

/-- The CW structure of the one-point space: a single `0`-cell. -/
@[instance_reducible]
def punit : CWComplex (univ : Set PUnit.{u + 1}) where
  cell n := match n with
    | 0 => PUnit.{u + 1}
    | _ + 1 => PEmpty.{u + 1}
  map n i :=
    { toFun := fun _ => PUnit.unit
      invFun := fun _ => 0
      source := Metric.ball 0 1
      target := univ
      map_source' := fun _ _ => trivial
      map_target' := fun _ _ => Metric.mem_ball_self zero_lt_one
      left_inv' := fun _ _ => by
        rcases n with _ | n
        · exact Subsingleton.elim _ _
        · exact PEmpty.elim i
      right_inv' := fun _ _ => rfl }
  source_eq _ _ := rfl
  continuousOn _ _ := continuousOn_const
  continuousOn_symm _ _ := continuousOn_const
  pairwiseDisjoint' := by
    rintro ⟨n, i⟩ - ⟨m, j⟩ - hne
    rcases n with _ | n
    · rcases m with _ | m
      · exact absurd rfl hne
      · exact PEmpty.elim j
    · exact PEmpty.elim i
  mapsTo' n i := by
    rcases n with _ | n
    · refine ⟨fun _ => ∅, fun z hz => ?_⟩
      have : ‖z‖ = 0 := by simp [Subsingleton.elim z 0]
      rw [mem_sphere_zero_iff_norm, this] at hz
      exact absurd hz zero_ne_one
    · exact PEmpty.elim i
  closed' A _ _ := A.subsingleton_of_subsingleton.isClosed
  union' := eq_univ_of_forall fun _ => mem_iUnion.mpr ⟨0, mem_iUnion.mpr ⟨PUnit.unit,
    ⟨0, Metric.mem_closedBall_self zero_le_one, rfl⟩⟩⟩

end Topology.CWComplex

open Topology.CWComplex
open MathlibExt.Topology.SmashProductWanted (BasedSpace smashProduct)

/-- **Based CW complex.** A pointed topological space whose underlying space is Hausdorff,
with a classical CW structure on the whole space in which the basepoint is a $0$-cell.

Source: [A. Hatcher, *Algebraic Topology* (§4.E, p. 448)][hatcher2022online], which works with
CW complexes having a basepoint $0$-cell. -/
structure BasedCWComplex : Type (u + 1) where
  /-- The underlying pointed space. -/
  toPointedTopCat : PointedTopCat.{u}
  /-- The underlying space is Hausdorff. -/
  [t2Space : T2Space toPointedTopCat.right]
  /-- The CW structure on the whole underlying space. -/
  [cwComplex : CWComplex (univ : Set toPointedTopCat.right)]
  /-- The basepoint is a `0`-cell. -/
  isVertex : ∃ c : cell (univ : Set toPointedTopCat.right) 0,
    map 0 c ![] = toPointedTopCat.hom PUnit.unit

namespace BasedCWComplex

attribute [instance] t2Space cwComplex

/-- The underlying type of a based CW complex. -/
abbrev Carrier (X : BasedCWComplex.{u}) : Type u := X.toPointedTopCat.right

/-- The basepoint of a based CW complex. -/
abbrev basepoint (X : BasedCWComplex.{u}) : X.Carrier := X.toPointedTopCat.hom PUnit.unit

/-- A `0`-cell at the basepoint. -/
def baseCell (X : BasedCWComplex.{u}) : cell (univ : Set X.Carrier) 0 := X.isVertex.choose

theorem map_baseCell (X : BasedCWComplex.{u}) : map 0 X.baseCell ![] = X.basepoint :=
  X.isVertex.choose_spec

/-- **The category of based CW complexes.** Morphisms are basepoint-preserving continuous
maps. -/
instance : Category BasedCWComplex.{u} :=
  inferInstanceAs (Category (InducedCategory PointedTopCat.{u} toPointedTopCat))

/-- A basepoint-preserving continuous map, as a morphism of based CW complexes. -/
def homMk {X Y : BasedCWComplex.{u}} (f : X.toPointedTopCat ⟶ Y.toPointedTopCat) : X ⟶ Y :=
  InducedCategory.homMk f

/-- The underlying based map of pointed spaces of a morphism of based CW complexes. -/
def pointedHom {X Y : BasedCWComplex.{u}} (f : X ⟶ Y) : X.toPointedTopCat ⟶ Y.toPointedTopCat :=
  InducedCategory.Hom.hom f

/-- The underlying continuous map of a morphism of based CW complexes. -/
def toContinuousMap {X Y : BasedCWComplex.{u}} (f : X ⟶ Y) : C(X.Carrier, Y.Carrier) :=
  (pointedHom f).right.hom

@[simp]
theorem toContinuousMap_homMk {X Y : BasedCWComplex.{u}}
    (f : X.toPointedTopCat ⟶ Y.toPointedTopCat) : toContinuousMap (homMk f) = f.right.hom :=
  rfl

theorem toContinuousMap_comp {X Y Z : BasedCWComplex.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    toContinuousMap (f ≫ g) = (toContinuousMap g).comp (toContinuousMap f) :=
  rfl

@[simp]
theorem toContinuousMap_basepoint {X Y : BasedCWComplex.{u}} (f : X ⟶ Y) :
    toContinuousMap f X.basepoint = Y.basepoint :=
  PointedTopCat.map_basepoint (pointedHom f)

/-- **Based homotopy.** Two based maps are related when they are homotopic relative to the
basepoint.

Source: [A. Hatcher, *Algebraic Topology* (§4.E, p. 448)][hatcher2022online], axiom (i), for
homotopy in the basepointed sense. -/
def Homotopic : HomRel BasedCWComplex.{u} := fun X _ f g =>
  (toContinuousMap f).HomotopicRel (toContinuousMap g) {X.basepoint}

private theorem homotopicRel_comp_right {A B C : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {f₀ f₁ : C(B, C)} {S : Set B} (h : f₀.HomotopicRel f₁ S) (g : C(A, B))
    {T : Set A} (hT : MapsTo g T S) : (f₀.comp g).HomotopicRel (f₁.comp g) T := by
  obtain ⟨F⟩ := h
  exact ⟨{ toHomotopy := F.toHomotopy.compContinuousMap g
           prop' := fun t x hx => F.prop t (g x) (hT hx) }⟩

instance : Congruence Homotopic.{u} where
  equivalence := ⟨fun _ => ContinuousMap.HomotopicRel.refl _, fun h => h.symm,
    fun h₁ h₂ => h₁.trans h₂⟩
  comp_left := fun {_ _ _} f {_ _} h => homotopicRel_comp_right h (toContinuousMap f) (by
    rintro _ rfl
    exact toContinuousMap_basepoint f)
  comp_right g h := ContinuousMap.HomotopicRel.comp_continuousMap h (toContinuousMap g)

/-- **The based homotopy category of based CW complexes.** Its objects are based CW complexes
and its morphisms are classes of based maps up to homotopy relative to the basepoint.

Source: [A. Hatcher, *Algebraic Topology* (§4.E, p. 448)][hatcher2022online], the homotopy axiom
for basepoint-preserving maps. -/
abbrev HomotopyCategory : Type (u + 1) := CategoryTheory.Quotient Homotopic.{u}

/-- The functor from based CW complexes to their based homotopy category. -/
abbrev toHomotopyCategory : BasedCWComplex.{u} ⥤ HomotopyCategory.{u} := Quotient.functor _

/-! ### The point -/

/-- **The one-point based CW complex.** -/
def point : BasedCWComplex.{u} where
  toPointedTopCat := Under.mk (𝟙 (TopCat.of PUnit.{u + 1}))
  t2Space := inferInstanceAs (T2Space PUnit.{u + 1})
  cwComplex := CWComplex.punit
  isVertex := ⟨PUnit.unit, rfl⟩

/-! ### Subcomplexes and quotients -/

/-- The setoid collapsing a set `A` to one point: two points are related when they are equal or
both lie in `A`. -/
def collapseSetoid {α : Type*} (A : Set α) : Setoid α where
  r x z := x = z ∨ x ∈ A ∧ z ∈ A
  iseqv := ⟨fun _ => Or.inl rfl, fun h => h.elim (fun e => Or.inl e.symm) (fun p => Or.inr p.symm),
    fun h k => by
      rcases h with rfl | ⟨ha, _⟩
      · exact k
      · rcases k with rfl | ⟨_, hc⟩
        · exact Or.inr ⟨ha, ‹_›⟩
        · exact Or.inr ⟨ha, hc⟩⟩

variable (X : BasedCWComplex.{u})

theorem baseCell_mem {A : Subcomplex (univ : Set X.Carrier)} (hA : X.basepoint ∈ A) :
    X.baseCell ∈ A.I 0 := by
  by_contra h
  refine Set.disjoint_left.mp (RelCWComplex.Subcomplex.disjoint_openCell_subcomplex_of_notMem A h)
    ⟨![], by simp, rfl⟩ ?_
  rw [map_baseCell]
  exact hA

/-- **A subcomplex containing the basepoint is a based CW complex.** Its underlying space is
the subcomplex with the subspace topology, its cells are the cells of the subcomplex, and its
basepoint is that of $X$.

Source: [A. Hatcher, *Algebraic Topology* (Chapter 0, p. 7)][hatcher2022online], for a
subcomplex as a cell complex in its own right. -/
def subcomplex (A : Subcomplex (univ : Set X.Carrier)) (hA : X.basepoint ∈ A) :
    BasedCWComplex.{u} where
  toPointedTopCat := Under.mk (TopCat.ofHom (ContinuousMap.const PUnit
    (⟨X.basepoint, hA⟩ : (A : Set X.Carrier))) : TopCat.of PUnit ⟶ TopCat.of (A : Set X.Carrier))
  t2Space := inferInstanceAs (T2Space (A : Set X.Carrier))
  cwComplex := CWComplex.subspace (A : Set X.Carrier)
  isVertex := ⟨(⟨X.baseCell, X.baseCell_mem hA⟩ : A.I 0), Subtype.ext <| by
    change (subspaceMap (A : Set X.Carrier) 0 (⟨X.baseCell, X.baseCell_mem hA⟩ : A.I 0) ![] :
      X.Carrier) = X.basepoint
    rw [val_subspaceMap_of_mem_closedBall (by simp)]
    exact X.map_baseCell⟩

/-- The inclusion of a subcomplex containing the basepoint. -/
def subcomplexInclusion (A : Subcomplex (univ : Set X.Carrier)) (hA : X.basepoint ∈ A) :
    X.subcomplex A hA ⟶ X :=
  homMk (Under.homMk (TopCat.ofHom (⟨Subtype.val, continuous_subtype_val⟩ :
    C((A : Set X.Carrier), X.Carrier))) (by ext; rfl))

/-- **A based CW complex obtained by collapsing a subcomplex.** Given a pointed space $P$ and a
quotient map $q$ from a Hausdorff CW complex $Z$ to $P$ that collapses a subcomplex $A$ and
makes no other identifications, with $q(a)$ the basepoint for a point $a$ of $A$, the space $P$
with the CW structure of $Z/A$ is a based CW complex.

Source: [A. Hatcher, *Algebraic Topology* (Chapter 0, “Quotients”, p. 8)][hatcher2022online];
that $P$ is Hausdorff is derived here. -/
def ofCollapse (P : PointedTopCat.{u}) {Z : Type u} [TopologicalSpace Z] [T2Space Z]
    [CWComplex (univ : Set Z)] (A : Subcomplex (univ : Set Z)) {a : Z} (ha : a ∈ A)
    (q : C(Z, P.right)) (hq : IsQuotientMap q) (hk : ∀ x z, q x = q z ↔ x = z ∨ x ∈ A ∧ z ∈ A)
    (hqa : q a = P.hom PUnit.unit) : BasedCWComplex.{u} :=
  haveI : NormalSpace Z := CWComplex.normalSpace_of_univ
  { toPointedTopCat := P
    t2Space := hq.t2Space_of_collapse A.closed hk
    cwComplex := (CWComplex.Subcomplex.exists_quotientCWComplex A ⟨a, ha⟩ q hq hk).choose
    isVertex := by
      obtain ⟨e, -, hv, -⟩ :=
        (CWComplex.Subcomplex.exists_quotientCWComplex A ⟨a, ha⟩ q hq hk).choose_spec
      exact ⟨e 0 .vertex, (hv ![]).trans hqa⟩ }

/-- **The quotient `X / A` by a subcomplex containing the basepoint.** The subcomplex is
collapsed to the basepoint; the CW structure has the cells of `X` outside `A` and one
`0`-cell, the basepoint.

Source: [A. Hatcher, *Algebraic Topology* (Chapter 0, “Quotients”, p. 8)][hatcher2022online]. -/
def quotient (A : Subcomplex (univ : Set X.Carrier)) (hA : X.basepoint ∈ A) :
    BasedCWComplex.{u} :=
  ofCollapse (Under.mk (TopCat.ofHom (ContinuousMap.const PUnit
      (Quotient.mk (collapseSetoid (A : Set X.Carrier)) X.basepoint)) :
      TopCat.of PUnit ⟶ TopCat.of (Quotient (collapseSetoid (A : Set X.Carrier)))))
    A hA ⟨Quotient.mk _, continuous_quotient_mk'⟩ isQuotientMap_quotient_mk'
    (fun _ _ => Quotient.eq) rfl

/-- The quotient map `X → X / A`. -/
def quotientMap (A : Subcomplex (univ : Set X.Carrier)) (hA : X.basepoint ∈ A) :
    X ⟶ X.quotient A hA :=
  homMk (Under.homMk (TopCat.ofHom ⟨Quotient.mk _, continuous_quotient_mk'⟩) (by ext; rfl))

/-! ### Wedges -/

section Wedge

variable {I : Type u} (X : I → BasedCWComplex.{u})

/-- The summands of a wedge, with an extra one-point summand so that the empty wedge is the
point. -/
def wedgeSummand : Option I → BasedCWComplex.{u}
  | none => point
  | some i => X i

/-- The disjoint union of the summands of a wedge. -/
abbrev WedgeSum : Type u := Σ j, (wedgeSummand X j).Carrier

/-- The basepoints of the summands, in their disjoint union. -/
def wedgeBase : Set (WedgeSum X) := {p | p.2 = (wedgeSummand X p.1).basepoint}

/-- The basepoint vertices of the summands, indexed by dimension. -/
def wedgeBaseCells : (n : ℕ) → Set (Σ j, cell (univ : Set (wedgeSummand X j).Carrier) n)
  | 0 => {c | map 0 c.2 ![] = (wedgeSummand X c.1).basepoint}
  | _ + 1 => ∅

/-- The basepoints of the summands form a subcomplex of their disjoint union. -/
def wedgeBaseSubcomplex :
    letI := CWComplex.sigma (X := fun j => (wedgeSummand X j).Carrier)
    Subcomplex (univ : Set (WedgeSum X)) :=
  letI := CWComplex.sigma (X := fun j => (wedgeSummand X j).Carrier)
  CWComplex.Subcomplex.mk' _ (wedgeBase X) (wedgeBaseCells X)
    (by
      rintro n ⟨c, hc⟩ p ⟨z, -, rfl⟩
      rcases n with _ | n
      · change sigmaMap 0 c z ∈ wedgeBase X
        rw [sigmaMap_apply, Subsingleton.elim z ![]]
        exact hc
      · exact hc.elim)
    (by
      apply subset_antisymm
      · refine iUnion_subset fun n => iUnion_subset fun ⟨c, hc⟩ => ?_
        rintro p ⟨z, -, rfl⟩
        rcases n with _ | n
        · change sigmaMap 0 c z ∈ wedgeBase X
          rw [sigmaMap_apply, Subsingleton.elim z ![]]
          exact hc
        · exact hc.elim
      · rintro ⟨j, x⟩ (hx : x = _)
        obtain ⟨c, hc⟩ := (wedgeSummand X j).isVertex
        simp only [mem_iUnion]
        refine ⟨0, ⟨(⟨j, c⟩ : Σ j, cell (univ : Set (wedgeSummand X j).Carrier) 0), hc⟩, ![],
          by simp, ?_⟩
        change sigmaMap 0 (⟨j, c⟩ : Σ j, cell (univ : Set (wedgeSummand X j).Carrier) 0) ![] = _
        rw [sigmaMap_apply, hc, hx])

/-- The basepoint of the extra one-point summand. -/
def wedgeBasepoint : WedgeSum X := ⟨none, PUnit.unit⟩

theorem wedgeBasepoint_mem : wedgeBasepoint X ∈ wedgeBase X := rfl

/-- **The wedge of a family of based CW complexes.** The quotient of the disjoint union of the
summands in which all basepoints are identified to one point, the basepoint of the wedge. The
disjoint union has an extra one-point summand, so that the empty wedge is a point. The CW
structure comes from collapsing the subcomplex of basepoints.

Source: [A. Hatcher, *Algebraic Topology* (Chapter 0, “Wedge Sum”, p. 10)][hatcher2022online]. -/
def wedge : BasedCWComplex.{u} :=
  letI := CWComplex.sigma (X := fun j => (wedgeSummand X j).Carrier)
  ofCollapse (Under.mk (TopCat.ofHom (ContinuousMap.const PUnit
      (Quotient.mk (collapseSetoid (wedgeBase X)) (wedgeBasepoint X))) :
      TopCat.of PUnit ⟶ TopCat.of (Quotient (collapseSetoid (wedgeBase X)))))
    (wedgeBaseSubcomplex X) (wedgeBasepoint_mem X) ⟨Quotient.mk _, continuous_quotient_mk'⟩
    isQuotientMap_quotient_mk' (fun _ _ => Quotient.eq) rfl

/-- The inclusion of a summand into the wedge. -/
def wedgeInclusion (i : I) : X i ⟶ wedge X :=
  homMk (Under.homMk (TopCat.ofHom (⟨fun x => Quotient.mk (collapseSetoid (wedgeBase X))
      (⟨some i, x⟩ : WedgeSum X), continuous_quotient_mk'.comp continuous_sigmaMk⟩ :
      C((X i).Carrier, Quotient (collapseSetoid (wedgeBase X)))))
    (by
      ext
      exact Quotient.sound (Or.inr ⟨rfl, wedgeBasepoint_mem X⟩)))

end Wedge

/-! ### Reduced suspension -/

/-- The standard circle, pointed at its north pole, as a based compactly generated weak
Hausdorff space. -/
def circleBasedSpace : BasedSpace.{u} :=
  ⟨TopCat.pointedSphere.{u} 1, inferInstanceAs (CompactlyGeneratedSpace (TopCat.sphere.{u} 1)),
    inferInstanceAs (WeakHausdorffSpace (TopCat.sphere.{u} 1))⟩

/-- The based compactly generated weak Hausdorff space underlying a based CW complex. -/
def toBasedSpace : BasedSpace.{u} :=
  ⟨X.toPointedTopCat, uCompactlyGeneratedSpace_of_classicalCW X.Carrier, inferInstance⟩

theorem isQuotientMap_smashQuotient :
    IsQuotientMap (smashProduct.quotient circleBasedSpace.{u} X.toBasedSpace) := by
  let _ := CWComplex.circleProd (X := X.Carrier)
  have := uCompactlyGeneratedSpace_of_classicalCW (TopCat.sphere.{u} 1 × X.Carrier)
  refine ⟨⟨(smashProduct.quotient_topology _ _).trans ?_⟩,
    smashProduct.surjective _ _⟩
  exact congrArg _ (eq_compactlyGenerated (X := TopCat.sphere.{u} 1 × X.Carrier)).symm

/-- **The reduced suspension `S¹ ∧ X` of a based CW complex.** The smash product of the circle,
pointed at its north pole, with $X$: the quotient of $S^1\times X$ collapsing
$S^1\times\{x_0\}\cup\{\text{north}\}\times X$ to the basepoint. Its CW structure comes from
the product cells of $S^1\times X$ by collapsing that subcomplex.

Source: [A. Hatcher, *Algebraic Topology* (Chapter 0, “Smash Product”, p. 10)][hatcher2022online]
and [A. Hatcher, *Algebraic Topology* (Chapter 0, Example 0.10, p. 12)][hatcher2022online], where
the reduced suspension is $X\wedge S^1$. The smash product is
`MathlibExt.Topology.SmashProductWanted.smashProduct`. -/
def suspension : BasedCWComplex.{u} :=
  letI := CWComplex.circleProd (X := X.Carrier)
  ofCollapse (smashProduct.obj circleBasedSpace X.toBasedSpace)
    (CWComplex.circleWedge X.basepoint X.baseCell X.map_baseCell)
    (a := (circleNorth, X.basepoint)) (Or.inl rfl)
    ⟨_, X.isQuotientMap_smashQuotient.continuous⟩ X.isQuotientMap_smashQuotient
    (smashProduct.eq_iff circleBasedSpace X.toBasedSpace)
    ((smashProduct.basepoint_iff circleBasedSpace
      X.toBasedSpace _).mpr (Or.inl rfl))

/-- The suspension `S¹ ∧ f` of a based map `f`. -/
def suspensionMap {X Y : BasedCWComplex.{u}} (f : X ⟶ Y) : X.suspension ⟶ Y.suspension :=
  homMk (smashProduct.map (X := circleBasedSpace) (X' := circleBasedSpace)
    (Y := X.toBasedSpace) (Y' := Y.toBasedSpace) (𝟙 _) (pointedHom f))

end BasedCWComplex
