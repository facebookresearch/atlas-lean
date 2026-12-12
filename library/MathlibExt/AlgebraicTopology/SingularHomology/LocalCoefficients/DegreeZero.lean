/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.LocalCoefficients
-- Use the actual first-vertex inclusions and the signed boundary on those inclusions.
import all MathlibExt.AlgebraicTopology.SingularHomology.LocalCoefficients
public import Mathlib.RepresentationTheory.Coinvariants
import Mathlib.CategoryTheory.Limits.Final
public import MathlibExt.Algebra.Category.Grp.ZModuleEquivalenceCompat

/-! # Zeroth singular homology of an abelian local system -/

noncomputable section

open CategoryTheory Limits AlgebraicTopology Convexity LocalCoefficientSystem.SingularChains
open scoped Simplicial unitInterval

universe u

namespace LocalCoefficientSystem.ZerothHomology

variable {X : TopCat.{u}} (L : LocalCoefficientSystem.{u, u} X)

private abbrev pt (x : X) := (TopCat.toSSetObj₀Equiv (X := X)).symm x

private abbrev zval (z : (TopCat.toSSet.obj X) _⦋0⦌) := vertexValue X z 0

private def inclPt (x : X) : L.obj ⟨x⟩ ⟶ L.singularChainComplex.X 0 := incl L 0 (pt x)

private lemma incl_z (z : (TopCat.toSSet.obj X) _⦋0⦌) : incl L 0 z = inclPt L (zval z) := by
  obtain ⟨x, rfl⟩ := (TopCat.toSSetObj₀Equiv (X := X)).symm.surjective z
  rfl

private abbrev K := L.singularChainComplex

private abbrev quotientMap : (K L).X 0 ⟶ (K L).homology 0 :=
  (K L).pOpcycles 0 ≫ (K L).isoHomologyι₀.inv

/-- **The singular homology class, with local coefficients, of a point with a coefficient.**

An element in the fiber of an abelian local system at a point gives a singular zero-cycle:
the constant zero-simplex at that point with the given coefficient. Its class defines an
additive map from the fiber to zeroth singular homology.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=124), §5.4,
the map from a fiber in the proof of Proposition 5.14(1),
printed pp. 107–108. The pointwise construction does not require connectedness. -/
public def pointClass (x : X) : L.obj ⟨x⟩ ⟶ L.singularChainComplex.homology 0 :=
  inclPt L x ≫ quotientMap L

private abbrev S₁ := (TopCat.toSSet.obj X) _⦋1⦌

private abbrev value (s : S₁ (X := X)) (i : Fin 2) := vertexValue X s i

private abbrev edge (s : S₁ (X := X)) : Path.Homotopic.Quotient (value s 0) (value s 1) :=
  (route (n := Opposite.op ⦋1⦌) (StdSimplex.single 0) (StdSimplex.single 1)).map
    (X.toSSetObjEquiv _ s)

set_option backward.isDefEq.respectTransparency false in
private lemma vertex_congr {x y : X} (h : x = y) :
    eqToHom (congrArg (fun t : X ↦ L.obj ⟨t⟩) h) ≫ inclPt L y = inclPt L x := by
  subst y
  simp

set_option backward.isDefEq.respectTransparency false in
private lemma edge_boundary (s : S₁ (X := X)) :
    incl L 1 s ≫ (K L).d 1 0 =
      (L.transport (edge s)).hom ≫ inclPt L (value s 1) - inclPt L (value s 0) := by
  rw [incl_d L 0 s, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_zsmul, neg_one_zsmul,
    ← sub_eq_add_neg]
  unfold faceComponent
  simp only [dite_eq_right (show (1 : Fin 2) ≠ 0 by decide)]
  rw [incl_z, incl_z]
  apply congrArg₂ (· - ·)
  · apply congrArg ((L.transport (edge s)).hom ≫ ·)
    exact vertex_congr L (by simp [vertexValue, StdSimplex.map_single])
  · exact vertex_congr L (by simp [vertexValue, StdSimplex.map_single])

private def descent (s : Cocone L) : (K L).X 0 ⟶ s.pt := Sigma.desc fun z ↦ s.ι.app ⟨zval z⟩

private lemma descent_pt (s : Cocone L) (x : X) : inclPt L x ≫ descent L s = s.ι.app ⟨x⟩ :=
  Sigma.ι_comp_desc _ _

set_option backward.isDefEq.respectTransparency false in
private lemma closed (s : Cocone L) : (K L).d 1 0 ≫ descent L s = 0 := by
  apply Sigma.hom_ext
  intro z
  change incl L 1 z ≫ _ ≫ _ = _
  rw [← Category.assoc, edge_boundary, Preadditive.sub_comp, Category.assoc, descent_pt, descent_pt]
  change L.map (X := ⟨value z 0⟩) (Y := ⟨value z 1⟩) (edge z) ≫ _ - _ = _
  rw [s.w, sub_self, comp_zero]

private def descH (s : Cocone L) : (K L).homology 0 ⟶ s.pt :=
  (K L).isoHomologyι₀.hom ≫
    (K L).descOpcycles (descent L s) 1 (by simp) (closed L s)

private lemma q_desc (s : Cocone L) : quotientMap L ≫ descH L s = descent L s := by
  change (_ ≫ (K L).isoHomologyι₀.inv) ≫ (K L).isoHomologyι₀.hom ≫ _ = _
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  exact (K L).p_descOpcycles ..

private lemma edge_rel (s : S₁ (X := X)) :
    (L.transport (edge s)).hom ≫ pointClass L (value s 1) = pointClass L (value s 0) := by
  have h : (incl L 1 s ≫ (K L).d 1 0) ≫ quotientMap L = 0 := by simp [quotientMap, Category.assoc]
  rw [edge_boundary, Preadditive.sub_comp, Category.assoc, sub_eq_zero] at h
  exact h

private def Rel {x y : X} (p : Path.Homotopic.Quotient x y) :=
  L.map (X := ⟨x⟩) (Y := ⟨y⟩) p ≫ pointClass L y = pointClass L x

private lemma rel_cast {a b x y : X} (p : Path.Homotopic.Quotient a b)
    (hx : x = a) (hy : y = b) (h : Rel L p) :
    Rel L (p.cast hx hy) := by
  subst x
  subst y
  simpa using h

private lemma path_rel {x y : X} (p : Path x y) : Rel L (.mk p) := by
  let i0 := (StdSimplex.single (0 : Fin 2) : StdSimplex ℝ (Fin 2))
  let i1 := (StdSimplex.single (1 : Fin 2) : StdSimplex ℝ (Fin 2))
  let e := StdSimplex.homeomorphI
  let g : C(StdSimplex ℝ (Fin 2), X) := p.toContinuousMap.comp (ContinuousMap.ofClass e)
  let s : S₁ (X := X) := (X.toSSetObjEquiv _).symm g
  have h0 : e i0 = 0 := by simp [i0, e]
  have h1 : e i1 = 1 := by simp [i1, e]
  have hx : x = value s 0 := (congrArg p h0).trans p.source |>.symm
  have hy : y = value s 1 := (congrArg p h1).trans p.target |>.symm
  have h : Rel L ((edge s).cast hx hy) := rel_cast L _ _ _ (edge_rel L s)
  let idp : Path (0 : I) 1 := ⟨ContinuousMap.id _, rfl, rfl⟩
  let r : Path i0 i1 := (idp.map e.symm.continuous).cast
    (e.symm_apply_eq.mpr h0.symm).symm (e.symm_apply_eq.mpr h1.symm).symm
  have eqr : route (n := Opposite.op ⦋1⦌) i0 i1 = .mk r := Subsingleton.elim ..
  have q : (edge s).cast hx hy = Path.Homotopic.Quotient.mk p := by
    change (((route (n := Opposite.op ⦋1⦌) i0 i1).map g).cast hx hy) = _
    rw [eqr]
    apply congrArg Path.Homotopic.Quotient.mk
    apply Path.ext
    funext t
    change p (e (e.symm t)) = p t
    rw [e.apply_symm_apply]
  exact q ▸ h

/-- **Path transport preserves the class of a local zero-cycle.**

If a path carries a fiber element from one point to another, the two resulting local
zero-cycles represent the same class in zeroth singular homology. This holds on an
arbitrary space and for every abelian local system.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=124), §5.4,
boundary relation in the proof of Proposition 5.14(1),
printed pp. 107–108. The pathwise statement for the singular model is derived here. -/
public theorem transport_pointClass {x y : X} (p : Path.Homotopic.Quotient x y) :
    (L.transport p).hom ≫ pointClass L y = pointClass L x := by
  induction p using Quotient.inductionOn with | h γ => exact path_rel L γ

set_option backward.isDefEq.respectTransparency false in
private def cocone : Cocone L where
  pt := (K L).homology 0
  ι := { app := fun x ↦ pointClass L x.as
         naturality := fun {x y} f ↦ by
           exact (transport_pointClass L f).trans (Category.comp_id _).symm }

set_option backward.isDefEq.respectTransparency false in
private def isColimit : IsColimit (cocone L) where
  desc := descH L
  fac s x := by
    change (inclPt L x.as ≫ quotientMap L) ≫ _ = _
    rw [Category.assoc, q_desc, descent_pt]
  uniq s m h := by
    apply (cancel_epi (quotientMap L)).mp
    rw [q_desc]
    apply Sigma.hom_ext
    intro z
    obtain ⟨x, rfl⟩ := (TopCat.toSSetObj₀Equiv (X := X)).symm.surjective z
    change inclPt L x ≫ quotientMap L ≫ m = inclPt L x ≫ descent L s
    rw [← Category.assoc, descent_pt]
    exact h ⟨x⟩

/-- **Zeroth singular homology with local coefficients is the colimit of the fibers.**

For an abelian local system on any topological space, its zeroth singular homology is the
colimit of the fiber groups and transport maps on the fundamental groupoid. Fibers in
different path components are not identified. No CW or local connectivity hypothesis is used.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=124), §5.4,
Proposition 5.14(1), printed pp. 107–108, for the
coinvariant description on a path-connected CW complex; the groupoid formula is derived here. -/
public def colimitIso : L.singularChainComplex.homology 0 ≅ colimit L :=
  (isColimit L).coconePointUniqueUpToIso (colimit.isColimit L)

/-- **Point classes give the canonical maps into the colimit.**

Under the colimit identification of zeroth singular homology with local coefficients, the
class of a point with its coefficient is the image under the colimit map from that fiber.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=124), §5.4,
derived from the fiber map in the proof of Proposition
5.14(1), printed pp. 107–108, using the fundamental groupoid on an arbitrary space. -/
public theorem pointClass_colimitIso (x : X) :
    pointClass L x ≫ (colimitIso L).hom = colimit.ι L ⟨x⟩ :=
  (isColimit L).fac (colimit.cocone L) ⟨x⟩

open AddCommGrpCat
open Representation (Coinvariants)

/-- **The integral representation on a fiber of a local system.**

Every based loop acts on the fiber of an abelian local system by forward transport.
These actions define a representation of the fundamental group on that fiber over the integers.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=124), §5.4,
the fundamental-group module used in Proposition
5.14(1), printed p. 107; the representation here is induced by the given local system. -/
@[expose] public def monodromyRep (x : X) :
    Representation ℤ (FundamentalGroup X x) (L.obj ⟨x⟩) :=
  (ModuleCat.endRingEquiv _).toMonoidHom.comp ((L ⋙ ModuleCat.intEquivalence.inverse).mapEnd _)

private abbrev Q (x : X) := AddCommGrpCat.of (monodromyRep L x).Coinvariants

private abbrev mkQ (x : X) : L.obj ⟨x⟩ ⟶ Q L x :=
  ofHom (Coinvariants.mk (monodromyRep L x)).toAddMonoidHom

private def coinCone (x : X) : Cocone (LocalCoefficientSystem.basedLoops x ⋙ L) where
  pt := Q L x
  ι := { app := fun _ ↦ mkQ L x
         naturality := fun {i j} g ↦ by
           apply ConcreteCategory.hom_ext
           intro v
           exact Coinvariants.mk_self_apply (monodromyRep L x) g v }

private def coinColimit (x : X) : IsColimit (coinCone L x) where
  desc s := by
    let j := SingleObj.star (FundamentalGroup X x)
    let f : L.obj ⟨x⟩ ⟶ s.pt := s.ι.app j
    refine ofHom (Coinvariants.lift (monodromyRep L x) f.hom.toIntLinearMap ?_).toAddMonoidHom
    intro g
    apply LinearMap.ext
    intro v
    exact ConcreteCategory.congr_hom (s.w (j := j) (j' := j) (show j ⟶ j from g)) v
  fac s j := by
    cases j
    rfl
  uniq s m h := by
    apply ConcreteCategory.hom_ext
    intro q
    obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective (monodromyRep L x) q
    exact ConcreteCategory.congr_hom (h (SingleObj.star _)) v

/-- **On a path-connected space, zeroth singular homology with local coefficients is the group of
coinvariants of based monodromy.**

For an abelian local system on a path-connected space, zeroth singular homology is the
quotient of the fiber at any basepoint by the subgroup generated by all differences
between an element and its transport around a loop.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=124), §5.4,
Proposition 5.14(1), printed pp. 107–108, for a
path-connected CW complex. The extension to arbitrary path-connected spaces is derived here. -/
public def coinvariantsIso [PathConnectedSpace X] (x : X) :
    L.singularChainComplex.homology 0 ≅ of (monodromyRep L x).Coinvariants :=
  let e := LocalCoefficientSystem.basedLoopsEquivalence x
  colimitIso L ≪≫ (Functor.Final.colimitIso e.functor L).symm ≪≫
    (colimit.isColimit _).coconePointUniqueUpToIso (coinColimit L x)

/-- **A zero-simplex at the basepoint maps to its residue class.**

For a path-connected space and an abelian local system, the isomorphism from zeroth
singular homology to the monodromy coinvariants sends a coefficient at the basepoint
to its residue under the quotient map.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=124), §5.4,
the fiber-to-homology map in the proof of Proposition
5.14(1), printed pp. 107–108, specialized here to singular zero-simplices
without a CW assumption. -/
public theorem pointClass_coinvariantsIso [PathConnectedSpace X] (x : X) :
    pointClass L x ≫ (coinvariantsIso L x).hom =
      ofHom (Coinvariants.mk (monodromyRep L x)).toAddMonoidHom := by
  let e := LocalCoefficientSystem.basedLoopsEquivalence x
  let j := SingleObj.star (FundamentalGroup X x)
  change _ ≫ (colimitIso L).hom ≫ (Functor.Final.colimitIso e.functor L).inv ≫ _ = _
  rw [← Category.assoc, pointClass_colimitIso]
  have hh := Functor.Final.ι_colimitIso_inv e.functor L j
  change colimit.ι L (e.functor.obj j) ≫ (Functor.Final.colimitIso e.functor L).inv ≫ _ = _
  rw [← Category.assoc, hh]
  exact (colimit.isColimit _).comp_coconePointUniqueUpToIso_hom (coinColimit L x) j

private lemma sameClass [PathConnectedSpace X] (x : X) (a b : L.obj ⟨x⟩) :
    pointClass L x a = pointClass L x b ↔ a - b ∈ Coinvariants.ker (monodromyRep L x) := by
  let e := coinvariantsIso L x
  have he (v : L.obj ⟨x⟩) : e.hom (pointClass L x v) = Coinvariants.mk (monodromyRep L x) v :=
    ConcreteCategory.congr_hom (pointClass_coinvariantsIso L x) v
  rw [← (ConcreteCategory.bijective_of_isIso e.hom).injective.eq_iff, he, he]
  exact Coinvariants.mk_eq_iff _

/-- **On a path-connected space, one fiber represents every class in zeroth singular homology with
local coefficients.**

For an abelian local system on a path-connected space, every class in zeroth singular
homology is represented by a single coefficient at any chosen basepoint.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=125), §5.4,
proof of Proposition 5.14(1), printed p. 108, for
a path-connected CW complex. The singular formulation without a CW assumption is derived here. -/
public theorem pointClass_surjective [PathConnectedSpace X] (x : X) :
    Function.Surjective (pointClass L x) := by
  intro b
  obtain ⟨a, ha⟩ := Coinvariants.mk_surjective (monodromyRep L x) ((coinvariantsIso L x).hom b)
  exact ⟨a, (ConcreteCategory.bijective_of_isIso (coinvariantsIso L x).hom).injective
    ((ConcreteCategory.congr_hom (pointClass_coinvariantsIso L x) a).trans ha)⟩

/-- **When two local zero-cycles give the same homology class.**

Let two points in a path-connected space carry coefficients in an abelian local system.
Choose any path between them. Their zeroth singular homology classes agree exactly when
the transported first coefficient minus the second lies in the subgroup generated by the
monodromy differences at the second point. The path need not be uniquely determined.

Source: J. F. Davis and P. Kirk,
[*Lecture Notes in Algebraic Topology*](https://pkirk.pages.iu.edu/papers/gsm35.pdf#page=124), §5.4,
derived from the coinvariant quotient of Proposition
5.14(1), printed pp. 107–108, and the singular path relation. -/
public theorem pointClass_eq_iff [PathConnectedSpace X] {x y : X} (p : Path.Homotopic.Quotient x y)
    (a : L.obj ⟨x⟩) (b : L.obj ⟨y⟩) : pointClass L x a = pointClass L y b ↔
      (L.transport p).hom a - b ∈ Coinvariants.ker (monodromyRep L y) := by
  have he : pointClass L y ((L.transport p).hom a) = pointClass L x a :=
    ConcreteCategory.congr_hom (transport_pointClass L p) a
  rw [← he]
  exact sameClass L y _ b

end LocalCoefficientSystem.ZerothHomology
