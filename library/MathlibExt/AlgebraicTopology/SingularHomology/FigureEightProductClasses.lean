/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.FigureEightPetalHomology
public import MathlibExt.AlgebraicTopology.SingularHomology.Sphere.Product
public import Mathlib.Algebra.Category.Grp.Biproducts
public import Mathlib.RingTheory.Noetherian.Orzech
import Mathlib.Tactic

/-! # Sphere - product splitting for the circle times the two - petal wedge -/

public noncomputable section
open Set Function Topology CategoryTheory CategoryTheory.Limits AlgebraicTopology
open scoped MonoidalCategory
namespace PetalProduct
local notation "T" => UnitAddCircle
local notation "W" => CyclicWedgeCover.base (0 : UnitAddCircle)
local notation "Z" => AddCommGrpCat.of ℤ
local notation "H" => singularHomologyℤFunctor

private def switchSphere (X : TopCat.{0}) : TopCat.of (T × X) ≅ X ⊗ TopCat.sphere.{0} 1 :=
  TopCat.isoOfHomeo ((Homeomorph.prodComm T X).trans
    ((Homeomorph.refl X).prodCongr (TopCat.homeoOfIso circleSphere)))

private def productSplit (X : TopCat.{0}) (m : ℕ) : singularHomologyℤ (1 + m) (TopCat.of (T × X)) ≅
    singularHomologyℤ (1 + m) X ⊞ singularHomologyℤ m X :=
  (H _).mapIso (switchSphere X) ≪≫ (SphereProduct.singularSplitting Z 1 m).app X

private def zeroH (X : TopCat.{0}) [PathConnectedSpace X] : singularHomologyℤ 0 X ≅ Z :=
  @asIso _ _ _ _ (X.singularHomology₀ε Z) (inferInstanceAs (IsIso (X.singularHomology₀ε Z)))

private def wedgeZero : singularHomologyℤ 0 (TopCat.of W) ≅ Z := by
  let _ := wedge_pathConnected; exact zeroH (TopCat.of W)

private def wedgeOne : singularHomologyℤ 1 (TopCat.of W) ≅ AddCommGrpCat.of (ℤ × ℤ) :=
  (petalSum 1 (by decide)).symm ≪≫ biprod.mapIso circleClass circleClass ≪≫
    AddCommGrpCat.biprodIsoProd Z Z

private lemma wedgeHigh (n : ℕ) (h : 2 ≤ n) : IsZero (singularHomologyℤ n (TopCat.of W)) := by
  let C := singularHomologyℤ n (TopCat.of T)
  have hC : IsZero C := circle_high n h
  let e : C ⊞ C ≅ C := (isoBiprodZero hC).symm
  exact hC.of_iso ((petalSum n (by omega)).symm ≪≫ e)

-- Orient the domain of each torus inclusion identically: swap factors into the sphere - product
-- convention, use its shifted summand and the fixed homology orientation of the petal circle.
def torusOrientation : singularHomologyℤ 2 (TopCat.of (T × T)) ≅ Z :=
  productSplit (TopCat.of T) 1 ≪≫ (isoZeroBiprod (circle_high 2 (by decide))).symm ≪≫ circleClass

private def reverseBlocks : AddCommGrpCat.of ((ℤ × ℤ) × ℤ) ≅ AddCommGrpCat.of (ℤ × (ℤ × ℤ)) :=
  (AddEquiv.prodComm : ((ℤ × ℤ) × ℤ) ≃+ (ℤ × (ℤ × ℤ))).toAddCommGrpIso

private def rankOne : singularHomologyℤ 1 (TopCat.of (T × W)) ≅ AddCommGrpCat.of (ℤ × (ℤ × ℤ)) :=
  productSplit (TopCat.of W) 0 ≪≫ biprod.mapIso wedgeOne wedgeZero ≪≫
    AddCommGrpCat.biprodIsoProd (AddCommGrpCat.of (ℤ × ℤ)) Z ≪≫ reverseBlocks

private def rankTwo : singularHomologyℤ 2 (TopCat.of (T × W)) ≅ AddCommGrpCat.of (ℤ × ℤ) :=
  productSplit (TopCat.of W) 1 ≪≫ (isoZeroBiprod (wedgeHigh 2 (by decide))).symm ≪≫ wedgeOne

def productZero : singularHomologyℤ 0 (TopCat.of (T × W)) ≅ Z := by
  let _ := wedge_pathConnected
  let _ : PathConnectedSpace T := (show Function.Surjective ((↑) : ℝ → T) from
    QuotientAddGroup.mk'_surjective _).pathConnectedSpace (AddCircle.continuous_mk' (1 : ℝ))
  exact zeroH (TopCat.of (T × W))

lemma productHigh (m : ℕ) : IsZero (singularHomologyℤ (m + 3) (TopCat.of (T × W))) := by
  let X := TopCat.of W
  have e := productSplit X (m + 2)
  have z := wedgeHigh (1 + (m + 2)) (by omega)
  let k : (singularHomologyℤ (1 + (m + 2)) X ⊞ singularHomologyℤ (m + 2) X) ≅
      singularHomologyℤ (1 + (m + 2)) X :=
    (isoBiprodZero (wedgeHigh (m + 2) (by omega))).symm
  exact (show 1 + (m + 2) = m + 3 by omega) ▸ z.of_iso (e ≪≫ k)

def torusSwap : TopCat.of (T × T) ⟶ TopCat.of T ⊗ TopCat.sphere.{0} 1 :=
  (switchSphere (TopCat.of T)).hom

lemma torusSwap_apply (u v : T) : torusSwap (u, v) = (v, circleSphere.hom u) := by rfl

lemma torusOrientation_read (x : singularHomologyℤ 2 (TopCat.of (T × T))) : torusOrientation.hom x =
    circleClass.hom ((biprod.snd : singularHomologyℤ 2 (TopCat.of T) ⊞
      singularHomologyℤ 1 (TopCat.of T) ⟶ singularHomologyℤ 1 (TopCat.of T))
      ((SphereProduct.singularSplitting Z 1 1).hom.app (TopCat.of T)
        ((H 2).map torusSwap x))) := by rfl

local notation "X" => T × W

def loop : Fin 3 → C(T, X) := ![
  ⟨fun u ↦ (u, petal false 0), continuous_id.prodMk continuous_const⟩,
  ⟨fun u ↦ (0, petal false u), continuous_const.prodMk (petal false).continuous⟩,
  ⟨fun u ↦ (0, petal true u), continuous_const.prodMk (petal true).continuous⟩]

def projectLoop : Fin 3 → C(X, T) := ![
  ⟨Prod.fst, continuous_fst⟩, (readPetal false).comp ⟨Prod.snd, continuous_snd⟩,
  (readPetal true).comp ⟨Prod.snd, continuous_snd⟩]

lemma loop_apply (u : T) (i : Fin 3) : loop i u =
    ![(u, petal false 0), (0, petal false u), (0, petal true u)] i := by fin_cases i <;> rfl

lemma projectLoop_apply (x : X) (i : Fin 3) : projectLoop i x =
    ![x.1, x.2.val.1, x.2.val.2] i := by fin_cases i <;> rfl

private lemma proj_loop (i j : Fin 3) : TopCat.ofHom (loop i) ≫ TopCat.ofHom (projectLoop j) =
    if i = j then 𝟙 (TopCat.of T) else TopCat.ofHom (.const T (0 : T)) := by
  fin_cases i <;> fin_cases j <;> ext <;> rfl

@[expose] def sheet (b : Bool) : C(T × T, X) := ⟨fun u ↦ (u.1, petal b u.2),
  continuous_fst.prodMk ((petal b).continuous.comp continuous_snd)⟩

def retractSheet (b : Bool) : C(X, T × T) := ⟨fun x ↦ (x.1, readPetal b x.2),
  continuous_fst.prodMk ((readPetal b).continuous.comp continuous_snd)⟩

lemma sheet_apply (b : Bool) (u v : T) : sheet b (u, v) = (u, petal b v) := by rfl
lemma retractSheet_apply (b : Bool) (x : X) : retractSheet b x = (x.1, readPetal b x.2) := by rfl

private def toFirst : TopCat.of (T × T) ⟶ TopCat.of T := TopCat.ofHom ⟨Prod.fst, continuous_fst⟩
private def fromFirst : TopCat.of T ⟶ TopCat.of (T × T) := TopCat.ofHom
  ⟨fun t ↦ (t, 0), continuous_id.prodMk continuous_const⟩
private lemma proj_sheet (i j : Bool) : TopCat.ofHom (sheet i) ≫ TopCat.ofHom (retractSheet j) =
    if i = j then 𝟙 _ else toFirst ≫ fromFirst := by cases i <;> cases j <;> rfl

private lemma nullConst : (H 1).map (TopCat.ofHom (.const T (0 : T))) = 0 := by
  let p : TopCat.of T ⟶ TopCat.of Unit := TopCat.ofHom (.const T ())
  let q : TopCat.of Unit ⟶ TopCat.of T := TopCat.ofHom (.const Unit 0)
  have eq : TopCat.ofHom (.const T (0 : T)) = p ≫ q := rfl
  rw [eq, Functor.map_comp, (isZero_singularHomologyℤ_of_contractible 1 (by decide) Unit).eq_of_tgt
    ((H 1).map p) 0, zero_comp]

private lemma killOtherSheet : (H 2).map (toFirst ≫ fromFirst) = 0 := by
  rw [Functor.map_comp, (circle_high 2 (by decide)).eq_of_tgt ((H 2).map toFirst) 0, zero_comp]

-- Use maps of the actual spaces in both directions. The rank comparison above makes
-- the surjective homology - coordinate maps injective over the integers, without making
-- choices of signs in a noncanonical splitting.
private def loopIn (i : Fin 3) : Z ⟶ singularHomologyℤ 1 (TopCat.of X) :=
  circleClass.inv ≫ (H 1).map (TopCat.ofHom (loop i))
private def loopOut (i : Fin 3) : singularHomologyℤ 1 (TopCat.of X) ⟶ Z :=
  (H 1).map (TopCat.ofHom (projectLoop i)) ≫ circleClass.hom
private lemma loop_pair (i j : Fin 3) : loopIn i ≫ loopOut j = if i = j then 𝟙 Z else 0 := by
  unfold loopIn loopOut
  rw [Category.assoc, ← Category.assoc ((H 1).map _), ← Functor.map_comp, proj_loop]
  split_ifs
  · simp
  · rw [nullConst, zero_comp, comp_zero]

private def torusIn (i : Bool) : Z ⟶ singularHomologyℤ 2 (TopCat.of X) :=
  torusOrientation.inv ≫ (H 2).map (TopCat.ofHom (sheet i))
private def torusOut (i : Bool) : singularHomologyℤ 2 (TopCat.of X) ⟶ Z :=
  (H 2).map (TopCat.ofHom (retractSheet i)) ≫ torusOrientation.hom
private lemma torus_pair (i j : Bool) : torusIn i ≫ torusOut j = if i = j then 𝟙 Z else 0 := by
  unfold torusIn torusOut
  rw [Category.assoc, ← Category.assoc ((H 2).map _), ← Functor.map_comp, proj_sheet]
  split_ifs
  · simp
  · rw [killOtherSheet, zero_comp, comp_zero]

private def readOne : singularHomologyℤ 1 (TopCat.of X) →+ ℤ × (ℤ × ℤ) :=
  (loopOut 0).hom.prod ((loopOut 1).hom.prod (loopOut 2).hom)
private def readTwo : singularHomologyℤ 2 (TopCat.of X) →+ ℤ × ℤ :=
  (torusOut false).hom.prod (torusOut true).hom

private lemma loop_entry (i j : Fin 3) (z : ℤ) :
    loopOut j (loopIn i z) = if i = j then z else 0 := by
  have h := ConcreteCategory.congr_hom (loop_pair i j) z
  split_ifs at h ⊢ <;> exact h
private lemma torus_entry (i j : Bool) (z : ℤ) :
    torusOut j (torusIn i z) = if i = j then z else 0 := by
  have h := ConcreteCategory.congr_hom (torus_pair i j) z
  split_ifs at h ⊢ <;> exact h

private lemma read_loop (i : Fin 3) (z : ℤ) : readOne (loopIn i z) =
    ![(z, (0, 0)), (0, (z, 0)), (0, (0, z))] i := by
  change (loopOut 0 (loopIn i z), loopOut 1 (loopIn i z), loopOut 2 (loopIn i z)) = _
  rw [loop_entry i 0 z, loop_entry i 1 z, loop_entry i 2 z]; fin_cases i <;> rfl
private lemma read_sheet (i : Bool) (z : ℤ) : readTwo (torusIn i z) =
    if i then (0, z) else (z, 0) := by
  change (torusOut false (torusIn i z), torusOut true (torusIn i z)) = _
  rw [torus_entry, torus_entry]; cases i <;> rfl

private lemma readOne_onto : Surjective readOne := by
  rintro ⟨a, b, c⟩; refine ⟨loopIn 0 a + loopIn 1 b + loopIn 2 c, ?_⟩
  rw [map_add, map_add, read_loop, read_loop, read_loop]; simp
private lemma readTwo_onto : Surjective readTwo := by
  rintro ⟨a, b⟩; refine ⟨torusIn false a + torusIn true b, ?_⟩
  rw [map_add, read_sheet, read_sheet]; simp

def markedOne : singularHomologyℤ 1 (TopCat.of X) ≃+ ℤ × (ℤ × ℤ) :=
  AddEquiv.ofBijective readOne ⟨IsNoetherian.injective_of_surjective_of_injective
    rankOne.addCommGroupIsoToAddEquiv.toIntLinearEquiv.toLinearMap readOne.toIntLinearMap
    rankOne.addCommGroupIsoToAddEquiv.injective readOne_onto, readOne_onto⟩

def markedTwo : singularHomologyℤ 2 (TopCat.of X) ≃+ ℤ × ℤ :=
  AddEquiv.ofBijective readTwo ⟨IsNoetherian.injective_of_surjective_of_injective
    rankTwo.addCommGroupIsoToAddEquiv.toIntLinearEquiv.toLinearMap readTwo.toIntLinearMap
    rankTwo.addCommGroupIsoToAddEquiv.injective readTwo_onto, readTwo_onto⟩

/-- **The three coordinate circles give the ordered first-homology basis.**

In the product of a circle with two circles wedged at a point, take the first circle
at the wedge point, then the two petal circles at the base point of the first factor.
Under the marked integral first-homology coordinates, their inclusion maps carry a
circle class of coefficient $z$ to $(z,0,0)$, $(0,z,0)$ and $(0,0,z)$, respectively.

Source: Derived here for the calculation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.2, Exercise 9(b), printed p. 156. -/
lemma loop_basis (i : Fin 3) (z : ℤ) : markedOne ((H 1).map (TopCat.ofHom (loop i))
    (circleClass.inv z)) = ![(z, (0, 0)), (0, (z, 0)), (0, (0, z))] i := read_loop i z

/-- **The two petal tori give the ordered second-homology basis.**

Take the product of a circle with the wedge of two circles. Include a torus by using
the identity on the first circle and one chosen petal on the second. With the same
sphere-product orientation on both source tori, a class of coefficient $z$ maps to
$(z,0)$ for the first petal and $(0,z)$ for the second in integral second homology.

Source: Derived here for the calculation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.2, Exercise 9(b), printed p. 156. -/
lemma sheet_basis (i : Bool) (z : ℤ) : markedTwo ((H 2).map (TopCat.ofHom (sheet i))
    (torusOrientation.inv z)) = if i then (0, z) else (z, 0) := read_sheet i z

/-- **Three circle projections recover the coefficients of every one-cycle class.**

Project the circle times the two-petal wedge onto the first circle, then onto each
petal circle by ignoring the first factor and collapsing the other petal. For any integral
first-homology class, its ordered triple of coefficients consists of the oriented circle
coefficients of its three images under these maps.

Source: Derived here for the calculation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.2, Exercise 9(b), printed p. 156. -/
lemma loop_coordinates (x : singularHomologyℤ 1 (TopCat.of X)) : markedOne x =
    (circleClass.hom ((H 1).map (TopCat.ofHom (projectLoop 0)) x),
     circleClass.hom ((H 1).map (TopCat.ofHom (projectLoop 1)) x),
     circleClass.hom ((H 1).map (TopCat.ofHom (projectLoop 2)) x)) := by rfl

/-- **The two torus retractions read off every integral two-cycle class.**

For each petal of the figure eight, its circle projection collapses the other petal
to the common vertex. Multiply each projection by the identity on a further circle.
The ordered coordinates of an integral second-homology class of this product are the
torus coefficients of its images under these two retractions, in the common orientation.

Source: Derived here for the calculation posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.2, Exercise 9(b), printed p. 156. -/
lemma sheet_coordinates (x : singularHomologyℤ 2 (TopCat.of X)) : markedTwo x =
    (torusOrientation.hom ((H 2).map (TopCat.ofHom (retractSheet false)) x),
     torusOrientation.hom ((H 2).map (TopCat.ofHom (retractSheet true)) x)) := by rfl

lemma inverse_loops (a b c : ℤ) : markedOne.symm (a, b, c) =
    (H 1).map (TopCat.ofHom (loop 0)) (circleClass.inv a) +
      (H 1).map (TopCat.ofHom (loop 1)) (circleClass.inv b) +
        (H 1).map (TopCat.ofHom (loop 2)) (circleClass.inv c) := by
  apply markedOne.injective
  rw [markedOne.apply_symm_apply, map_add, map_add, loop_basis, loop_basis, loop_basis]; simp

lemma inverse_tori (a b : ℤ) : markedTwo.symm (a, b) =
    (H 2).map (TopCat.ofHom (sheet false)) (torusOrientation.inv a) +
      (H 2).map (TopCat.ofHom (sheet true)) (torusOrientation.inv b) := by
  apply markedTwo.injective
  rw [markedTwo.apply_symm_apply, map_add, sheet_basis, sheet_basis]; simp

open ZeroObject in
/-- **Integral singular homology of a circle times a figure eight.**

The product of a circle with the wedge of two circles has integral singular homology
$\mathbb Z$ in degree zero, $\mathbb Z^3$ in degree one and $\mathbb Z^2$ in degree two.
All higher groups are zero.

Source: Posed as an exercise in A. Hatcher,
[*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), online edition,
§2.2, Exercise 9(b), printed p. 156. -/
def groups (n : ℕ) : singularHomologyℤ n (TopCat.of X) ≅
    match n with
    | 0 => Z
    | 1 => AddCommGrpCat.of (ℤ × (ℤ × ℤ))
    | 2 => AddCommGrpCat.of (ℤ × ℤ)
    | _ + 3 => 0 := by
  match n with
  | 0 => exact productZero
  | 1 => exact markedOne.toAddCommGrpIso
  | 2 => exact markedTwo.toAddCommGrpIso
  | m + 3 => exact (productHigh m).isoZero

lemma groups_one : groups 1 = markedOne.toAddCommGrpIso := by rfl
lemma groups_two : groups 2 = markedTwo.toAddCommGrpIso := by rfl

end PetalProduct
