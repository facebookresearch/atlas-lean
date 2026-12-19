/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitRoosBoundaryCoordinates
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialPolynomialLimOne
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Algebra.Category.ModuleCat.Products
public meta import Mathlib.Tactic

/-!
# An original objectwise split extension with alternating polynomial bonding

For a commutative coefficient ring \(R\), let \(P=R[X]\). The first tower is the
published regular-module tower with bonding map multiplication by \(X\).
The quotient tower is constant with value \(P\). The middle tower has value
\(P\times P\) and bonding map
\((a,c)\mapsto(Xa-t_nc,c)\), where \(t_n\) is the published alternating sequence
of constant polynomials \(1,0\).

The original inclusion and quotient are \(a\mapsto(a,0)\) and \((a,c)\mapsto c\).
The component section and retraction are actual linear maps. They split every
component sequence, while their incompatibility with the middle bonding map
produces the alternating positive Roos representative.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR

namespace CategoryTheory.Limits.SequentialSplitPolynomial

variable (R : Type uR) [CommRing R]

/-- **The middle regular-product module.** For \(P=R[X]\), this is the actual
\(P\)-module \(P\times P\), in the same carrier universe as \(R\).
The coefficient ring is arbitrary commutative; no domain or flatness premise is needed.

Source: derived here. -/
abbrev middle : SequentialPolynomial.Modules R :=
  ModuleCat.of (Polynomial R) (Polynomial R × Polynomial R)

/-- **The original inclusion into the first coordinate.** This actual linear
map sends \(a\in P\) to \((a,0)\). The category is the published \(P\)-module
category and \(R\) is an arbitrary commutative ring.

Source: derived here. -/
def inclusion : SequentialPolynomial.regular R ⟶ middle R :=
  ModuleCat.ofHom
    { toFun := fun a => (a, 0)
      map_add' := by intro a b; ext <;> simp
      map_smul' := by intro r a; ext <;> simp }

/-- **The original quotient to the second coordinate.** The actual linear map
\((a,c)\mapsto c\) is retained on every original component module.
The coefficient ring is arbitrary commutative.

Source: derived here. -/
def quotient : middle R ⟶ SequentialPolynomial.regular R :=
  ModuleCat.ofHom
    { toFun := Prod.snd
      map_add' := by intro a b; rfl
      map_smul' := by intro r a; rfl }

/-- **The actual component retraction.** The linear map \((a,c)\mapsto a\)
retracts the original inclusion. Its coefficient ring is arbitrary commutative.

Source: derived here. -/
def retraction : middle R ⟶ SequentialPolynomial.regular R :=
  ModuleCat.ofHom
    { toFun := Prod.fst
      map_add' := by intro a b; rfl
      map_smul' := by intro r a; rfl }

/-- **The actual component section.** The linear map \(c\mapsto(0,c)\) sections
the original quotient. It need not commute with the middle bonding map.
The coefficient ring is arbitrary commutative.

Source: derived here. -/
def sectionMap : SequentialPolynomial.regular R ⟶ middle R :=
  ModuleCat.ofHom
    { toFun := fun c => (0, c)
      map_add' := by intro a b; ext <;> simp
      map_smul' := by intro r a; ext <;> simp }

/-- **The original alternating off-diagonal bonding map.** At index \(n\), the
middle map sends \((a,c)\) to \((Xa-t_nc,c)\), with the published alternating
constant polynomial \(t_n\). This is an actual \(P\)-linear map over any
commutative \(R\); no splitting compatibility is assumed.

Source: derived here. -/
def bonding (n : ℕ) : middle R ⟶ middle R :=
  ModuleCat.ofHom
    { toFun := fun z =>
        (Polynomial.X * z.1 - SequentialPolynomial.alternating R n * z.2, z.2)
      map_add' := by
        intro a b
        apply Prod.ext
        · change Polynomial.X * (a.1 + b.1) -
            SequentialPolynomial.alternating R n * (a.2 + b.2) = _
          ring
        · rfl
      map_smul' := by
        intro r z
        apply Prod.ext
        · change Polynomial.X * (r * z.1) -
            SequentialPolynomial.alternating R n * (r * z.2) =
              r * (Polynomial.X * z.1 - SequentialPolynomial.alternating R n * z.2)
          ring
        · rfl }

/-- **The actual middle inverse system.** Its objects are \(P\times P\) and
its consecutive bonding maps are the original alternating off-diagonal maps.
The native inverse-sequence constructor retains all identities and compositions.

Source: derived here. -/
def middleTower : ℕᵒᵖ ⥤ SequentialPolynomial.Modules R :=
  Functor.ofOpSequence (X := fun _ => middle R) (bonding R)

/-- **The original constant quotient system.** It has the regular \(P\)-module
at every index and identity bonding maps. All original maps are retained.

Source: derived here. -/
def quotientTower : ℕᵒᵖ ⥤ SequentialPolynomial.Modules R :=
  (Functor.const ℕᵒᵖ).obj (SequentialPolynomial.regular R)

/-- **Consecutive middle maps are the original bonding maps.** At every \(n\),
the native middle-tower arrow from \(n+1\) to \(n\) is exactly the declared
alternating off-diagonal map. The coefficient ring is arbitrary commutative.

Source: derived here. -/
theorem middleTower_transition (n : ℕ) :
    (middleTower R).map (homOfLE (Nat.le_succ n)).op = bonding R n := by
  simpa only [middleTower] using
    (Functor.ofOpSequence_map_homOfLE_succ (bonding R) n)

/-- **The original inclusions are natural in the inverse-system direction.**
Multiplication by \(X\) on the first tower commutes with the first-coordinate
inclusion into the original middle bonding map. This gives an actual natural
transformation, with no asserted expected naturality input.

Source: derived here. -/
def inclusionTower : SequentialPolynomial.tower R ⟶ middleTower R :=
  NatTrans.ofOpSequence (fun _ => inclusion R) (by
    intro n
    rw [SequentialPolynomial.tower_transition, middleTower_transition]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    change (Polynomial.X * p, 0) =
      (Polynomial.X * p - SequentialPolynomial.alternating R n * 0, 0)
    simp)

/-- **The original quotients are natural in the inverse-system direction.**
The second coordinate of every middle bonding map is unchanged. Hence the
original quotient maps form a natural transformation to the constant system.

Source: derived here. -/
def quotientTowerMap : middleTower R ⟶ quotientTower R :=
  NatTrans.ofOpSequence (fun _ => quotient R) (by
    intro n
    rw [middleTower_transition]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    rfl)

/-- **The original short complex of inverse systems.** Its first, middle and
quotient systems are the actual towers above, with the original first-coordinate
inclusions and second-coordinate quotients. Their composite is zero at every index.

Source: derived here. -/
def sequence : ShortComplex (ℕᵒᵖ ⥤ SequentialPolynomial.Modules R) :=
  ShortComplex.mk (inclusionTower R) (quotientTowerMap R) (by
    apply NatTrans.ext
    intro n
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    rfl)

/-- **The original component sequences are natively split.** Their actual
section and retraction are the two coordinate maps. All three native splitting
equations hold in every \(P\)-module component, over arbitrary commutative \(R\).

Source: derived here. -/
def objectwiseSplitting : SequentialObjectwiseSplitting (sequence R) := fun n =>
  { r := retraction R
    s := sectionMap R
    f_r := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro p
      rfl
    s_g := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro p
      rfl
    id := by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro p
      change (p.1, 0) + (0, p.2) = p
      apply Prod.ext <;> simp }

/-- **The actual inverse-system sequence is short exact.** Native component
splittings earn short exactness of the same original natural-transformation
sequence. This uses no inverse-limit surjectivity premise.

Source: derived here. -/
theorem sequence_shortExact : (sequence R).ShortExact :=
  sequentialShortExact_of_objectwiseSplitting (sequence R) (objectwiseSplitting R)

/-- **The off-diagonal section defect is the original alternating scalar.**
The component section minus its transport through the middle bonding map,
followed by the actual retraction, is multiplication by the published \(t_n\).
The positive sign is determined by the original \(Xa-t_nc\) bonding convention.

Source: derived here. -/
theorem section_difference_retraction (n : ℕ) :
    (sectionMap R - sectionMap R ≫ bonding R n) ≫ retraction R =
      SequentialPolynomial.scalar R (SequentialPolynomial.alternating R n) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro p
  change 0 - (Polynomial.X * 0 - SequentialPolynomial.alternating R n * p) =
    SequentialPolynomial.alternating R n * p
  simp

end CategoryTheory.Limits.SequentialSplitPolynomial
