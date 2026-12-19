/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitPolynomialExtension
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitRightDerivedCoordinates

/-!
# The alternating polynomial class is an actual split-sequence boundary

The constant quotient system of the original off-diagonal extension has an
actual coherent unit morphism. Its product section lift has section components;
the original middle Roos difference and product retraction give the published
alternating \(1,0\) polynomial map.

Hence the positive Roos boundary of this coherent unit is the published
nonzero raw class map. The actual R1 object chart sends its first-derived
coordinate to that map, and evaluation at one is the published nonzero derived
class. This realizes the existing class by an original objectwise split sequence.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe uR

namespace CategoryTheory.Limits.SequentialSplitPolynomial

variable (R : Type uR) [CommRing R]

/-- **The original coherent unit has actual product coordinates.** The native
product map from the regular \(R[X]\)-module to the constant quotient system
has identity component at every index. No expected coherent lift is assumed.

Source: derived here. -/
def unitProduct : SequentialPolynomial.regular R ⟶ sequentialProduct (quotientTower R) :=
  Pi.lift (fun _ : ℕ => 𝟙 (SequentialPolynomial.regular R))

/-- **The product unit is annihilated by the actual constant-tower difference.**
Every bonding map of the quotient system is identity, so its native Roos
difference is zero on the product unit. This holds over every commutative \(R\).

Source: derived here. -/
theorem unitProduct_difference :
    unitProduct R ≫ sequentialDifference (quotientTower R) = 0 := by
  apply Pi.hom_ext
  intro n
  rw [Category.assoc, sequentialDifference_π, Preadditive.comp_sub,
    Pi.lift_π, ← Category.assoc, Pi.lift_π]
  change 𝟙 (SequentialPolynomial.regular R) - 𝟙 _ ≫ 𝟙 _ =
    0 ≫ Pi.π (fun n : ℕ => (quotientTower R).obj (op n)) n
  simp

/-- **The coherent quotient unit is constructed through the native limit kernel.**
The actual product unit factors through the kernel of the quotient Roos
difference, and the published limit-kernel isomorphism gives its original limit
morphism. No inverse-limit outcome is supplied as a premise.

Source: derived here. -/
def unitLimit : SequentialPolynomial.regular R ⟶ limit (quotientTower R) :=
  kernel.lift (sequentialDifference (quotientTower R)) (unitProduct R)
    (unitProduct_difference R) ≫ (sequentialLimitKernelIso (quotientTower R)).inv

/-- **The actual coherent unit retains the original product unit.** Its native
limit-to-product readout is exactly the identity-component product map.
The coefficient ring is arbitrary commutative.

Source: derived here. -/
theorem unitLimit_product :
    unitLimit R ≫ sequentialLimitToProduct (quotientTower R) = unitProduct R := by
  rw [unitLimit, Category.assoc, sequentialLimitKernelIso_inv_comp_toProduct, kernel.lift_ι]

/-- **The product lift of the coherent unit has its actual component section.**
At every \(n\), projection of the constructed lift to the original middle
module is the given second-coordinate section. All component maps are retained.

Source: derived here. -/
theorem unitLift_π (n : ℕ) :
    sequentialSplitBoundaryLift (sequence R) (objectwiseSplitting R) (unitLimit R) ≫
        Pi.π (fun n : ℕ => (middleTower R).obj (op n)) n = sectionMap R := by
  rw [sequentialSplitBoundaryLift, Category.assoc, sequentialSplitProductSection_π,
    ← Category.assoc, unitLimit_product, Pi.lift_π, Category.id_comp]
  rfl

/-- **The original middle difference of the unit lift is the section defect.**
Its \(n\)-th component is the actual section minus that section followed by
the original alternating off-diagonal bonding map. The sign is fixed by the
published Roos difference convention, over arbitrary commutative \(R\).

Source: derived here. -/
theorem unitLift_difference_π (n : ℕ) :
    (sequentialSplitBoundaryLift (sequence R) (objectwiseSplitting R) (unitLimit R) ≫
      sequentialDifference (middleTower R)) ≫
        Pi.π (fun n : ℕ => (middleTower R).obj (op n)) n =
      sectionMap R - sectionMap R ≫ bonding R n := by
  rw [Category.assoc, sequentialDifference_π, Preadditive.comp_sub,
    unitLift_π, ← Category.assoc, unitLift_π, middleTower_transition]

/-- **The actual split representative has the published alternating coordinates.**
Its \(n\)-th first-product projection is multiplication by the native
alternating polynomial \(t_n\). This follows from the original section defect
and its actual first-coordinate retraction.

Source: derived here. -/
theorem unitRepresentative_π (n : ℕ) :
    sequentialSplitBoundaryRepresentative (sequence R) (objectwiseSplitting R) (unitLimit R) ≫
        Pi.π (SequentialPolynomial.family R) n =
      SequentialPolynomial.scalar R (SequentialPolynomial.alternating R n) := by
  rw [sequentialSplitBoundaryRepresentative, Category.assoc,
    sequentialSplitProductRetraction_π, ← Category.assoc, unitLift_difference_π]
  exact section_difference_retraction R n

/-- **The split representative is the actual published alternating product map.**
The equality holds as an original module morphism from \(R[X]\) into the first
tower product. All component maps, bonding terms and signs are retained.

Source: derived here. -/
theorem unitRepresentative_alternating :
    sequentialSplitBoundaryRepresentative (sequence R) (objectwiseSplitting R) (unitLimit R) =
      SequentialPolynomial.alternatingMap R := by
  apply Pi.hom_ext
  intro n
  rw [unitRepresentative_π, SequentialPolynomial.alternatingMap_π]

/-- **The original coherent unit has the published positive raw boundary map.**
The new split-sequence coordinate is exactly the actual alternating class map
\(R[X]\to\lim^1_{\mathrm{Roos}}A\). This is equality of original module maps,
over arbitrary commutative \(R\), rather than a nonzero-class hypothesis.

Source: derived here. -/
theorem unitCoordinate_rawClassMap :
    sequentialSplitBoundaryCoordinate (sequence R) (objectwiseSplitting R)
        (SequentialPolynomial.regular R) (unitLimit R) = SequentialPolynomial.rawClassMap R := by
  change sequentialSplitBoundaryRepresentativeLinear (sequence R) (objectwiseSplitting R)
    (SequentialPolynomial.regular R) (unitLimit R) ≫ sequentialLimOneπ _ = _
  rw [sequentialSplitBoundaryRepresentativeLinear_apply, unitRepresentative_alternating]
  rfl

/-- **The positive Roos connecting map of the unit is the same raw class map.**
For the earned original short exact split extension, the coherent unit followed
by the published positive Roos boundary equals the native alternating class map.
This statement uses no canonical native R1 connecting-map identification.

Source: derived here. -/
theorem unitConnecting_rawClassMap :
    unitLimit R ≫ sequentialRoosConnecting (sequence R) (sequence_shortExact R) =
      SequentialPolynomial.rawClassMap R := by
  rw [← sequentialSplitBoundaryCoordinate_apply, unitCoordinate_rawClassMap]

/-- **The actual first-derived coordinate of the unit retains the existing chart.**
It is the published raw alternating map followed by the inverse natural
\(R^1\lim\)-object chart. This uses the actual published object comparison,
without an arbitrary native connecting-map equation.

Source: derived here. -/
theorem unitRightDerivedCoordinate :
    sequentialSplitRightDerivedCoordinate (sequence R) (objectwiseSplitting R)
        (SequentialPolynomial.regular R) (unitLimit R) =
      SequentialPolynomial.rawClassMap R ≫ (SequentialPolynomial.derivedOneChart R).inv := by
  change sequentialSplitBoundaryCoordinate (sequence R) (objectwiseSplitting R)
    (SequentialPolynomial.regular R) (unitLimit R) ≫ _ = _
  rw [unitCoordinate_rawClassMap]
  rfl

/-- **The first-derived unit coordinate evaluates to the existing derived class.**
The image of the original polynomial one is the published alternating derived
class. Its nonzero certificate is reused from the existing polynomial owner.
All input maps belong to the actual objectwise split extension.

Source: derived here. -/
theorem unitRightDerivedCoordinate_one :
    (sequentialSplitRightDerivedCoordinate (sequence R) (objectwiseSplitting R)
      (SequentialPolynomial.regular R) (unitLimit R)).hom (1 : Polynomial R) =
        SequentialPolynomial.derivedClass R := by
  rw [unitRightDerivedCoordinate]
  change (SequentialPolynomial.derivedOneChart R).inv.hom
      ((SequentialPolynomial.rawClassMap R).hom (1 : Polynomial R)) = _
  rw [SequentialPolynomial.rawClassMap_apply, one_smul]
  rfl

variable [Nontrivial R]

/-- **The actual split-sequence first-derived boundary coordinate is nonzero.**
Its value at polynomial one is the published nonzero alternating derived class.
This holds over every nontrivial commutative \(R\), including \(\mathbb Z\) and
\(\mathbb Z/6\), with the original module worlds and maps retained.

Source: derived here. -/
theorem unitRightDerivedCoordinate_ne_zero :
    sequentialSplitRightDerivedCoordinate (sequence R) (objectwiseSplitting R)
      (SequentialPolynomial.regular R) (unitLimit R) ≠ 0 := by
  intro h
  have hx := congrArg (fun f : SequentialPolynomial.regular R ⟶
    SequentialPolynomial.derivedOne R => f.hom (1 : Polynomial R)) h
  rw [unitRightDerivedCoordinate_one] at hx
  change SequentialPolynomial.derivedClass R = 0 at hx
  exact SequentialPolynomial.derivedClass_ne_zero R hx

/-- **The original coherent unit has no coherent middle lift.** In the actual
objectwise split extension over nontrivial commutative \(R\), no morphism into
\(\lim B\) projects to the constructed unit in \(\lim C\). A nonzero positive
Roos boundary supplies the obstruction; no limit-epi failure is assumed.

Source: derived here. -/
theorem unitLimit_no_middle_lift :
    ¬ ∃ b : SequentialPolynomial.regular R ⟶ limit (middleTower R),
      b ≫ limMap (sequence R).g = unitLimit R := by
  rintro ⟨b, hb⟩
  have hc := congrArg (fun f => f ≫
    sequentialRoosConnecting (sequence R) (sequence_shortExact R)) hb
  rw [Category.assoc, sequentialLimitMap_g_connecting, comp_zero,
    unitConnecting_rawClassMap] at hc
  have hx := congrArg (fun f : SequentialPolynomial.regular R ⟶
    SequentialPolynomial.limOne R => f.hom (1 : Polynomial R)) hc
  rw [SequentialPolynomial.rawClassMap_apply, one_smul] at hx
  exact SequentialPolynomial.rawClass_ne_zero R hx.symm

end CategoryTheory.Limits.SequentialSplitPolynomial
