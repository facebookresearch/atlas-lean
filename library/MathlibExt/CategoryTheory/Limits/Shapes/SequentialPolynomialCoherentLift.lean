/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialCoherentLiftAffine
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialSplitPolynomialCoefficients
public import Mathlib.RingTheory.Ideal.Span
public meta import Mathlib.Tactic

/-!
# Polynomial inputs with actual coherent middle lifts

For the published off-diagonal polynomial extension, the quotient input
\(x_p\) is the coherent constant polynomial \(p\). The existing period-two
product map is a primitive for \(p=1-X^2\), hence gives an actual middle-limit
lift with coordinates \((-1,1-X^2)\), \((-X,1-X^2)\), alternating thereafter.

Its multiples give every liftable polynomial input. Conversely, a coherent
lift kills the original positive coordinate, so the existing principal
annihilator theorem forces \(p\in(1-X^2)\). This retains arbitrary commutative
coefficient rings, including rings with zero divisors.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe uR

namespace CategoryTheory.Limits.SequentialSplitPolynomial

variable (R : Type uR) [CommRing R]

/-- **The actual polynomial quotient input.** In the original polynomial
tower sequence over \(R\), \(x_p\) is scalar multiplication by
\(p\in R[X]\) followed by the existing coherent unit map. The regular
\(R[X]\)-module and original quotient limit are retained.

Source: derived here. -/
def polynomialQuotientInput (p : Polynomial R) :
    SequentialPolynomial.regular R ⟶ limit (quotientTower R) :=
  SequentialPolynomial.scalar R p ≫ unitLimit R

/-- **Projection readout of a polynomial input.** For every index \(n\),
the \(n\)-th actual limit leg of \(x_p\) is multiplication by \(p\) on
\(R[X]\). The coefficient ring is any commutative ring.

Source: derived here. -/
@[reassoc]
theorem polynomialQuotientInput_π (p : Polynomial R) (n : ℕ) :
    polynomialQuotientInput R p ≫ limit.π (quotientTower R) (op n) =
      SequentialPolynomial.scalar R p := by
  have hu : unitLimit R ≫ limit.π (quotientTower R) (op n) =
      𝟙 (SequentialPolynomial.regular R) := by
    rw [← sequentialLimitToProduct_π, ← Category.assoc, unitLimit_product]
    simp only [unitProduct, Pi.lift_comp_π]
  rw [polynomialQuotientInput, Category.assoc, hu, Category.comp_id]

/-- **Scalar precomposition of the quotient input.** For polynomials
\(p,q\), precomposing \(x_p\) by multiplication by \(q\) gives
\(x_{pq}\) in the same original quotient limit.

Source: derived here. -/
theorem polynomialQuotientInput_comp_scalar (p q : Polynomial R) :
    SequentialPolynomial.scalar R q ≫ polynomialQuotientInput R p =
      polynomialQuotientInput R (p * q) := by
  have hs : SequentialPolynomial.scalar R q ≫ SequentialPolynomial.scalar R p =
      SequentialPolynomial.scalar R (p * q) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change p * (q * z) = (p * q) * z
    exact (mul_assoc p q z).symm
  rw [polynomialQuotientInput, polynomialQuotientInput, ← Category.assoc, hs]

/-- **An actual period-two boundary primitive.** The published periodic
product map \((1,X,1,X,\ldots)\) is a primitive for the raw representative
of \(x_{1-X^2}\) in the original off-diagonal extension over any \(R\).

Source: derived here. -/
def periodicBoundaryPrimitive :
    SequentialBoundaryPrimitive (sequence R) (objectwiseSplitting R)
      (polynomialQuotientInput R (SequentialPolynomial.annihilatorPolynomial R)) := by
  refine ⟨SequentialPolynomial.periodicMap R, ?_⟩
  rw [SequentialPolynomial.periodic_boundary_map, polynomialQuotientInput,
    sequentialSplitBoundaryRepresentative_comp_left, unitRepresentative_alternating]

/-- **An actual non-unit polynomial lift.** Correcting the original
product section by the period-two primitive constructs a coherent lift of
\(x_{1-X^2}\) to the original middle limit. No projectivity premise is needed.

Source: derived here. -/
def periodicCoherentLift :
    SequentialCoherentLift (sequence R)
      (polynomialQuotientInput R (SequentialPolynomial.annihilatorPolynomial R)) :=
  sequentialPrimitiveToLift (sequence R) (objectwiseSplitting R) _
    (periodicBoundaryPrimitive R)

/-- **Quotient readout of the periodic lift.** The actual middle-limit
map just constructed has quotient exactly \(x_{1-X^2}\), over every
commutative coefficient ring \(R\).

Source: derived here. -/
@[reassoc]
theorem periodicCoherentLift_quotient :
    (periodicCoherentLift R).val ≫ limMap (sequence R).g =
      polynomialQuotientInput R (SequentialPolynomial.annihilatorPolynomial R) :=
  (periodicCoherentLift R).property

/-- **Product readout of the periodic lift.** For the same original
extension, its middle product is the actual section lift of \(x_{1-X^2}\)
minus the periodic primitive followed by the original inclusion.

Source: derived here. -/
@[reassoc]
theorem periodicCoherentLift_toProduct :
    (periodicCoherentLift R).val ≫ sequentialLimitToProduct (middleTower R) =
      sequentialSplitBoundaryLift (sequence R) (objectwiseSplitting R)
        (polynomialQuotientInput R (SequentialPolynomial.annihilatorPolynomial R)) -
      SequentialPolynomial.periodicMap R ≫ sequentialProductMap (sequence R).f :=
  sequentialPrimitiveToLift_toProduct _ _ _ _

/-- **Every actual middle-limit leg of the periodic lift.** At index
\(n\), the leg of the constructed lift is the section after multiplication
by \(1-X^2\), minus inclusion after the native periodic coefficient \(b_n\).
This formula uses the original middle tower over arbitrary commutative \(R\).

Source: derived here. -/
theorem periodicCoherentLift_π (n : ℕ) :
    (periodicCoherentLift R).val ≫ limit.π (middleTower R) (op n) =
      SequentialPolynomial.scalar R (SequentialPolynomial.annihilatorPolynomial R) ≫
        sectionMap R - SequentialPolynomial.scalar R (SequentialPolynomial.periodic R n) ≫
          inclusion R := by
  have he := congrArg
    (fun f : SequentialPolynomial.regular R ⟶ sequentialProduct (middleTower R) =>
      f ≫ Pi.π (fun n : ℕ => (middleTower R).obj (op n)) n)
    (periodicCoherentLift_toProduct R)
  rw [Category.assoc, sequentialLimitToProduct_π, Preadditive.sub_comp] at he
  rw [Category.assoc, sequentialProductMap_π, ← Category.assoc,
    SequentialPolynomial.periodicMap_π] at he
  have hf : (sequence R).f.app (op n) = inclusion R := rfl
  have hl : sequentialSplitBoundaryLift (sequence R) (objectwiseSplitting R)
      (polynomialQuotientInput R (SequentialPolynomial.annihilatorPolynomial R)) ≫
        Pi.π (fun n : ℕ => (middleTower R).obj (op n)) n =
      SequentialPolynomial.scalar R (SequentialPolynomial.annihilatorPolynomial R) ≫
        sectionMap R := by
    rw [polynomialQuotientInput, sequentialSplitBoundaryLift_comp_left,
      Category.assoc, unitLift_π]
  rw [hf, hl] at he
  exact he

/-- **Element coordinates of the nonzero periodic lift.** For
\(z\in R[X]\), the actual \(n\)-th middle component is
\((-b_nz,(1-X^2)z)\), where \(b_n=1,X,1,X,\ldots\) is the published periodic
coefficient. The coefficient ring remains arbitrary commutative.

Source: derived here. -/
theorem periodicCoherentLift_apply (n : ℕ) (z : Polynomial R) :
    ((periodicCoherentLift R).val ≫ limit.π (middleTower R) (op n)).hom z =
      (-(SequentialPolynomial.periodic R n * z),
        SequentialPolynomial.annihilatorPolynomial R * z) := by
  rw [periodicCoherentLift_π]
  change (0, SequentialPolynomial.annihilatorPolynomial R * z) -
    (SequentialPolynomial.periodic R n * z, 0) = _
  simp

/-- **Coherent lifts of every principal multiple.** For any
\(q\in R[X]\), scalar precomposition of the periodic lift gives an actual
coherent middle lift of \(x_{(1-X^2)q}\). The original sequence is unchanged.

Source: derived here. -/
def principalMultipleCoherentLift (q : Polynomial R) :
    SequentialCoherentLift (sequence R)
      (polynomialQuotientInput R (SequentialPolynomial.annihilatorPolynomial R * q)) := by
  let y := sequentialCoherentLiftPrecompose (sequence R) (SequentialPolynomial.scalar R q)
    (polynomialQuotientInput R (SequentialPolynomial.annihilatorPolynomial R))
    (periodicCoherentLift R)
  refine ⟨y.val, ?_⟩
  rw [y.property, polynomialQuotientInput_comp_scalar]

/-- **Positive coordinate of a polynomial input.** In the original
extension, the coordinate of \(x_p\) is multiplication by \(p\) followed
by the published alternating-class map. This holds over every commutative \(R\).

Source: derived here. -/
theorem polynomialQuotientInput_coordinate (p : Polynomial R) :
    sequentialSplitBoundaryCoordinate (sequence R) (objectwiseSplitting R)
        (SequentialPolynomial.regular R) (polynomialQuotientInput R p) =
      SequentialPolynomial.scalar R p ≫ SequentialPolynomial.rawClassMap R := by
  rw [sequentialSplitBoundaryCoordinate_apply, polynomialQuotientInput,
    Category.assoc, unitConnecting_rawClassMap]

/-- **The exact polynomial zero-coordinate criterion.** For
\(p\in R[X]\), the positive coordinate of \(x_p\) is zero exactly when
\(p\in(1-X^2)\). The original alternating class and its proved annihilator
supply both directions, without a domain assumption on \(R\).

Source: derived here. -/
theorem polynomialQuotientInput_coordinate_zero_iff (p : Polynomial R) :
    sequentialSplitBoundaryCoordinate (sequence R) (objectwiseSplitting R)
        (SequentialPolynomial.regular R) (polynomialQuotientInput R p) = 0 ↔
      p ∈ SequentialPolynomial.annihilatorIdeal R := by
  rw [polynomialQuotientInput_coordinate]
  constructor
  · intro hz
    have hv := congrArg
      (fun f : SequentialPolynomial.regular R ⟶ SequentialPolynomial.limOne R =>
        f.hom (1 : Polynomial R)) hz
    change (SequentialPolynomial.rawClassMap R).hom
      ((SequentialPolynomial.scalar R p).hom 1) = 0 at hv
    rw [SequentialPolynomial.scalar_apply, mul_one,
      SequentialPolynomial.rawClassMap_apply] at hv
    exact (SequentialPolynomial.rawClass_annihilator_iff R p).mp hv
  · intro hp
    have hz := (SequentialPolynomial.rawClass_annihilator_iff R p).mpr hp
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change (SequentialPolynomial.rawClassMap R).hom
      ((SequentialPolynomial.scalar R p).hom z) = 0
    rw [SequentialPolynomial.scalar_apply, SequentialPolynomial.rawClassMap_apply,
      mul_comm p z, mul_smul, hz, smul_zero]

/-- **The exact polynomial coherent-lifting criterion.** In the original
off-diagonal extension, \(x_p\) admits a coherent middle-limit lift precisely
when \(p\in(1-X^2)\). Principal multiples have actual period-two-based lifts;
a lift kills the positive coordinate. No projectivity hypothesis is needed.

Source: derived here. -/
theorem polynomialQuotientInput_has_lift_iff (p : Polynomial R) :
    (∃ y : SequentialPolynomial.regular R ⟶ limit (middleTower R),
      y ≫ limMap (sequence R).g = polynomialQuotientInput R p) ↔
      p ∈ SequentialPolynomial.annihilatorIdeal R := by
  constructor
  · rintro ⟨y, hy⟩
    apply (polynomialQuotientInput_coordinate_zero_iff R p).mp
    exact sequentialBoundaryCoordinate_zero_of_lift (sequence R) (objectwiseSplitting R)
      (polynomialQuotientInput R p) ⟨y, hy⟩
  · intro hp
    change p ∈ Ideal.span ({SequentialPolynomial.annihilatorPolynomial R} :
      Set (Polynomial R)) at hp
    obtain ⟨q, hq⟩ := (Ideal.mem_span_singleton).mp hp
    refine ⟨(principalMultipleCoherentLift R q).val, ?_⟩
    rw [(principalMultipleCoherentLift R q).property, hq]

/-- **The exact actual first-derived polynomial criterion.** For the same
original extension and input \(x_p\), its transported coordinate in the
existing native \(R^1\lim\) object is zero exactly when \(p\in(1-X^2)\).
The natural object chart is used with its actual resolution hypotheses.

Source: derived here. -/
theorem polynomialQuotientInput_rightDerived_zero_iff (p : Polynomial R) :
    sequentialSplitRightDerivedCoordinate (sequence R) (objectwiseSplitting R)
        (SequentialPolynomial.regular R) (polynomialQuotientInput R p) = 0 ↔
      p ∈ SequentialPolynomial.annihilatorIdeal R :=
  (sequentialRightDerivedCoordinate_zero_iff_boundary (sequence R)
    (objectwiseSplitting R) _).trans (polynomialQuotientInput_coordinate_zero_iff R p)

section Nonzero

variable [Nontrivial R]

/-- **The principal-generator input is nonzero.** Over a nontrivial
commutative \(R\), \(x_{1-X^2}\ne0\): its degree-zero limit projection is
multiplication by \(1-X^2\), whose constant coefficient is one.

Source: derived here. -/
theorem annihilatorInput_ne_zero :
    polynomialQuotientInput R (SequentialPolynomial.annihilatorPolynomial R) ≠ 0 := by
  intro hz
  have hs : SequentialPolynomial.scalar R (SequentialPolynomial.annihilatorPolynomial R) = 0 := by
    rw [← polynomialQuotientInput_π R _ 0, hz, zero_comp]
  have hv := congrArg
    (fun f : SequentialPolynomial.regular R ⟶ SequentialPolynomial.regular R =>
      f.hom (1 : Polynomial R)) hs
  rw [SequentialPolynomial.scalar_apply, mul_one] at hv
  have hc := congrArg (fun p : Polynomial R => p.coeff 0) hv
  have h1 : (1 : R) = 0 := by
    simpa [SequentialPolynomial.annihilatorPolynomial, SequentialPolynomial.symbol] using hc
  exact one_ne_zero h1

/-- **The periodic coherent lift is nonzero.** Over the same nontrivial
\(R\), its quotient is the nonzero polynomial input \(x_{1-X^2}\), so its
underlying map to the actual middle limit cannot vanish.

Source: derived here. -/
theorem periodicCoherentLift_ne_zero : (periodicCoherentLift R).val ≠ 0 := by
  intro hz
  apply annihilatorInput_ne_zero R
  rw [← periodicCoherentLift_quotient, hz, zero_comp]

end Nonzero

end CategoryTheory.Limits.SequentialSplitPolynomial
