/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomSequenceSquares
public import MathlibExt.CategoryTheory.FunctorFamily.EndCoefficientPowers

/-!
# Actual source naturality of coefficient-power exact sequences

Each native End power of an actual coefficient natural transformation has
its actual component operator on Hom groups. A source morphism gives an
integer-linear postcomposition map between these Hom groups. Original
coefficient naturality proves the operator square and induces the literal
kernel-range, kernel-coimage and range-cokernel exact-sequence morphisms.

The source category and its universe are independent of the target category
and Hom carrier universe. Additivity or exactness of the coefficient functor
is not needed for these naturality squares.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uE vE

namespace MathlibExt.EndCoefficient

variable {C : Type uC} [Category.{vC} C]
  {E : Type uE} [Category.{vE} E] [Preadditive E] {F : C ⥤ E}

/-- **The original coefficient power as an actual target component End value.**
The endomorphism at \(M\) is the native evaluation image of \(e^n\).

**Context.** The actual evaluation functor's canonical End-ring map is
used, retaining both the original coefficient functor and source object.

Source: derived here. -/
def componentPowerEnd (e : End F) (n : ℕ) (M : C) : End (F.obj M) :=
  ((evaluation C E).obj M).mapEndRingHom F (e ^ n)

/-- **The component End retains the original coefficient power map.**
Its hom is exactly \(((e^n).asHom)_M\).

Source: derived here. -/
@[simp] theorem componentPowerEnd_asHom (e : End F) (n : ℕ) (M : C) :
    (componentPowerEnd e n M).asHom = (powerFamily e n).app M := rfl

/-- **The original source morphism gives an integer-linear Hom transport.**
For \(q:M\to N\), the map sends \(f:U\to F(M)\) to \(f\gg F(q)\).

**Context.** The target is preadditive and the actual functor map is
retained; no additivity or scalar-linear structure on the coefficient functor is needed.

Source: derived here. -/
def sourceHomTransport (U : E) {M N : C} (q : M ⟶ N) :
    (U ⟶ F.obj M) →ₗ[ℤ] (U ⟶ F.obj N) :=
  CategoryTheory.Linear.rightComp ℤ U (F.map q)

/-- **Actual coefficient-power naturality is the original Hom-operator square.**
The equality is \(L_q\circ P_{e^n_M}=P_{e^n_N}\circ L_q\).

**Context.** The native power natural transformation supplies the
actual source naturality square; no expected comparison outcome is a premise.

Source: derived here. -/
theorem sourceHomTransport_operator_square (e : End F) (n : ℕ) (U : E)
    {M N : C} (q : M ⟶ N) :
    (sourceHomTransport U q).comp (EndHom.postOperator U (componentPowerEnd e n M)) =
      (EndHom.postOperator U (componentPowerEnd e n N)).comp (sourceHomTransport U q) := by
  ext f
  change (f ≫ (powerFamily e n).app M) ≫ F.map q =
    (f ≫ F.map q) ≫ (powerFamily e n).app N
  rw [Category.assoc, ← (powerFamily e n).naturality q, ← Category.assoc]

/-- **Original source naturality gives a kernel-range exact-sequence morphism.**
For \(q:M\to N\), the middle map is \(f\mapsto f\gg F(q)\), with
the native induced maps on the original component-power kernels and ranges.

**Context.** All Hom objects have the target's original carrier universe;
the source category universe remains independent.

Source: derived here. -/
def componentKernelRangeMap (e : End F) (n : ℕ) (U : E) {M N : C} (q : M ⟶ N) :
    EndHom.kernelRangeSequence U (componentPowerEnd e n M) ⟶
      EndHom.kernelRangeSequence U (componentPowerEnd e n N) :=
  EndHom.kernelRangeSquare _ _ (sourceHomTransport U q)
    (sourceHomTransport_operator_square e n U q)

/-- **Original source naturality gives a kernel-coimage exact-sequence morphism.**
The middle source map and actual kernel quotient transport retain the
original component power in each source object.

**Context.** This is the native induced operator-square map, not a
desired sequence isomorphism or coefficient-functor exactness assumption.

Source: derived here. -/
def componentKernelCoimageMap (e : End F) (n : ℕ) (U : E) {M N : C} (q : M ⟶ N) :
    EndHom.kernelCoimageSequence U (componentPowerEnd e n M) ⟶
      EndHom.kernelCoimageSequence U (componentPowerEnd e n N) :=
  EndHom.kernelCoimageSquare _ _ (sourceHomTransport U q)
    (sourceHomTransport_operator_square e n U q)

/-- **Original source naturality gives a range-cokernel exact-sequence morphism.**
The maps retain the actual component-power ranges and original quotient
classes, with middle Hom transport \(f\mapsto f\gg F(q)\).

**Context.** No target Hom lift, exactness, or expected cokernel
comparison is required; original coefficient naturality proves well-definedness.

Source: derived here. -/
def componentRangeCokernelMap (e : End F) (n : ℕ) (U : E) {M N : C} (q : M ⟶ N) :
    EndHom.rangeCokernelSequence U (componentPowerEnd e n M) ⟶
      EndHom.rangeCokernelSequence U (componentPowerEnd e n N) :=
  EndHom.rangeCokernelSquare _ _ (sourceHomTransport U q)
    (sourceHomTransport_operator_square e n U q)

end MathlibExt.EndCoefficient
