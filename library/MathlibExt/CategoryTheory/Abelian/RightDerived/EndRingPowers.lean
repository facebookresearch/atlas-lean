/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.RightDerived.CoefficientHomLinear
public import MathlibExt.CategoryTheory.FunctorFamily.EndCoefficientPeriodicity

/-!
# The actual native derived coefficient End-ring map

The native derived coefficient assignment preserves addition, identity,
and the original composition. It therefore gives a ring homomorphism on
the actual native coefficient End rings. Its source multiplication uses
reverse categorical composition, and the target uses that same convention.

Nilpotency and periodicity relations transport in every actual derived
degree. Consequently native derived power and deviation families satisfy
uniform power-axis support bounds without exactness of the original coefficient
functor or desired nonzero higher-derived outcomes.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uC vC uE vE uR vM

namespace MathlibExt.DerivedCoefficient

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasInjectiveResolutions C]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  (F : C ⥤ E) [F.Additive]

/-- **The original native derived coefficient assignment is a ring map on End.**
In derived degree \(d\), the map sends \(e\in\operatorname{End}(F)\)
to the actual endomorphism with hom \(R^d(e.asHom)\).

**Context.** The categories are abelian and the source has native injective
resolutions. Published coefficient additivity and native identity/composition
prove all ring laws; no assumed additive assignment or new derived factory is used.

Source: derived here. -/
def nativeRightDerivedEndRingHom (d : ℕ) : End F →+* End (F.rightDerived d) where
  toFun e := End.of (NatTrans.rightDerived e.asHom d)
  map_one' := by
    apply End.ext
    exact NatTrans.rightDerived_id F d
  map_mul' e f := by
    apply End.ext
    exact NatTrans.rightDerived_comp f.asHom e.asHom d
  map_zero' := by
    apply End.ext
    exact (nativeRightDerivedLinearMap F F d).map_zero
  map_add' e f := by
    apply End.ext
    exact (nativeRightDerivedLinearMap F F d).map_add e.asHom f.asHom

/-- **The derived End-ring map retains the actual native coefficient hom.**
Its underlying natural transformation is \(R^d(e.asHom)\).

Source: derived here. -/
@[simp] theorem nativeRightDerivedEndRingHom_asHom (d : ℕ) (e : End F) :
    (nativeRightDerivedEndRingHom F d e).asHom = NatTrans.rightDerived e.asHom d := rfl

/-- **Actual native derivation preserves every coefficient end-ring power.**
The equation is \(D_d(e^n)=D_d(e)^n\), with the original End-ring order.

**Context.** This is the ordinary power law of the constructed ring hom,
not a scalar-linear functor structure over a noncommutative source ring.

Source: derived here. -/
theorem nativeRightDerivedEndRingHom_pow (d n : ℕ) (e : End F) :
    nativeRightDerivedEndRingHom F d (e ^ n) =
      (nativeRightDerivedEndRingHom F d e) ^ n :=
  (nativeRightDerivedEndRingHom F d).map_pow e n

/-- **Actual coefficient nilpotency transports in every derived degree.**
If \(e^k=0\), then \(D_d(e)^k=0\) for every \(d\).

**Context.** Exactness of \(F\), flatness of coefficient modules, and
nonzero higher-derived output are not needed; only the original algebraic
endomorphism equation is transported through the proved native ring map.

Source: derived here. -/
theorem nativeRightDerivedEnd_nilpotent (d k : ℕ) (e : End F) (hk : e ^ k = 0) :
    (nativeRightDerivedEndRingHom F d e) ^ k = 0 := by
  rw [← nativeRightDerivedEndRingHom_pow, hk, map_zero]

/-- **Actual coefficient periodicity transports in every derived degree.**
From \(e^{p+q}=e^p\), one gets \(D_d(e)^{p+q}=D_d(e)^p\).

**Context.** The actual two original powers are mapped by the same
native derived coefficient ring map; no expected periodicity outcome is assumed.

Source: derived here. -/
theorem nativeRightDerivedEnd_periodic (d p q : ℕ) (e : End F)
    (hpq : e ^ (p + q) = e ^ p) :
    (nativeRightDerivedEndRingHom F d e) ^ (p + q) =
      (nativeRightDerivedEndRingHom F d e) ^ p := by
  rw [← nativeRightDerivedEndRingHom_pow, ← nativeRightDerivedEndRingHom_pow, hpq]

end MathlibExt.DerivedCoefficient

namespace MathlibExt.EndCoefficient

variable {R : Type uR} [Ring R] [Small.{vM} R]
  {E : Type uE} [Category.{vE} E] [Abelian E]
  {F : ModuleCat.{vM} R ⥤ E} [F.Additive]

local instance constantDerivedFamilyAdditive (d : ℕ) :
    ∀ n : ℕ, ((fun _ : ℕ => F.rightDerived d) n).Additive := fun _ => inferInstance

/-- **Actual derived nilpotent coefficient powers have a uniform power support bound.**
If \(e^k=0\), then in every derived degree \(d\), the actual
finite-projective support of powers of \(D_d(e)\) lies in \(\{n\mid n<k\}\).

**Context.** The coefficient functor is additive over an arbitrary small
ring. The bound is on the power index, retaining all native derived degrees;
no exactness or desired higher-degree failure witness is a premise.

Source: derived here. -/
theorem derived_power_support_subset (e : End F) (k : ℕ) (hk : e ^ k = 0) (d : ℕ) :
    CategoryTheory.FunctorFamily.finiteProjectiveCoefficientNonzeroSupport
      (fun _ : ℕ => F.rightDerived d) (fun _ : ℕ => F.rightDerived d)
      (powerFamily (DerivedCoefficient.nativeRightDerivedEndRingHom F d e)) ⊆ {n | n < k} := by
  exact finiteProjective_power_support_subset _ k
    (DerivedCoefficient.nativeRightDerivedEnd_nilpotent F d k e hk)

end MathlibExt.EndCoefficient
