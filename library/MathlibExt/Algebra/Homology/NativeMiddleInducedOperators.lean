/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeInvisibleCoimageImageFactor

/-!
# The original operators induce the actual coimage-image coefficient equation

The existing native factor-through-coimage and factor-through-image
maps induce the two original operators on the middle objects.
Original ambient intertwining is equivalent to their middle coefficient square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.BoundaryInvisible

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C] [HasCokernels C]
variable {X Y : C}

/-- **The original operator induces an actual source-coimage endomorphism.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

Using the existing native factor \(\bar d:\mathrm{coim}\,d\to X\), define
\(d_c=\bar d\pi_d\). This retains the original source operator rather than introducing
an endomorphism-complex or a new operator category.

Source: derived here.
-/
def coimageOperator (d : X ⟶ X) : Abelian.coimage d ⟶ Abelian.coimage d :=
  Abelian.factorThruCoimage d ≫ Abelian.coimage.π d

/-- **The actual coimage operator retains its original projection square.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

The native maps satisfy \(\pi_dd_c=d\pi_d\), by the existing
factor-through-coimage equation. The actual original operator \(d\) is retained.

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem coimageOperator_π (d : X ⟶ X) :
    Abelian.coimage.π d ≫ coimageOperator d = d ≫ Abelian.coimage.π d := by
  rw [coimageOperator, ← Category.assoc, Abelian.coimage.fac]

/-- **The original operator induces an actual target-image endomorphism.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

Using the existing native image inclusion and original image factor, define
\(e_i=\iota_e\widehat e:\mathrm{im}\,e\to\mathrm{im}\,e\).
The construction retains the original target operator and native image object.

Source: derived here.
-/
def imageOperator (e : Y ⟶ Y) : Abelian.image e ⟶ Abelian.image e :=
  Abelian.image.ι e ≫ Abelian.factorThruImage e

/-- **The actual image operator retains its original inclusion square.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

The native maps satisfy \(e_i\iota_e=\iota_ee\), by the existing
native image factorization equation on the original target object.

Source: derived here.
-/
@[reassoc (attr := simp)]
theorem imageOperator_ι (e : Y ⟶ Y) :
    imageOperator e ≫ Abelian.image.ι e = Abelian.image.ι e ≫ e := by
  rw [imageOperator, Category.assoc, Abelian.image.fac]

/-- **Middle intertwining is exactly original ambient intertwining.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

For an actual \(a:\mathrm{coim}\,d\to\mathrm{im}\,e\), let
\(f_a=\pi_da\iota_e\). Then \(d_ca=ae_i\) if and only if \(df_a=f_ae\).
The converse uses original epimorphic and monomorphic cancellation, without a result premise.

Source: derived here.
-/
theorem middleOperator_square_iff (d : X ⟶ X) (e : Y ⟶ Y)
    (a : Abelian.coimage d ⟶ Abelian.image e) :
    coimageOperator d ≫ a = a ≫ imageOperator e ↔
      d ≫ (Abelian.coimage.π d ≫ a ≫ Abelian.image.ι e) =
        (Abelian.coimage.π d ≫ a ≫ Abelian.image.ι e) ≫ e := by
  constructor
  · intro h
    calc
      d ≫ (Abelian.coimage.π d ≫ a ≫ Abelian.image.ι e) =
          (Abelian.coimage.π d ≫ (coimageOperator d ≫ a)) ≫ Abelian.image.ι e := by
        simp only [Category.assoc, coimageOperator_π_assoc]
      _ = (Abelian.coimage.π d ≫ (a ≫ imageOperator e)) ≫ Abelian.image.ι e := by rw [h]
      _ = (Abelian.coimage.π d ≫ a ≫ Abelian.image.ι e) ≫ e := by
        simp only [Category.assoc, imageOperator_ι]
  · intro h
    apply (cancel_epi (Abelian.coimage.π d)).mp
    apply (cancel_mono (Abelian.image.ι e)).mp
    calc
      (Abelian.coimage.π d ≫ (coimageOperator d ≫ a)) ≫ Abelian.image.ι e =
          d ≫ (Abelian.coimage.π d ≫ a ≫ Abelian.image.ι e) := by
        simp only [Category.assoc, coimageOperator_π_assoc]
      _ = (Abelian.coimage.π d ≫ a ≫ Abelian.image.ι e) ≫ e := h
      _ = (Abelian.coimage.π d ≫ (a ≫ imageOperator e)) ≫ Abelian.image.ι e := by
        simp only [Category.assoc, imageOperator_ι]

/-- **The actual middle operator coefficients form their native additive subgroup.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

The subgroup consists of actual \(a:\mathrm{coim}\,d\to\mathrm{im}\,e\)
with \(d_ca=ae_i\). Only native hom-group addition is used, with independent object worlds.

Source: derived here.
-/
def middleOperatorCoefficients (d : X ⟶ X) (e : Y ⟶ Y) :
    AddSubgroup (Abelian.coimage d ⟶ Abelian.image e) where
  carrier := {a | coimageOperator d ≫ a = a ≫ imageOperator e}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb
    rw [Preadditive.comp_add, Preadditive.add_comp, ha, hb]
  neg_mem' := by
    intro a ha
    rw [Preadditive.comp_neg, Preadditive.neg_comp, ha]

end MathlibExt.BoundaryInvisible
