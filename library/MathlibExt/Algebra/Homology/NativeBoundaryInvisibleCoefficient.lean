/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.Images
public import Mathlib.CategoryTheory.Preadditive.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Original kernel and quotient invisibility is an ambient coefficient condition

Native coefficient maps vanish exactly when the original ambient
kernel inclusion and quotient projection kill the coefficient.
The resulting original coefficient subgroup retains the intertwining law.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.BoundaryInvisible

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C] [HasCokernels C]
variable {X Y : C}

/-- **Native kernel invisibility is the original inclusion equation.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

For \(f:X\to Y\) with \(df=fe\), the actual induced kernel coefficient
\(K(f)\) is zero exactly when \(\iota_{\ker d}f=0\).
Monicity of the actual native target inclusion proves the equivalence.

Source: derived here.
-/
theorem kernelCoefficient_zero_iff (d : X ⟶ X) (e : Y ⟶ Y)
    (f : X ⟶ Y) (h : d ≫ f = f ≫ e) :
    kernel.map d e f f h = 0 ↔ kernel.ι d ≫ f = 0 := by
  constructor
  · intro hf
    have hs := congrArg (fun q => q ≫ kernel.ι e) hf
    simpa [kernel.map] using hs
  · intro hf
    apply (cancel_mono (kernel.ι e)).mp
    simp [kernel.map, hf]

/-- **Native quotient invisibility is the original projection equation.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

For the same original coefficient relation \(df=fe\), the actual native
\(Q(f)\) is zero exactly when \(f\pi_{\mathrm{coker}\,e}=0\).
Epimorphic cancellation uses the original source quotient projection.

Source: derived here.
-/
theorem cokernelCoefficient_zero_iff (d : X ⟶ X) (e : Y ⟶ Y)
    (f : X ⟶ Y) (h : d ≫ f = f ≫ e) :
    cokernel.map d e f f h = 0 ↔ f ≫ cokernel.π e = 0 := by
  constructor
  · intro hf
    have hs := congrArg (fun q => cokernel.π d ≫ q) hf
    simpa [cokernel.map] using hs
  · intro hf
    apply (cancel_epi (cokernel.π d)).mp
    simp [cokernel.map, hf]

/-- **The actual boundary-invisible original coefficients form an additive subgroup.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

Its elements are original \(f:X\to Y\) satisfying \(df=fe\),
\(\iota_{\ker d}f=0\), and \(f\pi_{\mathrm{coker}\,e}=0\).
Only the native abelian hom group is used, without scalar linearity over a noncommutative ring.

Source: derived here.
-/
def invisibleCoefficients (d : X ⟶ X) (e : Y ⟶ Y) : AddSubgroup (X ⟶ Y) where
  carrier := {f | d ≫ f = f ≫ e ∧ kernel.ι d ≫ f = 0 ∧ f ≫ cokernel.π e = 0}
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    refine ⟨?_, ?_, ?_⟩
    · rw [Preadditive.comp_add, Preadditive.add_comp, hf.1, hg.1]
    · rw [Preadditive.comp_add, hf.2.1, hg.2.1, zero_add]
    · rw [Preadditive.add_comp, hf.2.2, hg.2.2, zero_add]
  neg_mem' := by
    intro f hf
    refine ⟨?_, ?_, ?_⟩
    · rw [Preadditive.comp_neg, Preadditive.neg_comp, hf.1]
    · rw [Preadditive.comp_neg, hf.2.1, neg_zero]
    · rw [Preadditive.neg_comp, hf.2.2, neg_zero]

/-- **The subgroup retains the actual original native boundary maps.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

For an original \(f\) with \(df=fe\), subgroup membership is equivalent
to the two actual equations \(K(f)=0\) and \(Q(f)=0\).
The original coefficient and intertwining witness are unchanged.

Source: derived here.
-/
theorem mem_invisibleCoefficients_iff (d : X ⟶ X) (e : Y ⟶ Y)
    (f : X ⟶ Y) (h : d ≫ f = f ≫ e) :
    f ∈ invisibleCoefficients d e ↔
      kernel.map d e f f h = 0 ∧ cokernel.map d e f f h = 0 := by
  change (d ≫ f = f ≫ e ∧ kernel.ι d ≫ f = 0 ∧ f ≫ cokernel.π e = 0) ↔ _
  rw [kernelCoefficient_zero_iff, cokernelCoefficient_zero_iff]
  exact ⟨fun hf => hf.2, fun hf => ⟨h, hf⟩⟩

end MathlibExt.BoundaryInvisible
