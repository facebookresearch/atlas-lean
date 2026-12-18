/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ModuleInvisibleMiddleComposition
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases

/-!
# An original nonflat integral coefficient has a detected nonmonic quotient-range factor

On ZMod8, original scalar four is invisible at the scalar-two
boundary, but its actual quotient-range factor is nonzero.
A nonzero original quotient class witnesses that this factor is nonmonic.
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace MathlibExtTest.ModEightInvisible

open MathlibExt.BoundaryInvisible

/-- **The original integral scalar-two endomorphism is the selected operator.**
All objects here are the original integral module \(\mathbb Z/8\),
its native submodules and quotients. Scalar actions, residue values
and quotient representatives retain their original meaning.

Let \(d:\mathbb Z/8\to_{\mathbb Z}\mathbb Z/8\) be scalar two,
using the native endomorphism ring of the original integral module.

Source: derived here.
-/
def d : Module.End ℤ (ZMod 8) := 2

/-- **The original scalar-four coefficient is a native integral linear map.**
All objects here are the original integral module \(\mathbb Z/8\),
its native submodules and quotients. Scalar actions, residue values
and quotient representatives retain their original meaning.

Let \(f:\mathbb Z/8\to_{\mathbb Z}\mathbb Z/8\) be scalar four,
with the original integral scalar action and residue carrier retained.

Source: derived here.
-/
def f : Module.End ℤ (ZMod 8) := 4

/-- **The original selected-operator value is twice its residue.**
All objects here are the original integral module \(\mathbb Z/8\),
its native submodules and quotients. Scalar actions, residue values
and quotient representatives retain their original meaning.

For \(x\in\mathbb Z/8\), the actual native map satisfies \(d(x)=2x\).
This is the original residue value, with no quotient or support replacement.

Source: derived here.
-/
theorem d_value (x : ZMod 8) : d x = 2 * x := by
  change (2 : ℕ) • x = 2 * x
  fin_cases x <;> decide

/-- **The original coefficient value is four times its residue.**
All objects here are the original integral module \(\mathbb Z/8\),
its native submodules and quotients. Scalar actions, residue values
and quotient representatives retain their original meaning.

For \(x\in\mathbb Z/8\), the actual coefficient satisfies \(f(x)=4x\),
on the original integral module.

Source: derived here.
-/
theorem f_value (x : ZMod 8) : f x = 4 * x := by
  change (4 : ℕ) • x = 4 * x
  fin_cases x <;> decide

/-- **The original scalar-four coefficient is the actual square of scalar two.**
All objects here are the original integral module \(\mathbb Z/8\),
its native submodules and quotients. Scalar actions, residue values
and quotient representatives retain their original meaning.

For every original residue \(x\), \(d(d(x))=f(x)\), retaining the original
operator composition and coefficient value.

Source: derived here.
-/
theorem d_square_value (x : ZMod 8) : d (d x) = f x := by
  rw [d_value, d_value, f_value]
  fin_cases x <;> decide

/-- **The original selected kernel is killed by the actual coefficient.**
All objects here are the original integral module \(\mathbb Z/8\),
its native submodules and quotients. Scalar actions, residue values
and quotient representatives retain their original meaning.

For \(x\in\ker d\), \(f(x)=d(d(x))=0\), so the actual native
submodule inclusion is \(\ker d\le\ker f\).

Source: derived here.
-/
theorem original_kernel_inclusion : d.ker ≤ f.ker := by
  intro x hx
  change d x = 0 at hx
  change f x = 0
  rw [← d_square_value, hx, map_zero]

/-- **Every original coefficient image is an actual selected-operator image.**
All objects here are the original integral module \(\mathbb Z/8\),
its native submodules and quotients. Scalar actions, residue values
and quotient representatives retain their original meaning.

The witness \(d(x)\) gives \(f(x)=d(d(x))\), hence
\(\mathrm{range}\,f\le\mathrm{range}\,d\), with original residue witnesses retained.

Source: derived here.
-/
theorem original_range_inclusion : f.range ≤ d.range := by
  rintro x ⟨y, rfl⟩
  exact ⟨d y, d_square_value y⟩

/-- **The original quotient-range middle factor is an actual native linear map.**
All objects here are the original integral module \(\mathbb Z/8\),
its native submodules and quotients. Scalar actions, residue values
and quotient representatives retain their original meaning.

Using the proved original inclusions, define
\(m_f:(\mathbb Z/8)/\ker d\to_{\mathbb Z}\mathrm{range}\,d\).
It retains the original scalar-four coefficient, not a substituted scalar criterion.

Source: derived here.
-/
def middle : ZMod 8 ⧸ d.ker →ₗ[ℤ] d.range :=
  moduleInvisibleMiddle d d f original_kernel_inclusion original_range_inclusion

/-- **The original unit class has actual middle value four.**
All objects here are the original integral module \(\mathbb Z/8\),
its native submodules and quotients. Scalar actions, residue values
and quotient representatives retain their original meaning.

For \([1]\in(\mathbb Z/8)/\ker d\), the original middle coefficient
satisfies \(m_f([1])=4\) as an actual range-subtype carrier.

Source: derived here.
-/
theorem middle_unit_value : (middle (d.ker.mkQ 1) : ZMod 8) = 4 := by
  change f 1 = 4
  rw [f_value, mul_one]

/-- **The actual original middle coefficient is nonzero.**
All objects here are the original integral module \(\mathbb Z/8\),
its native submodules and quotients. Scalar actions, residue values
and quotient representatives retain their original meaning.

The original unit-class value is \(4\ne0\) in \(\mathbb Z/8\),
so \(m_f\ne0\) as a native quotient-to-range linear map.

Source: derived here.
-/
theorem middle_nonzero : middle ≠ 0 := by
  intro h
  have hx := congrArg (fun q : d.range => (q : ZMod 8))
    (LinearMap.congr_fun h (d.ker.mkQ 1))
  change (middle (d.ker.mkQ 1) : ZMod 8) = 0 at hx
  rw [middle_unit_value] at hx
  exact (by decide : (4 : ZMod 8) ≠ 0) hx

/-- **The original quotient class of residue two is nonzero.**
All objects here are the original integral module \(\mathbb Z/8\),
its native submodules and quotients. Scalar actions, residue values
and quotient representatives retain their original meaning.

The actual class \([2]\) is nonzero because \(d(2)=4\ne0\),
so \(2\notin\ker d\) in the original module.

Source: derived here.
-/
theorem quotient_two_nonzero : d.ker.mkQ (2 : ZMod 8) ≠ 0 := by
  intro h
  have hx := Submodule.Quotient.mk_eq_zero.mp h
  change d (2 : ZMod 8) = 0 at hx
  rw [d_value] at hx
  exact (by decide : (2 : ZMod 8) * 2 ≠ 0) hx

/-- **The original nonzero quotient class is killed by the actual middle map.**
All objects here are the original integral module \(\mathbb Z/8\),
its native submodules and quotients. Scalar actions, residue values
and quotient representatives retain their original meaning.

The actual equation is \(m_f([2])=0\), since \(f(2)=4\cdot2=0\).
Both original quotient class and range-subtype target are retained.

Source: derived here.
-/
theorem middle_quotient_two_zero : middle (d.ker.mkQ (2 : ZMod 8)) = 0 := by
  apply Subtype.ext
  change f (2 : ZMod 8) = 0
  rw [f_value]
  decide

/-- **The actual original middle factor is not injective.**
All objects here are the original integral module \(\mathbb Z/8\),
its native submodules and quotients. Scalar actions, residue values
and quotient representatives retain their original meaning.

The original class \([2]\ne0\) satisfies \(m_f([2])=m_f(0)=0\).
Thus the faithful assignment of coefficients does not imply monicity of each individual factor.

Source: derived here.
-/
theorem middle_not_injective : ¬ Function.Injective middle := by
  intro h
  exact quotient_two_nonzero (h (by rw [middle_quotient_two_zero, map_zero]))

end MathlibExtTest.ModEightInvisible
