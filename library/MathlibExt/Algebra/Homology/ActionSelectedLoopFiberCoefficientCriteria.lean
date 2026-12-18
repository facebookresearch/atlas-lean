/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ActionSelectedLoopKernelCokernelAdditivity

/-!
# Original fiber criteria for actual selected-loop coefficient functors

Native parameter kernel and cokernel maps retain the original action
coefficient on elements and quotient classes. Their zero criteria use
actual defect kernels and ranges, without global invariants or flatness assumptions.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM vC

namespace MathlibExt.ActionCentralLoop

open CategoryTheory CategoryTheory.Limits MathlibExt.OperatorDiagram

variable {R : Type uR} [Ring R]
variable {M : Type uM} [Monoid M]

local notation "C" => ModuleCat.{vC} R
local notation "U" => Action.forget C M

/-- **The actual parameter-kernel map keeps the original action coefficient on elements.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For \(z\in M\), an actual coefficient \(f:X\to Y\), and \(q\in(\ker D_z)_X\),
the native target kernel chart reads its transported element as
\(f.\mathrm{hom}((\iota_{D_z})_Xq)\), with the original carrier and kernel witness.

Source: derived here.
-/
theorem selectedLoopKernel_coefficient_value (z : M) {X Y : Action C M}
    (f : X ⟶ Y) (q : (kernel (selectedLoopDefectFamily z)).obj X) :
    ((kernelElementChart U (selectedLoopDefectFamily z) Y).hom
        ((kernel (selectedLoopDefectFamily z)).map f q) : Y.V) =
      f.hom ((kernel.ι (selectedLoopDefectFamily z)).app X q) :=
  kernelElementChart_arrow_value U (selectedLoopDefectFamily z) f q

/-- **The parameter-cokernel map keeps the original transported quotient representative.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For \(z,f:X\to Y\), and \(q\in X.V\), the native coefficient class map has
chart value \([f.\mathrm{hom}(q)]\in Y.V/\operatorname{range}(D_z(Y))\).

Source: derived here.
-/
theorem selectedLoopCokernel_coefficient_value (z : M) {X Y : Action C M}
    (f : X ⟶ Y) (q : X.V) :
    (cokernelElementChart U (selectedLoopDefectFamily z) Y).hom
        ((cokernel (selectedLoopDefectFamily z)).map f
          ((cokernel.π (selectedLoopDefectFamily z)).app X q)) =
      ((selectedLoopDefectFamily z).app Y).hom.range.mkQ (f.hom q) :=
  cokernelElementChart_arrow_value U (selectedLoopDefectFamily z) f q

/-- **Zero of an actual parameter-cokernel coefficient is exactly target-range membership.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For \(z\) and a native coefficient \(f:X\to Y\), the actual quotient map
\(Q_z(f)\) is zero if and only if every original \(f.\mathrm{hom}(q)\)
lies in \(\operatorname{range}(D_z(Y))\). No centrality is needed for this parameter-family test.

Source: derived here.
-/
theorem selectedLoopCokernel_coefficient_eq_zero_iff (z : M)
    {X Y : Action C M} (f : X ⟶ Y) :
    (cokernel (selectedLoopDefectFamily z)).map f = 0 ↔
      ∀ q : X.V, f.hom q ∈ ((selectedLoopDefectFamily z).app Y).hom.range := by
  constructor
  · intro h q
    apply (cokernel_project_eq_zero_iff U (selectedLoopDefectFamily z) Y (f.hom q)).mp
    have hs := congrArg (fun t : X.V ⟶ (cokernel (selectedLoopDefectFamily z)).obj Y => t q)
      ((cokernel.π (selectedLoopDefectFamily z)).naturality f)
    rw [h] at hs
    exact hs
  · intro h
    apply (cancel_epi ((cokernel.π (selectedLoopDefectFamily z)).app X)).mp
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro q
    change (cokernel (selectedLoopDefectFamily z)).map f
      ((cokernel.π (selectedLoopDefectFamily z)).app X q) = 0
    have hs := congrArg (fun t : X.V ⟶ (cokernel (selectedLoopDefectFamily z)).obj Y => t q)
      ((cokernel.π (selectedLoopDefectFamily z)).naturality f)
    rw [← hs]
    exact (cokernel_project_eq_zero_iff U (selectedLoopDefectFamily z) Y (f.hom q)).mpr (h q)

/-- **A detected original coefficient class proves the parameter-cokernel map is nonzero.**
Let \(R\) be a ring, \(M\) a monoid, and \(C=\mathrm{Mod}_R\), with independent ring, monoid and
module universes. All action objects and coefficient maps are native
\(\operatorname{Action}(C,M)\) data.

For an actual \(q\in X.V\) with \(f.\mathrm{hom}(q)\notin\operatorname{range}D_z(Y)\),
the native map \(Q_z(f)\) is nonzero, witnessed by the original class of \(q\).

Source: derived here.
-/
theorem selectedLoopCokernel_coefficient_ne_zero_of_value (z : M)
    {X Y : Action C M} (f : X ⟶ Y) (q : X.V)
    (hq : f.hom q ∉ ((selectedLoopDefectFamily z).app Y).hom.range) :
    (cokernel (selectedLoopDefectFamily z)).map f ≠ 0 := by
  intro h
  exact hq ((selectedLoopCokernel_coefficient_eq_zero_iff z f).mp h q)

end MathlibExt.ActionCentralLoop
