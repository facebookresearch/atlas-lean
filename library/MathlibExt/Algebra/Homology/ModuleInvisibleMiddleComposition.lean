/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ModuleInvisibleQuotientRangeFactor

/-!
# Original module middle factors compose through the actual range-to-quotient map

The middle target range is included into its original module and
then projected to the quotient by its original kernel. This actual
map retains the original factor order and independent carrier universes.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR vV vW vU

namespace MathlibExt.BoundaryInvisible

variable {R : Type uR} [Ring R]
variable {V : Type vV} [AddCommGroup V] [Module R V]
variable {W : Type vW} [AddCommGroup W] [Module R W]
variable {U : Type vU} [AddCommGroup U] [Module R U]

/-- **The original middle-module transition is its actual inclusion followed by quotient.**
Fix an arbitrary ring \(R\), independently sized modules \(V,W,U\),
and original endomorphisms \(d,e,t\). All coefficients, ranges and
quotients retain the original module carriers and scalar actions.

For \(e\in\mathrm{End}_R W\), the native linear map
\(\delta_e:\mathrm{range}\,e\to_R W/\ker e\) is \(x\mapsto[x]\).
No range/quotient isomorphism or flatness is assumed.

Source: derived here.
-/
def moduleMiddleTransition (e : Module.End R W) : e.range →ₗ[R] W ⧸ e.ker :=
  e.ker.mkQ.comp e.range.subtype

/-- **The transition keeps the original range representative.**
Fix an arbitrary ring \(R\), independently sized modules \(V,W,U\),
and original endomorphisms \(d,e,t\). All coefficients, ranges and
quotients retain the original module carriers and scalar actions.

For \(q\in\mathrm{range}\,e\), the exact value is
\(\delta_e(q)=\operatorname{mkQ}_{\ker e}(q)\), in the original module quotient.

Source: derived here.
-/
theorem moduleMiddleTransition_value (e : Module.End R W) (q : e.range) :
    moduleMiddleTransition e q = e.ker.mkQ (q : W) := rfl

/-- **Original module coefficients compose through their actual middle transition.**
Fix an arbitrary ring \(R\), independently sized modules \(V,W,U\),
and original endomorphisms \(d,e,t\). All coefficients, ranges and
quotients retain the original module carriers and scalar actions.

For \(f:V\to_R W\), \(g:W\to_R U\) with their displayed source-kernel
and target-range inclusions, the original composite satisfies
\(m_{g\circ f}=m_g\circ\delta_e\circ m_f\).

Source: derived here.
-/
theorem moduleInvisibleMiddle_comp (d : Module.End R V) (e : Module.End R W)
    (t : Module.End R U) (f : V →ₗ[R] W) (g : W →ₗ[R] U)
    (hkf : d.ker ≤ f.ker) (hkg : e.ker ≤ g.ker)
    (hrf : f.range ≤ e.range) (hrg : g.range ≤ t.range) :
    moduleInvisibleMiddle d t (g.comp f)
      (by intro x hx; change g (f x) = 0; rw [hkf hx, map_zero])
      (by rintro x ⟨y, rfl⟩; exact hrg ⟨f y, rfl⟩) =
      (moduleInvisibleMiddle e t g hkg hrg).comp
        ((moduleMiddleTransition e).comp (moduleInvisibleMiddle d e f hkf hrf)) := by
  apply LinearMap.ext
  intro q
  obtain ⟨x, rfl⟩ := d.ker.mkQ_surjective q
  apply Subtype.ext
  rfl

end MathlibExt.BoundaryInvisible
