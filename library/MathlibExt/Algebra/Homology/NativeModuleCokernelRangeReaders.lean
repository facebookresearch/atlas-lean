/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# Actual native module cokernel projection range readers

The native cokernel/range quotient Iso gives vanishing and equality
criteria for the actual native cokernel projection. The original
linear map and module universe remain explicit, for arbitrary Ring
coefficients. These readers require no chosen quotient model premise.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Limits

variable {R : Type u} [Ring R] {M N : ModuleCat.{v} R}

/-- **Actual native module cokernel projection vanishing is original range membership.**
Local data: $R$ is an arbitrary ring, with module universe $v$ independent of its ring universe.
The original map is $f:M\to N$ in $\operatorname{ModuleCat}_R^v$.
Write $\pi_f$ for the actual native cokernel projection and $\operatorname{range}f$ for its
original linear range.

Fix arbitrary $R$ and module universe $v$ independently, original $f:M\to N$ and $y\in N$.
Then $\pi_f(y)=0$ iff $y\in\operatorname{range}(f.hom)$,
through the native cokernel/range quotient Iso, not a presumed quotient identification.

Source: derived here.
-/
theorem nativeModuleCokernelπ_eq_zero_iff_range (f : M ⟶ N) (y : N) :
    (cokernel.π f).hom y = 0 ↔ y ∈ f.hom.range := by
  let e := ModuleCat.cokernelIsoRangeQuotient f
  have hc : e.hom.hom ((cokernel.π f).hom y) = f.hom.range.mkQ y := by
    have h := congrArg (fun q => q.hom y) (ModuleCat.cokernel_π_cokernelIsoRangeQuotient_hom f)
    simpa only [e, ModuleCat.hom_comp, LinearMap.comp_apply] using h
  constructor
  · intro hy
    have hq : f.hom.range.mkQ y = 0 := by rw [← hc, hy, map_zero]
    change (Submodule.Quotient.mk y : N ⧸ f.hom.range) = 0 at hq
    exact Submodule.Quotient.mk_eq_zero.mp hq
  · intro hy
    have hq : f.hom.range.mkQ y = 0 := by
      change (Submodule.Quotient.mk y : N ⧸ f.hom.range) = 0
      exact Submodule.Quotient.mk_eq_zero.mpr hy
    have hzero : e.hom.hom ((cokernel.π f).hom y) = 0 := hc.trans hq
    have hi : e.inv.hom (e.hom.hom ((cokernel.π f).hom y)) = (cokernel.π f).hom y := by
      have h := congrArg (fun q => q.hom ((cokernel.π f).hom y)) e.hom_inv_id
      simpa only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id,
        LinearMap.id_apply] using h
    have h := congrArg e.inv.hom hzero
    simpa only [hi, map_zero] using h

/-- **Actual native module cokernel projection equality is original difference range membership.**
Local data: $R$ is an arbitrary ring, with module universe $v$ independent of its ring universe.
The original map is $f:M\to N$ in $\operatorname{ModuleCat}_R^v$.
Write $\pi_f$ for the actual native cokernel projection and $\operatorname{range}f$ for its
original linear range.

Fix $R,M,N,f$ as above and $x,y\in N$.
Then $\pi_f(x)=\pi_f(y)$ iff $x-y\in\operatorname{range}(f.hom)$,
using the actual native linear quotient map.

Source: derived here.
-/
theorem nativeModuleCokernelπ_eq_iff_range (f : M ⟶ N) (x y : N) :
    (cokernel.π f).hom x = (cokernel.π f).hom y ↔ x - y ∈ f.hom.range := by
  simpa only [map_sub, sub_eq_zero] using nativeModuleCokernelπ_eq_zero_iff_range f (x - y)

end CategoryTheory.Limits
