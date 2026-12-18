/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleCokernelHomologyClasses
public import MathlibExt.Algebra.Homology.DoubleKernelHomologyChart

/-!
# Actual cycle-lift characteristics of native two-term homology charts

The constructed native double homology charts retain the original
cycle and cokernel class representatives. The canonical kernel lift
gives the inverse degree-zero chart; an arbitrary original target-object
map gives the degree-one cokernel class. Both identities are proved
from native cycles, homology projection and short-complex homology data.
No desired chart-characteristic square is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open scoped ZeroObject

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X₀ X₁ Z : C} (f : X₀ ⟶ X₁)

/-- **Actual canonical native kernel cycle lift gives the inverse degree-zero double chart.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ is original,
and $K=\operatorname{double}(f)$ is the actual native integer complex in degrees $0,1$.
Write $\zeta_f^0:H^0K\cong\operatorname{ker}f$, $\zeta_f^1:H^1K\cong\operatorname{coker}f$
for the constructed charts and $q_f=\pi_f;(\zeta_f^1)^{-1}$ for the actual native class map.

Fix abelian $C$ and original $f:X_0\to X_1$. Let $K$ be its native integer double.
The original map $x=\iota_f;(e_0^f)^{-1}:\operatorname{ker}f\to K^0$ is a cycle.
Its actual native cycle class is the inverse of
$\zeta_f^0:H^0(K)\cong\operatorname{ker}f$.

Source: derived here.
-/
theorem doubleNativeKernelCycle_chart :
    let K := double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
    let x := kernel.ι f ≫ (doubleXIso₀ f
      (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).inv
    K.liftCycles x 1 (by rfl) (by
      rw [double_d f _ (by decide)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc, kernel.condition_assoc, zero_comp]) ≫
      K.homologyπ 0 = (doubleHomologyZeroKernel f).inv := by
  let K := double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
  let x := kernel.ι f ≫ (doubleXIso₀ f
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).inv
  have hx : x ≫ K.d 0 1 = 0 := by
    rw [double_d f _ (by decide)]
    simp only [x, Category.assoc, Iso.inv_hom_id_assoc, kernel.condition_assoc, zero_comp]
  have hi : (ComplexShape.up ℤ).prev (0 : ℤ) = -1 := rfl
  have hk : (ComplexShape.up ℤ).next (0 : ℤ) = 1 := rfl
  let T := ShortComplex.mk (0 : (0 : C) ⟶ X₀) f (by simp)
  let d := ShortComplex.LeftHomologyData.ofHasKernel T rfl
  let e := doubleKernelDiagramIso f
  let c := K.cyclesIsoSc' (-1) 0 1 hi hk
  let y := K.liftCycles x 1 hk hx ≫ c.hom ≫ ShortComplex.cyclesMap e.hom ≫ d.cyclesIso.hom
  have hy : y = 𝟙 (kernel f) := by
    apply (cancel_mono d.i).1
    calc
      _ = K.liftCycles x 1 hk hx ≫ K.iCycles 0 ≫ e.hom.τ₂ := by
        simp only [y, Category.assoc, d.cyclesIso_hom_comp_i,
          ShortComplex.cyclesMap_i, K.cyclesIsoSc'_hom_iCycles_assoc,
          K.cyclesIsoSc'_hom_iCycles]
      _ = x ≫ e.hom.τ₂ := by rw [K.liftCycles_i_assoc]
      _ = _ := by
        change (kernel.ι f ≫ (doubleXIso₀ f _).inv) ≫ (doubleXIso₀ f _).hom =
          𝟙 (kernel f) ≫ kernel.ι f
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]
  apply (cancel_mono (doubleHomologyZeroKernel f).hom).1
  change (K.liftCycles x 1 hk hx ≫ K.homologyπ 0) ≫ (doubleHomologyZeroKernel f).hom =
    (doubleHomologyZeroKernel f).inv ≫ (doubleHomologyZeroKernel f).hom
  have hp :
      (K.liftCycles x 1 hk hx ≫ K.homologyπ 0) ≫ (doubleHomologyZeroKernel f).hom =
        y ≫ d.π := by
    simp only [doubleHomologyZeroKernel, Iso.trans_hom, Category.assoc]
    change K.liftCycles x 1 hk hx ≫ K.homologyπ 0 ≫
        (K.homologyIsoSc' (-1) 0 1 hi hk).hom ≫
        ShortComplex.homologyMap e.hom ≫ d.homologyIso.hom = _
    simp only [Category.assoc, K.π_homologyIsoSc'_hom_assoc,
      ShortComplex.homologyπ_naturality_assoc, d.homologyπ_comp_homologyIso_hom, y]
  simpa only [hp, hy, Iso.inv_hom_id, Category.id_comp]

/-- **Actual native target-object cycle lift gives the original double cokernel class.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ is original,
and $K=\operatorname{double}(f)$ is the actual native integer complex in degrees $0,1$.
Write $\zeta_f^0:H^0K\cong\operatorname{ker}f$, $\zeta_f^1:H^1K\cong\operatorname{coker}f$
for the constructed charts and $q_f=\pi_f;(\zeta_f^1)^{-1}$ for the actual native class map.

Fix $C,f,K$ as above and original $b:Z\to X_1$. The actual native cycle
$x=b;(e_1^f)^{-1}:Z\to K^1$ has class $b;q_f$,
where $q_f=\pi_f;(\zeta_f^1)^{-1}:X_1\to H^1(K)$ is the constructed native cokernel class.

Source: derived here.
-/
theorem doubleNativeCokernelCycle_chart (b : Z ⟶ X₁) :
    let K := double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
    let x := b ≫ (doubleXIso₁ f
      (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).inv
    K.liftCycles x 2 (by rfl) (by
      rw [double_d_eq_zero₀ f _ 1 2 (by decide), comp_zero]) ≫ K.homologyπ 1 =
      b ≫ doubleCochainClass f := by
  let K := double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
  let x := b ≫ (doubleXIso₁ f
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).inv
  have hx : x ≫ K.d 1 2 = 0 := by rw [double_d_eq_zero₀ f _ 1 2 (by decide), comp_zero]
  have hi : (ComplexShape.up ℤ).prev (1 : ℤ) = 0 := rfl
  have hk : (ComplexShape.up ℤ).next (1 : ℤ) = 2 := rfl
  let T := ShortComplex.mk f (0 : X₁ ⟶ (0 : C)) (by simp)
  let d := ShortComplex.LeftHomologyData.ofHasCokernel T rfl
  let e := doubleCokernelDiagramIso f
  let c := K.cyclesIsoSc' 0 1 2 hi hk
  let y := K.liftCycles x 2 hk hx ≫ c.hom ≫ ShortComplex.cyclesMap e.hom ≫ d.cyclesIso.hom
  have hy : y = b := by
    apply (cancel_mono d.i).1
    calc
      _ = K.liftCycles x 2 hk hx ≫ K.iCycles 1 ≫ e.hom.τ₂ := by
        simp only [y, Category.assoc, d.cyclesIso_hom_comp_i,
          ShortComplex.cyclesMap_i, K.cyclesIsoSc'_hom_iCycles_assoc,
          K.cyclesIsoSc'_hom_iCycles]
      _ = x ≫ e.hom.τ₂ := by rw [K.liftCycles_i_assoc]
      _ = _ := by
        change (b ≫ (doubleXIso₁ f _ (by decide)).inv) ≫
            (doubleXIso₁ f _ (by decide)).hom = b ≫ 𝟙 X₁
        simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  apply (cancel_mono (doubleHomologyOneCokernel f).hom).1
  have hp :
      (K.liftCycles x 2 hk hx ≫ K.homologyπ 1) ≫ (doubleHomologyOneCokernel f).hom =
        y ≫ d.π := by
    simp only [doubleHomologyOneCokernel, Iso.trans_hom, Category.assoc]
    change K.liftCycles x 2 hk hx ≫ K.homologyπ 1 ≫
        (K.homologyIsoSc' 0 1 2 hi hk).hom ≫
        ShortComplex.homologyMap e.hom ≫ d.homologyIso.hom = _
    simp only [Category.assoc, K.π_homologyIsoSc'_hom_assoc,
      ShortComplex.homologyπ_naturality_assoc, d.homologyπ_comp_homologyIso_hom, y]
  simpa only [hp, hy, Category.assoc, doubleCochainClass_projection]

end HomologicalComplex
