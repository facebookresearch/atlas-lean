/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Module.TensorCoefficientImageConnectingLifts
public import Mathlib.Tactic.Abel

/-!
# Sharp original kernel and image criteria for the coefficient connecting map

The actual boundary D:ker(i_C₂)→range(f_N)/range(t_i) is injective precisely
when every original middle tensor killed by i_C₁ is killed by g_M. It is
surjective precisely when every original target image f_N(z) lifts through
i_C₁. Both statements use the original coefficient/source maps and are earned
from actual lift values and quotient universal properties.

No supplied boundary isomorphism, projectivity, global section or Flat
hypothesis is used. The native linear-equivalence constructor is invoked only
after the two original conditions have proved actual boundary bijectivity.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uR uM uN u0 u1 u2 uH

namespace MathlibExt.TensorCoefficientImageRows

variable {R : Type uR} [CommRing R]
variable {M : Type uM} [AddCommGroup M] [Module R M]
variable {N : Type uN} [AddCommGroup N] [Module R N]
variable {C₀ : Type u0} [AddCommGroup C₀] [Module R C₀]
variable {C₁ : Type u1} [AddCommGroup C₁] [Module R C₁]
variable {C₂ : Type u2} [AddCommGroup C₂] [Module R C₂]

/-- The original boundary D is injective iff ker(i_C₁) is contained in
ker(g_M). Both original tensor maps and all coefficient exactness data remain,
with no expected boundary-injectivity premise.

Source: original kernel-lift zero reflection and the actual last tensor square. -/
theorem tensorImageOriginalConnecting_injective_iff
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    Function.Injective
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i) ↔
      ∀ y : M ⊗[R] C₁, (i.rTensor C₁) y = 0 → (g.lTensor M) y = 0 := by
  let d := tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i
  constructor
  · intro hd y hy
    have hs := congrArg (fun h : M ⊗[R] C₁ →ₗ[R] N ⊗[R] C₂ => h y)
      (tensorImageSourceMap_last_square g i)
    have hk : (i.rTensor C₂) ((g.lTensor M) y) = 0 := by
      change (g.lTensor N) ((i.rTensor C₁) y) = (i.rTensor C₂) ((g.lTensor M) y) at hs
      rw [← hs, hy, map_zero]
    let x : (i.rTensor C₂).ker := ⟨(g.lTensor M) y, hk⟩
    have hx : d x = 0 :=
      (tensorImageOriginalConnecting_zero_iff_kernel_lift.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i x).mpr ⟨y, rfl, hy⟩
    have hx0 : x = 0 := hd (hx.trans (map_zero d).symm)
    exact congrArg Subtype.val hx0
  · intro hk x y hxy
    have hd : d (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    obtain ⟨z, hz, hiz⟩ :=
      (tensorImageOriginalConnecting_zero_iff_kernel_lift.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i (x - y)).mp hd
    have hv : (x - y).val = 0 := hz.symm.trans (hk z hiz)
    exact sub_eq_zero.mp (Subtype.ext hv)

/-- The original boundary D is surjective iff every actual target image
z∈range(f_N) has an original middle lift y with i_C₁(y)=z.val. This is exactly
target image containment in range(i_C₁), not an assumed boundary range.

Source: original individual-lift values and the actual image-map quotient relation. -/
theorem tensorImageOriginalConnecting_surjective_iff
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    Function.Surjective
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i) ↔
      ∀ z : (f.lTensor N).range, ∃ y : M ⊗[R] C₁, (i.rTensor C₁) y = z.val := by
  let d := tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i
  constructor
  · intro hd z
    obtain ⟨x, hx⟩ := hd ((tensorImageSourceMap f i).range.mkQ z)
    obtain ⟨y, z', hy, hz'⟩ := tensorImageOriginalConnecting_individual_lifts f g hfg hg i x
    have hq : (tensorImageSourceMap f i).range.mkQ (z' - z) = 0 := by
      rw [map_sub, ← tensorImageOriginalConnecting_eq.{uR, uM, uN, u0, u1, u2, uH}
        f g hfg hg i x y z' hy hz', hx, sub_self]
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_eq_zero.mp hq
    have hwv : (i.rTensor C₁) w.val = z'.val - z.val := congrArg Subtype.val hw
    refine ⟨y - w.val, ?_⟩
    rw [map_sub, hwv, ← hz']
    abel
  · intro hi q
    obtain ⟨z, rfl⟩ := Submodule.mkQ_surjective (tensorImageSourceMap f i).range q
    obtain ⟨y, hy⟩ := hi z
    have hs := congrArg (fun h : M ⊗[R] C₁ →ₗ[R] N ⊗[R] C₂ => h y)
      (tensorImageSourceMap_last_square g i)
    have hk : (i.rTensor C₂) ((g.lTensor M) y) = 0 := by
      change (g.lTensor N) ((i.rTensor C₁) y) = (i.rTensor C₂) ((g.lTensor M) y) at hs
      rw [← hs, hy]
      exact tensorImageRow_zero f g hfg hg z
    let x : (i.rTensor C₂).ker := ⟨(g.lTensor M) y, hk⟩
    exact ⟨x, tensorImageOriginalConnecting_eq.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i x y z rfl hy.symm⟩

/-- The original boundary is bijective exactly when the original middle
kernel containment and target image lifting conditions both hold.

Source: the proved sharp injectivity and surjectivity criteria. -/
theorem tensorImageOriginalConnecting_bijective_iff
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N) :
    Function.Bijective
      (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i) ↔
      (∀ y : M ⊗[R] C₁, (i.rTensor C₁) y = 0 → (g.lTensor M) y = 0) ∧
        (∀ z : (f.lTensor N).range, ∃ y : M ⊗[R] C₁, (i.rTensor C₁) y = z.val) := by
  change (Function.Injective _ ∧ Function.Surjective _) ↔ _
  rw [tensorImageOriginalConnecting_injective_iff.{uR, uM, uN, u0, u1, u2, uH},
    tensorImageOriginalConnecting_surjective_iff.{uR, uM, uN, u0, u1, u2, uH}]

/-- Original middle-kernel and target-image conditions earn the actual
boundary equivalence on its original kernel and image-range quotient.
The native ofBijective constructor uses the proved criteria, not an Iso input.

Source: original sharp criteria and native LinearEquiv.ofBijective. -/
def tensorImageOriginalConnectingEquiv_of_original_conditions
    (f : C₀ →ₗ[R] C₁) (g : C₁ →ₗ[R] C₂)
    (hfg : Function.Exact f g) (hg : Function.Surjective g) (i : M →ₗ[R] N)
    (hker : ∀ y : M ⊗[R] C₁, (i.rTensor C₁) y = 0 → (g.lTensor M) y = 0)
    (himage : ∀ z : (f.lTensor N).range, ∃ y : M ⊗[R] C₁, (i.rTensor C₁) y = z.val) :
    (i.rTensor C₂).ker ≃ₗ[R] ((f.lTensor N).range ⧸ (tensorImageSourceMap f i).range) :=
  LinearEquiv.ofBijective
    (tensorImageOriginalConnecting.{uR, uM, uN, u0, u1, u2, uH} f g hfg hg i)
    ((tensorImageOriginalConnecting_bijective_iff.{uR, uM, uN, u0, u1, u2, uH}
      f g hfg hg i).mpr ⟨hker, himage⟩)

end MathlibExt.TensorCoefficientImageRows
