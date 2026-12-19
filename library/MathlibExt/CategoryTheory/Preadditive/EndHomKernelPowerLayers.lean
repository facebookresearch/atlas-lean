/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Preadditive.EndHomPowerKernelSequences

/-!
# Actual graded kernel layers of native end-Hom powers

The next power kernel contains the previous kernel. Its actual quotient by
that submodule maps to the previous power range through the original previous
operator. The kernel is exactly the previous power kernel, so the induced
layer map is injective. Its image is exactly the kernel of the next-range map.

This constructs the short exact sequence K_(n+1)/K_n → I_n → I_(n+1)
from the original operator and its actual Hom witnesses, with no desired
layer isomorphism or splitting assumption.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe uE vE

namespace MathlibExt.EndHom

variable {E : Type uE} [Category.{vE} E] [Preadditive E] {X Y : E}

/-- **The original previous kernel as a submodule of the next kernel.**
The layer denominator is \(K_n\) inside \(K_{n+1}\), expressed by
native comap along the actual next-kernel subtype.

Source: derived here. -/
def kernelLayerSubmodule (X : E) (e : End Y) (n : ℕ) :
    Submodule ℤ (postOperator X (e ^ (n + 1))).ker :=
  (postOperator X (e ^ n)).ker.comap (postOperator X (e ^ (n + 1))).ker.subtype

/-- **The actual native kernel layer module object.**
The object is \(L^K_n=K_{n+1}/K_n\), with the original kernel carrier universe.

Source: derived here. -/
def kernelLayerObject (X : E) (e : End Y) (n : ℕ) : ModuleCat.{vE} ℤ :=
  ModuleCat.of ℤ ((postOperator X (e ^ (n + 1))).ker ⧸ kernelLayerSubmodule X e n)

/-- **The next kernel maps to the previous range by the original previous operator.**
The map \(u_n:K_{n+1}\to I_n\) is \(f\mapsto P_{e^n}(f)\).

**Context.** Every value has the original Hom witness \(f\), so
the target is the actual previous operator range.

Source: derived here. -/
def nextKernelToRange (X : E) (e : End Y) (n : ℕ) :
    (postOperator X (e ^ (n + 1))).ker →ₗ[ℤ] (postOperator X (e ^ n)).range :=
  ((postOperator X (e ^ n)).domRestrict (postOperator X (e ^ (n + 1))).ker).codRestrict
    (postOperator X (e ^ n)).range (fun f => ⟨f, rfl⟩)

/-- **The actual next-kernel map has the exact original layer denominator as kernel.**
One has \(\ker u_n=K_n\) inside \(K_{n+1}\).

**Context.** The target range subtype is zero exactly when its original
Hom value \(P_{e^n}(f)\) is zero. This proves the kernel equality.

Source: derived here. -/
theorem nextKernelToRange_ker (e : End Y) (n : ℕ) :
    (nextKernelToRange X e n).ker = kernelLayerSubmodule X e n := by
  apply Submodule.ext
  intro f
  change nextKernelToRange X e n f = 0 ↔ postOperator X (e ^ n) f = 0
  constructor
  · exact fun h => congrArg Subtype.val h
  · exact fun h => Subtype.ext h

/-- **The actual kernel layer maps to the previous range.**
The native quotient map \(\ell_n:L^K_n\to I_n\) sends \([f]\) to \(P_{e^n}(f)\).

**Context.** The exact kernel identity proves native quotient
well-definedness; no assumed layer comparison isomorphism is used.

Source: derived here. -/
def kernelLayerToRange (X : E) (e : End Y) (n : ℕ) :
    ((postOperator X (e ^ (n + 1))).ker ⧸ kernelLayerSubmodule X e n) →ₗ[ℤ]
      (postOperator X (e ^ n)).range :=
  (kernelLayerSubmodule X e n).liftQ (nextKernelToRange X e n)
    (nextKernelToRange_ker (X := X) e n).ge

/-- **The layer-to-range map retains the original Hom representative.**
The underlying Hom map of \(\ell_n([f])\) is exactly \(P_{e^n}(f)\).

Source: derived here. -/
@[simp] theorem kernelLayerToRange_mk (e : End Y) (n : ℕ)
    (f : (postOperator X (e ^ (n + 1))).ker) :
    (kernelLayerToRange X e n (Submodule.Quotient.mk f) : X ⟶ Y) =
      postOperator X (e ^ n) f := rfl

/-- **The actual kernel-layer map is injective.**
The native map \(\ell_n:L^K_n\to I_n\) is injective.

**Context.** The denominator is exactly the original map kernel, and
the native quotient-kernel theorem earns injectivity without a desired outcome premise.

Source: derived here. -/
theorem kernelLayerToRange_injective (e : End Y) (n : ℕ) :
    Function.Injective (kernelLayerToRange X e n) := by
  apply LinearMap.ker_eq_bot.mp
  exact Submodule.ker_liftQ_eq_bot _ _ (nextKernelToRange_ker (X := X) e n).ge
    (nextKernelToRange_ker (X := X) e n).le

/-- **The actual kernel-layer range sequence.**
The native short complex is \(L^K_n\xrightarrow{\ell_n}I_n\xrightarrow{a_n}I_{n+1}\).

**Context.** A next-kernel representative is killed by the original
next power, so its layer image lies in the actual next-range-map kernel.

Source: derived here. -/
def kernelLayerRangeSequence (X : E) (e : End Y) (n : ℕ) :
    ShortComplex (ModuleCat.{vE} ℤ) :=
  ShortComplex.mk (ModuleCat.ofHom (kernelLayerToRange X e n))
    (ModuleCat.ofHom (advancePowerRange X e n)) (by
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro q
      obtain ⟨f, rfl⟩ := (kernelLayerSubmodule X e n).mkQ_surjective q
      apply Subtype.ext
      change postOperator X e (postOperator X (e ^ n) f) = 0
      rw [← LinearMap.comp_apply, ← postOperator_power_succ]
      exact f.property)

/-- **The actual graded kernel-layer sequence is short exact.**
The sequence \(0\to K_{n+1}/K_n\to I_n\to I_{n+1}\to0\) is short exact.

**Context.** A retained range witness \(f\) killed by the next-range
operator lies in \(K_{n+1}\); its actual quotient class supplies the exact
lift. Injectivity and range-map surjectivity have been earned from native maps.

Source: derived here. -/
theorem kernelLayerRangeSequence_shortExact (e : End Y) (n : ℕ) :
    (kernelLayerRangeSequence X e n).ShortExact where
  exact := (kernelLayerRangeSequence X e n).moduleCat_exact_iff.mpr (by
    rintro ⟨y, f, hf⟩ hy
    have hv : postOperator X e y = 0 := congrArg Subtype.val hy
    have hk : postOperator X (e ^ (n + 1)) f = 0 := by
      rw [postOperator_power_succ]
      change postOperator X e (postOperator X (e ^ n) f) = 0
      rw [hf]
      exact hv
    refine ⟨Submodule.Quotient.mk ⟨f, hk⟩, ?_⟩
    apply Subtype.ext
    exact hf)
  mono_f := (ModuleCat.mono_iff_injective _).mpr (kernelLayerToRange_injective e n)
  epi_g := (ModuleCat.epi_iff_surjective _).mpr (advancePowerRange_surjective e n)

end MathlibExt.EndHom
