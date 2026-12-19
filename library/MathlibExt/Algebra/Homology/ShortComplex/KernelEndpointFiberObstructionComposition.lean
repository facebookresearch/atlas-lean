/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.KernelEndpointFiberObstructionNaturality

/-!
# Transport of the lifting obstruction along a second row map

For `φ : S ⟶ T` and `ψ : T ⟶ U`, a lift of the target point through
`φ` gives a lift of its `ψ` image through the composite. At the kernel
level the image of `K_φ` is sent into the image of `K_{φ≫ψ}` by `K_ψ`.
The resulting quotient map carries the obstruction class of a target
lift to the obstruction of its row image. No injectivity or
surjectivity of the second row map is assumed.

The formulas use diagrammatic composition `⋆`.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.ShortComplex

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  {S T U : ShortComplex C} [HasKernel S.g] [HasKernel T.g] [HasKernel U.g]
  (φ : S ⟶ T) (ψ : T ⟶ U) (P : C)

/-- The composite kernel-Hom action is the ordered composite of the two kernel-Hom actions.

\(K_{\phi\star\psi,P}=K_{\psi,P}\circ K_{\phi,P}\).

Source: derived here. -/
theorem kernelFiberHomMap_comp (k : P ⟶ kernel S.g) :
    (kernelFiberHomMap ψ P) ((kernelFiberHomMap φ P) k) =
      (kernelFiberHomMap (φ ≫ ψ) P) k := by
  apply (cancel_mono (kernel.ι U.g)).mp
  change ((k ≫ kernel.map S.g T.g φ.τ₂ φ.τ₃ φ.comm₂₃.symm) ≫
      kernel.map T.g U.g ψ.τ₂ ψ.τ₃ ψ.comm₂₃.symm) ≫ kernel.ι U.g =
    (k ≫ kernel.map S.g U.g (φ ≫ ψ).τ₂ (φ ≫ ψ).τ₃ (φ ≫ ψ).comm₂₃.symm) ≫
      kernel.ι U.g
  simp only [Category.assoc, kernel.map, kernel.lift_ι, kernel.lift_ι_assoc,
    ShortComplex.comp_τ₂]

/-- The second kernel-Hom action carries the first image into the composite image.

\(K_{\psi,P}(\operatorname{im}K_{\phi,P})\subseteq\operatorname{im}K_{\phi\star\psi,P}\).

Source: derived here. -/
theorem kernelFiberHomMap_range_comp :
    (kernelFiberHomMap φ P).range ≤
      (kernelFiberHomMap (φ ≫ ψ) P).range.comap (kernelFiberHomMap ψ P) := by
  rintro x ⟨k, rfl⟩
  exact ⟨k, (kernelFiberHomMap_comp φ ψ P k).symm⟩

/-- Native quotient descent gives the map on lifting-obstruction groups.

\(\overline K_{\psi}:\operatorname{coker}K_{\phi,P}\to
\operatorname{coker}K_{\phi\star\psi,P},\quad[x]\mapsto[K_{\psi,P}(x)]\).

Source: derived here. -/
abbrev kernelFiberObstructionMap :
    (P ⟶ kernel T.g) ⧸ (kernelFiberHomMap φ P).range →+
      (P ⟶ kernel U.g) ⧸ (kernelFiberHomMap (φ ≫ ψ) P).range :=
  QuotientAddGroup.map _ _ (kernelFiberHomMap ψ P) (kernelFiberHomMap_range_comp φ ψ P)

/-- The obstruction transport has its native representative formula.

\(\overline K_{\psi}([x])=[K_{\psi,P}(x)]\).

Source: derived here. -/
theorem kernelFiberObstructionMap_mk (k : P ⟶ kernel T.g) :
    kernelFiberObstructionMap φ ψ P (QuotientAddGroup.mk k) =
      (QuotientAddGroup.mk ((kernelFiberHomMap ψ P) k) :
        (P ⟶ kernel U.g) ⧸ (kernelFiberHomMap (φ ≫ ψ) P).range) := rfl

/-- Row transport of a target lift carries its obstruction to the composite obstruction.

\(\overline K_{\psi}(o^\phi_b(z))=o^{\phi\star\psi}_b(\psi_*(z))\).

Source: derived here. -/
theorem kernelFiberObstructionMap_target {y : P ⟶ S.X₃} (b : S.endpointFiber y)
    (z : T.endpointFiber (y ≫ φ.τ₃)) :
    kernelFiberObstructionMap φ ψ P (kernelFiberLiftObstruction φ P b z) =
      kernelFiberLiftObstruction (φ ≫ ψ) P b
        (endpointFiberCast (by simpa only [ShortComplex.comp_τ₃] using Category.assoc y φ.τ₃ ψ.τ₃)
          (endpointFiberRowMap ψ z)) := by
  change (QuotientAddGroup.mk ((kernelFiberHomMap ψ P)
      (kernelFiberDifference z (endpointFiberRowMap φ b))) :
      (P ⟶ kernel U.g) ⧸ (kernelFiberHomMap (φ ≫ ψ) P).range) =
    QuotientAddGroup.mk (kernelFiberDifference
      (endpointFiberCast (by simpa only [ShortComplex.comp_τ₃] using Category.assoc y φ.τ₃ ψ.τ₃)
        (endpointFiberRowMap ψ z))
      (endpointFiberRowMap (φ ≫ ψ) b))
  congr 1
  apply (cancel_mono (kernel.ι U.g)).mp
  rw [kernelFiberDifference_ι]
  change ((kernelFiberDifference z (endpointFiberRowMap φ b)) ≫
      kernel.map T.g U.g ψ.τ₂ ψ.τ₃ ψ.comm₂₃.symm) ≫ kernel.ι U.g =
    z.val ≫ ψ.τ₂ - b.val ≫ (φ ≫ ψ).τ₂
  rw [Category.assoc, kernel.map, kernel.lift_ι,
    ← Category.assoc, kernelFiberDifference_ι, Preadditive.sub_comp]
  simp only [Category.assoc, ShortComplex.comp_τ₂]

end CategoryTheory.ShortComplex
