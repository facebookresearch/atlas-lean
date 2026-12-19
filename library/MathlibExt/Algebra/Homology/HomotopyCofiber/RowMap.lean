/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.SequenceMap

/-!
# Naturality of the cofiber homology kernel-cokernel row

An arrow square between chain maps induces maps on the actual homology
cokernels, cofiber homology, and preceding homology kernels. The two
squares of the short exact rows commute. Their construction uses the
cofiber-sequence map, rather than a supplied homology comparison.
-/

@[expose] public noncomputable section

open CategoryTheory Limits

namespace HomologicalComplex

universe u v

variable {C : Type u} [Category.{v} C] [Abelian C]
variable {X Y X' Y' : ChainComplex C ℤ} (φ : X ⟶ Y) (ψ : X' ⟶ Y')

private lemma cofiberHomology_arrow_square (α : Arrow.mk φ ⟶ Arrow.mk ψ) (n : ℤ) :
    homologyMap φ n ≫ homologyMap α.right n =
      homologyMap α.left n ≫ homologyMap ψ n := by
  simpa only [homologyMap_comp] using
    congrArg (fun f => homologyMap f n) α.w.symm

private lemma cofiberHomology_inr_naturality (α : Arrow.mk φ ⟶ Arrow.mk ψ) (n : ℤ) :
    homologyMap α.right n ≫ homologyMap (cofiberInr ψ) n =
      homologyMap (cofiberInr φ) n ≫
        homologyMap (cofiberSequenceMap φ ψ α).τ₂ n := by
  simpa only [homologyMap_comp, cofiberSequenceMap_τ₁, cofiberSequence] using
    congrArg (fun f => homologyMap f n) (cofiberSequenceMap φ ψ α).comm₁₂

private lemma cofiberHomology_projection_naturality
    (α : Arrow.mk φ ⟶ Arrow.mk ψ) (n : ℤ) :
    homologyMap (cofiberSequenceMap φ ψ α).τ₂ n ≫
        cofiberHomologyShiftedProjection ψ n =
      cofiberHomologyShiftedProjection φ n ≫ homologyMap α.left (n - 1) := by
  have h := congrArg (fun f => homologyMap f n) (cofiberSequenceMap φ ψ α).comm₂₃
  simp only [homologyMap_comp, cofiberSequenceMap_τ₃, cofiberSequence] at h
  calc
    homologyMap (cofiberSequenceMap φ ψ α).τ₂ n ≫
        cofiberHomologyShiftedProjection ψ n =
      (homologyMap (cofiberProjection φ) n ≫
        homologyMap (cofiberShiftMap α.left) n) ≫
          (cofiberShiftHomologyIso X' n).hom := by
            dsimp only [cofiberHomologyShiftedProjection]
            simpa only [Category.assoc] using
              congrArg (fun f => f ≫ (cofiberShiftHomologyIso X' n).hom) h
    _ = cofiberHomologyShiftedProjection φ n ≫
        homologyMap α.left (n - 1) := by
      rw [Category.assoc, cofiberShiftHomologyIso_naturality]
      rfl

/-- The arrow square induces the canonical map on degree-n homology cokernels.

For \(u:X\to X'\), \(v:Y\to Y'\), and \(u\psi=\varphi v\),
this is the cokernel map of the homology square at degree \(n\). -/
def cofiberHomologyCokernelMap (α : Arrow.mk φ ⟶ Arrow.mk ψ) (n : ℤ) :
    cokernel (homologyMap φ n) ⟶ cokernel (homologyMap ψ n) :=
  cokernel.map (homologyMap φ n) (homologyMap ψ n)
    (homologyMap α.left n) (homologyMap α.right n)
    (by exact cofiberHomology_arrow_square φ ψ α n)

/-- The arrow square induces the canonical map on preceding homology kernels. -/
def cofiberHomologyKernelMap (α : Arrow.mk φ ⟶ Arrow.mk ψ) (n : ℤ) :
    kernel (homologyMap φ (n - 1)) ⟶ kernel (homologyMap ψ (n - 1)) :=
  kernel.map (homologyMap φ (n - 1)) (homologyMap ψ (n - 1))
    (homologyMap α.left (n - 1)) (homologyMap α.right (n - 1))
    (by exact cofiberHomology_arrow_square φ ψ α (n - 1))

/-- Cokernel transport commutes with the canonical map into cofiber homology. -/
@[reassoc]
lemma cofiberHomologyCokernelMap_inclusion
    (α : Arrow.mk φ ⟶ Arrow.mk ψ) (n : ℤ) :
    cofiberHomologyCokernelMap φ ψ α n ≫ cofiberHomologyCokernelInclusion ψ n =
      cofiberHomologyCokernelInclusion φ n ≫
        homologyMap (cofiberSequenceMap φ ψ α).τ₂ n := by
  apply (cancel_epi (cokernel.π (homologyMap φ n))).1
  simpa only [cofiberHomologyCokernelMap, cokernel.map, Category.assoc,
    cokernel.π_desc_assoc, cofiberHomologyCokernelInclusion_fac,
    cofiberHomologyCokernelInclusion_fac_assoc] using
      cofiberHomology_inr_naturality φ ψ α n

/-- Kernel transport commutes with the canonical projection from cofiber homology. -/
@[reassoc]
lemma cofiberHomology_projection_kernelMap
    (α : Arrow.mk φ ⟶ Arrow.mk ψ) (n : ℤ) :
    cofiberHomologyKernelProjection φ n ≫ cofiberHomologyKernelMap φ ψ α n =
      homologyMap (cofiberSequenceMap φ ψ α).τ₂ n ≫
        cofiberHomologyKernelProjection ψ n := by
  apply (cancel_mono (kernel.ι (homologyMap ψ (n - 1)))).1
  simpa only [cofiberHomologyKernelMap, kernel.map, Category.assoc,
    kernel.lift_ι, cofiberHomologyKernelProjection_fac,
    cofiberHomologyKernelProjection_fac_assoc] using
      (cofiberHomology_projection_naturality φ ψ α n).symm

/-- An arrow square maps the entire canonical cofiber homology short exact row.

The endpoint maps are the actual cokernel and kernel maps, and the middle
map is homology of the cofiber-sequence map. No comparison isomorphism is a premise. -/
def cofiberHomologyKernelCokernelMap (α : Arrow.mk φ ⟶ Arrow.mk ψ) (n : ℤ) :
    cofiberHomologyKernelCokernelRow φ n ⟶ cofiberHomologyKernelCokernelRow ψ n :=
  ShortComplex.homMk (cofiberHomologyCokernelMap φ ψ α n)
    (homologyMap (cofiberSequenceMap φ ψ α).τ₂ n)
    (cofiberHomologyKernelMap φ ψ α n)
    (by exact cofiberHomologyCokernelMap_inclusion φ ψ α n)
    (by exact (cofiberHomology_projection_kernelMap φ ψ α n).symm)

@[simp]
lemma cofiberHomologyKernelCokernelMap_τ₁ (α : Arrow.mk φ ⟶ Arrow.mk ψ) (n : ℤ) :
    (cofiberHomologyKernelCokernelMap φ ψ α n).τ₁ =
      cofiberHomologyCokernelMap φ ψ α n := rfl

@[simp]
lemma cofiberHomologyKernelCokernelMap_τ₂ (α : Arrow.mk φ ⟶ Arrow.mk ψ) (n : ℤ) :
    (cofiberHomologyKernelCokernelMap φ ψ α n).τ₂ =
      homologyMap (cofiberSequenceMap φ ψ α).τ₂ n := rfl

@[simp]
lemma cofiberHomologyKernelCokernelMap_τ₃ (α : Arrow.mk φ ⟶ Arrow.mk ψ) (n : ℤ) :
    (cofiberHomologyKernelCokernelMap φ ψ α n).τ₃ =
      cofiberHomologyKernelMap φ ψ α n := rfl

/-- Primitive homology conditions make the cofiber-row middle map invertible.

At degree \(n\), assume \(H_n(u)\) is epi and \(H_n(v)\) is an isomorphism.
At degree \(n-1\), assume \(H_{n-1}(u)\) is an isomorphism and
\(H_{n-1}(v)\) is mono. The endpoint cokernel and kernel maps are then
isomorphisms, and the short exact rows force the actual middle homology map to be an iso. -/
lemma cofiberHomologyKernelCokernelMap_isIso_middle
    (α : Arrow.mk φ ⟶ Arrow.mk ψ) (n : ℤ)
    [Epi (homologyMap α.left n)] [IsIso (homologyMap α.right n)]
    [IsIso (homologyMap α.left (n - 1))] [Mono (homologyMap α.right (n - 1))] :
    IsIso (homologyMap (cofiberSequenceMap φ ψ α).τ₂ n) := by
  let f := cofiberHomologyKernelCokernelMap φ ψ α n
  haveI : IsIso f.τ₁ := by
    change IsIso (cofiberHomologyCokernelMap φ ψ α n)
    dsimp only [cofiberHomologyCokernelMap]
    infer_instance
  haveI : IsIso f.τ₃ := by
    change IsIso (cofiberHomologyKernelMap φ ψ α n)
    dsimp only [cofiberHomologyKernelMap]
    infer_instance
  haveI : Mono f.τ₂ := ShortComplex.mono_τ₂_of_exact_of_mono f
    (cofiberHomologyKernelCokernelRow_shortExact φ n).exact
  haveI : Epi f.τ₂ := ShortComplex.epi_τ₂_of_exact_of_epi f
    (cofiberHomologyKernelCokernelRow_shortExact ψ n).exact
  change IsIso f.τ₂
  infer_instance

end HomologicalComplex
