/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.KInjective.AdditivePathKernelCoefficients

/-!
# Original coefficient readout from a zero-map augmentation kernel

For the actual zero source map, the first augmented summand maps to zero.
Its native kernel lift is an actual cochain section of the first-component readout.
The canonical kernel coefficient map retains the original coefficient at that summand.

Only the displayed kernels are required; no general cochain section of a fibration
or replacement-existence statement is made.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]

/-- Let independently universe-indexed `C,D` be preadditive with binary biproducts,
`F : C ⥤ D` additive, `H_F` its actual cochain reader, and `I,J` arbitrary cochain
complexes. Put `f₀ = [H_F(0 : I ⟶ J),p_{H_F(J)}]` and assume its actual kernel exists.
The original first summand has the native kernel lift
\(s_F:H_F(I)\to\ker(f_0)\), because the additive image of the zero map is zero.
This is an actual cochain map, with its original inclusion retained.

Source: constructed here with native `kernel.lift`. -/
def additivePathZeroKernelSection (F : C ⥤ D) [F.Additive]
    (I J : CochainComplex C ℤ)
    [HasKernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map (0 : I ⟶ J)))] :
    (F.mapHomologicalComplex (.up ℤ)).obj I ⟶
      kernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map (0 : I ⟶ J))) :=
  kernel.lift
    (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map (0 : I ⟶ J)))
    biprod.inl (by
      simp only [injectiveModelFibration, biprod.inl_desc]
      ext q
      exact F.map_zero)

/-- In the same independently universe-indexed preadditive/binary-biproduct setting,
for additive `F`, cochain complexes `I,J`, and the existing actual kernel of the
zero-map augmentation `f₀`, its constructed section has original characteristic
\(s_F\,;\,\iota_{f_0}=\mathrm{inl}:H_F(I)\to H_F(I)\boxplus P(H_F(J))\).

Source: derived here from the native kernel lift characteristic. -/
theorem additivePathZeroKernelSection_ι (F : C ⥤ D) [F.Additive]
    (I J : CochainComplex C ℤ)
    [HasKernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map (0 : I ⟶ J)))] :
    additivePathZeroKernelSection F I J ≫
        kernel.ι (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map (0 : I ⟶ J))) =
      biprod.inl := by
  simp [additivePathZeroKernelSection]

/-- Let `C,D` be independently universe-indexed preadditive categories with binary
biproducts, `F` additive, `H_F` its cochain reader, and `I,J` any cochain complexes.
For the existing actual kernel of the zero-map augmentation, define the readout by
`r_F = ι_{f₀} ; fst : ker(f₀) ⟶ H_F(I)`. Its constructed cochain section satisfies
\(s_F\,;\,r_F=\mathrm{id}_{H_F(I)}\). This is a retract of the kernel onto the
original first summand, rather than a cochain section of an arbitrary augmentation.

Source: derived here from the original kernel-lift characteristic. -/
theorem additivePathZeroKernelSection_roundTrip (F : C ⥤ D) [F.Additive]
    (I J : CochainComplex C ℤ)
    [HasKernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map (0 : I ⟶ J)))] :
    additivePathZeroKernelSection F I J ≫
        kernel.ι (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map (0 : I ⟶ J))) ≫
          biprod.fst = 𝟙 ((F.mapHomologicalComplex (.up ℤ)).obj I) := by
  rw [← Category.assoc, additivePathZeroKernelSection_ι]
  simp

/-- Let independently universe-indexed `C,D` be preadditive with binary biproducts,
`F,F' : C ⥤ D` additive, `H_F,H_F'` their actual cochain readers, and
`θ : H_F ⟶ H_F'`. For arbitrary complexes `I,J`, assume the two actual kernels of the
zero-map augmentations exist. Let `s_F` be the constructed first-summand section and
`r_F' = ι_F' ; fst` the original target readout. The actual canonical kernel coefficient
`k_{θ,0}` retains the original coefficient:
\(s_F\,;\,k_{\theta,0}\,;\,r_{F'}=\theta_I:H_F(I)\to H_{F'}(I)\).
No desired readout equality, retract data, or kernel comparison is an input.

Source: derived here from the original section and canonical coefficient characteristic. -/
theorem additivePathZeroKernelCoefficient_readout
    (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ F'.mapHomologicalComplex (.up ℤ))
    (I J : CochainComplex C ℤ)
    [HasKernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map (0 : I ⟶ J)))]
    [HasKernel (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map (0 : I ⟶ J)))] :
    additivePathZeroKernelSection F I J ≫ additivePathKernelCoefficient F F' θ (0 : I ⟶ J) ≫
        kernel.ι (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map (0 : I ⟶ J))) ≫
          biprod.fst = θ.app I := by
  let s := additivePathZeroKernelSection F I J
  let k := additivePathKernelCoefficient F F' θ (0 : I ⟶ J)
  let A := additivePathAugmentationCoefficient F F' θ (0 : I ⟶ J)
  let ι := kernel.ι (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map (0 : I ⟶ J)))
  let ι' := kernel.ι (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map (0 : I ⟶ J)))
  let p := (biprod.fst :
    (F'.mapHomologicalComplex (.up ℤ)).obj I ⊞
        injectiveModelPath ((F'.mapHomologicalComplex (.up ℤ)).obj J) ⟶
      (F'.mapHomologicalComplex (.up ℤ)).obj I)
  have hk : k ≫ ι' = ι ≫ A.left := additivePathKernelCoefficient_ι F F' θ (0 : I ⟶ J)
  have hs : s ≫ ι = biprod.inl := additivePathZeroKernelSection_ι F I J
  change s ≫ (k ≫ (ι' ≫ p)) = θ.app I
  calc
    s ≫ (k ≫ (ι' ≫ p)) = s ≫ ((k ≫ ι') ≫ p) :=
      congrArg (fun t => s ≫ t) (Category.assoc k ι' p).symm
    _ = s ≫ ((ι ≫ A.left) ≫ p) := congrArg (fun t => s ≫ (t ≫ p)) hk
    _ = (s ≫ (ι ≫ A.left)) ≫ p := (Category.assoc _ _ _).symm
    _ = ((s ≫ ι) ≫ A.left) ≫ p :=
      congrArg (fun t => t ≫ p) (Category.assoc s ι A.left).symm
    _ = (biprod.inl ≫ A.left) ≫ p := congrArg (fun t => (t ≫ A.left) ≫ p) hs
    _ = θ.app I := by
      dsimp only [A, p]
      simp [additivePathAugmentationCoefficient, Category.assoc]

end CategoryTheory.Functor
