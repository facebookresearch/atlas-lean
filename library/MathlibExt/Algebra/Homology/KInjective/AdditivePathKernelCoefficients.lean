/-
Copyright (c) 2026 Toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Toskua
-/

module

public import MathlibExt.Algebra.Homology.KInjective.AdditivePathCoefficientTransport
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# Coefficients on the canonical kernels of the constructed path augmentations

The original coefficient projection square produces an actual map between the
augmented arrows. Applying the native kernel map gives canonical kernel coefficients,
with their original inclusion characteristic and identity/composition laws.

The displayed kernels are actual cochain kernels. No preservation of K-injectivity,
global replacement, or computed-kernel isomorphism is assumed.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex CochainComplex

universe uC vC uD vD

namespace CategoryTheory.Functor

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasBinaryBiproducts C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasBinaryBiproducts D]
  {I J : CochainComplex C ℤ}

/-- Let `C,D` be independently universe-indexed preadditive categories with binary
biproducts, `F,F' : C ⥤ D` additive, `H_F,H_F'` their cochain readers, and
`θ : H_F ⟶ H_F'`. For an arbitrary map `g : I ⟶ J`, put
`f_F = [H_F(g),p_{H_F(J)}] : H_F(I) ⊞ P(H_F(J)) ⟶ H_F(J)`, and similarly `f_F'`.
The actual coefficient map of augmented arrows has source component
`θ_I ⊞ M_θ(J)` and target component `θ_J`; its square is
\((\theta_I\boxplus M_\theta(J))\,;\,f_{F'}=f_F\,;\,\theta_J\).
The first summand uses original naturality at `g`; the second uses the original path
projection square. No invertibility of `θ` is required.

Source: constructed here from `additivePathCoefficientMap_projection`. -/
def additivePathAugmentationCoefficient
    (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ F'.mapHomologicalComplex (.up ℤ))
    (g : I ⟶ J) :
    Arrow.mk (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g)) ⟶
      Arrow.mk (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map g)) :=
  Arrow.homMk (biprod.map (θ.app I) (additivePathCoefficientMap F F' θ J))
    (θ.app J) (by
      apply biprod.hom_ext'
      · simpa [Category.assoc, injectiveModelFibration] using (θ.naturality g).symm
      · simpa [Category.assoc, injectiveModelFibration] using
          additivePathCoefficientMap_projection F F' θ J)

/-- For preadditive `C,D` with binary biproducts, an additive reader `F`, its actual
cochain reader `H_F`, and any `g : I ⟶ J`, the augmented coefficient for `𝟙 H_F` is
the actual identity arrow map: \(A_{\mathrm{id},g}=\mathrm{id}_{f_F}\).
Both source and target components are identities; the original projection is retained.

Source: derived here from the constructed coefficient map. -/
theorem additivePathAugmentationCoefficient_id (F : C ⥤ D) [F.Additive] (g : I ⟶ J) :
    additivePathAugmentationCoefficient F F (𝟙 (F.mapHomologicalComplex (.up ℤ))) g =
      𝟙 (Arrow.mk (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g))) := by
  ext : 1
  · apply biprod.hom_ext' <;>
      simp [additivePathAugmentationCoefficient, additivePathCoefficientMap, Category.assoc]
  · simp [additivePathAugmentationCoefficient]

/-- Let `C,D` be independently universe-indexed preadditive categories with binary
biproducts and `F,F',F'' : C ⥤ D` additive. For coefficient natural transformations
`θ : H_F ⟶ H_F'`, `ψ : H_F' ⟶ H_F''`, and an actual `g : I ⟶ J`, the constructed
augmented arrow maps compose in their original order:
\(A_{\theta,g}\,;\,A_{\psi,g}=A_{\theta;\psi,g}:f_F\to f_{F''}\).

Source: derived here from actual coefficient composition and the binary components. -/
theorem additivePathAugmentationCoefficient_comp
    (F F' F'' : C ⥤ D) [F.Additive] [F'.Additive] [F''.Additive]
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ F'.mapHomologicalComplex (.up ℤ))
    (ψ : F'.mapHomologicalComplex (.up ℤ) ⟶ F''.mapHomologicalComplex (.up ℤ))
    (g : I ⟶ J) :
    additivePathAugmentationCoefficient F F' θ g ≫
        additivePathAugmentationCoefficient F' F'' ψ g =
      additivePathAugmentationCoefficient F F'' (θ ≫ ψ) g := by
  ext : 1
  · apply biprod.hom_ext' <;>
      simp [additivePathAugmentationCoefficient, additivePathCoefficientMap, Category.assoc]
  · simp [additivePathAugmentationCoefficient]

/-- Let `C,D` be independently universe-indexed preadditive categories with binary
biproducts, `F,F'` additive, `θ : H_F ⟶ H_F'`, and `g : I ⟶ J`. Assume only that the
two actual cochain kernels `ker(f_F)` and `ker(f_F')` exist. The native kernel map of
the constructed augmented square is
\(k_{\theta,g}:\ker(f_F)\to\ker(f_{F'})\). Its source/target square is the original
one above, with the native kernel square oriented as `f_F ; θ_J = A_θ.left ; f_F'`.
No comparison isomorphism or exactness of the reader is an input.

Source: constructed here with native `kernel.map` and the actual augmented square. -/
def additivePathKernelCoefficient
    (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ F'.mapHomologicalComplex (.up ℤ))
    (g : I ⟶ J)
    [HasKernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g))]
    [HasKernel (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map g))] :
    kernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g)) ⟶
      kernel (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map g)) :=
  kernel.map
    (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g))
    (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map g))
    (additivePathAugmentationCoefficient F F' θ g).left
    (additivePathAugmentationCoefficient F F' θ g).right
    (additivePathAugmentationCoefficient F F' θ g).w.symm

/-- In the preceding independently universe-indexed preadditive/binary-biproduct
setting, let the displayed actual kernels of `f_F,f_F'` exist, with canonical
inclusions `ι_F,ι_F'`. The constructed coefficient map has its original characteristic:
\(k_{\theta,g}\,;\,\iota_{F'}=\iota_F\,;\,A_{\theta,g}.\mathrm{left}\)
as maps `ker(f_F) ⟶ H_F'(I) ⊞ P(H_F'(J))`.

Source: derived here from the native kernel-map characteristic. -/
theorem additivePathKernelCoefficient_ι
    (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ F'.mapHomologicalComplex (.up ℤ))
    (g : I ⟶ J)
    [HasKernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g))]
    [HasKernel (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map g))] :
    additivePathKernelCoefficient F F' θ g ≫
        kernel.ι (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map g)) =
      kernel.ι (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g)) ≫
        (additivePathAugmentationCoefficient F F' θ g).left := by
  simp [additivePathKernelCoefficient]

/-- In preadditive `C,D` with binary biproducts, for additive `F`, actual cochain reader
`H_F`, any `g : I ⟶ J`, and the actual kernel of `f_F`, the identity coefficient gives
the canonical kernel identity: \(k_{\mathrm{id},g}=\mathrm{id}_{\ker(f_F)}\).

Source: derived here by cancellation of the original canonical kernel inclusion. -/
theorem additivePathKernelCoefficient_id (F : C ⥤ D) [F.Additive] (g : I ⟶ J)
    [HasKernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g))] :
    additivePathKernelCoefficient F F (𝟙 (F.mapHomologicalComplex (.up ℤ))) g =
      𝟙 (kernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g))) := by
  apply (cancel_mono
    (kernel.ι (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g)))).1
  rw [additivePathKernelCoefficient_ι]
  have hA :
      (additivePathAugmentationCoefficient F F (𝟙 (F.mapHomologicalComplex (.up ℤ))) g).left =
        𝟙 _ :=
    congrArg (fun s :
      Arrow.mk (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g)) ⟶
        Arrow.mk (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g)) =>
      s.left) (additivePathAugmentationCoefficient_id F g)
  rw [hA]
  simp

/-- Let independently universe-indexed `C,D` be preadditive with binary biproducts,
`F,F',F''` additive, `θ : H_F ⟶ H_F'`, `ψ : H_F' ⟶ H_F''`, and `g : I ⟶ J`.
Assume that the three actual displayed cochain kernels exist. The original canonical
kernel coefficients compose:
\(k_{\theta,g}\,;\,k_{\psi,g}=k_{\theta;\psi,g}:\ker(f_F)\to\ker(f_{F''})\).
The equality is detected through the original inclusion of the third kernel.

Source: derived here from the actual augmented composition and kernel characteristics. -/
theorem additivePathKernelCoefficient_comp
    (F F' F'' : C ⥤ D) [F.Additive] [F'.Additive] [F''.Additive]
    (θ : F.mapHomologicalComplex (.up ℤ) ⟶ F'.mapHomologicalComplex (.up ℤ))
    (ψ : F'.mapHomologicalComplex (.up ℤ) ⟶ F''.mapHomologicalComplex (.up ℤ))
    (g : I ⟶ J)
    [HasKernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g))]
    [HasKernel (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map g))]
    [HasKernel (injectiveModelFibration ((F''.mapHomologicalComplex (.up ℤ)).map g))] :
    additivePathKernelCoefficient F F' θ g ≫ additivePathKernelCoefficient F' F'' ψ g =
      additivePathKernelCoefficient F F'' (θ ≫ ψ) g := by
  let ι := kernel.ι (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g))
  let ι' := kernel.ι (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map g))
  let ι'' := kernel.ι (injectiveModelFibration ((F''.mapHomologicalComplex (.up ℤ)).map g))
  let A := additivePathAugmentationCoefficient F F' θ g
  let B := additivePathAugmentationCoefficient F' F'' ψ g
  let E := additivePathAugmentationCoefficient F F'' (θ ≫ ψ) g
  have hA : A.left ≫ B.left = E.left :=
    congrArg (fun s :
      Arrow.mk (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g)) ⟶
        Arrow.mk (injectiveModelFibration ((F''.mapHomologicalComplex (.up ℤ)).map g)) =>
      s.left) (additivePathAugmentationCoefficient_comp F F' F'' θ ψ g)
  apply (cancel_mono ι'').1
  calc
    (additivePathKernelCoefficient F F' θ g ≫
        additivePathKernelCoefficient F' F'' ψ g) ≫ ι'' =
      additivePathKernelCoefficient F F' θ g ≫
        (additivePathKernelCoefficient F' F'' ψ g ≫ ι'') := Category.assoc _ _ _
    _ = additivePathKernelCoefficient F F' θ g ≫ (ι' ≫ B.left) :=
      congrArg (fun t => additivePathKernelCoefficient F F' θ g ≫ t)
        (additivePathKernelCoefficient_ι F' F'' ψ g)
    _ = (additivePathKernelCoefficient F F' θ g ≫ ι') ≫ B.left :=
      (Category.assoc _ _ _).symm
    _ = (ι ≫ A.left) ≫ B.left :=
      congrArg (fun t => t ≫ B.left) (additivePathKernelCoefficient_ι F F' θ g)
    _ = ι ≫ (A.left ≫ B.left) := Category.assoc _ _ _
    _ = ι ≫ E.left := congrArg (fun t => ι ≫ t) hA
    _ = additivePathKernelCoefficient F F'' (θ ≫ ψ) g ≫ ι'' :=
      (additivePathKernelCoefficient_ι F F'' (θ ≫ ψ) g).symm

private theorem additivePathAugmentationCoefficient_left_zero
    (F F' : C ⥤ D) [F.Additive] [F'.Additive] (g : I ⟶ J) :
    (additivePathAugmentationCoefficient F F' 0 g).left = 0 := by
  apply biprod.hom_ext' <;>
    simp [additivePathAugmentationCoefficient, additivePathCoefficientMap, Category.assoc]

private theorem additivePathAugmentationCoefficient_left_add
    (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (θ ψ : F.mapHomologicalComplex (.up ℤ) ⟶ F'.mapHomologicalComplex (.up ℤ))
    (g : I ⟶ J) :
    (additivePathAugmentationCoefficient F F' (θ + ψ) g).left =
      (additivePathAugmentationCoefficient F F' θ g).left +
        (additivePathAugmentationCoefficient F F' ψ g).left := by
  apply biprod.hom_ext' <;>
    simp [additivePathAugmentationCoefficient, additivePathCoefficientMap, Category.assoc,
      Preadditive.comp_add, Preadditive.add_comp]

private theorem additivePathKernelCoefficient_zero
    (F F' : C ⥤ D) [F.Additive] [F'.Additive] (g : I ⟶ J)
    [HasKernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g))]
    [HasKernel (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map g))] :
    additivePathKernelCoefficient F F' 0 g = 0 := by
  apply (cancel_mono
    (kernel.ι (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map g)))).1
  rw [additivePathKernelCoefficient_ι, additivePathAugmentationCoefficient_left_zero]
  simp

private theorem additivePathKernelCoefficient_add
    (F F' : C ⥤ D) [F.Additive] [F'.Additive]
    (θ ψ : F.mapHomologicalComplex (.up ℤ) ⟶ F'.mapHomologicalComplex (.up ℤ))
    (g : I ⟶ J)
    [HasKernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g))]
    [HasKernel (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map g))] :
    additivePathKernelCoefficient F F' (θ + ψ) g =
      additivePathKernelCoefficient F F' θ g + additivePathKernelCoefficient F F' ψ g := by
  let ι := kernel.ι (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g))
  let ι' := kernel.ι (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map g))
  apply (cancel_mono ι').1
  calc
    additivePathKernelCoefficient F F' (θ + ψ) g ≫ ι' =
        ι ≫ (additivePathAugmentationCoefficient F F' (θ + ψ) g).left :=
      additivePathKernelCoefficient_ι F F' (θ + ψ) g
    _ = ι ≫ ((additivePathAugmentationCoefficient F F' θ g).left +
        (additivePathAugmentationCoefficient F F' ψ g).left) :=
      congrArg (fun t => ι ≫ t) (additivePathAugmentationCoefficient_left_add F F' θ ψ g)
    _ = ι ≫ (additivePathAugmentationCoefficient F F' θ g).left +
        ι ≫ (additivePathAugmentationCoefficient F F' ψ g).left :=
      Preadditive.comp_add _ _ _
    _ = additivePathKernelCoefficient F F' θ g ≫ ι' +
        additivePathKernelCoefficient F F' ψ g ≫ ι' := by
      congr 1
      · exact (additivePathKernelCoefficient_ι F F' θ g).symm
      · exact (additivePathKernelCoefficient_ι F F' ψ g).symm
    _ = (additivePathKernelCoefficient F F' θ g +
        additivePathKernelCoefficient F F' ψ g) ≫ ι' :=
      (Preadditive.add_comp _ _ _).symm

/-- Let independently universe-indexed `C,D` be preadditive with binary biproducts,
`F,F' : C ⥤ D` additive, and `g : I ⟶ J` any unbounded cochain map. Assume only that
the displayed actual kernels of the constructed augmentations `f_F,f_F'` exist.
The actual assignment is an additive homomorphism:
\(\theta\longmapsto k_{\theta,g} : \mathrm{Nat}(H_F,H_{F'})\to
\mathrm{Hom}(\ker(f_F),\ker(f_{F'}))\). Its zero/add laws are proved through the
original inclusions and binary source components, rather than supplied as hypotheses.

Source: derived here from the actual coefficient maps and canonical kernel characteristics. -/
def additivePathKernelCoefficientAddMonoidHom
    (F F' : C ⥤ D) [F.Additive] [F'.Additive] (g : I ⟶ J)
    [HasKernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g))]
    [HasKernel (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map g))] :
    (F.mapHomologicalComplex (.up ℤ) ⟶ F'.mapHomologicalComplex (.up ℤ)) →+
      (kernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g)) ⟶
        kernel (injectiveModelFibration ((F'.mapHomologicalComplex (.up ℤ)).map g))) where
  toFun θ := additivePathKernelCoefficient F F' θ g
  map_zero' := additivePathKernelCoefficient_zero F F' g
  map_add' θ ψ := additivePathKernelCoefficient_add F F' θ ψ g

/-- In the same independently universe-indexed preadditive/binary-biproduct setting,
for an additive reader `F`, actual `g : I ⟶ J`, existing canonical kernel of `f_F`,
and `n : ℕ`, the coefficient `n • 𝟙 H_F` has its actual kernel scalar value:
\(k_{n\,\mathrm{id},g}=n\,\mathrm{id}_{\ker(f_F)} : \ker(f_F)\to\ker(f_F)\).
No scalar equality, invertibility, or global exactness is an input.

Source: derived here from the proved additive assignment and actual identity coefficient. -/
theorem additivePathKernelCoefficient_nsmul_id
    (F : C ⥤ D) [F.Additive] (g : I ⟶ J) (n : ℕ)
    [HasKernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g))] :
    additivePathKernelCoefficient F F (n • 𝟙 (F.mapHomologicalComplex (.up ℤ))) g =
      n • 𝟙 (kernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g))) := by
  change (additivePathKernelCoefficientAddMonoidHom F F g)
      (n • 𝟙 (F.mapHomologicalComplex (.up ℤ))) =
    n • 𝟙 (kernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g)))
  rw [map_nsmul]
  change n • additivePathKernelCoefficient F F (𝟙 (F.mapHomologicalComplex (.up ℤ))) g =
    n • 𝟙 (kernel (injectiveModelFibration ((F.mapHomologicalComplex (.up ℤ)).map g)))
  rw [additivePathKernelCoefficient_id]

end CategoryTheory.Functor
