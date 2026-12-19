/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.NormCompositionSequenceMaps

/-!
# Actual ordered composition of the sequence coefficient maps

Two composable original factor squares give the composite factor square.
The native kernel and cokernel characteristics prove ordered composition
for all four adjacent row morphisms. This supplies actual composition
laws rather than independently chosen maps of the resulting sequence.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem factorSquare_comp {U V U' V' U'' V'' : C}
    (a : U ⟶ V) (a' : U' ⟶ V') (a'' : U'' ⟶ V'')
    (p : U ⟶ U') (q : V ⟶ V') (p' : U' ⟶ U'') (q' : V' ⟶ V'')
    (h : a ≫ q = p ≫ a') (h' : a' ≫ q' = p' ≫ a'') :
    a ≫ (q ≫ q') = (p ≫ p') ≫ a'' := by
  rw [← Category.assoc, h, Category.assoc, h', ← Category.assoc]

private theorem kernelMap_comp {U V U' V' U'' V'' : C}
    (a : U ⟶ V) (a' : U' ⟶ V') (a'' : U'' ⟶ V'')
    (p : U ⟶ U') (q : V ⟶ V') (p' : U' ⟶ U'') (q' : V' ⟶ V'')
    (h : a ≫ q = p ≫ a') (h' : a' ≫ q' = p' ≫ a'') :
    kernel.map a a' p q h ≫ kernel.map a' a'' p' q' h' =
      kernel.map a a'' (p ≫ p') (q ≫ q') (factorSquare_comp a a' a'' p q p' q' h h') := by
  apply (cancel_mono (kernel.ι a'')).mp
  simp only [kernel.map, Category.assoc, kernel.lift_ι_assoc, kernel.lift_ι]

private theorem cokernelMap_comp {U V U' V' U'' V'' : C}
    (a : U ⟶ V) (a' : U' ⟶ V') (a'' : U'' ⟶ V'')
    (p : U ⟶ U') (q : V ⟶ V') (p' : U' ⟶ U'') (q' : V' ⟶ V'')
    (h : a ≫ q = p ≫ a') (h' : a' ≫ q' = p' ≫ a'') :
    cokernel.map a a' p q h ≫ cokernel.map a' a'' p' q' h' =
      cokernel.map a a'' (p ≫ p') (q ≫ q')
        (factorSquare_comp a a' a'' p q p' q' h h') := by
  apply (cancel_epi (cokernel.π a)).mp
  simp only [cokernel.map, ← Category.assoc, cokernel.π_desc, cokernel.π_desc_assoc]

variable {X Y Z X' Y' Z' X'' Y'' Z'' : C}
  (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y') (g' : Y' ⟶ Z')
  (f'' : X'' ⟶ Y'') (g'' : Y'' ⟶ Z'')
  (p : X ⟶ X') (q : Y ⟶ Y') (r : Z ⟶ Z')
  (p' : X' ⟶ X'') (q' : Y' ⟶ Y'') (r' : Z' ⟶ Z'')
  (hf : f ≫ q = p ≫ f') (hg : g ≫ r = q ≫ g')
  (hf' : f' ≫ q' = p' ≫ f'') (hg' : g' ≫ r' = q' ≫ g'')

/-- **The actual kernel-row coefficients retain ordered composition.**
Let \(C\) be abelian and \((f,g),(f',g'),(f'',g'')\) be three pairs
of composable arrows on \((X,Y,Z),(X',Y',Z'),(X'',Y'',Z'')\).
Let coefficients \((p,q,r)\), \((p',q',r')\) satisfy their two original
factor squares. Then
\[K(p,q,r);K(p',q',r')=K(pp',qq',rr').\]
The composite squares are derived from the originals, and all three native
kernel components use the actual ordered coefficient maps.

Source: derived here.
-/
theorem normCompositeKernelRowHom_comp :
    normCompositeKernelRowHom f g f' g' p q r hf hg ≫
        normCompositeKernelRowHom f' g' f'' g'' p' q' r' hf' hg' =
      normCompositeKernelRowHom f g f'' g'' (p ≫ p') (q ≫ q') (r ≫ r')
        (by exact factorSquare_comp f f' f'' p q p' q' hf hf')
        (by exact factorSquare_comp g g' g'' q r q' r' hg hg') := by
  apply ShortComplex.Hom.ext
  · exact kernelMap_comp f f' f'' p q p' q' hf hf'
  · exact kernelMap_comp (f ≫ g) (f' ≫ g') (f'' ≫ g'') p r p' r'
      (normCompositeCoefficient_square f g f' g' p q r hf hg)
      (normCompositeCoefficient_square f' g' f'' g'' p' q' r' hf' hg')
  · exact kernelMap_comp g g' g'' q r q' r' hg hg'

/-- **The actual first obstruction-row coefficients retain ordered composition.**
For abelian \(C\), three original factor pairs and composable coefficients
\((p,q,r),(p',q',r')\) obeying the two factor squares at each stage,
\[O_1(p,q,r);O_1(p',q',r')=O_1(pp',qq',rr').\]
Here \(O_1\) maps \([\ker(fg)\to\ker g\to\operatorname{coker}f]\).
Native kernel and quotient characteristics retain the original composition order,
including the actual middle connecting coefficient.

Source: derived here.
-/
theorem normCompositeFirstObstructionRowHom_comp :
    normCompositeFirstObstructionRowHom f g f' g' p q r hf hg ≫
        normCompositeFirstObstructionRowHom f' g' f'' g'' p' q' r' hf' hg' =
      normCompositeFirstObstructionRowHom f g f'' g'' (p ≫ p') (q ≫ q') (r ≫ r')
        (by exact factorSquare_comp f f' f'' p q p' q' hf hf')
        (by exact factorSquare_comp g g' g'' q r q' r' hg hg') := by
  apply ShortComplex.Hom.ext
  · exact kernelMap_comp (f ≫ g) (f' ≫ g') (f'' ≫ g'') p r p' r'
      (normCompositeCoefficient_square f g f' g' p q r hf hg)
      (normCompositeCoefficient_square f' g' f'' g'' p' q' r' hf' hg')
  · exact kernelMap_comp g g' g'' q r q' r' hg hg'
  · exact cokernelMap_comp f f' f'' p q p' q' hf hf'

/-- **The actual second obstruction-row coefficients retain ordered composition.**
Let \(C\) be abelian, \((f,g),(f',g'),(f'',g'')\) be original composable
factor pairs, and \((p,q,r),(p',q',r')\) satisfy the two squares at each stage.
For the row \([\ker g\to\operatorname{coker}f\to\operatorname{coker}(fg)]\),
\[O_2(p,q,r);O_2(p',q',r')=O_2(pp',qq',rr').\]
The maps are the existing native kernel/cokernel components of the constructed
row morphisms; no composition law is imposed as an extra hypothesis.

Source: derived here.
-/
theorem normCompositeSecondObstructionRowHom_comp :
    normCompositeSecondObstructionRowHom f g f' g' p q r hf hg ≫
        normCompositeSecondObstructionRowHom f' g' f'' g'' p' q' r' hf' hg' =
      normCompositeSecondObstructionRowHom f g f'' g'' (p ≫ p') (q ≫ q') (r ≫ r')
        (by exact factorSquare_comp f f' f'' p q p' q' hf hf')
        (by exact factorSquare_comp g g' g'' q r q' r' hg hg') := by
  apply ShortComplex.Hom.ext
  · exact kernelMap_comp g g' g'' q r q' r' hg hg'
  · exact cokernelMap_comp f f' f'' p q p' q' hf hf'
  · exact cokernelMap_comp (f ≫ g) (f' ≫ g') (f'' ≫ g'') p r p' r'
      (normCompositeCoefficient_square f g f' g' p q r hf hg)
      (normCompositeCoefficient_square f' g' f'' g'' p' q' r' hf' hg')

/-- **The actual final quotient-row coefficients retain ordered composition.**
For abelian \(C\), three original factor pairs and actual composable coefficients
\((p,q,r),(p',q',r')\) satisfying their two factor squares,
\[Q(p,q,r);Q(p',q',r')=Q(pp',qq',rr').\]
The row is \([\operatorname{coker}f\to\operatorname{coker}(fg)\to\operatorname{coker}g]\).
Native epic projections detect the three ordered quotient components, without
assuming a result-level composition or an exact coefficient functor.

Source: derived here.
-/
theorem normCompositeCokernelRowHom_comp :
    normCompositeCokernelRowHom f g f' g' p q r hf hg ≫
        normCompositeCokernelRowHom f' g' f'' g'' p' q' r' hf' hg' =
      normCompositeCokernelRowHom f g f'' g'' (p ≫ p') (q ≫ q') (r ≫ r')
        (by exact factorSquare_comp f f' f'' p q p' q' hf hf')
        (by exact factorSquare_comp g g' g'' q r q' r' hg hg') := by
  apply ShortComplex.Hom.ext
  · exact cokernelMap_comp f f' f'' p q p' q' hf hf'
  · exact cokernelMap_comp (f ≫ g) (f' ≫ g') (f'' ≫ g'') p r p' r'
      (normCompositeCoefficient_square f g f' g' p q r hf hg)
      (normCompositeCoefficient_square f' g' f'' g'' p' q' r' hf' hg')
  · exact cokernelMap_comp g g' g'' q r q' r' hg hg'

section Identity

/-- **The actual original identity coefficients give the kernel-row identity.**
Let \(C\) be abelian and \(f:X\to Y\), \(g:Y\to Z\) arbitrary.
For \((1_X,1_Y,1_Z)\), the constructed coefficient morphism satisfies
\[K(1_X,1_Y,1_Z)=1_{[\ker f\to\ker(fg)\to\ker g]}.\]
Native kernel identity maps supply all three components; the factor squares
are the actual identity equations rather than additional assumptions.

Source: derived here.
-/
theorem normCompositeKernelRowHom_id (f : X ⟶ Y) (g : Y ⟶ Z) :
    normCompositeKernelRowHom f g f g (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) =
      𝟙 (normCompositeKernelRow f g) := by
  apply ShortComplex.Hom.ext <;> simp [normCompositeKernelRowHom, kernel.map_id]

/-- **The original identity coefficients give the first obstruction-row identity.**
For abelian \(C\) and arbitrary \(f:X\to Y\), \(g:Y\to Z\),
the actual coefficient maps \((1_X,1_Y,1_Z)\) give
\[O_1(1_X,1_Y,1_Z)=1_{[\ker(fg)\to\ker g\to\operatorname{coker}f]}.\]
The native kernel and quotient identity maps retain the original connecting row.

Source: derived here.
-/
theorem normCompositeFirstObstructionRowHom_id (f : X ⟶ Y) (g : Y ⟶ Z) :
    normCompositeFirstObstructionRowHom f g f g (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) =
      𝟙 (normCompositeFirstObstructionRow f g) := by
  apply ShortComplex.Hom.ext <;>
    simp [normCompositeFirstObstructionRowHom, kernel.map_id, cokernel.map_id]

/-- **The original identity coefficients give the second obstruction-row identity.**
Let \(C\) be abelian and \(f:X\to Y\), \(g:Y\to Z\) arbitrary.
The constructed row morphism satisfies
\[O_2(1_X,1_Y,1_Z)=1_{[\ker g\to\operatorname{coker}f\to\operatorname{coker}(fg)]}.\]
Every actual component is the native kernel or cokernel identity map.

Source: derived here.
-/
theorem normCompositeSecondObstructionRowHom_id (f : X ⟶ Y) (g : Y ⟶ Z) :
    normCompositeSecondObstructionRowHom f g f g (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) =
      𝟙 (normCompositeSecondObstructionRow f g) := by
  apply ShortComplex.Hom.ext <;>
    simp [normCompositeSecondObstructionRowHom, kernel.map_id, cokernel.map_id]

/-- **The original identity coefficients give the final quotient-row identity.**
For abelian \(C\) and arbitrary \(f:X\to Y\), \(g:Y\to Z\),
\[Q(1_X,1_Y,1_Z)=1_{[\operatorname{coker}f\to\operatorname{coker}(fg)
 \to\operatorname{coker}g]}.\]
Native quotient identity maps prove the three components, with the original
projection and factor maps retained.

Source: derived here.
-/
theorem normCompositeCokernelRowHom_id (f : X ⟶ Y) (g : Y ⟶ Z) :
    normCompositeCokernelRowHom f g f g (𝟙 _) (𝟙 _) (𝟙 _) (by simp) (by simp) =
      𝟙 (normCompositeCokernelRow f g) := by
  apply ShortComplex.Hom.ext <;> simp [normCompositeCokernelRowHom, cokernel.map_id]

end Identity

end CategoryTheory.Abelian
