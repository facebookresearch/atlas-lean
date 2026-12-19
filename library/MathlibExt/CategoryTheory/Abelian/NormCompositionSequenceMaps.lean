/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Abelian.NormCompositionCoefficients

/-!
# Actual coefficient morphisms of the composition six-term sequence

Two original factor squares give morphisms of all four adjacent short complexes.
The middle coefficient acts on the positive connecting map. If the original
three coefficients are isomorphisms, the native kernel and cokernel map
instances make every short-complex morphism an isomorphism as well.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Abelian

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X Y Z X' Y' Z' : C}
  (f : X ⟶ Y) (g : Y ⟶ Z) (f' : X' ⟶ Y') (g' : Y' ⟶ Z')
  (p : X ⟶ X') (q : Y ⟶ Y') (r : Z ⟶ Z')
  (hf : f ≫ q = p ≫ f') (hg : g ≫ r = q ≫ g')

/-- **The original factor squares give the actual kernel-row morphism.**
Let \(C\) be abelian, \(f:X\to Y\), \(g:Y\to Z\),
\(f':X'\to Y'\), \(g':Y'\to Z'\), and \((p,q,r)\) satisfy
\(f;q=p;f'\), \(g;r=q;g'\). The morphism
\[[\ker f\to\ker(fg)\to\ker g]\longrightarrow
  [\ker f'\to\ker(f'g')\to\ker g']\]
has components \(\ker(p,q),\ker(p,r),\ker(q,r)\).
Both squares follow from the original coefficients; no exactness or desired
row morphism is assumed.

Source: derived here.
-/
def normCompositeKernelRowHom :
    normCompositeKernelRow f g ⟶ normCompositeKernelRow f' g' where
  τ₁ := kernel.map f f' p q hf
  τ₂ := kernel.map (f ≫ g) (f' ≫ g') p r
    (normCompositeCoefficient_square f g f' g' p q r hf hg)
  τ₃ := kernel.map g g' q r hg
  comm₁₂ := (normCompositeKernelInclusion_naturality f g f' g' p q r hf hg).symm
  comm₂₃ := (normCompositeKernelMap_naturality f g f' g' p q r hf hg).symm

/-- **The actual first obstruction row retains the original middle coefficient.**
For abelian \(C\), original factors \(f,g,f',g'\), and coefficients
\((p,q,r)\) satisfying the two factor squares, the morphism
\[[\ker(fg)\to\ker g\xrightarrow{\iota_g;\pi_f}\operatorname{coker}f]
 \longrightarrow
 [\ker(f'g')\to\ker g'\xrightarrow{\iota_{g'};\pi_{f'}}\operatorname{coker}f']\]
has components \(\ker(p,r),\ker(q,r),\operatorname{coker}(p,q)\).
Its connecting square is earned from the native inclusion and projection laws.

Source: derived here.
-/
def normCompositeFirstObstructionRowHom :
    normCompositeFirstObstructionRow f g ⟶ normCompositeFirstObstructionRow f' g' where
  τ₁ := kernel.map (f ≫ g) (f' ≫ g') p r
    (normCompositeCoefficient_square f g f' g' p q r hf hg)
  τ₂ := kernel.map g g' q r hg
  τ₃ := cokernel.map f f' p q hf
  comm₁₂ := (normCompositeKernelMap_naturality f g f' g' p q r hf hg).symm
  comm₂₃ := normCompositeBoundary_naturality f g f' g' p q r hf hg

/-- **The second obstruction row gives an actual quotient coefficient morphism.**
For abelian \(C\), original factors \(f,g,f',g'\), and the two squares
of \((p,q,r)\), the morphism
\[[\ker g\to\operatorname{coker}f\to\operatorname{coker}(fg)]
 \longrightarrow
 [\ker g'\to\operatorname{coker}f'\to\operatorname{coker}(f'g')]\]
has components \(\ker(q,r),\operatorname{coker}(p,q),
\operatorname{coker}(p,r)\). The original middle coefficient supplies the
connecting square, and the second factor square supplies the quotient square.

Source: derived here.
-/
def normCompositeSecondObstructionRowHom :
    normCompositeSecondObstructionRow f g ⟶ normCompositeSecondObstructionRow f' g' where
  τ₁ := kernel.map g g' q r hg
  τ₂ := cokernel.map f f' p q hf
  τ₃ := cokernel.map (f ≫ g) (f' ≫ g') p r
    (normCompositeCoefficient_square f g f' g' p q r hf hg)
  comm₁₂ := normCompositeBoundary_naturality f g f' g' p q r hf hg
  comm₂₃ := normCompositeCokernelMap_naturality f g f' g' p q r hf hg

/-- **The actual final quotient row retains both original endpoint coefficients.**
For abelian \(C\), factors \(f,g,f',g'\), and \((p,q,r)\) satisfying
the original two squares, the morphism
\[[\operatorname{coker}f\to\operatorname{coker}(fg)\to\operatorname{coker}g]
 \longrightarrow
 [\operatorname{coker}f'\to\operatorname{coker}(f'g')\to\operatorname{coker}g']\]
has components \(\operatorname{coker}(p,q),\operatorname{coker}(p,r),
\operatorname{coker}(q,r)\). Each component is the existing native quotient map.

Source: derived here.
-/
def normCompositeCokernelRowHom :
    normCompositeCokernelRow f g ⟶ normCompositeCokernelRow f' g' where
  τ₁ := cokernel.map f f' p q hf
  τ₂ := cokernel.map (f ≫ g) (f' ≫ g') p r
    (normCompositeCoefficient_square f g f' g' p q r hf hg)
  τ₃ := cokernel.map g g' q r hg
  comm₁₂ := normCompositeCokernelMap_naturality f g f' g' p q r hf hg
  comm₂₃ := normCompositeCokernelProjection_naturality f g f' g' p q r hf hg

/-- **Isomorphisms of the three original coefficients transport the kernel row.**
Let \(C\) be abelian, \(f:X\to Y\), \(g:Y\to Z\), \(f':X'\to Y'\),
\(g':Y'\to Z'\), and \(p:X\to X'\), \(q:Y\to Y'\), \(r:Z\to Z'\)
be isomorphisms with \(f;q=p;f'\), \(g;r=q;g'\). The actual row map gives
\[[\ker f\to\ker(fg)\to\ker g]\simeq[\ker f'\to\ker(f'g')\to\ker g'].\]
Native kernel-map instances prove its component claims; no result-row
isomorphism is a premise.

Source: derived here.
-/
theorem normCompositeKernelRowHom_isIso [IsIso p] [IsIso q] [IsIso r] :
    IsIso (normCompositeKernelRowHom f g f' g' p q r hf hg) := by
  apply ShortComplex.isIso_of_isIso

/-- **Original coefficient isomorphisms transport the first obstruction row.**
Let \(C\) be abelian, \(f:X\to Y\), \(g:Y\to Z\), \(f':X'\to Y'\),
\(g':Y'\to Z'\), and isomorphisms \((p,q,r):(X,Y,Z)\to(X',Y',Z')\)
satisfy \(f;q=p;f'\), \(g;r=q;g'\). The constructed row map gives
\[[\ker(fg)\to\ker g\to\operatorname{coker}f]
 \simeq[\ker(f'g')\to\ker g'\to\operatorname{coker}f'].\]
Native kernel and cokernel maps retain the actual original coefficients.

Source: derived here.
-/
theorem normCompositeFirstObstructionRowHom_isIso [IsIso p] [IsIso q] [IsIso r] :
    IsIso (normCompositeFirstObstructionRowHom f g f' g' p q r hf hg) := by
  apply ShortComplex.isIso_of_isIso

/-- **Original coefficient isomorphisms transport the second obstruction row.**
Let \(C\) be abelian, \(f:X\to Y\), \(g:Y\to Z\), \(f':X'\to Y'\),
\(g':Y'\to Z'\), and isomorphisms \((p,q,r):(X,Y,Z)\to(X',Y',Z')\)
satisfy the two original factor squares. The actual row map gives
\[[\ker g\to\operatorname{coker}f\to\operatorname{coker}(fg)]
 \simeq[\ker g'\to\operatorname{coker}f'\to\operatorname{coker}(f'g')].\]
The native short-complex criterion uses the three earned component isomorphisms.

Source: derived here.
-/
theorem normCompositeSecondObstructionRowHom_isIso [IsIso p] [IsIso q] [IsIso r] :
    IsIso (normCompositeSecondObstructionRowHom f g f' g' p q r hf hg) := by
  apply ShortComplex.isIso_of_isIso

/-- **Original coefficient isomorphisms transport the final quotient row.**
Let \(C\) be abelian, \(f:X\to Y\), \(g:Y\to Z\), \(f':X'\to Y'\),
\(g':Y'\to Z'\), and isomorphisms \((p,q,r):(X,Y,Z)\to(X',Y',Z')\)
satisfy \(f;q=p;f'\), \(g;r=q;g'\). The constructed map gives
\[[\operatorname{coker}f\to\operatorname{coker}(fg)\to\operatorname{coker}g]
 \simeq[\operatorname{coker}f'\to\operatorname{coker}(f'g')\to\operatorname{coker}g'].\]
Native cokernel-map instances supply every component and retain the quotient projections.

Source: derived here.
-/
theorem normCompositeCokernelRowHom_isIso [IsIso p] [IsIso q] [IsIso r] :
    IsIso (normCompositeCokernelRowHom f g f' g' p q r hf hg) := by
  apply ShortComplex.isIso_of_isIso

end CategoryTheory.Abelian
