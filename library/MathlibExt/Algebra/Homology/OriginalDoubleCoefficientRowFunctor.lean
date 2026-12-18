/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.OriginalDoubleShortExactCoefficientDiagram
public import Mathlib.CategoryTheory.Comma.Arrow

/-!
# Actual native double-row functor on original short-complex arrows

Original morphisms of short complexes are coefficient diagrams whose
three component arrows give native integer doubles. A commuting square
of such diagrams gives a native morphism of the resulting complex-valued
short complexes. The original two rows and their actual maps are retained,
with identity/composition proved at native component maps.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S₀ S₁ T₀ T₁ : ShortComplex C}
  {ψ : S₀ ⟶ S₁} {φ : T₀ ⟶ T₁}

/-- **Actual native component-one double map of an original row-diagram square.**
Local data: $C$ is abelian with independent universes, $S_0,S_1$ are original short complexes,
and $\psi:S_0\to S_1$ is an actual coefficient diagram with component arrows $f_i=\psi.\tau_i$.
Its native double row is $\mathcal B(\psi)=[\operatorname{double}(f_1)\to
\operatorname{double}(f_2)\to\operatorname{double}(f_3)]$; $h_0,h_1$ name original row short
exactness.

Fix abelian $C$, actual original row maps $\psi:S_0\to S_1$, $\phi:T_0\to T_1$,
and $\alpha:S_0\to T_0$, $\beta:S_1\to T_1$ with $\psi;\beta=\alpha;\phi$.
Their native component-one arrow square gives the actual map
$\operatorname{double}(\psi.\tau_1)\to\operatorname{double}(\phi.\tau_1)$.

Source: derived here.
-/
def originalDoubleRowMapOne (α : S₀ ⟶ T₀) (β : S₁ ⟶ T₁)
    (w : ψ ≫ β = α ≫ φ) :
    double ψ.τ₁ (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double φ.τ₁ (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) :=
  doubleOriginalArrowMap α.τ₁ β.τ₁ (by
    simpa only [ShortComplex.comp_τ₁] using
      congrArg (fun q : S₀ ⟶ T₁ => q.τ₁) w)

/-- **Actual native component-two double map of an original row-diagram square.**
Local data: $C$ is abelian with independent universes, $S_0,S_1$ are original short complexes,
and $\psi:S_0\to S_1$ is an actual coefficient diagram with component arrows $f_i=\psi.\tau_i$.
Its native double row is $\mathcal B(\psi)=[\operatorname{double}(f_1)\to
\operatorname{double}(f_2)\to\operatorname{double}(f_3)]$; $h_0,h_1$ name original row short
exactness.

Fix $C,\psi,\phi,\alpha,\beta,w$ as above. The actual component-two square gives
$\operatorname{double}(\psi.\tau_2)\to\operatorname{double}(\phi.\tau_2)$.

Source: derived here.
-/
def originalDoubleRowMapTwo (α : S₀ ⟶ T₀) (β : S₁ ⟶ T₁)
    (w : ψ ≫ β = α ≫ φ) :
    double ψ.τ₂ (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double φ.τ₂ (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) :=
  doubleOriginalArrowMap α.τ₂ β.τ₂ (by
    simpa only [ShortComplex.comp_τ₂] using
      congrArg (fun q : S₀ ⟶ T₁ => q.τ₂) w)

/-- **Actual native component-three double map of an original row-diagram square.**
Local data: $C$ is abelian with independent universes, $S_0,S_1$ are original short complexes,
and $\psi:S_0\to S_1$ is an actual coefficient diagram with component arrows $f_i=\psi.\tau_i$.
Its native double row is $\mathcal B(\psi)=[\operatorname{double}(f_1)\to
\operatorname{double}(f_2)\to\operatorname{double}(f_3)]$; $h_0,h_1$ name original row short
exactness.

Fix $C,\psi,\phi,\alpha,\beta,w$ as above. The actual component-three square gives
$\operatorname{double}(\psi.\tau_3)\to\operatorname{double}(\phi.\tau_3)$.

Source: derived here.
-/
def originalDoubleRowMapThree (α : S₀ ⟶ T₀) (β : S₁ ⟶ T₁)
    (w : ψ ≫ β = α ≫ φ) :
    double ψ.τ₃ (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double φ.τ₃ (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) :=
  doubleOriginalArrowMap α.τ₃ β.τ₃ (by
    simpa only [ShortComplex.comp_τ₃] using
      congrArg (fun q : S₀ ⟶ T₁ => q.τ₃) w)

/-- **Actual native morphism of double rows from an original coefficient-diagram square.**
Local data: $C$ is abelian with independent universes, $S_0,S_1$ are original short complexes,
and $\psi:S_0\to S_1$ is an actual coefficient diagram with component arrows $f_i=\psi.\tau_i$.
Its native double row is $\mathcal B(\psi)=[\operatorname{double}(f_1)\to
\operatorname{double}(f_2)\to\operatorname{double}(f_3)]$; $h_0,h_1$ name original row short
exactness.

Fix $C,\psi,\phi,\alpha,\beta,w$ as above.
The three actual component double maps form a native short-complex morphism
$\operatorname{doubleRow}(\psi)\to\operatorname{doubleRow}(\phi)$.
The two native cochain commutations follow from the original row-map commutations,
not assumed complex-valued squares.

Source: derived here.
-/
def originalDoubleRowMap (α : S₀ ⟶ T₀) (β : S₁ ⟶ T₁)
    (w : ψ ≫ β = α ≫ φ) :
    originalDoubleShortComplexOfHom ψ ⟶ originalDoubleShortComplexOfHom φ :=
  ShortComplex.homMk (originalDoubleRowMapOne α β w)
    (originalDoubleRowMapTwo α β w) (originalDoubleRowMapThree α β w)
    (by
      change originalDoubleRowMapOne α β w ≫ doubleOriginalArrowMap T₀.f T₁.f φ.comm₁₂ =
        doubleOriginalArrowMap S₀.f S₁.f ψ.comm₁₂ ≫ originalDoubleRowMapTwo α β w
      rw [originalDoubleRowMapOne, originalDoubleRowMapTwo,
        doubleOriginalArrowMap_comp, doubleOriginalArrowMap_comp, α.comm₁₂, β.comm₁₂])
    (by
      change originalDoubleRowMapTwo α β w ≫ doubleOriginalArrowMap T₀.g T₁.g φ.comm₂₃ =
        doubleOriginalArrowMap S₀.g S₁.g ψ.comm₂₃ ≫ originalDoubleRowMapThree α β w
      rw [originalDoubleRowMapTwo, originalDoubleRowMapThree,
        doubleOriginalArrowMap_comp, doubleOriginalArrowMap_comp, α.comm₂₃, β.comm₂₃])

/-- **Actual native double-row functor on original short-complex arrows.**
Local data: $C$ is abelian with independent universes, $S_0,S_1$ are original short complexes,
and $\psi:S_0\to S_1$ is an actual coefficient diagram with component arrows $f_i=\psi.\tau_i$.
Its native double row is $\mathcal B(\psi)=[\operatorname{double}(f_1)\to
\operatorname{double}(f_2)\to\operatorname{double}(f_3)]$; $h_0,h_1$ name original row short
exactness.

Fix abelian $C$ with independent universes. The native Arrow category of
$\operatorname{ShortComplex}(C)$ records actual original coefficient diagrams.
The object $\psi$ maps to its actual native double row, and a native square
maps to the three constructed double component maps.
Original component identity and composition prove the functor laws.

Source: derived here.
-/
def originalDoubleRowFunctor :
    Arrow (ShortComplex C) ⥤ ShortComplex (CochainComplex C ℤ) where
  obj a := originalDoubleShortComplexOfHom a.hom
  map σ := originalDoubleRowMap σ.left σ.right (Arrow.w σ).symm
  map_id a := by
    apply ShortComplex.hom_ext
    all_goals
      simp only [originalDoubleRowMap, originalDoubleRowMapOne, originalDoubleRowMapTwo,
        originalDoubleRowMapThree, Arrow.id_left, Arrow.id_right, ShortComplex.id_τ₁,
        ShortComplex.id_τ₂, ShortComplex.id_τ₃, doubleOriginalArrowMap_id]
  map_comp σ τ := by
    apply ShortComplex.hom_ext
    all_goals
      simp only [originalDoubleRowMap, originalDoubleRowMapOne, originalDoubleRowMapTwo,
        originalDoubleRowMapThree, Arrow.comp_left, Arrow.comp_right, ShortComplex.comp_τ₁,
        ShortComplex.comp_τ₂, ShortComplex.comp_τ₃, doubleOriginalArrowMap_comp]

end HomologicalComplex
