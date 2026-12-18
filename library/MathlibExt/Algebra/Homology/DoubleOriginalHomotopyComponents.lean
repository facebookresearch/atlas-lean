/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleOriginalHomotopyPerturbation

/-!
# Actual original-arrow components of native double null homotopies

The actual native degree-one-to-zero datum of $H:X_1\to Y_0$ produces
the original component pair $fH,Hg$. The formulas use native double
differentials and term Isos, retaining the original maps. Perturbing
a native cochain map therefore has the literal original component
pair $p_\phi+fH,q_\phi+Hg$.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X₀ X₁ Y₀ Y₁ : C} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁}

/-- **Actual native original double homotopy datum at the sole supported pair.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,f,g,H$ as above and the shape relation $0+1=1$.
The actual datum at $(1,0)$ is $e_1^f;H;(e_0^g)^{-1}$.

Source: derived here.
-/
theorem doubleOriginalHomotopyDatum_one_zero (H : X₁ ⟶ Y₀)
    (h : (ComplexShape.up ℤ).Rel (0 : ℤ) 1) :
    doubleOriginalHomotopyDatum H 1 0 h =
      (doubleXIso₁ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).hom ≫
        H ≫ (doubleXIso₀ g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).inv := by
  simp only [doubleOriginalHomotopyDatum, dif_pos rfl]

/-- **The actual native double homotopy datum is zero away from source degree one.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,f,g,H$ as above and integers $i,j$ with the supplied shape relation $j+1=i$.
If $i\ne1$, the actual native datum is zero.

Source: derived here.
-/
theorem doubleOriginalHomotopyDatum_zero (H : X₁ ⟶ Y₀) (i j : ℤ)
    (h : (ComplexShape.up ℤ).Rel j i) (hi : i ≠ 1) :
    doubleOriginalHomotopyDatum H i j h = 0 := by
  simp only [doubleOriginalHomotopyDatum, dif_neg hi]

/-- **The actual native double null map has original source component $fH$.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix abelian $C$, original $f:X_0\to X_1$, $g:Y_0\to Y_1$ and $H:X_1\to Y_0$.
For $N(h_H)$ the actual native null map, its original source-object reader is $f;H$.

Source: derived here.
-/
theorem doubleOriginalNull_read_zero (H : X₁ ⟶ Y₀) :
    doubleReadZero (Homotopy.nullHomotopicMap' (doubleOriginalHomotopyDatum H)) = f ≫ H := by
  rw [doubleReadZero, Homotopy.nullHomotopicMap'_f
    (show (ComplexShape.up ℤ).Rel (-1 : ℤ) 0 from rfl)
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)]
  simp only [doubleOriginalHomotopyDatum_one_zero,
    doubleOriginalHomotopyDatum_zero _ 0 (-1) _ (by decide),
    double_d f _ (by decide), comp_zero, add_zero, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The actual native double null map has original target component $Hg$.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,f,g,H$ as above. The actual original target-object reader of $N(h_H)$ is $H;g$.

Source: derived here.
-/
theorem doubleOriginalNull_read_one (H : X₁ ⟶ Y₀) :
    doubleReadOne (Homotopy.nullHomotopicMap' (doubleOriginalHomotopyDatum H)) = H ≫ g := by
  rw [doubleReadOne, Homotopy.nullHomotopicMap'_f
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
    (show (ComplexShape.up ℤ).Rel (1 : ℤ) 2 from rfl)]
  simp only [doubleOriginalHomotopyDatum_one_zero,
    doubleOriginalHomotopyDatum_zero _ 2 1 _ (by decide),
    double_d g _ (by decide), zero_comp, zero_add, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]

/-- **Actual native double source reader is additive.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix abelian $C$, original $f,g$ and actual native double maps $\phi,\psi$.
Then $p_{\phi+\psi}=p_\phi+p_\psi$, using native degree-zero map addition and bilinearity.

Source: derived here.
-/
theorem doubleReadZero_add
    (φ ψ : double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) :
    doubleReadZero (φ + ψ) = doubleReadZero φ + doubleReadZero ψ := by
  simp only [doubleReadZero, HomologicalComplex.add_f_apply,
    Preadditive.comp_add, Preadditive.add_comp]

/-- **Actual native double target reader is additive.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,f,g,\phi,\psi$ as above. Then $q_{\phi+\psi}=q_\phi+q_\psi$,
using native degree-one map addition and the actual term-Isos.

Source: derived here.
-/
theorem doubleReadOne_add
    (φ ψ : double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) :
    doubleReadOne (φ + ψ) = doubleReadOne φ + doubleReadOne ψ := by
  simp only [doubleReadOne, HomologicalComplex.add_f_apply,
    Preadditive.comp_add, Preadditive.add_comp]

/-- **Actual original source reader of a native double perturbation.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,f,g,H$ as above and actual $\phi$ between the native doubles.
Then $p_{\phi+N(h_H)}=p_\phi+f;H$ as original-object maps.

Source: derived here.
-/
theorem doubleOriginalPerturbed_read_zero
    (φ : double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) (H : X₁ ⟶ Y₀) :
    doubleReadZero (doubleOriginalPerturbedMap φ H) = doubleReadZero φ + f ≫ H := by
  rw [doubleOriginalPerturbedMap, doubleReadZero_add, doubleOriginalNull_read_zero]

/-- **Actual original target reader of a native double perturbation.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,f,g,H,\phi$ as above. Then $q_{\phi+N(h_H)}=q_\phi+H;g$ as original-object maps.

Source: derived here.
-/
theorem doubleOriginalPerturbed_read_one
    (φ : double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) (H : X₁ ⟶ Y₀) :
    doubleReadOne (doubleOriginalPerturbedMap φ H) = doubleReadOne φ + H ≫ g := by
  rw [doubleOriginalPerturbedMap, doubleReadOne_add, doubleOriginalNull_read_one]

end HomologicalComplex
