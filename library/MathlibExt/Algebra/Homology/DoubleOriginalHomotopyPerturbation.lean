/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleKernelCokernelHomotopy
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Tactic.Omega

/-!
# Actual native integer-double perturbations from original morphism homotopies

A morphism $H:X_1\to Y_0$ gives the actual degree-one-to-zero native
homotopy datum between two integer doubles. The native null map changes
the original component pair by $fH,Hg$, while addition to an actual
cochain map gives an actual homotopy. Original kernel/cokernel readers
are unchanged, with no assumed component or quotient square.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X₀ X₁ Y₀ Y₁ : C} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁}

/-- **Actual native integer-double homotopy datum from an original degree-one-to-zero map.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix abelian $C$, original $f:X_0\to X_1$, $g:Y_0\to Y_1$ and $H:X_1\to Y_0$.
The actual native datum $h_H^{i,j}:\operatorname{double}(f)^i\to\operatorname{double}(g)^j$
for $j+1=i$ uses the native term Isos at $(i,j)=(1,0)$ and is zero otherwise.

Source: derived here.
-/
def doubleOriginalHomotopyDatum (H : X₁ ⟶ Y₀) :
    ∀ i j : ℤ, (ComplexShape.up ℤ).Rel j i →
      ((double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).X i ⟶
        (double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).X j) := by
  intro i j hij
  by_cases hi : i = 1
  · subst i
    have hj : j = 0 := by
      change j + 1 = (1 : ℤ) at hij
      omega
    subst j
    exact (doubleXIso₁ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).hom ≫
      H ≫ (doubleXIso₀ g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).inv
  · exact 0

/-- **Actual native perturbation of an original integer-double cochain map.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,f,g,H$ as above and an actual native cochain map $\phi$ between their doubles.
The native map $\phi+N(h_H)$ retains the original source and target complexes.
Its perturbation is an actual native null-homotopic map, not a presumed quotient map.

Source: derived here.
-/
def doubleOriginalPerturbedMap
    (φ : double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl))
    (H : X₁ ⟶ Y₀) :
    double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) :=
  φ + Homotopy.nullHomotopicMap' (doubleOriginalHomotopyDatum H)

/-- **Actual native integer-double perturbation is homotopic to the original map.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,f,g,\phi,H$ as above. Native homotopy addition gives
$\phi+N(h_H)\simeq\phi$ with the actual original cochain endpoints.

Source: derived here.
-/
def doubleOriginalPerturbedHomotopy
    (φ : double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl))
    (H : X₁ ⟶ Y₀) : Homotopy (doubleOriginalPerturbedMap φ H) φ :=
  ((Homotopy.refl φ).add (Homotopy.nullHomotopy' (doubleOriginalHomotopyDatum H))).trans
    (Homotopy.ofEq (add_zero φ))

/-- **Actual native integer-double perturbations retain both original kernel and cokernel maps.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,f,g,\phi,H$ as above. The actual original native reader maps of
$\phi+N(h_H)$ equal those of $\phi$ on both the chosen kernels and cokernels.

Source: derived here.
-/
theorem doubleOriginalPerturbedReaders
    (φ : double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl))
    (H : X₁ ⟶ Y₀) :
    doubleReadKernel (doubleOriginalPerturbedMap φ H) = doubleReadKernel φ ∧
      doubleReadCokernel (doubleOriginalPerturbedMap φ H) = doubleReadCokernel φ :=
  ⟨doubleReadKernel_eq_of_homotopy (doubleOriginalPerturbedHomotopy φ H),
    doubleReadCokernel_eq_of_homotopy (doubleOriginalPerturbedHomotopy φ H)⟩

end HomologicalComplex
