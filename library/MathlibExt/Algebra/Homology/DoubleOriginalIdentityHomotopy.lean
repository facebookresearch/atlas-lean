/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleOriginalHomotopyPerturbation
public import MathlibExt.Algebra.Homology.DoubleKernelCokernelQuasiIsoCriterion

/-!
# Actual native identity perturbation equivalences of integer doubles

Perturbing the native identity map of an original integer double by
the null map of $H:X_1\to X_0$ gives an actual native homotopy equivalence.
Its inverse is the original identity and both returns use the same
constructed homotopy. The original kernel/cokernel maps are identities,
without assuming the displayed cochain components are invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v uD vD

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X₀ X₁ : C} (f : X₀ ⟶ X₁)

/-- **Actual native identity-perturbation equivalence of an original integer double.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix abelian $C$, original $f:X_0\to X_1$ and $H:X_1\to X_0$.
For the actual native double $K$, the perturbation $1_K+N(h_H)$ is the forward map
of a constructed native homotopy equivalence $K\simeq K$ with inverse $1_K$.

Source: derived here.
-/
def doubleOriginalIdentityHomotopyEquiv (H : X₁ ⟶ X₀) :
    HomotopyEquiv
      (double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl))
      (double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) where
  hom := doubleOriginalPerturbedMap (𝟙 _) H
  inv := 𝟙 _
  homotopyHomInvId := (Homotopy.ofEq (Category.comp_id _)).trans
    (doubleOriginalPerturbedHomotopy (𝟙 _) H)
  homotopyInvHomId := (Homotopy.ofEq (Category.id_comp _)).trans
    (doubleOriginalPerturbedHomotopy (𝟙 _) H)

/-- **The actual native identity perturbation is a quasi-isomorphism.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,f,H,K$ as above. The actual cochain map $1_K+N(h_H)$ is a native
quasi-isomorphism by its constructed homotopy equivalence.

Source: derived here.
-/
theorem doubleOriginalIdentity_quasiIso (H : X₁ ⟶ X₀) :
    QuasiIso (doubleOriginalPerturbedMap
      (𝟙 (double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl))) H) := by
  let e := doubleOriginalIdentityHomotopyEquiv f H
  change QuasiIso e.hom
  infer_instance

/-- **Every additive coefficient functor preserves the actual native identity-perturbation
equivalence.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.
The actual original homotopy map is $H:X_1\to Y_0$ (or $X_0$ for an identity return).

Fix $C,f,H,K$ as above, preadditive $D$ with independent universes and additive $F:C\to D$.
The native mapped identity perturbation is the forward map of an actual mapped homotopy equivalence;
preservation of kernels, cokernels, products or homology is not assumed.

Source: derived here.
-/
def doubleOriginalIdentityMappedHomotopyEquiv {D : Type uD} [Category.{vD} D]
    [Preadditive D]
    (F : C ⥤ D) [F.Additive] (H : X₁ ⟶ X₀) :
    HomotopyEquiv
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)))
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl))) :=
  F.mapHomotopyEquiv (doubleOriginalIdentityHomotopyEquiv f H)

end HomologicalComplex
