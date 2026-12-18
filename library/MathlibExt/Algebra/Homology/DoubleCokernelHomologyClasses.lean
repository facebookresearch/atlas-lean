/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleCokernelHomologyNaturality

/-!
# Actual native two-term homology class projections and original-arrow naturality

The actual first-homology cokernel chart supplies a native class map
from the original target object. Boundaries vanish and the map is epic.
Every actual native cochain map retains the original target-object
reader on these class projections. No chosen expected class lift or
surjectivity of a coefficient component is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {X₀ X₁ Y₀ Y₁ : C} (f : X₀ ⟶ X₁)

/-- **Actual native first-homology class projection for an arbitrary integer double.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix abelian $C$, original $f:X_0\to X_1$ and the actual native double $K$ in degrees $0,1$.
With $\zeta_f:H^1(K)\cong\operatorname{coker}f$ the actual chart, define
$q_f:X_1\to H^1(K)$ by $\pi_f;\zeta_f^{-1}$.

Source: derived here.
-/
def doubleCochainClass :
    X₁ ⟶ (double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).homology 1 :=
  cokernel.π f ≫ (doubleHomologyOneCokernel f).inv

/-- **The actual native double class retains its original quotient projection.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix $C,f,K,\zeta_f,q_f$ as above. Then $q_f;\zeta_f=\pi_f$ on the actual chosen objects.

Source: derived here.
-/
@[reassoc]
theorem doubleCochainClass_projection :
    doubleCochainClass f ≫ (doubleHomologyOneCokernel f).hom = cokernel.π f := by
  simp only [doubleCochainClass, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- **The original differential is a boundary for the actual native double class.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix $C,f,K,\zeta_f,q_f$ as above. Then $f;q_f=0$ by the actual native cokernel projection.

Source: derived here.
-/
@[reassoc]
theorem doubleCochainClass_boundary : f ≫ doubleCochainClass f = 0 := by
  simp only [doubleCochainClass, ← Category.assoc, cokernel.condition, zero_comp]

/-- **The actual native double class projection is epic.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix $C,f,K,\zeta_f,q_f$ as above. The actual map $q_f$ is epic because it is the
native cokernel projection followed by the actual chart inverse.

Source: derived here.
-/
instance doubleCochainClass_epi : Epi (doubleCochainClass f) := by
  dsimp only [doubleCochainClass]
  infer_instance

/-- **Every actual native double cochain map retains original target-object class naturality.**
Local data: $C$ is abelian with independent universes, $f:X_0\to X_1$ and $g:Y_0\to Y_1$
are the named original morphisms. Their actual native integer doubles lie in degrees $0,1$;
$p_\phi,q_\phi$ read a native cochain map through its term Isos, and
$K_\phi,L_\phi$ are the native kernel/cokernel maps earned from its differential square.

Fix $C,f,K$ as above, $g:Y_0\to Y_1$, its actual native double $L$, and
$\phi:K\to L$. Let $q_\phi:X_1\to Y_1$ be the original target-object reader.
Then $q_f;H^1(\phi)=q_\phi;q_g$ follows from actual native cokernel-chart naturality,
not a presumed homology-class square.

Source: derived here.
-/
theorem doubleCochainClass_naturality {g : Y₀ ⟶ Y₁} (φ :
    double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) :
    doubleCochainClass f ≫ homologyMap φ 1 = doubleReadOne φ ≫ doubleCochainClass g := by
  apply (cancel_mono (doubleHomologyOneCokernel g).hom).1
  have h := congrArg (fun q => doubleCochainClass f ≫ q)
    (doubleHomologyOneCokernel_naturality φ)
  calc
    _ = (doubleCochainClass f ≫ (doubleHomologyOneCokernel f).hom) ≫
        doubleReadCokernel φ := by
      simpa only [Category.assoc] using h
    _ = doubleReadOne φ ≫ cokernel.π g := by
      rw [doubleCochainClass_projection, doubleReadCokernel_projection]
    _ = _ := by
      rw [Category.assoc, doubleCochainClass_projection]

end HomologicalComplex
