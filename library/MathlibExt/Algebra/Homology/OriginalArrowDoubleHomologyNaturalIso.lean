/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.OriginalArrowDoubleFunctor
public import MathlibExt.CategoryTheory.Limits.Shapes.OriginalArrowKernelCokernelFunctors
public import MathlibExt.Algebra.Homology.DoubleOriginalArrowKernelCokernelReadout

/-!
# Actual natural kernel/cokernel homology Isos on original-arrow doubles

The actual native integer-double functor on original arrows has degree-zero
homology naturally isomorphic to the original native kernel functor and
degree-one homology naturally isomorphic to the original cokernel functor.
The components are the constructed native two-term charts, and naturality
uses the actual original-arrow map readouts. No expected NatIso is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- **Actual degree-zero kernel homology natural Iso on original arrows.**
Local data: $C$ is abelian with independent universes; $a$ is a native original arrow.
The actual integer double $\mathcal D(a)$ has its original terms in degrees $0,1$,
with constructed charts $H^0\mathcal D(a)\cong K(a)$ and $H^1\mathcal D(a)\cong L(a)$.

Fix abelian $C$ with independent universes, the native original-arrow double functor
$\mathcal D:\operatorname{Arrow}(C)\to\operatorname{CochainComplex}_{\mathbb Z}(C)$
and actual kernel functor $K(a)=\operatorname{ker}(a.hom)$.
The constructed native charts give $H^0\circ\mathcal D\cong K$, natural in every
original arrow square through its actual native kernel map.

Source: derived here.
-/
def originalArrowDoubleHomologyZeroNatIso :
    originalArrowDoubleFunctor C ⋙ homologyFunctor C (ComplexShape.up ℤ) 0 ≅
      originalArrowKernelFunctor C :=
  NatIso.ofComponents (fun a => doubleHomologyZeroKernel a.hom) (by
    intro a b σ
    change homologyMap (doubleOriginalArrowMap σ.left σ.right (Arrow.w σ).symm) 0 ≫
        (doubleHomologyZeroKernel b.hom).hom =
      (doubleHomologyZeroKernel a.hom).hom ≫ kernel.map _ _ σ.left σ.right (Arrow.w σ).symm
    have h := doubleHomologyZeroKernel_naturality
      (doubleOriginalArrowMap σ.left σ.right (Arrow.w σ).symm)
    rw [doubleOriginalArrowMap_read_kernel] at h
    exact h)

/-- **Actual degree-one cokernel homology natural Iso on original arrows.**
Local data: $C$ is abelian with independent universes; $a$ is a native original arrow.
The actual integer double $\mathcal D(a)$ has its original terms in degrees $0,1$,
with constructed charts $H^0\mathcal D(a)\cong K(a)$ and $H^1\mathcal D(a)\cong L(a)$.

Fix $C,\mathcal D$ as above and the actual native cokernel functor
$L(a)=\operatorname{coker}(a.hom)$. The constructed charts give
$H^1\circ\mathcal D\cong L$, natural in every original arrow square and
retaining its actual source/target quotient map.

Source: derived here.
-/
def originalArrowDoubleHomologyOneNatIso :
    originalArrowDoubleFunctor C ⋙ homologyFunctor C (ComplexShape.up ℤ) 1 ≅
      originalArrowCokernelFunctor C :=
  NatIso.ofComponents (fun a => doubleHomologyOneCokernel a.hom) (by
    intro a b σ
    change homologyMap (doubleOriginalArrowMap σ.left σ.right (Arrow.w σ).symm) 1 ≫
        (doubleHomologyOneCokernel b.hom).hom =
      (doubleHomologyOneCokernel a.hom).hom ≫ cokernel.map _ _ σ.left σ.right (Arrow.w σ).symm
    have h := doubleHomologyOneCokernel_naturality
      (doubleOriginalArrowMap σ.left σ.right (Arrow.w σ).symm)
    rw [doubleOriginalArrowMap_read_cokernel] at h
    exact h)

/-- **Actual original-arrow degree-zero natural Iso retains its native chart component.**
Local data: $C$ is abelian with independent universes; $a$ is a native original arrow.
The actual integer double $\mathcal D(a)$ has its original terms in degrees $0,1$,
with constructed charts $H^0\mathcal D(a)\cong K(a)$ and $H^1\mathcal D(a)\cong L(a)$.

Fix $C$ as above and a native original arrow $a$.
The actual hom component at $a$ is the constructed native kernel chart
$\zeta^0_{a.hom}:H^0(\mathcal D(a))\to\operatorname{ker}(a.hom)$.

Source: derived here.
-/
theorem originalArrowDoubleHomologyZeroNatIso_hom (a : Arrow C) :
    (originalArrowDoubleHomologyZeroNatIso C).hom.app a =
      (doubleHomologyZeroKernel a.hom).hom := rfl

/-- **Actual original-arrow degree-one natural Iso retains its native chart component.**
Local data: $C$ is abelian with independent universes; $a$ is a native original arrow.
The actual integer double $\mathcal D(a)$ has its original terms in degrees $0,1$,
with constructed charts $H^0\mathcal D(a)\cong K(a)$ and $H^1\mathcal D(a)\cong L(a)$.

Fix $C,a$ as above. The actual hom component at $a$ is the constructed native cokernel chart
$\zeta^1_{a.hom}:H^1(\mathcal D(a))\to\operatorname{coker}(a.hom)$.

Source: derived here.
-/
theorem originalArrowDoubleHomologyOneNatIso_hom (a : Arrow C) :
    (originalArrowDoubleHomologyOneNatIso C).hom.app a =
      (doubleHomologyOneCokernel a.hom).hom := rfl

end HomologicalComplex
