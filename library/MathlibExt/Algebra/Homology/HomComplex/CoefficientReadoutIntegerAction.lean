/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientHomologyReadout
public import Mathlib.Algebra.Homology.Additive

/-!
# Additive coefficient actions on the original homology readout

The coefficient readout is additive in the actual natural transformation as well
as the original class. Integer actions therefore give a two-sided scalar rectangle.
These equations use native homology maps and componentwise coefficient morphisms,
with no linear-functor assumption beyond additivity. They describe actual kernels
of noninvertible coefficients and retain their integer signs.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive]
  (P : C) (K : CochainComplex C ℤ) (n : ℤ)

/-- **Adding coefficient transformations adds the actual homology readouts.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi:C\to D$, arbitrary
$P$, integer complex $K$, $n\in\mathbb Z$, original class $x$ and
$\tau,\tau':\Phi\to\Psi$. Then $r_{\tau+\tau'}(x)=r_\tau(x)+r_{\tau'}(x)$.
Native mapped-complex components and ordinary homology maps determine the sum;
neither exactness nor projectivity is required.

Source: derived here. -/
lemma coefficientHomologyReadout_add_coefficient (τ τ' : Φ ⟶ Ψ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ (τ + τ') P K n x =
      coefficientHomologyReadout Φ Ψ τ P K n x +
        coefficientHomologyReadout Φ Ψ τ' P K n x := by
  have h : ((τ + τ').mapHomologicalComplex (.up ℤ)).app K =
      (τ.mapHomologicalComplex (.up ℤ)).app K +
        (τ'.mapHomologicalComplex (.up ℤ)).app K := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  change _ ≫ HomologicalComplex.homologyMap
      (((τ + τ').mapHomologicalComplex (.up ℤ)).app K) n = _
  rw [h, HomologicalComplex.homologyMap_add, comp_add]

/-- **Integer coefficient multiplication retains the original scalar sign.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, arbitrary $P$,
integer complex $K$, $n\in\mathbb Z$, $k\in\mathbb Z$, natural
$\tau:\Phi\to\Psi$ and original class $x$, one has
$r_{k\tau}(x)=k\,r_\tau(x)$. The component of $k\tau$ on the actual mapped
complex is $k$ times the native component of $\tau$, and homology is additive.

Source: derived here. -/
lemma coefficientHomologyReadout_integer_coefficient (k : ℤ) (τ : Φ ⟶ Ψ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ (k • τ) P K n x =
      k • coefficientHomologyReadout Φ Ψ τ P K n x := by
  have h : ((k • τ).mapHomologicalComplex (.up ℤ)).app K =
      k • (τ.mapHomologicalComplex (.up ℤ)).app K := by
    apply HomologicalComplex.hom_ext
    intro i
    rfl
  have hh : HomologicalComplex.homologyMap
      (((k • τ).mapHomologicalComplex (.up ℤ)).app K) n =
      k • HomologicalComplex.homologyMap ((τ.mapHomologicalComplex (.up ℤ)).app K) n := by
    rw [h]
    change (HomologicalComplex.homologyFunctor D (.up ℤ) n).map
      (k • (τ.mapHomologicalComplex (.up ℤ)).app K) =
        k • (HomologicalComplex.homologyFunctor D (.up ℤ) n).map
          ((τ.mapHomologicalComplex (.up ℤ)).app K)
    simp only [Functor.map_zsmul]
  change _ ≫ HomologicalComplex.homologyMap
      (((k • τ).mapHomologicalComplex (.up ℤ)).app K) n = k • (_ ≫ _)
  rw [hh, comp_zsmul]

/-- **Two integer inputs give the actual coefficient-class scalar rectangle.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, arbitrary $P$,
integer complex $K$, $n,k,l\in\mathbb Z$, natural $\tau:\Phi\to\Psi$ and
original class $x$. The actual bilinear readout satisfies
$r_{k\tau}(l x)=(kl)r_\tau(x)$. The two integers may be negative; no additional
ring-linearity assumption is introduced.

Source: derived here. -/
lemma coefficientHomologyReadout_integer_rectangle (k l : ℤ) (τ : Φ ⟶ Ψ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ (k • τ) P K n (l • x) =
      (k * l) • coefficientHomologyReadout Φ Ψ τ P K n x := by
  rw [coefficientHomologyReadout_integer_coefficient, map_zsmul, smul_smul]

/-- **An integer annihilator is the actual kernel condition of the scalar rectangle.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, arbitrary $P$,
integer complex $K$, $n,k,l\in\mathbb Z$, natural $\tau:\Phi\to\Psi$ and
class $x$, the native readout $r_{k\tau}(lx)$ is zero if and only if
$(kl)r_\tau(x)=0$. This describes the actual coefficient kernel, including
zero-divisor examples, without assuming invertibility of the coefficient.

Source: derived here. -/
lemma coefficientHomologyReadout_integer_kernel_iff (k l : ℤ) (τ : Φ ⟶ Ψ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ (k • τ) P K n (l • x) = 0 ↔
      (k * l) • coefficientHomologyReadout Φ Ψ τ P K n x = 0 := by
  rw [coefficientHomologyReadout_integer_rectangle]

end CochainComplex.HomComplex
