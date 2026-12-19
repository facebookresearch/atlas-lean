/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.PreservedCoefficientHomologyKernelImage
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowPolynomialMorphism

/-!
# Actual native coefficient polynomial kernels and images under local preservation

The earned native homology chart intertwines the actual coefficient homology
operator and its original component on the selected homology object. Native
powers and signed integer sums retain this actual square. The corresponding
native polynomial kernel and image maps inherit isomorphisms, without a
globally exact or linear coefficient functor or another comparison factory.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CategoryTheory.ShortComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  {S : ShortComplex C} (h : S.LeftHomologyData)
  (Φ : C ⥤ D) [Φ.PreservesZeroMorphisms] [h.IsPreservedBy Φ] (τ : Φ ⟶ Φ)
  (A : Finset ℕ) (c : ℕ → ℤ)

private lemma preservedCoefficient_operator_power (i : ℕ) :
    ((End.of (homologyMap (S.mapNatTrans τ))) ^ i).asHom ≫ (h.map Φ).homologyIso.hom =
      (h.map Φ).homologyIso.hom ≫ ((End.of (τ.app h.H)) ^ i).asHom :=
  CochainComplex.HomComplex.actual_end_power_intertwining _ _ _
    (preservedCoefficientHomology_comm h Φ Φ τ) i

/-- **The actual local native homology chart intertwines every finite signed coefficient polynomial.**
Fix abelian $C,D$ with four independent worlds, original $S$, selected native
left homology data $h$, zero-preserving $\Phi$ preserving its actual outgoing
kernel and boundary cokernel, actual $\tau:\Phi\to\Phi$, finite
$A\subset\mathbb N$ and integer weights $c$. With native chart $e$,
$p(H(S\tau));e=e;p(\tau_H)$.
The earned coefficient square, native powers and integer sums prove this actual
polynomial law, without additivity/global exactness of $\Phi$ or a linear-functor premise.

Source: derived here. -/
lemma preservedCoefficient_polynomial_comm :
    (∑ i ∈ A, c i • ((End.of (homologyMap (S.mapNatTrans τ))) ^ i).asHom) ≫
        (h.map Φ).homologyIso.hom =
      (h.map Φ).homologyIso.hom ≫
        (∑ i ∈ A, c i • ((End.of (τ.app h.H)) ^ i).asHom) := by
  rw [sum_comp, comp_sum]
  apply Finset.sum_congr rfl
  intro i hi
  rw [zsmul_comp, comp_zsmul]
  exact congrArg (fun f => c i • f) (preservedCoefficient_operator_power h Φ τ i)

/-- **The actual local native homology polynomial vanishes exactly with its original component polynomial.**
For abelian $C,D$ with independent worlds, original $S$ and selected native $h$,
zero-preserving locally preserving $\Phi$, actual $\tau$, finite $A$ and
integer weights $c$, one has $p(H(S\tau))=0\iff p(\tau_H)=0$.
The earned native chart cancels the actual polynomial square, with no supplied
polynomial outcome, global exactness or projectivity assumption.

Source: derived here. -/
lemma preservedCoefficient_polynomial_zero_iff :
    (∑ i ∈ A, c i • ((End.of (homologyMap (S.mapNatTrans τ))) ^ i).asHom) = 0 ↔
      (∑ i ∈ A, c i • ((End.of (τ.app h.H)) ^ i).asHom) = 0 := by
  constructor
  · intro hz
    apply (cancel_epi (h.map Φ).homologyIso.hom).1
    rw [← preservedCoefficient_polynomial_comm, hz, zero_comp, comp_zero]
  · intro hz
    apply (cancel_mono (h.map Φ).homologyIso.hom).1
    rw [preservedCoefficient_polynomial_comm, hz, comp_zero, zero_comp]

/-- **The actual native kernel map identifies the local coefficient polynomial kernels.**
Fix abelian $C,D$ with independent worlds, original $S$, selected native left
data $h$, zero-preserving locally preserving $\Phi$, actual $\tau$, finite $A$
and integer weights $c$. The native kernel map from $\ker p(H(S\tau))$
to $\ker p(\tau_H)$ induced by the earned chart is an isomorphism.
The native commuting-square kernel-map instance applies to the proved polynomial
square; no parallel kernel or homology-comparison factory is defined.

Source: derived here. -/
lemma preservedCoefficient_polynomial_kernel_map_isIso :
    IsIso (kernel.map
      (∑ i ∈ A, c i • ((End.of (homologyMap (S.mapNatTrans τ))) ^ i).asHom)
      (∑ i ∈ A, c i • ((End.of (τ.app h.H)) ^ i).asHom)
      (h.map Φ).homologyIso.hom (h.map Φ).homologyIso.hom
      (preservedCoefficient_polynomial_comm h Φ τ A c)) := by
  infer_instance

/-- **The actual native image map identifies the local coefficient polynomial images.**
For abelian $C,D$ with independent worlds, original $S$ and selected native $h$,
zero-preserving locally preserving $\Phi$, actual $\tau$, finite $A$ and
integer weights $c$, the native image map from $\operatorname{im}p(H(S\tau))$
to $\operatorname{im}p(\tau_H)$ induced by the earned chart is an isomorphism.
The existing native image functor maps the actual arrow isomorphism of that
polynomial square, without a new image or polynomial comparison factory.

Source: derived here. -/
lemma preservedCoefficient_polynomial_image_map_isIso :
    IsIso (image.map (Arrow.homMk (h.map Φ).homologyIso.hom (h.map Φ).homologyIso.hom
      (preservedCoefficient_polynomial_comm h Φ τ A c).symm)) := by
  let e := Arrow.isoMk'
    (∑ i ∈ A, c i • ((End.of (homologyMap (S.mapNatTrans τ))) ^ i).asHom)
    (∑ i ∈ A, c i • ((End.of (τ.app h.H)) ^ i).asHom)
    (h.map Φ).homologyIso (h.map Φ).homologyIso
    (preservedCoefficient_polynomial_comm h Φ τ A c).symm
  change IsIso ((Limits.im D).map e.hom)
  infer_instance

end CategoryTheory.ShortComplex
