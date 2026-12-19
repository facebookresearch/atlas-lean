/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowSplitKernelComparison
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Actual kernel and image maps of structurally split coefficient readouts

A native split coefficient-arrow square compares the actual readout kernels and
determines additive maps between their actual ranges. The range maps use the
original natural source section and target homology retraction. Their inverse
equations hold on actual readout images, without claiming an isomorphism of the
larger Hom groups or manufacturing lifts of arbitrary mapped classes.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ Φ' Ψ' : C ⥤ D) [Φ.Additive] [Ψ.Additive] [Φ'.Additive] [Ψ'.Additive]
  (τ : Φ ⟶ Ψ) (κ : Φ' ⟶ Ψ')
  (s : Arrow.mk τ ⟶ Arrow.mk κ) (u : Φ' ⟶ Φ) (v : Ψ' ⟶ Ψ)
  (hu : u ≫ s.left = 𝟙 Φ') (hv : s.right ≫ v = 𝟙 Ψ)
  (P : C) (K : CochainComplex C ℤ) (n : ℤ)

include hu hv

/-- **The actual structurally compared readouts have equal original kernels.**
Fix abelian $C,D$ with independent worlds, four additive coefficient functors,
native $s:\tau\to\kappa$, actual natural $u,v$ with $u;s_L=\mathrm{id}$ and
$s_R;v=\mathrm{id}$, arbitrary original $P$, integer complex $K$ and
$n\in\mathbb Z$. Then $\ker r_{\tau,P,K,n}=\ker r_{\kappa,P,K,n}$ as
native additive subgroups of the same original cohomology quotient.
The actual split-kernel criterion proves equality, without exactness or projectivity.

Source: derived here. -/
lemma coefficientArrowReadout_ker_eq :
    (coefficientHomologyReadout Φ Ψ τ P K n).ker =
      (coefficientHomologyReadout Φ' Ψ' κ P K n).ker := by
  ext x
  exact coefficientHomologyReadout_split_arrow_zero_iff Φ Ψ Φ' Ψ' τ κ
    s u v hu hv P K n x

/-- **The actual forward image formula reads every original class in the compared arrow.**
For abelian $C,D$ with independent worlds, four additive functors, actual native
$s:\tau\to\kappa$, natural $u,v$ with $u;s_L=\mathrm{id}$ and
$s_R;v=\mathrm{id}$, arbitrary $P$, integer complex $K$, $n\in\mathbb Z$
and original class $x$,
$(u_P;r_\tau(x));H^n(s_R(K))=r_\kappa(x)$.
The original native square and source inverse equation determine the actual image;
no lift of an arbitrary codomain morphism is presumed.

Source: derived here. -/
lemma coefficientArrowReadout_forward_original
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    (u.app P ≫ coefficientHomologyReadout Φ Ψ τ P K n x) ≫
        HomologicalComplex.homologyMap ((s.right.mapHomologicalComplex (.up ℤ)).app K) n =
      coefficientHomologyReadout Φ' Ψ' κ P K n x := by
  have hP : u.app P ≫ s.left.app P = 𝟙 (Φ'.obj P) :=
    congrArg (fun θ : Φ' ⟶ Φ' => θ.app P) hu
  rw [Category.assoc, coefficientHomologyReadout_arrow_morphism,
    ← Category.assoc, hP, Category.id_comp]

/-- **The actual backward image formula recovers every original class readout.**
Fix abelian $C,D$ with independent worlds, four additive functors, native
$s:\tau\to\kappa$, natural $u,v$ with $u;s_L=\mathrm{id}$ and
$s_R;v=\mathrm{id}$, arbitrary $P$, integer complex $K$, $n\in\mathbb Z$
and original class $x$.
Then $(s_L(P);r_\kappa(x));H^n(v_K)=r_\tau(x)$.
Mapping the actual natural inverse equation earns the homology retraction;
no exactness or mapped-projectivity assumption is used.

Source: derived here. -/
lemma coefficientArrowReadout_backward_original
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    (s.left.app P ≫ coefficientHomologyReadout Φ' Ψ' κ P K n x) ≫
        HomologicalComplex.homologyMap ((v.mapHomologicalComplex (.up ℤ)).app K) n =
      coefficientHomologyReadout Φ Ψ τ P K n x := by
  have hK : (s.right.mapHomologicalComplex (.up ℤ)).app K ≫
      (v.mapHomologicalComplex (.up ℤ)).app K =
      𝟙 ((Ψ.mapHomologicalComplex (.up ℤ)).obj K) := by
    have h := congrArg (fun θ : Ψ ⟶ Ψ => (θ.mapHomologicalComplex (.up ℤ)).app K) hv
    simpa only [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app,
      NatTrans.mapHomologicalComplex_id, NatTrans.id_app] using h
  rw [← coefficientHomologyReadout_arrow_morphism Φ Ψ Φ' Ψ' τ κ s P K n x,
    Category.assoc, ← HomologicalComplex.homologyMap_comp, hK,
    HomologicalComplex.homologyMap_id, Category.comp_id]

/-- **The native split source section maps the actual readout range into the compared range.**
For abelian $C,D$ with independent worlds, four additive functors, native
$s:\tau\to\kappa$ and actual split data $u,v$, arbitrary $P$, integer complex $K$
and $n\in\mathbb Z$, the native additive range map sends
$z\in\operatorname{range}(r_\tau)$ to $u_P;z;H^n(s_R(K))$.
Its membership in $\operatorname{range}(r_\kappa)$ is earned from an actual
original class representing $z$, not assumed for arbitrary mapped morphisms.

Source: derived here. -/
def coefficientArrowReadout_forward_range :
    (coefficientHomologyReadout Φ Ψ τ P K n).range →+
      (coefficientHomologyReadout Φ' Ψ' κ P K n).range where
  toFun z := ⟨(u.app P ≫ z.val) ≫
      HomologicalComplex.homologyMap ((s.right.mapHomologicalComplex (.up ℤ)).app K) n, by
    obtain ⟨x, hx⟩ := z.property
    refine ⟨x, ?_⟩
    rw [← hx, coefficientArrowReadout_forward_original Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n]⟩
  map_zero' := by
    apply Subtype.ext
    change (u.app P ≫ 0) ≫ _ = 0
    rw [comp_zero, zero_comp]
  map_add' z z' := by
    apply Subtype.ext
    change (u.app P ≫ (z.val + z'.val)) ≫ _ = _
    rw [comp_add, add_comp]

/-- **The native target homology retraction maps the actual compared range back.**
Fix abelian $C,D$ with independent worlds, four additive functors, native
$s:\tau\to\kappa$ with actual split data, arbitrary $P$, integer complex $K$
and $n\in\mathbb Z$. The backward additive range map sends
$z\in\operatorname{range}(r_\kappa)$ to $s_L(P);z;H^n(v_K)$.
Its original-range membership follows from the actual backward readout equation,
without a comparison isomorphism of the larger Hom groups.

Source: derived here. -/
def coefficientArrowReadout_backward_range :
    (coefficientHomologyReadout Φ' Ψ' κ P K n).range →+
      (coefficientHomologyReadout Φ Ψ τ P K n).range where
  toFun z := ⟨(s.left.app P ≫ z.val) ≫
      HomologicalComplex.homologyMap ((v.mapHomologicalComplex (.up ℤ)).app K) n, by
    obtain ⟨x, hx⟩ := z.property
    refine ⟨x, ?_⟩
    rw [← hx, coefficientArrowReadout_backward_original Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n]⟩
  map_zero' := by
    apply Subtype.ext
    change (s.left.app P ≫ 0) ≫ _ = 0
    rw [comp_zero, zero_comp]
  map_add' z z' := by
    apply Subtype.ext
    change (s.left.app P ≫ (z.val + z'.val)) ≫ _ = _
    rw [comp_add, add_comp]

/-- **The actual forward range map sends each native original generator to the same class image.**
For abelian $C,D$ with independent worlds, four additive functors, native split
$s:\tau\to\kappa$, arbitrary $P$, integer complex $K$, $n\in\mathbb Z$ and
original class $x$, the forward map sends $r_\tau^{\mathrm{range}}(x)$ to
$r_\kappa^{\mathrm{range}}(x)$. The formula is the original split readout equation
on the actual native range-restricted maps.

Source: derived here. -/
lemma coefficientArrowReadout_forward_range_original
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientArrowReadout_forward_range Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n
        ((coefficientHomologyReadout Φ Ψ τ P K n).rangeRestrict x) =
      (coefficientHomologyReadout Φ' Ψ' κ P K n).rangeRestrict x := by
  apply Subtype.ext
  exact coefficientArrowReadout_forward_original Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n x

/-- **The actual backward range map recovers the native original class image.**
Fix abelian $C,D$ with independent worlds, four additive functors, native split
$s:\tau\to\kappa$, arbitrary $P$, integer complex $K$, $n\in\mathbb Z$ and
original class $x$. The backward map sends $r_\kappa^{\mathrm{range}}(x)$ to
$r_\tau^{\mathrm{range}}(x)$, by the actual target homology inverse equation.

Source: derived here. -/
lemma coefficientArrowReadout_backward_range_original
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientArrowReadout_backward_range Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n
        ((coefficientHomologyReadout Φ' Ψ' κ P K n).rangeRestrict x) =
      (coefficientHomologyReadout Φ Ψ τ P K n).rangeRestrict x := by
  apply Subtype.ext
  exact coefficientArrowReadout_backward_original Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n x

/-- **The backward actual range map recovers every element of the original readout image.**
Fix abelian $C,D$ with independent worlds, four additive functors, native split
$s:\tau\to\kappa$, arbitrary $P$, integer complex $K$ and $n\in\mathbb Z$.
The backward range map composed with the forward range map is the identity on
$\operatorname{range}(r_\tau)$. An actual original class representing each range
element proves the equation; no inverse on the larger Hom group is asserted.

Source: derived here. -/
lemma coefficientArrowReadout_range_left_inverse :
    Function.LeftInverse
      (coefficientArrowReadout_backward_range Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n)
      (coefficientArrowReadout_forward_range Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n) := by
  intro z
  obtain ⟨x, hx⟩ := z.property
  have hz : z = (coefficientHomologyReadout Φ Ψ τ P K n).rangeRestrict x := by
    apply Subtype.ext
    exact hx.symm
  rw [hz, coefficientArrowReadout_forward_range_original,
    coefficientArrowReadout_backward_range_original]

/-- **The forward actual range map recovers every element of the compared readout image.**
For abelian $C,D$ with independent worlds, four additive functors, native split
$s:\tau\to\kappa$, arbitrary $P$, integer complex $K$ and $n\in\mathbb Z$,
the forward map composed with the backward map is the identity on
$\operatorname{range}(r_\kappa)$. The native range witness and the actual split
readout equations prove this without a full-functor or mapped-projectivity hypothesis.

Source: derived here. -/
lemma coefficientArrowReadout_range_right_inverse :
    Function.RightInverse
      (coefficientArrowReadout_backward_range Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n)
      (coefficientArrowReadout_forward_range Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n) := by
  intro z
  obtain ⟨x, hx⟩ := z.property
  have hz : z = (coefficientHomologyReadout Φ' Ψ' κ P K n).rangeRestrict x := by
    apply Subtype.ext
    exact hx.symm
  rw [hz, coefficientArrowReadout_backward_range_original,
    coefficientArrowReadout_forward_range_original]

/-- **The actual structurally induced readout-range map is bijective.**
Fix abelian $C,D$ with independent worlds, four additive functors, native split
$s:\tau\to\kappa$, arbitrary $P$, integer complex $K$ and $n\in\mathbb Z$.
The explicit forward additive map between native readout ranges is bijective by
the preceding actual left and right inverse equations. This is a statement on the
specified image map, without defining a second group comparison factory.

Source: derived here. -/
lemma coefficientArrowReadout_forward_range_bijective :
    Function.Bijective
      (coefficientArrowReadout_forward_range Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n) :=
  ⟨(coefficientArrowReadout_range_left_inverse Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n).injective,
    (coefficientArrowReadout_range_right_inverse Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n).surjective⟩

end CochainComplex.HomComplex
