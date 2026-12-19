/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowMorphismReadout
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientReadoutModelMaps
public import Mathlib.CategoryTheory.CommSq

/-!
# Structural split coefficient squares compare actual readout kernels

An actual natural section of the source component and natural retraction of the
target component of a coefficient-arrow morphism compare its two readout kernels.
Their homology cancellation is earned by mapping the supplied inverse equations,
not by assuming that termwise monomorphisms remain monic on homology. A genuine
native coefficient-arrow isomorphism supplies these data. Exact faithful target
reflection and original native model maps can then be transported through the
structural square, without fullness or mapped-projectivity assumptions.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe uC vC uD vD

namespace CategoryTheory.CommSq

variable {D : Type uD} [Category.{vD} D] [HasZeroMorphisms D]

/-- **An actual section and retraction compare zero in a native commuting square.**
Fix $D:\mathrm{Type}\,u_D$ with Hom world $v_D$ and zero morphisms,
$f:X\to Y$, $g:X'\to Y'$, $\alpha:X\to X'$, $\beta:Y\to Y'$ and native
square $f;\beta=\alpha;g$. Actual $u:X'\to X$ and $v:Y'\to Y$ with
$u;\alpha=\mathrm{id}_{X'}$ and $\beta;v=\mathrm{id}_Y$ give $f=0\iff g=0$.
The two supplied inverse equations earn cancellation without mono/epi outcomes.

Source: derived here. -/
lemma eq_zero_iff_of_section_retraction {X X' Y Y' : D}
    {f : X ⟶ Y} {g : X' ⟶ Y'} {α : X ⟶ X'} {β : Y ⟶ Y'}
    (sq : CommSq f α β g)
    (u : X' ⟶ X) (v : Y' ⟶ Y)
    (hu : u ≫ α = 𝟙 X') (hv : β ≫ v = 𝟙 Y) : f = 0 ↔ g = 0 := by
  constructor
  · intro hf
    have hg : α ≫ g = 0 := by rw [← sq.w, hf, zero_comp]
    have hh := congrArg (fun q : X ⟶ Y' => u ≫ q) hg
    rw [← Category.assoc, hu, Category.id_comp, comp_zero] at hh
    exact hh
  · intro hg
    have hf : f ≫ β = 0 := by rw [sq.w, hg, comp_zero]
    have hh := congrArg (fun q : X ⟶ Y' => q ≫ v) hf
    rw [Category.assoc, hv, Category.comp_id, zero_comp] at hh
    exact hh

end CategoryTheory.CommSq

namespace CochainComplex.HomComplex

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ Φ' Ψ' : C ⥤ D) [Φ.Additive] [Ψ.Additive] [Φ'.Additive] [Ψ'.Additive]
  (τ : Φ ⟶ Ψ) (κ : Φ' ⟶ Ψ')

/-- **Actual split coefficient components give equivalence of the two readout kernels.**
Fix abelian $C,D$ with independent worlds, four additive coefficient functors,
native arrows $\tau:\Phi\to\Psi$, $\kappa:\Phi'\to\Psi'$ and actual
$s:\tau\to\kappa$ with components $\alpha,\beta$. Supply natural maps
$u:\Phi'\to\Phi$, $v:\Psi'\to\Psi$ with $u;\alpha=\mathrm{id}_{\Phi'}$ and
$\beta;v=\mathrm{id}_{\Psi}$. For arbitrary $P$, integer complex $K$,
$n\in\mathbb Z$ and original class $x$,
$r_{\tau,P,K,n}(x)=0\iff r_{\kappa,P,K,n}(x)=0$.
The supplied natural inverse equations earn the source and homology cancellations;
no exactness, fullness or projectivity is assumed.

Source: derived here. -/
lemma coefficientHomologyReadout_split_arrow_zero_iff
    (s : Arrow.mk τ ⟶ Arrow.mk κ) (u : Φ' ⟶ Φ) (v : Ψ' ⟶ Ψ)
    (hu : u ≫ s.left = 𝟙 Φ') (hv : s.right ≫ v = 𝟙 Ψ)
    (P : C) (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x = 0 ↔
      coefficientHomologyReadout Φ' Ψ' κ P K n x = 0 := by
  have huP : u.app P ≫ s.left.app P = 𝟙 (Φ'.obj P) :=
    congrArg (fun θ : Φ' ⟶ Φ' => θ.app P) hu
  have hvK : (s.right.mapHomologicalComplex (.up ℤ)).app K ≫
      (v.mapHomologicalComplex (.up ℤ)).app K =
      𝟙 ((Ψ.mapHomologicalComplex (.up ℤ)).obj K) := by
    have h := congrArg (fun θ : Ψ ⟶ Ψ => (θ.mapHomologicalComplex (.up ℤ)).app K) hv
    simpa only [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app,
      NatTrans.mapHomologicalComplex_id, NatTrans.id_app] using h
  have hvH : HomologicalComplex.homologyMap
      ((s.right.mapHomologicalComplex (.up ℤ)).app K) n ≫
      HomologicalComplex.homologyMap ((v.mapHomologicalComplex (.up ℤ)).app K) n =
      𝟙 (((Ψ.mapHomologicalComplex (.up ℤ)).obj K).homology n) := by
    rw [← HomologicalComplex.homologyMap_comp, hvK, HomologicalComplex.homologyMap_id]
  exact CommSq.eq_zero_iff_of_section_retraction
    (CommSq.mk (coefficientHomologyReadout_arrow_morphism Φ Ψ Φ' Ψ' τ κ s P K n x))
    (u.app P) _ huP hvH

/-- **A genuine native isomorphism of coefficient arrows retains the actual readout kernel.**
For abelian $C,D$ with independent worlds, four additive coefficient functors,
native $\tau,\kappa$ and actual $e:\operatorname{Arrow.mk}\tau\cong
\operatorname{Arrow.mk}\kappa$, fix arbitrary $P$, integer complex $K$,
$n\in\mathbb Z$ and original class $x$. Then $r_\tau(x)=0\iff r_\kappa(x)=0$.
The native inverse components of $e$ supply the section and retraction, so the
statement does not assume a desired isomorphism of cohomology or homology outputs.

Source: derived here. -/
lemma coefficientHomologyReadout_arrowIso_zero_iff
    (e : Arrow.mk τ ≅ Arrow.mk κ) (P : C) (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x = 0 ↔
      coefficientHomologyReadout Φ' Ψ' κ P K n x = 0 :=
  coefficientHomologyReadout_split_arrow_zero_iff Φ Ψ Φ' Ψ' τ κ
    e.hom e.inv.left e.inv.right (Arrow.inv_hom_id_left e) (Arrow.hom_inv_id_right e)
    P K n x

/-- **Original class reflection can be transported through the actual split coefficient square.**
Fix abelian $C,D$ with independent worlds, four additive coefficient functors,
native $s:\tau\to\kappa$ with actual natural section $u$ of its source component
and retraction $v$ of its target component. Suppose $\Psi'$ is exact and faithful,
$P$ is original projective and $\kappa_P$ is epic. For integer complex $K$,
$n\in\mathbb Z$ and original $x$, $r_\tau(x)=0\iff x=0$.
Only the compared target $\Psi'$ has the exact faithful hypotheses; the split
coefficient maps transport the earned original class reflection.

Source: derived here. -/
lemma coefficientHomologyReadout_reflects_zero_of_split_arrow
    [PreservesFiniteLimits Ψ'] [PreservesFiniteColimits Ψ'] [Ψ'.Faithful]
    (s : Arrow.mk τ ⟶ Arrow.mk κ) (u : Φ' ⟶ Φ) (v : Ψ' ⟶ Ψ)
    (hu : u ≫ s.left = 𝟙 Φ') (hv : s.right ≫ v = 𝟙 Ψ)
    (P : C) [Projective P] [Epi (κ.app P)] (K : CochainComplex C ℤ) (n : ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x = 0 ↔ x = 0 := by
  rw [coefficientHomologyReadout_split_arrow_zero_iff Φ Ψ Φ' Ψ' τ κ s u v hu hv P K n,
    coefficientHomologyReadout_reflects_zero Φ' Ψ' κ P K n]

/-- **Actual native model reflection is transported through the split coefficient square.**
For abelian $C,D$ with independent worlds, four additive coefficient functors,
native $s:\tau\to\kappa$ and actual section/retraction data, suppose $\Psi'$ is
exact and faithful, $P$ is original projective and $\kappa_P$ is epic.
For integer complexes $K,L$, native $q:K\to L$ quasi-isomorphic at $n$ and
original class $x$, one has $r_{\tau,P,L,n}(q_*x)=0\iff x=0$.
The original quasi-isomorphism and native coefficient inverses earn this comparison,
without a mapped-source projectivity or expected model-lift premise.

Source: derived here. -/
lemma coefficientHomologyReadout_model_reflects_zero_of_split_arrow
    [PreservesFiniteLimits Ψ'] [PreservesFiniteColimits Ψ'] [Ψ'.Faithful]
    (s : Arrow.mk τ ⟶ Arrow.mk κ) (u : Φ' ⟶ Φ) (v : Ψ' ⟶ Ψ)
    (hu : u ≫ s.left = 𝟙 Φ') (hv : s.right ≫ v = 𝟙 Ψ)
    (P : C) [Projective P] [Epi (κ.app P)] {K L : CochainComplex C ℤ}
    (q : K ⟶ L) (n : ℤ) [_root_.QuasiIsoAt q n]
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P L n (CohomologyClass.postcompAddHom q x) = 0 ↔
      x = 0 := by
  rw [coefficientHomologyReadout_split_arrow_zero_iff Φ Ψ Φ' Ψ' τ κ s u v hu hv P L n,
    coefficientHomologyReadout_model_reflects_zero Φ' Ψ' κ P q n]

end CochainComplex.HomComplex
