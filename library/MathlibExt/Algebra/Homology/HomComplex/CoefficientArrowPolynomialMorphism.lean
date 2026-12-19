/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.HomComplex.CoefficientArrowSplitKernelComparison
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Preadditive.Basic

/-!
# Actual coefficient-arrow intertwiners transport finite-polynomial readout kernels

A native morphism between coefficient arrows can intertwine two native coefficient
endomorphisms. The actual mapped complex and homology squares retain their powers
and finite integer polynomials. Native sections and retractions compare the two
resulting readout kernels. The proof uses native arrow powers and functor maps on
endomorphism monoids, without original component lifts or new comparison factories.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CochainComplex.HomComplex

universe uC vC uD vD uE vE

/-- **Native arrow powers retain an actual endomorphism intertwiner.**
Fix $E:\mathrm{Type}\,u_E$ with Hom world $v_E$, $f:X\to Y$, native
$a\in\operatorname{End}(X)$, $b\in\operatorname{End}(Y)$ and actual
$a;f=f;b$. For every $k\in\mathbb N$, $a^k;f=f;b^k$.
The native arrow endomorphism with components $a,b$ and existing functor maps
on endomorphism monoids prove the equation without a comparison factory.

Source: derived here. -/
lemma actual_end_power_intertwining {E : Type uE} [Category.{vE} E]
    {X Y : E} (f : X ⟶ Y) (a : End X) (b : End Y)
    (h : a.asHom ≫ f = f ≫ b.asHom) (k : ℕ) :
    (a ^ k).asHom ≫ f = f ≫ (b ^ k).asHom := by
  let w : End (Arrow.mk f) := End.of (Arrow.homMk a.asHom b.asHom h)
  have hl := congrArg End.asHom
    (((Arrow.leftFunc : Arrow E ⥤ E).mapEnd (Arrow.mk f)).map_pow w k)
  have hr := congrArg End.asHom
    (((Arrow.rightFunc : Arrow E ⥤ E).mapEnd (Arrow.mk f)).map_pow w k)
  change (w ^ k).asHom.left = (a ^ k).asHom at hl
  change (w ^ k).asHom.right = (b ^ k).asHom at hr
  have hw : (w ^ k).asHom.left ≫ f = f ≫ (w ^ k).asHom.right := (w ^ k).asHom.w
  rw [hl, hr] at hw
  exact hw

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ Φ' Ψ' : C ⥤ D) [Φ.Additive] [Ψ.Additive] [Φ'.Additive] [Ψ'.Additive]
  (τ : Φ ⟶ Ψ) (κ : Φ' ⟶ Ψ')

/-- **An actual native coefficient-arrow intertwiner retains all target homology powers.**
Fix abelian $C,D$ with independent worlds, four additive functors, coefficient
arrows $\tau,\kappa$, native $s:\tau\to\kappa$, endomorphisms $a\in\operatorname{End}(\tau)$,
$b\in\operatorname{End}(\kappa)$ and actual $a;s=s;b$. For integer complex $K$,
$n\in\mathbb Z$, let $B=H^n(s_R(K))$, $T_a=H^n(a_R(K))$ and $T_b=H^n(b_R(K))$.
Then $T_a^k;B=B;T_b^k$ for every $k\in\mathbb N$. Native arrow powers and
the existing functor map on endomorphisms earn the equation, without output assumptions.

Source: derived here. -/
lemma coefficientArrow_intertwiner_homology_pow
    (s : Arrow.mk τ ⟶ Arrow.mk κ) (a : End (Arrow.mk τ)) (b : End (Arrow.mk κ))
    (hab : a.asHom ≫ s = s ≫ b.asHom) (K : CochainComplex C ℤ) (n : ℤ) (k : ℕ) :
    ((End.of (HomologicalComplex.homologyMap
        ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ k).asHom ≫
        HomologicalComplex.homologyMap ((s.right.mapHomologicalComplex (.up ℤ)).app K) n =
      HomologicalComplex.homologyMap ((s.right.mapHomologicalComplex (.up ℤ)).app K) n ≫
        ((End.of (HomologicalComplex.homologyMap
          ((b.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ k).asHom := by
  have hr : a.asHom.right ≫ s.right = s.right ≫ b.asHom.right :=
    congrArg (fun f : Arrow.mk τ ⟶ Arrow.mk κ => f.right) hab
  have hk := congrArg (fun θ : Ψ ⟶ Ψ' => (θ.mapHomologicalComplex (.up ℤ)).app K) hr
  simp only [NatTrans.mapHomologicalComplex_comp, NatTrans.comp_app] at hk
  have hh := congrArg (fun f : (Ψ.mapHomologicalComplex (.up ℤ)).obj K ⟶
      (Ψ'.mapHomologicalComplex (.up ℤ)).obj K =>
        HomologicalComplex.homologyMap f n) hk
  simp only [HomologicalComplex.homologyMap_comp] at hh
  exact actual_end_power_intertwining _ _ _ hh k

/-- **The actual coefficient-arrow square transports finite integer polynomial readouts.**
For abelian $C,D$ with independent worlds, four additive coefficient functors,
native $s:\tau\to\kappa$, actual intertwining endomorphisms $a,b$, arbitrary $P$,
integer complex $K$, $n\in\mathbb Z$, finite $A\subset\mathbb N$, integer weights
$c$ and original class $x$, set $B=H^n(s_R(K))$ and target operators $T_a,T_b$.
Then $r_\tau(x);\sum_{i\in A}c_iT_a^i;B
=s_L(P);r_\kappa(x);\sum_{i\in A}c_iT_b^i$.
The actual natural square and native power transport retain every integer sign.

Source: derived here. -/
lemma coefficientHomologyReadout_arrow_polynomial_morphism
    (s : Arrow.mk τ ⟶ Arrow.mk κ) (a : End (Arrow.mk τ)) (b : End (Arrow.mk κ))
    (hab : a.asHom ≫ s = s ≫ b.asHom) (P : C) (K : CochainComplex C ℤ) (n : ℤ)
    (A : Finset ℕ) (c : ℕ → ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) ≫
        HomologicalComplex.homologyMap ((s.right.mapHomologicalComplex (.up ℤ)).app K) n =
      s.left.app P ≫ coefficientHomologyReadout Φ' Ψ' κ P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((b.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) := by
  have hp : (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
      ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) ≫
      HomologicalComplex.homologyMap ((s.right.mapHomologicalComplex (.up ℤ)).app K) n =
      HomologicalComplex.homologyMap ((s.right.mapHomologicalComplex (.up ℤ)).app K) n ≫
      (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
        ((b.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) := by
    rw [sum_comp, comp_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [zsmul_comp, comp_zsmul,
      coefficientArrow_intertwiner_homology_pow Φ Ψ Φ' Ψ' τ κ s a b hab K n i]
  rw [hp, ← Category.assoc, coefficientHomologyReadout_arrow_morphism, Category.assoc]

/-- **Actual split components compare the two finite-polynomial readout kernels.**
Fix abelian $C,D$ with independent worlds, four additive functors, native
$s:\tau\to\kappa$, actual intertwining endomorphisms $a,b$, and supplied natural
$u:\Phi'\to\Phi$, $v:\Psi'\to\Psi$ with $u;s_L=\mathrm{id}$ and
$s_R;v=\mathrm{id}$. For arbitrary $P$, integer complex $K$, $n\in\mathbb Z$,
finite integer polynomial $p$ and original $x$, one has
$r_\tau(x);p(T_a)=0\iff r_\kappa(x);p(T_b)=0$.
The native square, actual inverse equations and mapped homology prove cancellation.

Source: derived here. -/
lemma coefficientHomologyReadout_split_arrow_polynomial_zero_iff
    (s : Arrow.mk τ ⟶ Arrow.mk κ) (a : End (Arrow.mk τ)) (b : End (Arrow.mk κ))
    (hab : a.asHom ≫ s = s ≫ b.asHom)
    (u : Φ' ⟶ Φ) (v : Ψ' ⟶ Ψ)
    (hu : u ≫ s.left = 𝟙 Φ') (hv : s.right ≫ v = 𝟙 Ψ)
    (P : C) (K : CochainComplex C ℤ) (n : ℤ) (A : Finset ℕ) (c : ℕ → ℤ)
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((a.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) = 0 ↔
      coefficientHomologyReadout Φ' Ψ' κ P K n x ≫
        (∑ i ∈ A, c i • ((End.of (HomologicalComplex.homologyMap
          ((b.asHom.right.mapHomologicalComplex (.up ℤ)).app K) n)) ^ i).asHom) = 0 := by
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
    (CommSq.mk (by simpa only [Category.assoc] using
      coefficientHomologyReadout_arrow_polynomial_morphism
        Φ Ψ Φ' Ψ' τ κ s a b hab P K n A c x)) (u.app P) _ huP hvH

end CochainComplex.HomComplex
