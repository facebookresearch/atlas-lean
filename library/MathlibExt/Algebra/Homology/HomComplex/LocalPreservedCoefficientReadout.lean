/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.ShortComplex.PreservedCoefficientCycleRepresentatives
public import MathlibExt.Algebra.Homology.HomComplex.CoefficientHomologyReadout
public import MathlibExt.Algebra.Homology.HomComplex.MappedSingleCocycleNormalization

/-!
# Actual coefficient readouts under selected native local preservation

Preserving the native outgoing kernel and boundary cokernel at the chosen degree
identifies the actual coefficient readout through the selected original homology
object. The proof uses actual single-cocycle representatives and their native
lift/quotient characteristic. Faithfulness and an epic original coefficient
component then reflect original projective-source classes, with no global
exactness or mapped-source projectivity assumption.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive

namespace CochainComplex.HomComplex

universe uC vC uD vD

variable {C : Type uC} [Category.{vC} C] [Abelian C]
  {D : Type uD} [Category.{vD} D] [Abelian D]
  (Φ Ψ : C ⥤ D) [Φ.Additive] [Ψ.Additive] (τ : Φ ⟶ Ψ)
  (P : C) (K : CochainComplex C ℤ) (n : ℤ)
  (h : (K.sc n).LeftHomologyData) [h.IsPreservedBy Ψ]

/-- **The actual local native homology chart identifies the coefficient readout.**
Fix abelian $C,D$ with four independent worlds, additive $\Phi,\Psi:C\to D$,
actual $\tau:\Phi\to\Psi$, arbitrary original $P$, integer complex $K$,
$n\in\mathbb Z$ and selected native left data $h$ for $K.sc(n)$.
Assume $\Psi$ preserves that data's actual outgoing kernel and boundary cokernel.
Then for original class $x$,
$r_\tau(x);c_{\Psi,h}=\tau_P;\Psi(\sigma_{P,K,n}(x);c_h)$,
where both charts are the existing native homology-data isomorphisms.
Actual single-cocycle and native lift/quotient characteristics prove the equation;
global exactness, source projectivity and a desired comparison premise are absent.

Source: derived here. -/
lemma localPreservedCoefficientReadout_comparison
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x ≫ (h.map Ψ).homologyIso.hom =
      τ.app P ≫ Ψ.map (singleSourceHomologyComparison P K n x ≫ h.homologyIso.hom) := by
  obtain ⟨z, rfl⟩ := x.mk_surjective
  obtain ⟨f, hf, hz⟩ := Cocycle.fromSingleMk_surjective z n (zero_add n) (n + 1) rfl
  rw [← hz]
  have hrel : (ComplexShape.up ℤ).Rel n (n + 1) := by change n + 1 = n + 1; rfl
  have hfS : f ≫ (K.sc n).g = 0 := by
    change f ≫ K.dFrom n = 0
    rw [K.dFrom_eq hrel, ← Category.assoc, hf, zero_comp]
  have hC : singleSourceHomologyComparison P K n
      (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)) ≫ h.homologyIso.hom =
      h.liftH f hfS := by
    rw [singleSourceHomologyComparison_fromSingle]
    change ((K.sc n).liftCycles f hfS ≫ (K.sc n).homologyπ) ≫ h.homologyIso.hom =
      h.liftH f hfS
    rw [Category.assoc, ShortComplex.LeftHomologyData.homologyπ_comp_homologyIso_hom,
      ← Category.assoc, ShortComplex.LeftHomologyData.liftCycles_comp_cyclesIso_hom]
    rfl
  have hΨ : singleSourceHomologyComparison (Ψ.obj P)
      ((Ψ.mapHomologicalComplex (.up ℤ)).obj K) n
      (CohomologyClass.precompAddHom
        ((HomologicalComplex.singleMapHomologicalComplex Ψ (.up ℤ) 0).inv.app P)
        (CohomologyClass.mapFunctorAddHom Ψ
          (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)))) ≫
        (h.map Ψ).homologyIso.hom = Ψ.map (h.liftH f hfS) := by
    rw [singleSourceHomologyComparison_mapped_cycle]
    exact ShortComplex.preservedCoefficient_cycle_projection_map h Ψ f hfS
  have hτ := singleSourceHomologyComparison_mapped_natTrans Φ Ψ P K n τ
    (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf))
  change coefficientHomologyReadout Φ Ψ τ P K n
      (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)) =
      τ.app P ≫ singleSourceHomologyComparison (Ψ.obj P)
        ((Ψ.mapHomologicalComplex (.up ℤ)).obj K) n
        (CohomologyClass.precompAddHom
          ((HomologicalComplex.singleMapHomologicalComplex Ψ (.up ℤ) 0).inv.app P)
          (CohomologyClass.mapFunctorAddHom Ψ
            (.mk (Cocycle.fromSingleMk f (zero_add n) (n + 1) rfl hf)))) at hτ
  rw [hτ, Category.assoc, hΨ, hC]

/-- **The actual local coefficient readout detects its original homology-data compression.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, actual $\tau$,
arbitrary $P$, integer $K$, $n\in\mathbb Z$, selected native $h$ and its
local preservation by $\Psi$, one has
$r_\tau(x)=0\iff\tau_P;\Psi(\sigma(x);c_h)=0$.
The actual mapped native chart is invertible, so its comparison formula proves
this zero criterion without global exactness or projectivity.

Source: derived here. -/
lemma localPreservedCoefficientReadout_zero_iff
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x = 0 ↔
      τ.app P ≫ Ψ.map (singleSourceHomologyComparison P K n x ≫ h.homologyIso.hom) = 0 := by
  constructor
  · intro hz
    rw [← localPreservedCoefficientReadout_comparison, hz, zero_comp]
  · intro hz
    apply (cancel_mono (h.map Ψ).homologyIso.hom).1
    rw [localPreservedCoefficientReadout_comparison, hz, zero_comp]

/-- **Faithful local preservation reflects actual original projective-source classes.**
Fix abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, actual $\tau$,
original projective $P$, integer $K$, $n\in\mathbb Z$ and selected native $h$.
Assume only the actual local kernel/boundary-cokernel preservation by faithful
$\Psi$ and epic $\tau_P$. Then $r_\tau(x)=0\iff x=0$.
Native chart cancellation, faithfulness and the existing original projective
reader prove reflection. No global exactness, fullness or projectivity of any
mapped source is assumed.

Source: derived here. -/
lemma localPreservedCoefficientReadout_reflects_zero [Projective P] [Ψ.Faithful] [Epi (τ.app P)]
    (x : CohomologyClass ((CochainComplex.singleFunctor C 0).obj P) K n) :
    coefficientHomologyReadout Φ Ψ τ P K n x = 0 ↔ x = 0 := by
  constructor
  · intro hz
    have hc := (localPreservedCoefficientReadout_zero_iff Φ Ψ τ P K n h x).1 hz
    have hm : Ψ.map (singleSourceHomologyComparison P K n x ≫ h.homologyIso.hom) = 0 := by
      apply (cancel_epi (τ.app P)).1
      simpa only [comp_zero] using hc
    have ho : singleSourceHomologyComparison P K n x ≫ h.homologyIso.hom = 0 := by
      apply Ψ.map_injective
      simpa only [Ψ.map_zero] using hm
    have hs : singleSourceHomologyComparison P K n x = 0 := by
      apply (cancel_mono h.homologyIso.hom).1
      simpa only [zero_comp] using ho
    rw [singleSourceHomologyComparison_eq_projectiveReader] at hs
    apply (projectiveHomologyReader P K n).injective
    simpa only [map_zero] using hs
  · intro hz
    rw [hz, map_zero]

/-- **Faithful local preservation makes the actual original readout injective.**
For abelian $C,D$ with independent worlds, additive $\Phi,\Psi$, actual $\tau$,
original projective $P$, integer $K$, $n\in\mathbb Z$, selected native $h$,
faithful locally preserving $\Psi$ and epic $\tau_P$, the actual additive
readout is injective. Equal readouts kill the original difference, and the
preceding native local reflection makes the original classes equal.

Source: derived here. -/
lemma localPreservedCoefficientReadout_injective [Projective P] [Ψ.Faithful] [Epi (τ.app P)] :
    Function.Injective (coefficientHomologyReadout Φ Ψ τ P K n) := by
  intro x y hxy
  have hz : coefficientHomologyReadout Φ Ψ τ P K n (x - y) = 0 := by
    simp only [map_sub, hxy, sub_self]
  exact sub_eq_zero.mp ((localPreservedCoefficientReadout_reflects_zero Φ Ψ τ P K n h (x - y)).1 hz)

end CochainComplex.HomComplex
