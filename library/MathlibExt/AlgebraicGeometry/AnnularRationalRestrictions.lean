/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.EqualCharacteristicFFRingModels
import MathlibExt.AlgebraicGeometry.AnnularRationalDomains
import Mathlib.RingTheory.Finiteness.Ideal

/-!
# Rational restrictions on the equal-characteristic annulus

The chart rings of the punctured power series spectrum carry their completed rational
topologies and continuous transition homomorphisms for inclusions of rational opens.
-/

set_option autoImplicit false
noncomputable section

namespace WantedExt.AlgebraicGeometry.EqualCharacteristicFFModels

open TopologicalSpace
open MathlibExt.AlgebraicGeometry.AffineAdicSpectra
open MathlibExt.AlgebraicGeometry.EqualCharacteristicCoefficientModels
open MathlibExt.AlgebraicGeometry.EqualCharacteristicFFRingModels
open MathlibExt.RingTheory.AdicRationalRingModels

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [Fintype k]
  {C : ResidueData p k} {S : Base p k C}

private theorem period_fg : (periodIdeal p k C S).FG :=
  Submodule.fg_span ((Set.finite_singleton _).insert _)

private theorem product_mem : prime p k C S * baseCoefficient p k C S S.varpi ∈
    periodIdeal p k C S :=
  Ideal.mul_mem_right _ _ (Ideal.subset_span (Set.mem_insert _ _))

private def chart (P : RationalPresentation p k C S) :
    AnnularChart (Ring p k C S) (periodIdeal p k C S) where
  T := P.numerators
  s := P.denominator
  fg := period_fg
  mem := by
    obtain ⟨a, ha⟩ := P.punctured
    rw [ha]
    exact Ideal.mul_mem_right _ _ product_mem
  isOpen := P.annular.1

private theorem restriction {P Q : RationalPresentation p k C S} (h : Q.openSet ≤ P.openSet) :
    ∃! f : ChartRing p k C S P →+* ChartRing p k C S Q,
      @Continuous _ _ (chart P).topology (chart Q).topology f ∧
        f.comp (chartCoefficient p k C S P) = chartCoefficient p k C S Q := by
  apply (chart P).lift_of_subset (chart Q) rfl
  intro v hv hQ
  have he : prime p k C S * baseCoefficient p k C S S.varpi ∣ (chart Q).s := Q.punctured
  let y : Y p k C S := ⟨⟨v, hv⟩,
    (chart Q).factor_ne_zero hQ ((dvd_mul_right _ _).trans he),
    (chart Q).factor_ne_zero hQ ((dvd_mul_left _ _).trans he)⟩
  exact (P.domain y).mp (h ((Q.domain y).mpr hQ))

private theorem rationalBasis (U : Opens (ySpace p k C S)) (y : Y p k C S) (hy : y ∈ U) :
    ∃ P : RationalPresentation p k C S, y ∈ P.openSet ∧ P.openSet ≤ U := by
  let π : Y p k C S → Spa (⊤ : Subring (Ring p k C S)) := Subtype.val
  let ρ : Spa (⊤ : Subring (Ring p k C S)) → Spectrum (Ring p k C S) := Subtype.val
  obtain ⟨V, hv, eV⟩ := (isOpen_induced_iff (f := π)).mp U.is_open'
  obtain ⟨W, hw, eW⟩ := (isOpen_induced_iff (f := ρ)).mp hv
  have he (z : Y p k C S) : z.val.val ∈ W ↔ z ∈ U := by
    change z ∈ π ⁻¹' (ρ ⁻¹' W) ↔ z ∈ U.carrier
    rw [eW, eV]
    rfl
  let _ := y.val.val.relation
  obtain ⟨P, hp, hm, ho, hs⟩ := AnnularChart.exists_domain (I := periodIdeal p k C S)
    rfl period_fg product_mem hw y.val.val y.val.property.1 ((he y).mpr hy)
    (ValuativeRel.zero_vlt_mul y.property.1 y.property.2)
  let Q : RationalPresentation p k C S :=
    { numerators := P.T
      denominator := P.s
      annular := ⟨P.isOpen, 1, Nat.one_pos, by rw [pow_one]; exact P.mem⟩
      punctured := hp
      openSet := ⟨π ⁻¹' (ρ ⁻¹' {w | P.domain w}),
        (ho.preimage (show Continuous ρ from continuous_subtype_val)).preimage
          (show Continuous π from continuous_subtype_val)⟩
      domain := fun _ ↦ Iff.rfl }
  exact ⟨Q, hm, fun z hz ↦ (he z).mp (hs hz)⟩

/-- Restriction maps of the rational charts of the annulus: for a prime $p$, a finite field $k$ of
characteristic $p$ with $\#k = p^f$ (`C`) and a perfectoid base `S` (a characteristic-$p$ perfectoid
pair $(R, R^+)$ with $R^+$ a perfect $k$-algebra and a pseudo-uniformizer $\varpi \in R^+$), on the
annulus $Y_S$ (the points of $\operatorname{Spa} R^+[[t]]$ at which $t$ and $\varpi$ do not vanish),
a topology on each completed rational chart ring with the ideal-filtration basis of neighbourhoods
of zero, and continuous restriction ring maps from a rational chart to every smaller one that are
compatible with the coefficient maps from $R^+[[t]]$; continuous ring maps between chart rings that
agree on these coefficients are equal, and rational opens form a basis of the topology of $Y_S$. -/
@[instance_reducible] public def rationalRestrictionDictionary
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [Fintype k]
    (C : ResidueData p k) (S : Base p k C) : RationalRestrictions p k C S where
  topology P := (chart P).topology
  neighbourhoods P := (chart P).neighbourhoods
  restrict h := (restriction h).exists.choose
  continuous h := (restriction h).exists.choose_spec.1
  coefficient h := (restriction h).exists.choose_spec.2
  unique {P Q} := (chart P).hom_ext (chart Q)
  basis := rationalBasis

end WantedExt.AlgebraicGeometry.EqualCharacteristicFFModels
