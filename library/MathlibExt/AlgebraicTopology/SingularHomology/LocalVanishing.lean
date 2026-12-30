/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import MathlibExt.AlgebraicTopology.SingularHomology.IntegerGrading
import MathlibExt.AlgebraicTopology.SingularHomology.EuclideanLocal
import MathlibExt.Topology.Category.TopPair.Range

/-!
# Integral local homology outside the dimension

The integer grading extends the relative singular chain complex by zero in negative
degrees. In nonnegative degrees we compare the excision pair directly with a punctured
Euclidean chart.
-/

public section

open CategoryTheory Limits ZeroObject Set

namespace AlgebraicTopology

-- Restrict the chart to the part of its domain left after removing the marked point.
private noncomputable def puncturedChartIso {M : TopCat.{0}} {U : Set M} {V : Type}
    [TopologicalSpace V] (e : U ≃ₜ V) (p : U) :
    excisionSourcePair M ({(p : M)}ᶜ : Set M) U ≅
      TopPair.ofSubset (X := TopCat.of V) ({e p}ᶜ : Set V) := by
  let P := excisionSourcePair M ({(p : M)}ᶜ : Set M) U
  have hr (y : U) : y ∈ range P.map ↔ e y ≠ e p := by
    rw [e.injective.ne_iff]
    constructor
    · rintro ⟨z, rfl⟩ h
      exact z.property.1 (congrArg Subtype.val h)
    · intro h
      exact ⟨⟨y.val, fun he => h (Subtype.ext he), y.property⟩, rfl⟩
  let r : range P.map ≃ₜ ({e p}ᶜ : Set V) := e.subtype hr
  exact TopPair.rangeIso P ≪≫
    MorphismProperty.Arrow.isoMk (TopCat.isoOfHomeo r) (TopCat.isoOfHomeo e) (by ext; rfl)

/-- **Integral local homology vanishes outside the manifold dimension.** Let $n \ge 0$ be
an integer and $M$ a Hausdorff space in which every point has an open neighborhood
homeomorphic to $\mathbb R^n$. For every $x \in M$ and every integer $i \ne n$,
$H_i(M,M \setminus \{x\};\mathbb Z)$ is zero.

The relative chain complex is the quotient of the integral singular chains of $M$ by
those in the complement of $x$. In degree $j \ge 0$ the chains before taking the quotient
are finite integral sums of continuous maps from the standard $j$-simplex, with alternating
face boundary and zero boundary in degree zero. The chain and homology groups in negative
degrees are zero.

Source: [Allen Hatcher, *Algebraic Topology* (online edition, §3.3, local homology
calculation, p. 231)][hatcher2022online] (not read; unverified) -/
theorem isZero_integralLocalHomology_of_ne (M : TopCat.{0}) [T2Space M] (n : ℕ)
    (hM : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ Nonempty (U ≃ₜ EuclideanSpace ℝ (Fin n)))
    (x : M) (i : ℤ) (hi : i ≠ (n : ℤ)) :
    IsZero ((relativeSingularHomologyIntFunctor AddCommGrpCat (AddCommGrpCat.of ℤ) i).obj
      (TopPair.ofSubset ({x}ᶜ : Set M))) := by
  by_cases hneg : i < 0
  · exact isZero_relativeSingularHomologyIntFunctor_of_neg _ _ _ hneg _
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt hneg)
  have hk : k ≠ n := fun h => hi (congrArg Nat.cast h)
  obtain ⟨U, hU, hx, ⟨e⟩⟩ := hM x
  have cover : (univ : Set M) ⊆ interior ({x}ᶜ : Set M) ∪ interior U := by
    rw [isOpen_compl_singleton.interior_eq, hU.interior_eq]
    intro y _
    by_cases h : y = x
    · exact Or.inr (h ▸ hx)
    · exact Or.inl h
  let G := AddCommGrpCat.of ℤ
  let c := e.trans (Homeomorph.Set.univ _).symm
  let p : U := ⟨x, hx⟩
  exact (isZero_zero _).of_iso
    ((relativeSingularHomologyNatToIntIso _ G k).app _ ≪≫
      (excisionHomologyIso M {x}ᶜ U G cover k).symm ≪≫
      (relativeSingularHomologyFunctor _ G k).mapIso (puncturedChartIso c p) ≪≫
      openEuclideanLocalHomologyIso G n k isOpen_univ (c p) ≪≫ eqToIso (ite_eq_right hk))

end AlgebraicTopology
