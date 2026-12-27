/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
  Author: @toskua
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.CupCocycleOneOne
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.FiniteCyclic

/-!
# Explicit low-degree comparison with the cyclic even resolution

For a finite group and a chosen element `g`, this file constructs a morphism
from the inhomogeneous degree-two short complex to the even cyclic short
complex `A --N--> A --(ρ(g)-1)--> A`.  Its components are evaluation at
`g`, the sum `z ↦ ∑ h, z(h,g)`, and the sum `w ↦ ∑ h, w(g,h,g)`.

The comparison proves that a two-coboundary maps to a representation norm,
that a two-cocycle maps to a `g`-invariant, and that the invariant of a cup
of one-cocycles is the explicit sum
`∑ h, x(h) ⊗ ρ(h)(y(g))`.  It also induces a map from ordinary H2 to
the homology of the cyclic even complex.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

open CategoryTheory MonoidalCategory
open scoped BigOperators

namespace groupCohomology

universe u

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]

/-- Evaluate a one-cochain at the chosen group element. -/
noncomputable def cyclicEvalOne (A : Rep k G) (g : G) :
    ModuleCat.of k (G → A) ⟶ ModuleCat.of k A :=
  ModuleCat.ofHom
    { toFun := fun b => b g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

/-- Sum a two-cochain over its first argument with second argument `g`. -/
noncomputable def cyclicSumTwo (A : Rep k G) (g : G) :
    ModuleCat.of k (G × G → A) ⟶ ModuleCat.of k A :=
  ModuleCat.ofHom
    { toFun := fun z => ∑ h : G, z (h, g)
      map_add' := fun x y => by
        simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        change (∑ h : G, r • x (h, g)) = r • ∑ h : G, x (h, g)
        rw [Finset.smul_sum] }

/-- Sum a three-cochain over its middle argument with outer arguments `g`. -/
noncomputable def cyclicSumThree (A : Rep k G) (g : G) :
    ModuleCat.of k (G × G × G → A) ⟶ ModuleCat.of k A :=
  ModuleCat.ofHom
    { toFun := fun z => ∑ h : G, z (g, h, g)
      map_add' := fun x y => by
        simp only [Pi.add_apply, Finset.sum_add_distrib]
      map_smul' := fun r x => by
        change (∑ h : G, r • x (g, h, g)) = r • ∑ h : G, x (g, h, g)
        rw [Finset.smul_sum] }

/-- Summing the inhomogeneous coboundary equals the representation norm of
the one-cochain evaluated at `g`. -/
theorem cyclicEvalOne_comp_norm (A : Rep k G) (g : G) :
    cyclicEvalOne A g ≫ A.norm.asHom.toModuleCatHom =
      d₁₂ A ≫ cyclicSumTwo A g := by
  ext b
  change A.ρ.norm (b g) =
    ∑ h : G, (A.ρ h (b g) - b (h * g) + b h)
  unfold Representation.norm
  simp only [LinearMap.sum_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  have hright : (∑ h : G, b (h * g)) = ∑ h : G, b h := by
    simpa using Fintype.sum_bijective (· * g)
      (Group.mulRight_bijective g) (fun h => b (h * g)) (fun h => b h)
        (fun _ => rfl)
  rw [hright, sub_add_cancel]

/-- The degree-two and degree-three sums intertwine the inhomogeneous
differential with `ρ(g)-1`. -/
theorem cyclicSumTwo_comp_sub (A : Rep k G) (g : G) :
    cyclicSumTwo A g ≫ (Rep.applyAsHom A g - 𝟙 A).toModuleCatHom =
      d₂₃ A ≫ cyclicSumThree A g := by
  ext z
  change A.ρ g (∑ h : G, z (h, g)) - (∑ h : G, z (h, g)) =
    ∑ h : G, (A.ρ g (z (h, g)) - z (g * h, g) +
      z (g, h * g) - z (g, h))
  rw [map_sum]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hleft : (∑ h : G, z (g * h, g)) = ∑ h : G, z (h, g) := by
    simpa using Fintype.sum_bijective (g * ·)
      (Group.mulLeft_bijective g) (fun h => z (g * h, g)) (fun h => z (h, g))
        (fun _ => rfl)
  have hright : (∑ h : G, z (g, h * g)) = ∑ h : G, z (g, h) := by
    simpa using Fintype.sum_bijective (· * g)
      (Group.mulRight_bijective g) (fun h => z (g, h * g)) (fun h => z (g, h))
        (fun _ => rfl)
  rw [hleft, hright]
  abel

/-- Explicit morphism from the inhomogeneous H2 short complex to the cyclic
even short complex. -/
noncomputable def cyclicEvenComparisonHom (A : Rep k G) (g : G) :
    shortComplexH2 A ⟶ Rep.FiniteCyclicGroup.normHomCompSub A g where
  τ₁ := cyclicEvalOne A g
  τ₂ := cyclicSumTwo A g
  τ₃ := cyclicSumThree A g
  comm₁₂ := cyclicEvalOne_comp_norm A g
  comm₂₃ := cyclicSumTwo_comp_sub A g

/-- The cyclic invariant `∑ h, z(h,g)` attached to a two-cocycle. -/
noncomputable def cyclicTwoCocycleInvariant
    (A : Rep k G) (g : G) (z : cocycles₂ A) :
    LinearMap.ker (Rep.applyAsHom A g - 𝟙 A).hom.toLinearMap := by
  refine ⟨∑ h : G, z (h, g), ?_⟩
  have hcomm := ConcreteCategory.congr_hom
    (cyclicSumTwo_comp_sub A g) z
  change (Rep.applyAsHom A g - 𝟙 A).hom
      ((cyclicSumTwo A g).hom z) = 0
  calc
    _ = (cyclicSumThree A g).hom (d₂₃ A z) := hcomm
    _ = (cyclicSumThree A g).hom 0 := congrArg _ z.property
    _ = 0 := map_zero _

/-- The cyclic invariant of an explicit two-coboundary is a representation
norm. -/
theorem cyclicTwoCocycleInvariant_coboundary
    (A : Rep k G) (g : G) (b : G → A) :
    (cyclicTwoCocycleInvariant A g
      ⟨d₁₂ A b, d₁₂_apply_mem_cocycles₂ b⟩ : A) =
      A.norm.asHom.hom (b g) := by
  have hcomm := ConcreteCategory.congr_hom
    (cyclicEvalOne_comp_norm A g) b
  exact hcomm.symm

/-- Cohomologous two-cocycles have cyclic invariants differing by a norm. -/
theorem cyclicTwoCocycleInvariant_sub_mem_norm_range_of_H2π_eq
    (A : Rep k G) (g : G) (z w : cocycles₂ A)
    (hzw : H2π A z = H2π A w) :
    (cyclicTwoCocycleInvariant A g z : A) -
        (cyclicTwoCocycleInvariant A g w : A) ∈
      LinearMap.range A.norm.asHom.hom.toLinearMap := by
  have hboundary := (H2π_eq_iff z w).mp hzw
  rw [coboundaries₂] at hboundary
  rcases hboundary with ⟨b, hb⟩
  refine ⟨b g, ?_⟩
  change A.norm.asHom.hom (b g) = _
  rw [← cyclicTwoCocycleInvariant_coboundary A g b]
  change (∑ h : G, d₁₂ A b (h, g)) =
    (∑ h : G, z (h, g)) - (∑ h : G, w (h, g))
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro h _
  exact congrFun hb (h, g)

/-- The cyclic invariant of a cup of one-cocycles is an explicit tensor
sum. -/
theorem cyclicTwoCocycleInvariant_cup
    (A B : Rep k G) (g : G) (x : cocycles₁ A) (y : cocycles₁ B) :
    (cyclicTwoCocycleInvariant (A ⊗ B : Rep k G) g
      (cupCocycleOneOne A B x y) : (A ⊗ B : Rep k G)) =
      ∑ h : G, x h ⊗ₜ[k] B.ρ h (y g) := by
  rfl

/-- Map on H2 induced by the explicit cyclic-even short-complex
comparison. -/
noncomputable def cyclicEvenComparisonMap (A : Rep k G) (g : G) :
    H2 A ⟶ (Rep.FiniteCyclicGroup.normHomCompSub A g).homology :=
  (H2Iso A).hom ≫
    (shortComplexH2 A).moduleCatHomologyIso.inv ≫
      ShortComplex.homologyMap (cyclicEvenComparisonHom A g)

end groupCohomology
