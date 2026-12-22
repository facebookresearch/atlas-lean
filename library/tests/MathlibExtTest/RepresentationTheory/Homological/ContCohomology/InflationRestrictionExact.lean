/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.RepresentationTheory.Homological.ContCohomology.InflationRestrictionExact

/-! # Tests for inflation and restriction in degree one -/

open ContinuousCohomology

namespace MathlibExtTest.ContinuousCohomology.InflationRestrictionExact

-- The trivial action of `Multiplicative ℤ` on itself, by monoid endomorphisms.
local instance trivialAction : MulDistribMulAction (Multiplicative ℤ) (Multiplicative ℤ) where
  smul _ m := m
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_mul _ _ _ := rfl
  smul_one _ := rfl

-- For the trivial action, a continuous homomorphism, here the identity, is a cocycle.
theorem id_mem :
    ContinuousMap.id (Multiplicative ℤ) ∈
      nonabelianOneCocycles (Multiplicative ℤ) (Multiplicative ℤ) := by
  rw [mem_nonabelianOneCocycles_iff]
  intro g g'
  rfl

-- Its class is not the trivial class, so `H¹_cont` here has at least two elements.
example :
    Quotient.mk (nonabelianCohomologous _ _) ⟨ContinuousMap.id (Multiplicative ℤ), id_mem⟩ ≠
      (1 : Quotient (nonabelianCohomologous (Multiplicative ℤ) (Multiplicative ℤ))) := by
  rw [one_eq_mk_nonabelianCohomologous, Ne, mk_eq_mk_iff_nonabelianCohomologous]
  rintro ⟨m, hm⟩
  have h := hm (Multiplicative.ofAdd 1)
  change (1 : Multiplicative ℤ) = m⁻¹ * Multiplicative.ofAdd 1 * m at h
  rw [mul_comm m⁻¹, inv_mul_cancel_right] at h
  exact one_ne_zero (ofAdd_eq_one.1 h.symm)

-- Restriction to the trivial subgroup sends every class to the trivial class.
theorem restriction_bot (y : Quotient (nonabelianCohomologous (Multiplicative ℤ)
    (Multiplicative ℤ))) : nonabelianRestriction ⊥ y = 1 := by
  obtain ⟨a, rfl⟩ := Quotient.exists_rep y
  rw [nonabelianRestriction_mk ⊥ a ⟨1, one_mem_nonabelianOneCocycles⟩ ?_,
    one_eq_mk_nonabelianCohomologous]
  rintro ⟨h, hh⟩
  obtain rfl := Subgroup.mem_bot.1 hh
  exact (nonabelianOneCocycles_apply_one a).symm

-- So, by the exactness at `H¹_cont(G, M)` (item 3), every class is inflated from `G ⧸ ⊥`; the
-- orbit maps of the trivial action are constant, hence continuous.
example (y : Quotient (nonabelianCohomologous (Multiplicative ℤ) (Multiplicative ℤ))) :
    ∃ x, nonabelianInflation ⊥ x = y :=
  (inflation_restriction_exact_one.{0, 0, 0, 0} (⊥ : Subgroup (Multiplicative ℤ))).2.2.1
    (fun _ ↦ continuous_const) y (restriction_bot y)

-- Inflation has trivial kernel (item 1), here for the whole group.
example (x : Quotient (nonabelianCohomologous (Multiplicative ℤ ⧸ (⊤ : Subgroup (Multiplicative ℤ)))
      (FixedPoints.subgroup (⊤ : Subgroup (Multiplicative ℤ)) (Multiplicative ℤ))))
    (hx : nonabelianInflation ⊤ x = 1) : x = 1 :=
  (inflation_restriction_exact_one.{0, 0, 0, 0} (⊤ : Subgroup (Multiplicative ℤ))).1 x hx

-- Item 4 for the trivial representation of `Multiplicative ℤ` on `ℤ` over `ℤ`: inflation from the
-- trivial subgroup is injective in degree one. The action `(g, v) ↦ v` is jointly continuous.
example : Function.Injective (inflation (⊥ : Subgroup (Multiplicative ℤ))
    (TopRep.of (ContRepresentation.trivial ℤ (Multiplicative ℤ) ℤ)) 1).hom :=
  ((inflation_restriction_exact_one.{0, 0, 0, 0} (M := Multiplicative ℤ)
    (⊥ : Subgroup (Multiplicative ℤ))).2.2.2 _ continuous_snd).1

end MathlibExtTest.ContinuousCohomology.InflationRestrictionExact
