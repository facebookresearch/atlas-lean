/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.GroupGrowthGenerators
import MathlibExt.GroupTheory.PolynomialGrowth.ExponentialBound
import MathlibExt.GroupTheory.PolynomialGrowth.Gromov
import MathlibExt.GroupTheory.PolynomialGrowth.KleinerBasic
import MathlibExt.GroupTheory.PolynomialGrowth.NilpotentByCyclicFG
import MathlibExt.GroupTheory.VirtuallyNilpotentGrowth

/-!
# Tests for Gromov's polynomial growth theorem

Examples exercising Gromov's theorem, the translation action on Lipschitz harmonic functions, the
displacement of isometries, the exponential bound, the maps onto `ℤ` and the counting lemmas for
subgroups of finite index.
-/

open MathlibExt.GroupTheory.PolynomialGrowth MathlibExt.GroupTheory.PolynomialGrowthWanted

-- With the converse (Wolf, Bass): for a finite generating family `P` of `G`, `P` has polynomial
-- growth if and only if `G` is virtually nilpotent.
example {G ι : Type*} [Group G] [Finite ι] (P : Group.Generators G ι) :
    P.HasPolynomialGrowth ↔ ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H :=
  ⟨virtuallyNilpotent_of_hasPolynomialGrowth P, fun ⟨H, hH, hn⟩ =>
    hasPolynomialGrowth_of_virtuallyNilpotent P H hH hn⟩

-- The infinite cyclic group has a nilpotent subgroup of finite index.
example : ∃ H : Subgroup (Multiplicative ℤ), H.FiniteIndex ∧ Group.IsNilpotent H :=
  virtuallyNilpotent_of_hasPolynomialGrowth _ Group.Generators.hasPolynomialGrowth_intGenerators

-- Constants are Lipschitz harmonic, and so are left translates of Lipschitz harmonic functions.
example {G ι : Type*} [Group G] [Fintype ι] (P : Group.Generators G ι) (f : G → ℝ)
    (hf : f ∈ lipschitzHarmonic P) (g : G) (c : ℝ) :
    (fun x => f (g * x) + c) ∈ lipschitzHarmonic P :=
  (lipschitzHarmonic P).add_mem (comp_mul_left_mem_lipschitzHarmonic hf g)
    (const_mem_lipschitzHarmonic P c)

-- Translation acts on Lipschitz harmonic functions vanishing at the identity by isometries.
example {G ι : Type*} [Group G] [Fintype ι] (P : Group.Generators G ι) (g : G)
    (f : LipSpace P) : ‖translRep P g f‖ = ‖f‖ :=
  (translRep P g).norm_map f

-- Harmonic functions that attain their maximum are constant.
example {G ι : Type*} [Group G] [Fintype ι] (P : Group.Generators G ι) {f : G → ℝ}
    (hf : IsHarmonic P f) (hmax : ∀ x, f x ≤ f 1) : ∀ x, f x = f 1 :=
  hf.eq_of_isMaxOn hmax

-- The identity isometry does not move anything.
example : displacement (1 : ℝ ≃ₗᵢ[ℝ] ℝ) = 0 := displacement_one

-- The exponential bound used by the growth arguments.
example : ¬ ∀ n : ℕ, 2 ^ n ≤ 5 * (3 * n + 1) ^ 4 := not_two_pow_le 5 3 4

-- The infinite cyclic group maps onto itself.
example : ∃ φ : Multiplicative ℤ →* Multiplicative ℤ, Function.Surjective φ :=
  have : Group.FG (Multiplicative ℤ) := Group.Generators.intGenerators.fg
  exists_surjective_int_of_isNilpotent

-- An infinite group of polynomial growth has a subgroup of finite index mapping onto `ℤ`.
example : ∃ H : Subgroup (Multiplicative ℤ), H.FiniteIndex ∧
    ∃ φ : H →* Multiplicative ℤ, Function.Surjective φ :=
  exists_finiteIndex_surjective_int _ Group.Generators.hasPolynomialGrowth_intGenerators

-- A finitely generated group has finitely many subgroups of index two.
example : {H : Subgroup (Multiplicative ℤ) | H.index = 2}.Finite :=
  have : Group.FG (Multiplicative ℤ) := Group.Generators.intGenerators.fg
  Subgroup.finite_setOf_index_eq two_ne_zero

-- Word balls of a finite generating family are counted by the growth function.
example {G ι : Type*} [Group G] [Finite ι] (P : Group.Generators G ι) (r : ℕ) :
    (Harmonic.ball P r).card = P.growth r :=
  Harmonic.card_ball r
