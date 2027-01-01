/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.AlmostRegularAutomorphismDerivedLengthKourovka14Problem96
import MathlibExt.Algebra.Lie.RegularAutomorphism
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-!
# Tests for the derived-length bound and its Lie algebra input
-/

namespace MathlibExtTest.GroupTheory.AlmostRegularAutomorphismDerivedLength

open MathlibExt.GroupTheory.AlmostRegularAutomorphismDerivedLengthKourovka14Problem96Wanted

-- Pin the quantifier order and both bounds independently of the proposition's name.
example :
  ∃ (f : ℕ → ℕ → ℕ → ℕ) (g : ℕ → ℕ), ∀ p n m : ℕ, p.Prime →
    ∀ (P : Type) [Group P] [Finite P], IsPGroup p P →
      ∀ φ : MulAut P, orderOf φ = p ^ n → Nat.card {x : P // φ x = x} = p ^ m →
        ∃ H : Subgroup P, H.index ≤ f p n m ∧ Subgroup.derivedSeries H (g m) = ⊥ :=
  boundedIndexSubgroupOfBoundedDerivedLength_holds

-- Take the identity, so the period is one and every element is fixed.
example : ∃ (f : ℕ → ℕ → ℕ) (g : ℕ → ℕ), ∀ p m : ℕ, p.Prime →
    ∀ (P : Type) [Group P] [Finite P], IsPGroup p P → Nat.card P = p ^ m →
      ∃ H : Subgroup P, H.index ≤ f p m ∧ Subgroup.derivedSeries H (g m) = ⊥ := by
  obtain ⟨f, g, h⟩ := boundedIndexSubgroupOfBoundedDerivedLength_holds
  refine ⟨fun p => f p 0, g, fun p m hp P _ _ hP hc => h p 0 m hp P hP 1 (by simp) ?_⟩
  exact (Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => rfl)).trans hc

open LieAlgebra

universe u v

-- Test the finite-dimensional, algebraically closed characteristic-zero case. The three
-- underscored hypotheses describe that specialisation; Kreknin's theorem does not need them.
private theorem isSolvable_of_fixedPointFree {k : Type u} [Field k] [_char : CharZero k]
    [_closed : IsAlgClosed k] (p : ℕ) (hp : p.Prime) :
    ∀ (e : ℕ) (L : Type v) [LieRing L] [LieAlgebra k L] [_fd : FiniteDimensional k L]
      (φ : L ≃ₗ⁅k⁆ L), (φ : L →ₗ[k] L) ^ p ^ e = 1 → (∀ x, φ x = x → x = 0) →
      IsSolvable L := by
  intro e L _ _ _ φ hφ hfix
  apply IsSolvable.mk (derivedSeries_eq_bot_of_regular_automorphism φ (pow_pos hp.pos e) _ hfix)
  change ((φ : Module.End k L) : L → L)^[p ^ e] = id
  rw [← FunLike.coe_pow_eq_iterate, hφ]
  rfl

end MathlibExtTest.GroupTheory.AlmostRegularAutomorphismDerivedLength
