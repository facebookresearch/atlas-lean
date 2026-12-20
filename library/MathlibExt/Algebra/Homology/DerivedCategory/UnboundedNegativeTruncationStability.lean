/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.DerivedCategory.UnboundedTruncationTransition

/-!
# Eventual cohomological stability of the negative truncation tower

For `K` in the unbounded derived category and an ordinary coefficient dimension
bound `d`, the transition from `τ≥−m K` to `τ≥−n K`, with `n ≤ m`, is invertible
on total derived cohomology in degree `i` once `d-i ≤ n`. This is stability of
the truncated cohomology diagram. It does not assert that its limit is the
cohomology of `K`; that requires a separate derived-limit comparison.
-/

@[expose] public noncomputable section

namespace CategoryTheory.Functor

open Limits

universe uC uD vC vD wC wD w

variable {C : Type uC} {D : Type uD} [Category.{vC} C] [Category.{vD} D]
  [Abelian C] [Abelian D] [EnoughInjectives C] [IsGrothendieckAbelian.{w} C]
  [HasDerivedCategory.{wC} C] [HasDerivedCategory.{wD} D]
  (F : C ⥤ D) [F.Additive]

local notation "RF" =>
  (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
    DerivedCategory.Qh (HomotopyCategory.quasiIso C (ComplexShape.up ℤ))

/-- Every canonical negative-truncation transition beyond the finite threshold
is invertible on the specified total-derived cohomology group. -/
theorem isIso_totalRightDerived_negativeTruncation_transition (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory C) (i : ℤ) (n m : ℕ) (hnm : n ≤ m)
    (hn : (d : ℤ)-i ≤ (n : ℤ)) :
    IsIso ((DerivedCategory.homologyFunctor D i).map
      (RF.map ((DerivedCategory.TStructure.t.natTransTruncGEOfLE
        (-(m : ℤ)) (-(n : ℤ)) (by omega)).app K))) :=
  F.isIso_totalRightDerived_truncGE_transition_of_coefficient_bound d hF K
    (-(m : ℤ)) (-(n : ℤ)) i (by omega) (by omega)

/-- In particular, the adjacent transition out of level `n+1` is invertible
once the stated finite coefficient threshold is reached. -/
theorem isIso_totalRightDerived_negativeTruncation_succ (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory C) (i : ℤ) (n : ℕ)
    (hn : (d : ℤ)-i ≤ (n : ℤ)) :
    IsIso ((DerivedCategory.homologyFunctor D i).map
      (RF.map ((DerivedCategory.TStructure.t.natTransTruncGEOfLE
        (-((n+1 : ℕ) : ℤ)) (-(n : ℤ)) (by omega)).app K))) :=
  F.isIso_totalRightDerived_negativeTruncation_transition d hF K i n (n+1)
    (Nat.le_succ n) hn

/-- A concrete natural threshold exists for every integer cohomology degree,
including degrees below zero, without a lower bound on `K`. -/
theorem exists_eventual_totalRightDerived_negativeTruncation_stability (d : ℕ)
    (hF : ∀ (p : ℕ), d < p → ∀ A : C, IsZero ((F.rightDerived p).obj A))
    (K : DerivedCategory C) (i : ℤ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ m : ℕ, n ≤ m →
      IsIso ((DerivedCategory.homologyFunctor D i).map
        (RF.map ((DerivedCategory.TStructure.t.natTransTruncGEOfLE
          (-(m : ℤ)) (-(n : ℤ)) (by omega)).app K))) := by
  refine ⟨((d : ℤ)-i).toNat, ?_⟩
  intro n hn m hnm
  apply F.isIso_totalRightDerived_negativeTruncation_transition d hF K i n m hnm
  have hcast : (((d : ℤ)-i).toNat : ℤ) ≤ (n : ℤ) := by omega
  by_cases hnonneg : 0 ≤ (d : ℤ)-i
  · rwa [Int.toNat_of_nonneg hnonneg] at hcast
  · omega

end CategoryTheory.Functor
