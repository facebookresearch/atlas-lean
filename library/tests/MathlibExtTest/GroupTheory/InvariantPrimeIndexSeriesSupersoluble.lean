/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.InvariantPrimeIndexSeriesSupersoluble

/-!
# Tests for automorphism groups preserving a chain of prime indices

The theorem is applied to the shortest chains: one step, for the whole automorphism group of a
group of prime order, and two steps, through a subgroup which need not be normal.
-/

open MathlibExt.GroupTheory.AbnormalSupersolubleFactorizationKourovka19Problem100Wanted
open MathlibExt.GroupTheory.InvariantPrimeIndexSeriesSupersolubleKourovka4Problem71Wanted

-- With no step, the group is trivial.
example (G : Type) [Group G] [Finite G] [Subsingleton G] :
    IsSupersoluble (⊤ : Subgroup (MulAut G)) :=
  invariantPrimeIndexSeriesSupersoluble_holds G ⊤ 0 (fun _ => ⊤) rfl (Subsingleton.elim _ _)
    (by simp) (by simp)

-- The automorphism group of a group of prime order is supersoluble.
example (G : Type) [Group G] [Finite G] (hG : (Nat.card G).Prime) :
    IsSupersoluble (⊤ : Subgroup (MulAut G)) := by
  refine invariantPrimeIndexSeriesSupersoluble_holds G ⊤ 1 (fun i => if i = 0 then ⊤ else ⊥)
    (by simp) (by simp) (fun i hi => ?_) fun i _ a _ g hg => ?_
  · obtain rfl : i = 0 := by omega
    simpa using hG
  · obtain rfl | hi := eq_or_ne i 0
    · simp
    · simp_all

-- An invariant subgroup of prime order and prime index suffices.
example (G : Type) [Group G] [Finite G] (H : Subgroup G) (hH : (Nat.card H).Prime)
    (hp : H.index.Prime) (A : Subgroup (MulAut G)) (hA : ∀ a ∈ A, ∀ g ∈ H, a g ∈ H) :
    IsSupersoluble A := by
  refine invariantPrimeIndexSeriesSupersoluble_holds G A 2
    (fun i => if i = 0 then ⊤ else if i = 1 then H else ⊥) (by simp) (by simp) (fun i hi => ?_)
    fun i _ a ha g hg => ?_
  · obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
    · simpa using hp
    · simpa using hH
  · obtain rfl | rfl | hi : i = 0 ∨ i = 1 ∨ 2 ≤ i := by omega
    · simp
    · simpa using hA a ha g (by simpa using hg)
    · simp_all [show i ≠ 0 by omega, show i ≠ 1 by omega]
