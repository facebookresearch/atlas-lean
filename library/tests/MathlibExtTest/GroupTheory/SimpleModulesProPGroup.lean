/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.SimpleModulesProPGroup
import Mathlib.Data.ZMod.Units

#check @ProPGroup.discrete_eq_zero_of_forall_smul_eq_self_imp_eq_zero
#check @ProPGroup.smul_eq_self_and_nonempty_addEquiv_of_simple
#check @ProPGroup.subsingleton_iff_fixedPoints_eq_bot
#check @ProPGroup.smul_sub_mem_and_nonempty_addEquiv_of_simple_quotient
#check @ProPGroup.exists_compositionSeries

-- A finite `2`-group with the discrete topology is a pro-`2` group, so a `2`-primary module over
-- it with no nonzero invariant element is zero.
example {A : Type} [AddCommGroup A] [DistribMulAction (Multiplicative (ZMod 2)) A]
    (hprim : ∀ a : A, ∃ n : ℕ, 2 ^ n • a = 0)
    (hfix : ∀ a : A, (∀ g : Multiplicative (ZMod 2), g • a = a) → a = 0) (a : A) : a = 0 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : TopologicalSpace (Multiplicative (ZMod 2)) := ⊥
  have : DiscreteTopology (Multiplicative (ZMod 2)) := ⟨rfl⟩
  have h2 : IsPGroup 2 (Multiplicative (ZMod 2)) := IsPGroup.of_card (n := 1) (by simp)
  refine ProPGroup.discrete_eq_zero_of_forall_smul_eq_self_imp_eq_zero (p := 2)
    (fun U => h2.to_quotient (U : Subgroup _)) (fun b => isOpen_discrete _) hprim hfix a

-- A finite `p`-primary module over a finite `p`-group has a chain of stable subgroups from `0` to
-- the whole module on whose factors the group acts trivially, each isomorphic to `ℤ/pℤ`.
private theorem exists_series {p : ℕ} [Fact p.Prime] {G A : Type} [Group G] [Finite G]
    (hG : IsPGroup p G) [AddCommGroup A] [Finite A] [DistribMulAction G A]
    (hprim : ∀ a : A, ∃ n : ℕ, p ^ n • a = 0) :
    ∃ (n : ℕ) (s : Fin (n + 1) → AddSubgroup A), s 0 = ⊥ ∧ s (Fin.last n) = ⊤ ∧
      ∀ i : Fin n, (∀ g : G, ∀ x ∈ s i.succ, g • x - x ∈ s i.castSucc) ∧
        Nonempty ((s i.succ ⧸ (s i.castSucc).addSubgroupOf (s i.succ)) ≃+ ZMod p) := by
  let _ : TopologicalSpace G := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  obtain ⟨n, s, h0, hn, -, hs⟩ := ProPGroup.exists_compositionSeries (p := p) (G := G) (A := A)
    (fun U => hG.to_quotient (U : Subgroup _)) (fun b => isOpen_discrete _) hprim
  exact ⟨n, s, h0, hn, fun i => (hs i).2.2⟩

-- The nontrivial action of `{±1}` on `ℤ/4ℤ` by sign is an instance.
example : ∃ (n : ℕ) (s : Fin (n + 1) → AddSubgroup (ZMod 4)), s 0 = ⊥ ∧ s (Fin.last n) = ⊤ ∧
    ∀ i : Fin n, (∀ g : ℤˣ, ∀ x ∈ s i.succ, g • x - x ∈ s i.castSucc) ∧
      Nonempty ((s i.succ ⧸ (s i.castSucc).addSubgroupOf (s i.succ)) ≃+ ZMod 2) :=
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exists_series (IsPGroup.of_card (n := 1) (by simp)) fun a => ⟨2, by revert a; decide⟩

example : ((-1 : ℤˣ) • (1 : ZMod 4)) ≠ 1 := by decide
