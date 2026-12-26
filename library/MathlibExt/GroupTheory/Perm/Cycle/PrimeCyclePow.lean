/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Perm.Cycle.Factors

/-!
# Prime cycles in powers of permutations

If some power `σ ^ m` of a permutation is a cycle of prime length `p`, then `σ` itself has a cycle of
length `p`, and no other cycle of `σ` has length divisible by `p`.

## Main declarations

* `Equiv.Perm.exists_mem_cycleFactorsFinset_card_eq_prime_of_isCycle_pow`
-/

@[expose] public section

open Equiv.Perm Finset

namespace Equiv.Perm

/-- If `σ ^ m` is a cycle with support of prime size `p`, then `σ` has a cycle factor `c` with support of
size `p`, and every other cycle factor has support size not divisible by `p`. -/
theorem exists_mem_cycleFactorsFinset_card_eq_prime_of_isCycle_pow {α : Type*} [DecidableEq α]
    [Fintype α]
    (σ : Equiv.Perm α) (p : ℕ) (hp : Nat.Prime p)
    (m : ℕ) (hm : (σ ^ m).IsCycle) (hcard : (σ ^ m).supportFinset.card = p) :
    ∃ c ∈ σ.cycleFactorsFinset, c.supportFinset.card = p ∧
      ∀ d ∈ σ.cycleFactorsFinset, d ≠ c → ¬(p ∣ d.supportFinset.card) := by
  have hsupp_ne : (σ ^ m).supportFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, ne_eq, support_eq_empty_iff]
    exact hm.ne_one
  obtain ⟨x, hx_sm⟩ := hsupp_ne
  have hx_σ : x ∈ σ.supportFinset := support_pow_le σ m hx_sm
  set c := σ.cycleOf x with hc_def
  have hc_mem : c ∈ σ.cycleFactorsFinset :=
    cycleOf_mem_cycleFactorsFinset_iff.mpr hx_σ
  have hc_cycle : c.IsCycle := (mem_cycleFactorsFinset_iff.mp hc_mem).1
  have hsupp_le : (σ ^ m).supportFinset ≤ c.supportFinset := by
    intro y hy
    have hsame : σ.SameCycle x y := by
      have hsc := hm.sameCycle (mem_supportFinset_iff.mp hx_sm) (mem_supportFinset_iff.mp hy)
      exact hsc.of_pow
    rw [hc_def, mem_supportFinset_cycleOf_iff]
    exact ⟨hsame, hx_σ⟩
  have hcm_eq : c ^ m = σ ^ m := by
    ext y
    by_cases hy : y ∈ c.supportFinset
    · have hsame : σ.SameCycle x y := by
        rw [hc_def, mem_supportFinset_cycleOf_iff] at hy
        exact hy.1
      have heq_cycleOf : σ.cycleOf y = c := by
        rw [hc_def]
        exact (SameCycle.symm hsame).cycleOf_eq
      change (c ^ m) y = (σ ^ m) y
      rw [← heq_cycleOf]
      exact (cycleOf_pow_apply_self σ y m)
    · have hy_not_sm : y ∉ (σ ^ m).supportFinset := fun h => hy (hsupp_le h)
      rw [show (σ ^ m) y = y from notMem_support.mp hy_not_sm]
      exact pow_apply_eq_self_of_apply_eq_self (notMem_support.mp hy) m
  have hcop : m.Coprime (orderOf c) := hc_cycle.pow_iff.mp (hcm_eq ▸ hm)
  have hc_card : c.supportFinset.card = p := by
    have h : (c ^ m).supportFinset.card = p := hcm_eq ▸ hcard
    rwa [show (c ^ m).supportFinset = c.supportFinset from
      support_pow_coprime hcop] at h
  refine ⟨c, hc_mem, hc_card, ?_⟩
  intro e he hne
  have he_cycle : e.IsCycle := (mem_cycleFactorsFinset_iff.mp he).1
  have he_disj : Equiv.Perm.Disjoint c e :=
    σ.cycleFactorsFinset_pairwise_disjoint (Finset.mem_coe.mpr hc_mem)
      (Finset.mem_coe.mpr he) (Ne.symm hne)
  have hem_eq_one : e ^ m = 1 := by
    ext a
    simp only [one_apply]
    by_cases ha : a ∈ e.supportFinset
    · have ha_c : a ∉ c.supportFinset := by
        intro hac
        exact absurd ha (Finset.disjoint_left.mp he_disj.disjoint_support hac)
      have ha_sm : a ∉ (σ ^ m).supportFinset := fun h => ha_c (hsupp_le h)
      have hae : σ.cycleOf a = e := (cycle_is_cycleOf ha he).symm
      calc (e ^ m) a = (σ.cycleOf a ^ m) a := by rw [hae]
        _ = (σ ^ m) a := cycleOf_pow_apply_self σ a m
        _ = a := notMem_support.mp ha_sm
    · exact pow_apply_eq_self_of_apply_eq_self (notMem_support.mp ha) m
  have hcard_dvd : e.supportFinset.card ∣ m := by
    have := orderOf_dvd_of_pow_eq_one hem_eq_one
    rwa [he_cycle.orderOf] at this
  have hcop_p : Nat.Coprime m p := by rwa [hc_cycle.orderOf, hc_card] at hcop
  intro hp_dvd
  have hpm : p ∣ m := dvd_trans hp_dvd hcard_dvd
  have h1 : p ∣ 1 := hcop_p ▸ Nat.dvd_gcd hpm dvd_rfl
  exact absurd (Nat.le_of_dvd Nat.one_pos h1) (Nat.not_le.mpr hp.one_lt)

end Equiv.Perm
