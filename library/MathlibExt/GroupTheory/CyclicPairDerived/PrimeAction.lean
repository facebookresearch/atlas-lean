/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CyclicPairDerived.FifthAction
import Mathlib.Tactic

/-!
# Fixed points at prime exponent

Consider conjugation on a nontrivial normal abelian subgroup killed
by a prime in a finite group satisfying `PairPowers`. Commutator
differences square to zero and anticommute. For two-torsion they
vanish. For odd primes we can cancel two and use the anticommutator
identity for reduced actions. These relations give a common nonzero
fixed point of the commutators.
-/

open scoped IsMulCommutative commutatorElement

namespace MathlibExt.GroupTheory.CyclicPairDerived

variable {G A : Type*} [Group G] [AddCommGroup A] {p : ℕ}

private theorem cancel_scalar (hp : p.Prime) (ha : ∀ a : A, (p : ℤ) • a = 0)
    {k : ℤ} (hk : ¬(p : ℤ) ∣ k) {f : AddMonoid.End A} (hf : k • f = 0) : f = 0 := by
  obtain ⟨r, s, hrs⟩ := (Nat.prime_iff_prime_int.mp hp).coprime_iff_not_dvd.mpr hk
  have he : (p : ℤ) • f = 0 := by ext1 a; exact ha (f a)
  calc
    f = (r * p + s * k) • f := by rw [hrs, one_smul]
    _ = 0 := by
      rw [add_smul, mul_smul, mul_smul, he, hf]
      ext1 a
      simp

variable (H : Subgroup G) [H.Normal] [IsMulCommutative H] [Finite H]

private theorem relations (h : PairPowers G) (hp : p.Prime)
    (ha : ∀ a : Additive H, (p : ℤ) • a = 0) :
    SquareZero (action H) ∧ ∀ x ∈ commutatorSet G, ∀ y ∈ commutatorSet G,
      diff (action H) x * diff (action H) y + diff (action H) y * diff (action H) x = 0 := by
  have q : Quadratic (action H) := action_scalar h H
  by_cases he : p = 2
  · subst p
    have hz (x : G) (hx : x ∈ commutatorSet G) : diff (action H) x = 0 := by
      ext1 a
      exact sub_eq_zero.mpr (q.fixes_two hx (ha a))
    exact ⟨fun x hx ↦ by rw [hz x hx, zero_mul], fun x hx _ _ ↦ by
      rw [hz x hx, zero_mul, mul_zero, zero_add]⟩
  have h2 : ¬(p : ℤ) ∣ 2 := by
    exact_mod_cast (mt (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp he)
  have z : SquareZero (action H) := by
    rintro _ ⟨a, b, rfl⟩
    exact cancel_scalar hp ha h2 (twice_square H h a b)
  have r : Reduced (action H) :=
    ⟨q, z, fun _ hx _ hy ↦ cancel_scalar hp ha h2 (twice_triple q z hx hy)⟩
  refine ⟨z, ?_⟩
  intro x hx y hy
  obtain ⟨t, ht, ht'⟩ := r.anticommutator hx hy
  by_cases hd : (p : ℤ) ∣ t
  · obtain ⟨m, rfl⟩ := hd
    rw [ht, mul_smul]
    ext1 a
    exact ha _
  · exact cancel_scalar hp ha hd ht'

private theorem common_kernel [Nontrivial A] (ρ : G →* AddMonoid.End A)
    (hz : SquareZero ρ) (hr : ∀ x ∈ commutatorSet G, ∀ y ∈ commutatorSet G,
      diff ρ x * diff ρ y + diff ρ y * diff ρ x = 0)
    (s : Finset G) (hs : ∀ x ∈ s, x ∈ commutatorSet G) :
    ∃ a : A, a ≠ 0 ∧ ∀ x ∈ s, diff ρ x a = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    exact ⟨a, ha, by simp⟩
  | @insert x s _ ih =>
    rw [Finset.forall_mem_insert] at hs
    obtain ⟨a, ha, hfix⟩ := ih hs.2
    by_cases he : diff ρ x a = 0
    · exact ⟨a, ha, by rw [Finset.forall_mem_insert]; exact ⟨he, hfix⟩⟩
    refine ⟨diff ρ x a, he, ?_⟩
    rw [Finset.forall_mem_insert]
    refine ⟨DFunLike.congr_fun (hz x hs.1) a, ?_⟩
    intro y hy
    have hxy : diff ρ y (diff ρ x a) + diff ρ x (diff ρ y a) = 0 :=
      DFunLike.congr_fun (hr y (hs.2 y hy) x hs.1) a
    rwa [hfix y hy, map_zero, add_zero] at hxy

/-- In a finite group satisfying `PairPowers`, the commutators fix a
common nonzero vector in any nontrivial normal abelian subgroup
annihilated by a prime. -/
public theorem common_fixed [Finite G] [Nontrivial H] (h : PairPowers G) (hp : p.Prime)
    (ha : ∀ a : Additive H, (p : ℤ) • a = 0) :
    ∃ a : Additive H, a ≠ 0 ∧ ∀ x ∈ commutatorSet G, action H x a = a := by
  classical
  obtain ⟨hz, hr⟩ := relations H h hp ha
  have hf := (commutatorSet G).toFinite
  obtain ⟨a, ha, hfix⟩ := common_kernel (action H) hz hr hf.toFinset
    (fun _ hx ↦ hf.mem_toFinset.mp hx)
  exact ⟨a, ha, fun _ hx ↦ sub_eq_zero.mp (hfix _ (hf.mem_toFinset.mpr hx))⟩

end MathlibExt.GroupTheory.CyclicPairDerived
