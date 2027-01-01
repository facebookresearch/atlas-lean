/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CyclicPairDerived.PairReduction
public import MathlibExt.GroupTheory.CyclicPairDerived.DerivedWords
import Mathlib.Tactic

/-!
# Third derived words in a reduced action

In a reduced action the anticommutator of two commutator differences
is an integer multiple of their sum and is killed by that integer.
Bézout's identity applied to two squared coefficients shows that the
product of any two such anticommutators vanishes. Expanding a third
derived word expresses its difference as an integer linear combination
of these anticommutators.
-/

open scoped commutatorElement

namespace MathlibExt.GroupTheory.CyclicPairDerived

variable {R : Type*} [Ring R]

private theorem square_gcd (a b : ℤ) :
    (↑((a ^ 2).gcd (b ^ 2)) : ℤ) ∣ a * b := by
  rw [Int.gcd_def, Int.natAbs_pow, Int.natAbs_pow, Nat.pow_gcd_pow, Nat.cast_pow,
    sq, ← Int.gcd_def]
  exact mul_dvd_mul (Int.gcd_dvd_left _ _) (Int.gcd_dvd_right _ _)

private theorem scaled_product {u v x y : R} {a b : ℤ}
    (hu : u = a • x) (ha : a • u = 0) (hv : v = b • y) (hb : b • v = 0) :
    u * v = 0 := by
  obtain ⟨k, hk⟩ := square_gcd a b
  have h₁ : (a ^ 2) • (x * y) = 0 := by
    rw [← smul_mul_assoc, sq, mul_smul, ← hu, ha, zero_mul]
  have h₂ : (b ^ 2) • (x * y) = 0 := by
    rw [← mul_smul_comm, sq, mul_smul, ← hv, hb, mul_zero]
  rw [hu, hv, smul_mul_assoc, mul_smul_comm, ← mul_smul, hk, Int.gcd_eq_gcd_ab,
    mul_comm _ k, mul_smul, add_smul, mul_comm (a ^ 2), mul_comm (b ^ 2),
    mul_smul, mul_smul, h₁, h₂, smul_zero, smul_zero, add_zero, smul_zero]

variable {G : Type*} [Group G] {ρ : G →* R}

private def symmProd (u v : R) := u * v + v * u

private theorem symm_mul (q : Reduced ρ) {a b c d : G}
    (ha : a ∈ commutatorSet G) (hb : b ∈ commutatorSet G)
    (hc : c ∈ commutatorSet G) (hd : d ∈ commutatorSet G) :
    symmProd (diff ρ a) (diff ρ b) * symmProd (diff ρ c) (diff ρ d) = 0 := by
  obtain ⟨_, h₁, h₂⟩ := q.anticommutator ha hb
  obtain ⟨_, h₃, h₄⟩ := q.anticommutator hc hd
  exact scaled_product h₁ h₂ h₃ h₄

private theorem maps_triple (q : Reduced ρ) (f : R →+ R)
    (hf : ∀ a ∈ commutatorSet G, ∀ b ∈ commutatorSet G,
      f (symmProd (diff ρ a) (diff ρ b)) = 0)
    {a b c : G} (ha : a ∈ commutatorSet G) (hb : b ∈ commutatorSet G)
    (hc : c ∈ commutatorSet G) :
    f (symmProd (diff ρ a) (symmProd (diff ρ b) (diff ρ c))) = 0 := by
  obtain ⟨t, ht, _⟩ := q.anticommutator hb hc
  have he : symmProd (diff ρ a) (symmProd (diff ρ b) (diff ρ c)) =
      t • (symmProd (diff ρ a) (diff ρ b) + symmProd (diff ρ a) (diff ρ c)) := by
    unfold symmProd
    rw [ht, mul_smul_comm, smul_mul_assoc, ← smul_add, mul_add, add_mul]
    congr 1
    abel
  rw [he, map_zsmul, map_add, hf _ ha _ hb, hf _ ha _ hc, add_zero, smul_zero]

private theorem maps_third (q : Reduced ρ) (f : R →+ R)
    (hf : ∀ a ∈ commutatorSet G, ∀ b ∈ commutatorSet G,
      f (symmProd (diff ρ a) (diff ρ b)) = 0)
    {x : G} (hx : x ∈ words G 3) : f (diff ρ x) = 0 := by
  obtain ⟨z, hz, c, hc, rfl⟩ := hx
  rw [q.bracket (words_comm hz) (words_comm hc)]
  obtain ⟨a, ha, b, hb, rfl⟩ := hz
  have ha' := words_comm ha
  have hb' := words_comm hb
  have hc' := words_comm hc
  rw [q.bracket ha' hb']
  have he (u v w : R) : (u * v - v * u) * w - w * (u * v - v * u) =
      symmProd u (symmProd v w) - symmProd v (symmProd u w) := by
    unfold symmProd
    noncomm_ring
  rw [he, map_sub, maps_triple q f hf ha' hb' hc', maps_triple q f hf hb' ha' hc', sub_zero]

/-- In a reduced action the product of the differences for any two
values of the third derived word vanishes. -/
public theorem Reduced.third_mul (q : Reduced ρ) {x y : G}
    (hx : x ∈ words G 3) (hy : y ∈ words G 3) : diff ρ x * diff ρ y = 0 := by
  refine maps_third q (AddMonoidHom.mulRight (diff ρ y)) ?_ hx
  intro a ha b hb
  refine maps_third q (AddMonoidHom.mulLeft (symmProd (diff ρ a) (diff ρ b))) ?_ hy
  exact fun _ hc _ hd ↦ symm_mul q ha hb hc hd

/-- In a reduced action every element of the fourth derived subgroup
maps to one. -/
public theorem Reduced.fourth (q : Reduced ρ) {x : G}
    (hx : x ∈ Subgroup.derivedSeries G 4) : ρ x = 1 := by
  rw [← closure_words] at hx
  suffices Subgroup.closure (words G 4) ≤ ρ.ker from this hx
  refine (Subgroup.closure_le _).mpr ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  change ρ ⁅a, b⁆ = 1
  apply sub_eq_zero.mp
  change diff ρ ⁅a, b⁆ = 0
  rw [q.bracket (words_comm ha) (words_comm hb), q.third_mul ha hb, q.third_mul hb ha,
    sub_zero]

end MathlibExt.GroupTheory.CyclicPairDerived
