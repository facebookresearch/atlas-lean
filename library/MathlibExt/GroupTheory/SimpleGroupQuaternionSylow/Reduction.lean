/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Isolation

/-!
# Reduction to the isolated-involution theorem

The odd normal subgroup in the conclusion of the isolated-involution theorem is
trivial in a simple group of even order. A central involution then generates the
whole group, contradicting the size of its Sylow subgroup.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

private theorem card_eq_two_of_central_mod_odd {G : Type*} [Group G]
    [IsSimpleGroup G] {t : G} (ht : orderOf t = 2) (N : Subgroup G) [N.Normal]
    (hodd : Odd (Nat.card N)) (hN : ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N) : Nat.card G = 2 := by
  have hdvd : 2 ∣ Nat.card G := ht ▸ orderOf_dvd_natCard t
  have hbot : N = ⊥ := (Subgroup.Normal.eq_bot_or_eq_top N).resolve_right fun he ↦ by
    rw [he, Subgroup.card_top] at hodd
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr hdvd)
  have hcentral : t ∈ Subgroup.center G := by
    apply Subgroup.mem_center_iff.mpr
    intro g
    have hc := hN g
    simpa only [hbot, Subgroup.mem_bot, mul_inv_eq_iff_eq_mul, one_mul] using hc
  have normalPowers : (Subgroup.zpowers t).Normal :=
    Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hcentral)
  have htop : Subgroup.zpowers t = ⊤ :=
    (Subgroup.Normal.eq_bot_or_eq_top _).resolve_left fun he ↦ by
      simpa [he, ht] using (Nat.card_zpowers t)
  simpa only [htop, Subgroup.card_top, ht] using Nat.card_zpowers t

/-- **Reduction to the isolated-involution theorem.** Suppose $G$ is a finite simple group with a
Sylow $2$-subgroup isomorphic to $Q_8^k$ for some $k>0$. If every involution $t$ whose only
commuting conjugate is itself is central modulo some normal subgroup of odd order, then these
hypotheses are contradictory.

Source: [G. Glauberman, *Subgroups of finite groups*
(Theorem 3 and its application on p. 4)][glauberman1967subgroups]. -/
public theorem refute_of_isolated_involution_theorem {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (P : Sylow 2 G) {k : ℕ} (hk : 0 < k)
    (e : (P : Subgroup G) ≃* (Fin k → QuaternionGroup 2))
    (hstar : ∀ t : G, t ≠ 1 → t * t = 1 →
      (∀ g : G, g * t * g⁻¹ * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t) →
      ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N) : False := by
  obtain ⟨t, ht, hlocal⟩ := exists_isolated_of_quaternion_sylow P hk e
  obtain ⟨hsq, hne⟩ := orderOf_eq_prime_iff.mp ht
  obtain ⟨N, hnormal, hodd, hN⟩ := hstar t hne (by simpa only [sq] using hsq) hlocal
  have hG := card_eq_two_of_central_mod_odd ht N hodd hN
  have hcard : Nat.card (P : Subgroup G) = 8 ^ k := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
    simp [QuaternionGroup.card]
  have hle := Nat.le_of_dvd (Nat.card_pos (α := G)) (P : Subgroup G).card_subgroup_dvd_card
  rw [hG, hcard] at hle
  have hlower : 8 ^ 1 ≤ 8 ^ k := Nat.pow_le_pow_right (by decide) hk
  omega

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
