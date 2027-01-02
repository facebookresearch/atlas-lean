/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-!
# Squaring the cyclic generator in a generalized quaternion group
-/

namespace QuaternionGroup

private theorem exists_xa_of_notMem_zpowers {G : Type*} [instG : Group G] {m : ℕ} [hm : NeZero m]
    (e : G ≃* QuaternionGroup m) {x g : G} (hx : e x = a 1) (hg : g ∉ Subgroup.zpowers x) :
    ∃ i, e g = xa i := by
  cases he : e g with
  | xa i => exact ⟨i, rfl⟩
  | a i =>
    exfalso
    apply hg
    refine Subgroup.mem_zpowers_iff.mpr ⟨(i.val : ℤ), e.injective ?_⟩
    rw [zpow_natCast, map_pow, hx, a_one_pow, ZMod.natCast_zmod_val, he]

/-- **Quaternion relations for the even-power generator and an element in the other coset.**
Identify $G$ with $Q_{2^n}$ for $n\ge 4$, let $x$ be its standard cyclic generator and put
$u=x^2$. For every $g\notin\langle x\rangle$, the order of $u$ is $2^{n-2}$, and
$g^4=1$, $gug^{-1}=u^{-1}$ and $g^2=u^{2^{n-3}}$.

Source: [K. Conrad, *Generalized quaternions* (§3, Theorems 3.2–3.3, pp. 2–3;
§4, proofs of Theorem 4.2(1) and Corollary 4.5, pp. 5–6)][conradGenquat]. -/
public theorem even_power_coset_relations {G : Type*} [instG : Group G] {n : ℕ} (hn : 4 ≤ n)
    (e : G ≃* QuaternionGroup (2 ^ (n - 2))) {x u g : G} (hx : e x = a 1) (hu : u = x ^ 2)
    (hg : g ∉ Subgroup.zpowers x) :
    orderOf u = 2 ^ (n - 2) ∧ g ^ 4 = 1 ∧ g * u * g⁻¹ = u⁻¹ ∧ g ^ 2 = u ^ (2 ^ (n - 3)) := by
  obtain ⟨i, hi⟩ := exists_xa_of_notMem_zpowers e hx hg
  have horder : orderOf x = 2 * 2 ^ (n - 2) := by rw [← e.orderOf_eq, hx, orderOf_a_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hu, orderOf_pow_of_dvd (by decide : 2 ≠ 0) (horder ▸ dvd_mul_right 2 _), horder,
      Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  · apply e.injective
    rw [map_pow, hi, xa_pow_four, map_one]
  · rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
    apply e.injective
    simp only [map_mul, hu, map_pow, hx, hi, a_one_pow, xa_mul_a, a_mul_xa, add_sub_cancel_right]
  · have hexp : 2 * 2 ^ (n - 3) = 2 ^ (n - 2) := by
      conv_rhs => rw [show n - 2 = n - 3 + 1 by omega, pow_succ']
    apply e.injective
    rw [hu, ← pow_mul, hexp, map_pow, hi, xa_sq, map_pow, hx, a_one_pow]

end QuaternionGroup
