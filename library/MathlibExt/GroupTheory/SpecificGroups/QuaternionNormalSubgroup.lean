/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion

/-! # Normal subgroups outside the standard cyclic subgroup of a generalized quaternion group -/

namespace QuaternionGroup

private theorem conj_a_one_of_not_mem_zpowers {m : ℕ} [NeZero m] {g : QuaternionGroup m}
    (hg : g ∉ Subgroup.zpowers (a 1)) : g * a 1 * g⁻¹ = (a 1)⁻¹ := by
  cases g with
  | a i =>
    apply (hg ?_).elim
    refine Subgroup.mem_zpowers_iff.mpr ⟨(i.val : ℤ), ?_⟩
    rw [zpow_natCast, a_one_pow, ZMod.natCast_zmod_val]
  | xa i =>
    rw [mul_inv_eq_iff_eq_mul, eq_inv_mul_iff_mul_eq]
    simp

/-- **Normal subgroups meeting the other quaternion coset contain the even powers.**
In $Q_{2^n}$ with $n \ge 4$, let $x$ generate the standard cyclic subgroup of index two.
If a normal subgroup $N$ is not contained in $\langle x\rangle$, then
$\langle x^2\rangle \le N$. We write $n=k+4$, so $k=0$ gives $Q_{16}$.

Source: [K. Conrad, *Generalized quaternions* (§3, Theorem 3.2(4), pp. 2–3;
§4, proof of Corollary 4.5, p. 6)][conradGenquat]. -/
public theorem zpowers_sq_le_of_normal_not_le_zpowers (k : ℕ)
    (N : Subgroup (QuaternionGroup (2 ^ (k + 2)))) [hN : N.Normal]
    (hout : ¬ N ≤ Subgroup.zpowers (a 1)) : Subgroup.zpowers ((a 1) ^ 2) ≤ N := by
  obtain ⟨g, hg, hcoset⟩ := IsConcreteLE.not_le_iff_exists.mp hout
  have hconj := conj_a_one_of_not_mem_zpowers hcoset
  have hprod := N.mul_mem hg (hN.conj_mem _ (N.inv_mem hg) (a 1))
  rw [← mul_assoc g, ← mul_assoc g, hconj] at hprod
  apply Subgroup.zpowers_le.mpr
  exact N.inv_mem_iff.mp (by simpa only [pow_two, mul_inv_rev] using hprod)

end QuaternionGroup
