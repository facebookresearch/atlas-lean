/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Transfer

/-!
# The cyclic Sylow case

Burnside transfer takes values in a cyclic group and has kernel of odd order, so its
kernel contains every commutator, not just commutators with the distinguished involution.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

/-- **Cyclic Sylow case of the $Z^*$-theorem.** If a finite group $G$ contains an element
$t\ne1$ with $t^2=1$ and has a cyclic Sylow $2$-subgroup, then there is a normal subgroup
$N$ of odd order containing $gtg^{-1}t^{-1}$ for all $g\in G$. The witness is the kernel
of transfer to the cyclic Sylow subgroup.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, p. 325, following Lemma 15.4)][dade1971blocknotes]. -/
public theorem exists_odd_normal_of_cyclic_sylow {G : Type*} [Group G] [Finite G]
    (t : G) (ht1 : t ≠ 1) (ht2 : t * t = 1) (P : Sylow 2 G) (hP : IsCyclic P) :
    ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧
      ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N := by
  have hord : orderOf t = 2 := orderOf_eq_prime (by simpa only [sq] using ht2) ht1
  have hmin := (Nat.minFac_eq_two_iff (Nat.card G)).mpr (hord ▸ orderOf_dvd_natCard t)
  let f := MonoidHom.transferSylow P (hP.normalizer_le_centralizer hmin)
  refine ⟨f.ker, inferInstance, ?_, fun g ↦ ?_⟩
  · exact Nat.not_even_iff_odd.mp fun he ↦
      MonoidHom.not_dvd_card_ker_transferSylow P _ (even_iff_two_dvd.mp he)
  · change f (g * t * g⁻¹ * t⁻¹) = 1
    simp only [map_mul, map_inv]
    rw [IsMulCommutative.is_comm.comm (f g) (f t), mul_assoc (f t), mul_inv_cancel, mul_one,
      mul_inv_cancel]

end MathlibExt.GroupTheory.GlaubermanZStar
