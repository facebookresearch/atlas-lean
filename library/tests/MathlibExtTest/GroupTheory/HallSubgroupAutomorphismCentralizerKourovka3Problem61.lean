/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.HallSubgroupAutomorphismCentralizerKourovka3Problem61
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.GroupTheory.SpecificGroups.ZGroup
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Tests for `MathlibExt.GroupTheory.HallSubgroupAutomorphismCentralizerKourovka3Problem61`

The theorem is applied to three automorphisms, and in each case the order and the index of the
resulting Hall subgroup of the centralizer are computed. In every case the given Hall subgroup is
not contained in the centralizer, or the centralizer is not a `π`-group.

* An inner automorphism of order `3` of the dihedral group of order `30`, with `π = {2, 3}`: the
  centralizer has order `15` and its Hall subgroup has order `3`.
* The automorphism `scale 11` of order `2` of the same group, with `π = {2, 3}`: the centralizer
  has order `10` and its Hall subgroup has order `2`.
* An automorphism of order `2` of the cyclic group of order `105`, with `π = {2, 3, 5}`, where the
  order of the automorphism does not divide the order of the group: the centralizer has order `21`
  and its Hall subgroup has order `3`.
-/

namespace MathlibExtTest.GroupTheory.HallSubgroupAutomorphismCentralizerKourovka3Problem61

open MathlibExt.GroupTheory.DPiHallIntersectionKourovka18Problem31Wanted
open MathlibExt.GroupTheory.HallSubgroupAutomorphismCentralizerKourovka3Problem61Wanted

/-- If the order of `C` is the product of a `π`-number `a` and a number `b` without prime divisors
in `π`, then a Hall `π`-subgroup of `C` has order `a` and index `b`. -/
private theorem card_eq_of_isHall {C : Type} [Group C] [Finite C] {π : Set ℕ} {K : Subgroup C}
    (hK : IsHallPiSubgroup π K) {a b : ℕ} (hC : Nat.card C = a * b)
    (ha : ∀ q : ℕ, q.Prime → q ∣ a → q ∈ π) (hb : ∀ q : ℕ, q.Prime → q ∣ b → q ∉ π) :
    Nat.card K = a ∧ K.index = b := by
  have h := K.card_mul_index
  rw [hC] at h
  have h1 : Nat.card K ∣ a :=
    (Nat.coprime_of_dvd fun q hq h1 h2 => hb q hq h2 (hK.1 q hq h1)).dvd_of_dvd_mul_right
      (h ▸ Dvd.intro _ rfl)
  have h2 : a ∣ Nat.card K :=
    (Nat.coprime_of_dvd fun q hq h1 h2 => hK.2 q hq h2 (ha q hq h1)).dvd_of_dvd_mul_right
      (h ▸ Dvd.intro _ rfl)
  have h3 := Nat.dvd_antisymm h1 h2
  refine ⟨h3, ?_⟩
  rw [h3] at h
  exact Nat.eq_of_mul_eq_mul_left (h3 ▸ Nat.card_pos) h

/-- The theorem for a Hall subgroup of squarefree order, whose Sylow subgroups are cyclic, with the
order and the index of the Hall subgroup of the centralizer read off from the order of the
centralizer. -/
private theorem exists_hall_of_squarefree {G : Type} [Group G] [Finite G] {π : Set ℕ} {p : ℕ}
    (σ : MulAut G) (hp : p.Prime) (hpπ : p ∈ π) (hσ : orderOf σ = p) (H : Subgroup G)
    (hH : IsHallPiSubgroup π H) (hsq : Squarefree (Nat.card H)) {a b : ℕ}
    (hC : Nat.card ((σ : G →* G).eqLocus (MonoidHom.id G)) = a * b)
    (ha : ∀ q : ℕ, q.Prime → q ∣ a → q ∈ π) (hb : ∀ q : ℕ, q.Prime → q ∣ b → q ∉ π) :
    ∃ K : Subgroup ((σ : G →* G).eqLocus (MonoidHom.id G)),
      IsHallPiSubgroup π K ∧ Nat.card K = a ∧ K.index = b := by
  obtain ⟨K, hK⟩ := automorphismCentralizerHasHallSubgroup_holds G π p σ hp hpπ hσ
    ⟨H, hH, (IsZGroup.of_squarefree hsq).isZGroup⟩
  exact ⟨K, hK, card_eq_of_isHall hK hC ha hb⟩

/-- The order of a fixed point subgroup, as the number of fixed points. -/
private theorem card_eqLocus {G : Type} [Group G] [Fintype G] [DecidableEq G] (σ : MulAut G) :
    Nat.card ((σ : G →* G).eqLocus (MonoidHom.id G)) = Fintype.card {g : G // σ g = g} := by
  rw [← Nat.card_eq_fintype_card]
  exact Nat.card_congr (Equiv.subtypeEquivRight fun _ => Iff.rfl)

/-- A prime divisor of a prime is equal to it. -/
private theorem eq_of_prime_dvd {q l : ℕ} (hq : q.Prime) (hl : l.Prime) (h : q ∣ l) : q = l :=
  (Nat.prime_dvd_prime_iff_eq hq hl).mp h

/-! ### The dihedral group of order `30` -/

/-- The automorphism of the dihedral group of order `30` that multiplies the parameters of the
rotations and the reflections by `k`, where `k * k = 1`. -/
private def scale (k : ZMod 15) (hk : k * k = 1) : MulAut (DihedralGroup 15) :=
  { toFun := fun
      | .r i => .r (k * i)
      | .sr i => .sr (k * i)
    invFun := fun
      | .r i => .r (k * i)
      | .sr i => .sr (k * i)
    left_inv := by rintro (i | i) <;> simp [← mul_assoc, hk]
    right_inv := by rintro (i | i) <;> simp [← mul_assoc, hk]
    map_mul' := by
      rintro (i | i) (j | j) <;> simp [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr,
        DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr, mul_add, mul_sub] }

/-- The subgroup of order `6`: the fixed points of `scale 4`. -/
private def six : Subgroup (DihedralGroup 15) :=
  ((scale 4 (by decide) : MulAut (DihedralGroup 15)) : DihedralGroup 15 →* DihedralGroup 15).eqLocus
    (MonoidHom.id _)

private theorem card_six : Nat.card six = 6 := by
  rw [six, card_eqLocus]
  decide +kernel

private theorem index_six : six.index = 5 := by
  have h := six.card_mul_index
  rw [card_six, DihedralGroup.nat_card] at h
  omega

/-- `six` is a Hall `{2, 3}`-subgroup of the dihedral group of order `30`. -/
private theorem isHall_six : IsHallPiSubgroup {2, 3} six := by
  refine ⟨fun q hq hd => ?_, fun q hq hd => ?_⟩
  · rw [card_six, show (6 : ℕ) = 2 * 3 from rfl, hq.dvd_mul] at hd
    exact hd.imp (eq_of_prime_dvd hq (by norm_num)) (eq_of_prime_dvd hq (by norm_num))
  · rw [index_six] at hd
    rw [eq_of_prime_dvd hq (by norm_num) hd]
    simp

private theorem squarefree_card_six : Squarefree (Nat.card six) := by
  rw [card_six, show (6 : ℕ) = 2 * 3 from rfl,
    Nat.squarefree_mul ((Nat.coprime_primes Nat.prime_two Nat.prime_three).mpr (by norm_num))]
  exact ⟨Nat.prime_two.squarefree, Nat.prime_three.squarefree⟩

-- Conjugation by a rotation of order `3`: the centralizer is the rotation subgroup, of order `15`.
example : ∃ K : Subgroup (((MulAut.conj (DihedralGroup.r 5) : MulAut (DihedralGroup 15)) :
    DihedralGroup 15 →* DihedralGroup 15).eqLocus (MonoidHom.id _)),
    IsHallPiSubgroup {2, 3} K ∧ Nat.card K = 3 ∧ K.index = 5 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  refine exists_hall_of_squarefree (MulAut.conj (DihedralGroup.r 5)) Nat.prime_three (by simp)
    (orderOf_eq_prime ?_ ?_) six isHall_six squarefree_card_six ?_ (fun q hq hd => ?_)
    (fun q hq hd => ?_)
  · rw [← map_pow, show (DihedralGroup.r 5 : DihedralGroup 15) ^ 3 = 1 by decide, map_one]
  · intro h
    exact absurd (DFunLike.congr_fun h (DihedralGroup.sr 0)) (by decide)
  · rw [card_eqLocus]
    decide +kernel
  · exact Or.inr (eq_of_prime_dvd hq (by norm_num) hd)
  · rw [eq_of_prime_dvd hq (by norm_num) hd]
    simp

-- The automorphism `scale 11` of order `2`: the centralizer has order `10`.
example : ∃ K : Subgroup (((scale 11 (by decide) : MulAut (DihedralGroup 15)) :
    DihedralGroup 15 →* DihedralGroup 15).eqLocus (MonoidHom.id _)),
    IsHallPiSubgroup {2, 3} K ∧ Nat.card K = 2 ∧ K.index = 5 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine exists_hall_of_squarefree (scale 11 (by decide)) Nat.prime_two (by simp)
    (orderOf_eq_prime (MulEquiv.ext ?_) ?_) six isHall_six squarefree_card_six ?_
    (fun q hq hd => ?_) (fun q hq hd => ?_)
  · rw [pow_two]
    decide
  · intro h
    exact absurd (DFunLike.congr_fun h (DihedralGroup.r 1)) (by decide)
  · rw [card_eqLocus]
    decide +kernel
  · exact Or.inl (eq_of_prime_dvd hq (by norm_num) hd)
  · rw [eq_of_prime_dvd hq (by norm_num) hd]
    simp

/-! ### The cyclic group of order `105` -/

/-- Multiplication by `64` on the cyclic group of order `105`, an automorphism of order `2`. -/
private def mulSixtyFour : MulAut (Multiplicative (ZMod 105)) :=
  { toFun := fun x => .ofAdd (64 * x.toAdd)
    invFun := fun x => .ofAdd (64 * x.toAdd)
    left_inv := fun x => by
      change Multiplicative.ofAdd (64 * (64 * x.toAdd)) = x
      rw [← mul_assoc, show (64 * 64 : ZMod 105) = 1 by decide, one_mul]
      rfl
    right_inv := fun x => by
      change Multiplicative.ofAdd (64 * (64 * x.toAdd)) = x
      rw [← mul_assoc, show (64 * 64 : ZMod 105) = 1 by decide, one_mul]
      rfl
    map_mul' := fun x y => by
      change Multiplicative.ofAdd (64 * (x.toAdd + y.toAdd)) = _
      rw [mul_add]
      rfl }

/-- The subgroup of order `15`, generated by `7`. -/
private def fifteen : Subgroup (Multiplicative (ZMod 105)) :=
  Subgroup.zpowers (Multiplicative.ofAdd 7)

private theorem card_fifteen : Nat.card fifteen = 15 := by
  rw [fifteen, Nat.card_zpowers, orderOf_ofAdd_eq_addOrderOf,
    show (7 : ZMod 105) = ((7 : ℕ) : ZMod 105) from rfl, ZMod.addOrderOf_coe' 105 (by norm_num)]
  decide

private theorem index_fifteen : fifteen.index = 7 := by
  have h := fifteen.card_mul_index
  rw [card_fifteen, Nat.card_congr Multiplicative.toAdd, Nat.card_zmod] at h
  omega

-- An automorphism of order `2` of a group of odd order: the centralizer has order `21`.
example : ∃ K : Subgroup ((mulSixtyFour : Multiplicative (ZMod 105) →*
    Multiplicative (ZMod 105)).eqLocus (MonoidHom.id _)),
    IsHallPiSubgroup {2, 3, 5} K ∧ Nat.card K = 3 ∧ K.index = 7 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  refine exists_hall_of_squarefree mulSixtyFour Nat.prime_two (by simp)
    (orderOf_eq_prime (MulEquiv.ext ?_) ?_) fifteen ⟨fun q hq hd => ?_, fun q hq hd => ?_⟩ ?_ ?_
    (fun q hq hd => ?_) (fun q hq hd => ?_)
  · rw [pow_two]
    decide +kernel
  · intro h
    exact absurd (DFunLike.congr_fun h (Multiplicative.ofAdd 1)) (by decide)
  · rw [card_fifteen, show (15 : ℕ) = 3 * 5 from rfl, hq.dvd_mul] at hd
    exact Or.inr (hd.imp (eq_of_prime_dvd hq (by norm_num)) (eq_of_prime_dvd hq (by norm_num)))
  · rw [index_fifteen] at hd
    rw [eq_of_prime_dvd hq (by norm_num) hd]
    simp
  · rw [card_fifteen, show (15 : ℕ) = 3 * 5 from rfl,
      Nat.squarefree_mul ((Nat.coprime_primes Nat.prime_three Nat.prime_five).mpr (by norm_num))]
    exact ⟨Nat.prime_three.squarefree, Nat.prime_five.squarefree⟩
  · rw [card_eqLocus]
    decide +kernel
  · exact Or.inr (Or.inl (eq_of_prime_dvd hq (by norm_num) hd))
  · rw [eq_of_prime_dvd hq (by norm_num) hd]
    simp

end MathlibExtTest.GroupTheory.HallSubgroupAutomorphismCentralizerKourovka3Problem61
