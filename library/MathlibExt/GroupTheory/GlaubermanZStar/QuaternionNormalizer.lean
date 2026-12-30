/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.GlaubermanZStar.QuaternionLocal
public import MathlibExt.GroupTheory.GlaubermanZStar.UniqueInvolution
import Mathlib.GroupTheory.Transfer
import Mathlib.Tactic.LinearCombination

/-!
# Odd normal complements in cyclic subgroup normalizers

A central element of order greater than two rules out a noncyclic generalized quaternion
two-group. Applied in the centralizer of a cyclic two-subgroup, this gives a cyclic Sylow
subgroup and allows transfer. The quotient of the normalizer by the centralizer acts by
automorphisms of the cyclic group.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

open QuaternionGroup Subgroup

/-- **Central elements of generalized quaternion groups square to one.** For $n\ge 2$, an
element of the center of the dicyclic group of order $4n$ has square one. In particular the
center contains no element of order four, including when the ambient group has order eight.

Source: Consequence of [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§6, (6.1) and Proposition 6.2)][dade1971blocknotes]. -/
public theorem quaternion_square_of_mem_center {n : ℕ} (hn : 2 ≤ n) {x : QuaternionGroup n}
    (hx : x ∈ center (QuaternionGroup n)) : x ^ 2 = 1 := by
  cases x with
  | a i =>
    have he := xa.inj (mem_center_iff.mp hx (xa 0))
    have hi : i + i = 0 := by
      change 0 + i = 0 - i at he
      linear_combination he
    rw [sq, a_mul_a, hi, a_zero]
  | xa i =>
    have he := xa.inj (mem_center_iff.mp hx (a 1))
    change i - 1 = i + 1 at he
    have hz : (2 : ZMod (2 * n)) = 0 := by linear_combination -he
    have hd : 2 * n ∣ 2 := (ZMod.natCast_eq_zero_iff ..).mp (by simpa using hz)
    have hbad := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega

private theorem unique_pair_in_two_group {G A : Type*} [Group G] [Finite G] [Group A]
    (f : A →* G) (hf : Function.Injective f) (hA : IsPGroup 2 A) (P : Sylow 2 G)
    {n : ℕ} [NeZero n] (e : P ≃* QuaternionGroup n) {x y : A}
    (hx : orderOf x = 2) (hy : orderOf y = 2) : x = y := by
  obtain ⟨Q, hQ⟩ := (hA.of_surjective f.rangeRestrict f.rangeRestrict_surjective).exists_le_sylow
  let j := ((Q.equiv P).trans e).toMonoidHom.comp ((inclusion hQ).comp f.rangeRestrict)
  have hj : Function.Injective j := ((Q.equiv P).trans e).injective.comp
    ((inclusion_injective hQ).comp fun u v h ↦ hf (congrArg Subtype.val h))
  apply hj
  exact (quaternion_order_two_iff.mp ((orderOf_injective j hj x).trans hx)).trans
    (quaternion_order_two_iff.mp ((orderOf_injective j hj y).trans hy)).symm

private theorem cyclic_of_unique_pair_and_center {A : Type*} [Group A] [Finite A]
    (hA : IsPGroup 2 A) (hu : ∀ x y : A, orderOf x = 2 → orderOf y = 2 → x = y)
    {z : A} (hc : z ∈ center A) (hz : 2 < orderOf z) : IsCyclic A := by
  have hn : z ≠ 1 := by rintro rfl; simp at hz
  have ht := orderOf_pow_orderOf_div (orderOf_pos z).ne' (hA.dvd_orderOf hn)
  rcases cyclic_or_quaternion_of_unique_involution hA ht (fun x hx ↦ hu x _ hx ht) with h | ⟨m, ⟨e⟩⟩
  · exact h
  · have hcen : e z ∈ center (QuaternionGroup (2 ^ (m + 1))) := by
      rw [← map_center_eq e]
      exact ⟨z, hc, rfl⟩
    have hm : 2 ≤ 2 ^ (m + 1) := by
      rw [pow_succ]
      have hpos : 0 < 2 ^ m := pow_pos (by decide) _
      omega
    have hs := quaternion_square_of_mem_center hm hcen
    have hs' : z ^ 2 = 1 := e.injective (by rw [map_pow, hs, map_one])
    exact False.elim (hz.not_ge (Nat.le_of_dvd (by decide) (orderOf_dvd_of_pow_eq_one hs')))

private theorem characteristic_odd_transfer_kernel {A B : Type*} [Group A] [Group B]
    (f : A →* B) (hB : IsPGroup 2 B) (hK : Odd (Nat.card f.ker)) :
    f.ker.Characteristic := by
  apply characteristic_iff_map_le.mpr
  rintro e _ ⟨x, hx, rfl⟩
  change f (e x) = 1
  by_contra h
  let w : f.ker := ⟨x, hx⟩
  have hxodd : Odd (orderOf x) := (orderOf_coe w) ▸ hK.of_dvd_nat (orderOf_dvd_natCard w)
  have heq := orderOf_injective e.toMonoidHom e.injective x
  have hodd := (heq.symm ▸ hxodd : Odd (orderOf (e x)))
  exact (hodd.of_dvd_nat (orderOf_map_dvd f (e x))).not_two_dvd_nat (hB.dvd_orderOf h)

private theorem lift_odd_complement {H : Type*} [Group H] [Finite H] (C : Subgroup H) [C.Normal]
    (S : Sylow 2 C) (hS : IsCyclic S) (h2 : 2 ∣ Nat.card C) (b : ℕ) (hb : C.index = 2 ^ b) :
    ∃ K : Subgroup H, K.Normal ∧ Odd (Nat.card K) ∧ K ≤ C ∧ ∃ j : ℕ, K.index = 2 ^ j := by
  have hcen := hS.normalizer_le_centralizer ((Nat.minFac_eq_two_iff _).mpr h2)
  let f := MonoidHom.transferSylow S hcen
  have ho : Odd (Nat.card f.ker) := Nat.not_even_iff_odd.mp fun h ↦
    MonoidHom.not_dvd_card_ker_transferSylow S hcen (even_iff_two_dvd.mp h)
  have hch : f.ker.Characteristic := characteristic_odd_transfer_kernel f S.isPGroup ho
  have hi : f.ker.index = Nat.card S :=
    (MonoidHom.ker_transferSylow_isComplement' S hcen).symm.index_eq_card
  obtain ⟨a, ha⟩ := S.isPGroup.exists_card_eq
  refine ⟨f.ker.map C.subtype, inferInstance, ?_, map_subtype_le _, a + b, ?_⟩
  · rwa [card_map_of_injective C.subtype_injective]
  · rw [index_map_subtype, hi, ha, hb, pow_add]

private theorem cyclic_sylow_at_center {G A : Type*} [Group G] [Finite G] [Group A] [Finite A]
    (f : A →* G) (hf : Function.Injective f) (P : Sylow 2 G) {n : ℕ} [NeZero n]
    (e : P ≃* QuaternionGroup n) (z : A) (hz : z ∈ center A) (m : ℕ)
    (ho : orderOf z = 2 ^ m) (hlt : 2 < orderOf z) : ∃ S : Sylow 2 A, IsCyclic S := by
  have hD : IsPGroup 2 (zpowers z) := IsPGroup.of_card ((Nat.card_zpowers z).trans ho)
  obtain ⟨S, hS⟩ := hD.exists_le_sylow
  let w : S := ⟨z, hS (mem_zpowers z)⟩
  have hw : w ∈ center S := mem_center_iff.mpr fun x ↦ Subtype.ext (mem_center_iff.mp hz x.val)
  let j := f.comp S.toSubgroup.subtype
  have hj : Function.Injective j := hf.comp S.toSubgroup.subtype_injective
  exact ⟨S, cyclic_of_unique_pair_and_center S.isPGroup
    (fun x y hx hy ↦ unique_pair_in_two_group j hj S.isPGroup P e hx hy) hw
    ((orderOf_coe w) ▸ hlt)⟩

/-- **Odd normal complement in a cyclic two-subgroup normalizer.** Suppose a Sylow
$2$-subgroup of a finite group $G$ is generalized quaternion. If $s$ has order $2^{m+2}$,
its cyclic subgroup has normalizer $H$ with a normal subgroup $K$ of odd order and
$2$-power index. Moreover every element of $K$ centralizes $s$. This works also for an
element of order four in a Sylow subgroup of order eight.

Source: Generalization of the local calculations in [E. C. Dade, *Character Theory
Pertaining to Finite Simple Groups* (§6, Lemma 6.9; §14, Lemma 14.15)][dade1971blocknotes]. -/
public theorem quaternion_normalizer_odd_complement {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {n : ℕ} [NeZero n] (e : P ≃* QuaternionGroup n) (s : G) (m : ℕ)
    (hs : orderOf s = 2 ^ (m + 2)) : let D := zpowers s
    let H := normalizer (D : Set G)
    ∃ K : Subgroup H, K.Normal ∧ Odd (Nat.card K) ∧ K ≤ (centralizer (D : Set G)).subgroupOf H ∧
      ∃ b : ℕ, K.index = 2 ^ b := by
  let D := zpowers s
  let H := normalizer (D : Set G)
  let f := D.normalizerMonoidHom
  let C := f.ker
  have hC : C = (centralizer (D : Set G)).subgroupOf H := D.normalizerMonoidHom_ker
  have hcs : s ∈ centralizer (D : Set G) := by
    rw [show D = closure {s} from zpowers_eq_closure s, centralizer_closure]
    exact mem_centralizer_singleton_iff.mpr (Commute.refl s)
  let zH : H := ⟨s, le_normalizer (mem_zpowers s)⟩
  let z : C := ⟨zH, hC.symm ▸ (show zH ∈ (centralizer (D : Set G)).subgroupOf H from hcs)⟩
  let j := H.subtype.comp C.subtype
  have hj : Function.Injective j := H.subtype_injective.comp C.subtype_injective
  have hz : z ∈ center C := by
    apply mem_center_iff.mpr
    intro x
    have hx : x.val.val ∈ centralizer (D : Set G) := hC.le x.property
    exact Subtype.ext (Subtype.ext (hx s (mem_zpowers s)).symm)
  have hzo : orderOf z = 2 ^ (m + 2) := (orderOf_injective j hj z).symm.trans hs
  have hlt : 2 < orderOf z := by
    rw [hzo, pow_add]
    have hpos : 0 < 2 ^ m := pow_pos (by decide) _
    omega
  obtain ⟨S, hS⟩ := cyclic_sylow_at_center j hj P e z hz (m + 2) hzo hlt
  have h2 : 2 ∣ Nat.card C := dvd_trans (hzo ▸ dvd_pow_self 2 (by omega)) (orderOf_dvd_natCard z)
  have hsize : Nat.card (MulAut D) = 2 ^ (m + 1) := by
    rw [IsCyclic.card_mulAut, Nat.card_zpowers, hs, Nat.totient_prime_pow_succ Nat.prime_two]
    simp
  obtain ⟨b, hb⟩ := ((IsPGroup.of_card hsize).to_subgroup f.range).exists_card_eq
  obtain ⟨K, hn, ho, hle, hpow⟩ := lift_odd_complement C S hS h2 b ((index_ker f).trans hb)
  exact ⟨K, hn, ho, hle.trans hC.le, hpow⟩

/-- **Isolation with a generalized quaternion Sylow subgroup.** In a finite group $G$ with
a generalized quaternion Sylow $2$-subgroup, any two commuting involutions are equal.
Indeed in the centralizer of either one there is a common $2$-subgroup containing both.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§6, Proposition 6.2; §15, Lemma 15.4)][dade1971blocknotes]. -/
public theorem eq_of_commuting_quaternion_involutions {G : Type*} [Group G] [Finite G]
    (P : Sylow 2 G) {n : ℕ} [NeZero n] (e : P ≃* QuaternionGroup n) {u v : G}
    (hu : orderOf u = 2) (hv : orderOf v = 2) (hc : Commute u v) : u = v := by
  let C := centralizer ({v} : Set G)
  let x : C := ⟨u, mem_centralizer_singleton_iff.mpr hc⟩
  let y : C := ⟨v, mem_centralizer_singleton_iff.mpr (Commute.refl v)⟩
  have hx : orderOf x = 2 := (orderOf_coe x).symm.trans hu
  have hy : orderOf y = 2 := (orderOf_coe y).symm.trans hv
  have hp (w : C) (hw : orderOf w = 2) : IsPGroup 2 (zpowers w) :=
    IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hw, pow_one])
  have hnormal : (zpowers y).Normal := normal_of_le_center (zpowers_le.mpr
    (mem_center_iff.mpr fun g ↦ Subtype.ext (mem_centralizer_singleton_iff.mp g.property).eq))
  obtain ⟨S, hS⟩ := (hp x hx).exists_le_sylow
  let x' : S := ⟨x, hS (mem_zpowers x)⟩
  let y' : S := ⟨y, (hp y hy).le_sylow_of_normal S (mem_zpowers y)⟩
  let j := C.subtype.comp S.toSubgroup.subtype
  have hj : Function.Injective j := C.subtype_injective.comp S.toSubgroup.subtype_injective
  exact congrArg j (unique_pair_in_two_group j hj S.isPGroup P e
    ((orderOf_coe x').symm.trans hx) ((orderOf_coe y').symm.trans hy))

end MathlibExt.GroupTheory.GlaubermanZStar
