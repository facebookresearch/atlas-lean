/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Kernel
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Products
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Transfer

/-!
# Passing an isolated involution to a quotient

The product of two conjugates has odd order, a condition preserved by homomorphisms. In a
quotient where two such conjugates commute their product also squares to one.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

private theorem equal_of_odd_product {G : Type*} [Group G] (u v : G) (hu : u ^ 2 = 1)
    (hv : v ^ 2 = 1) (hc : Commute u v) (ho : Odd (orderOf (u * v))) : u = v := by
  have hpow : (u * v) ^ 2 = 1 := by rw [hc.mul_pow, hu, hv, one_mul]
  obtain ⟨m, hm⟩ := ho
  have hd := orderOf_dvd_of_pow_eq_one hpow
  have hle := Nat.le_of_dvd (by decide : 0 < 2) hd
  have h1 : u * v = 1 := orderOf_eq_one_iff.mp (by omega)
  apply mul_right_cancel (b := v)
  simp only [h1, ← sq, hv]

/-- **Isolation in a homomorphic image.** Let $f:G\to H$ be a surjective group homomorphism
with $G$ finite and $t$ an isolated involution of $G$. Then no conjugate of $f(t)$ other than
$f(t)$ commutes with it. This includes the case $f(t)=1$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, central quotient in the proof of (15.8), pp. 324–325)][dade1971simple]. -/
public theorem isolated_image {G H : Type*} [Group G] [Finite G] [Group H] (f : G →* H)
    (hf : Function.Surjective f) (t : G) (ht : orderOf t = 2)
    (hi : ∀ u : G, IsConj t u → Commute u t → u = t) (v : H) (hv : IsConj (f t) v)
    (hc : Commute v (f t)) : v = f t := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hv
  obtain ⟨a, rfl⟩ := hf g
  let u := (MulAut.conj a) t
  have hf' : f u = v := by simpa only [u, MulAut.conj_apply, map_mul, map_inv] using hg
  have hsq : t ^ 2 = 1 := (orderOf_eq_prime_iff.mp ht).1
  have hq : ∀ x : G, x ^ 2 = 1 → (f x) ^ 2 = 1 := fun x hx ↦ by rw [← map_pow, hx, map_one]
  rw [← hf'] at hc ⊢
  have hus : u ^ 2 = 1 := (map_pow (MulAut.conj a) t 2).symm.trans
    ((congrArg (MulAut.conj a) hsq).trans (map_one _))
  apply equal_of_odd_product _ _ (hq u hus) (hq t hsq) hc
  rw [← map_mul]
  exact Odd.of_dvd_nat (odd_order_product_of_isolated ht (isConj_iff.mpr ⟨a, rfl⟩) hi)
    (orderOf_map_dvd f (u * t))

private theorem characteristic_odd_kernel (G : Type) [Group G] [Fintype G]
    (I : Ideal (integralClosure ℤ ℂ)) [I.IsMaximal] [I.LiesOver (Ideal.span ({2} : Set ℤ))] :
    (principalKernel G I).Characteristic := by
  let K := principalKernel G I
  apply Subgroup.characteristic_iff_map_le.mpr
  intro e
  have normalImage := (inferInstance : K.Normal).map e.toMonoidHom e.surjective
  have he := Nat.card_congr (e.subgroupMap K).toEquiv
  exact odd_normal_le_principalKernel I (K.map e.toMonoidHom) (he ▸ odd_card_principalKernel I)

/-- **Passing from a normal subgroup containing the involution.** Suppose $G$ is finite, $H$ is
normal in $G$, and $t\in H$ is an isolated involution of $G$. If $t$ is central modulo an odd
normal subgroup of $H$ inside $H$, then it is central modulo an odd normal subgroup of $G$.
The subgroup $H$ is not required to be proper.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, normal subgroup reduction, pp. 323–324)][dade1971simple]. -/
public theorem lift_normal_induction {G : Type} [Group G] [Finite G] (H : Subgroup G) [H.Normal]
    (a : H) (ht : orderOf (a : G) = 2)
    (hi : ∀ u : G, IsConj (a : G) u → Commute u a → u = a)
    (M : Subgroup H) [M.Normal] (ho : Odd (Nat.card M))
    (hm : ∀ b : H, b * a * b⁻¹ * a⁻¹ ∈ M) :
    ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : G, g * a * g⁻¹ * (a : G)⁻¹ ∈ N := by
  let enumeration : Fintype H := Fintype.ofFinite H
  obtain ⟨I, hmax, hover⟩ := exists_maximal_over_two
  let K := principalKernel H I
  have hch : K.Characteristic := characteristic_odd_kernel H I
  let N := K.map H.subtype
  have hn : N.Normal := inferInstance
  have hcard := Nat.card_congr (K.equivMapOfInjective H.subtype H.subtype_injective).toEquiv
  refine ⟨N, hn, hcard ▸ odd_card_principalKernel I, ?_⟩
  intro g
  let q := QuotientGroup.mk' N
  let b : H := ⟨g * a * g⁻¹, (inferInstance : H.Normal).conj_mem _ a.property g⟩
  have hcomm : Commute (q b) (q a) := by
    have hmem := Subgroup.mem_map_of_mem H.subtype (odd_normal_le_principalKernel I M ho (hm b))
    have he := (QuotientGroup.eq_one_iff (N := N) _).mpr hmem
    change q ((b : G) * a * (b : G)⁻¹ * (a : G)⁻¹) = 1 at he
    change q (b : G) * q a = q a * q b
    simpa only [map_mul, map_inv, mul_inv_eq_iff_eq_mul, one_mul] using he
  have hcon : IsConj (a : G) (b : G) := isConj_iff.mpr ⟨g, rfl⟩
  have he := isolated_image q (QuotientGroup.mk'_surjective N) a ht hi (q b) (q.map_isConj hcon)
    hcomm
  simpa only [div_eq_mul_inv, b] using (QuotientGroup.eq_iff_div_mem (N := N)).mp he

private theorem characteristic_odd_part {H : Type*} [Group H] [Finite H] (D : Subgroup H)
    (hD : Nat.card D = 2) (hi : Odd D.index) (hc : D ≤ Subgroup.center H) :
    ∃ K : Subgroup H, K.Characteristic ∧ Odd (Nat.card K) ∧ ∀ x : H, Odd (orderOf x) → x ∈ K := by
  have hp : IsPGroup 2 D := IsPGroup.of_card (n := 1) hD
  let S := hp.toSylow (mt even_iff_two_dvd.mpr (Nat.not_even_iff_odd.mpr hi))
  have hn : Subgroup.normalizer (S : Set H) ≤ Subgroup.centralizer (S : Set H) :=
    fun y _ z hz ↦ (Subgroup.mem_center_iff.mp (hc hz) y).symm
  let v := MonoidHom.transferSylow S hn
  have ho := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp
    (MonoidHom.not_dvd_card_ker_transferSylow S hn))
  have hmem (x : H) (hx : Odd (orderOf x)) : x ∈ v.ker := by
    change v x = 1
    by_contra he
    exact (Nat.not_even_iff_odd.mpr hx) (even_iff_two_dvd.mpr
      ((S.isPGroup.dvd_orderOf he).trans (orderOf_map_dvd v x)))
  refine ⟨v.ker, Subgroup.characteristic_iff_map_le.mpr (fun e ↦ ?_), ho, hmem⟩
  rintro _ ⟨x, hx, rfl⟩
  apply hmem
  rw [MulEquiv.coe_toMonoidHom, e.orderOf_eq]
  exact Odd.of_dvd_nat ho (v.ker.orderOf_dvd_natCard hx)

/-- **Lifting through a central subgroup of order two.** Let $Z$ be central of order two in a
finite group $G$ and $t$ an isolated involution. If the image of $t$ in $G/Z$ is central modulo
an odd normal subgroup there, then $t$ is central modulo an odd normal subgroup of $G$. The
odd subgroup upstairs is the characteristic odd part of the preimage of the subgroup downstairs.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, central quotient reduction, pp. 324–325)][dade1971simple]. -/
public theorem lift_central_two {G : Type*} [Group G] [Finite G] (Z : Subgroup G) [Z.Normal]
    (hz : Z ≤ Subgroup.center G) (hZ : Nat.card Z = 2) (t : G) (ht : orderOf t = 2)
    (hi : ∀ u : G, IsConj t u → Commute u t → u = t)
    (M : Subgroup (G ⧸ Z)) [M.Normal] (ho : Odd (Nat.card M))
    (hm : ∀ b : G ⧸ Z, b * (t : G ⧸ Z) * b⁻¹ * (t : G ⧸ Z)⁻¹ ∈ M) :
    ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N := by
  let q := QuotientGroup.mk' Z
  let H := M.comap q
  have hle : Z ≤ H := fun x hx ↦ by
    change q x ∈ M
    rw [show q x = 1 from (QuotientGroup.eq_one_iff _).mpr hx]
    exact M.one_mem
  let D := Z.subgroupOf H
  have hD : Nat.card D = 2 := (Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv).trans hZ
  have hindex : D.index = Nat.card M := by
    change Z.relIndex H = Nat.card M
    have hk := Subgroup.relIndex_ker (K := H) q
    have hi : H.map q = M := Subgroup.map_comap_eq_self_of_surjective
      (QuotientGroup.mk'_surjective Z) M
    simpa only [q, QuotientGroup.ker_mk', hi] using hk
  have hcent : D ≤ Subgroup.center H := fun x hx ↦ Subgroup.mem_center_iff.mpr fun y ↦
    Subtype.ext (Subgroup.mem_center_iff.mp (hz hx) (y : G))
  obtain ⟨K, hch, hodd, hoddmem⟩ := characteristic_odd_part D hD (hindex ▸ ho) hcent
  have hcard := Nat.card_congr (K.equivMapOfInjective H.subtype H.subtype_injective).toEquiv
  refine ⟨K.map H.subtype, inferInstance, hcard ▸ hodd, fun g ↦ ?_⟩
  let u := g * t * g⁻¹
  have hx : u * t⁻¹ ∈ H := by
    change q (g * t * g⁻¹ * t⁻¹) ∈ M
    simpa only [q, map_mul, map_inv, QuotientGroup.mk'_apply] using hm (q g)
  let x : H := ⟨_, hx⟩
  have hxodd := odd_order_product_of_isolated ht (isConj_iff.mpr ⟨g, rfl⟩) hi
  apply Subgroup.mem_map_of_mem H.subtype (x := x)
  apply hoddmem
  rw [← Subgroup.orderOf_coe, show (x : G) = u * t⁻¹ from rfl, inv_eq_self_of_orderOf_eq_two ht]
  exact hxodd

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
