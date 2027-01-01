/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Reduction
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.NormalReduction
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Products
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.QuaternionBase
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.SelectedKernel
import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.UniqueInvolution
import Mathlib.GroupTheory.Transfer

/-!
# Isolated involutions for Sylow two-subgroups of exponent dividing four

This family is closed under taking subgroups and quotients. The induction on the group order
can therefore use the order-eight quaternion theorem without any assertion about Sylow
subgroups of larger generalized quaternion type.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

private abbrev Four (G : Type*) [Group G] := ∀ (P : Sylow 2 G) (x : P), x ^ 4 = 1

private abbrev Iso {G : Type*} [Group G] (t : G) := ∀ u : G, IsConj t u → Commute u t → u = t

private abbrev Star {G : Type*} [Group G] (t : G) :=
  ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N

private theorem four_subgroup {G : Type*} [Group G] (h : Four G) (H : Subgroup G) :
    Four H := by
  intro P x
  obtain ⟨R, he⟩ := P.exists_comap_subtype_eq
  have hx : (x.val : G) ∈ R := show x.val ∈ R.comap H.subtype from he.symm ▸ x.property
  exact Subtype.ext (Subtype.ext (congrArg (R : Subgroup G).subtype (h R ⟨_, hx⟩)))

private theorem four_image {G K : Type*} [Group G] [Finite G] [Group K] (h : Four G) (f : G →* K)
    (hf : Function.Surjective f) : Four K := by
  intro P x
  obtain ⟨R, rfl⟩ := Sylow.mapSurjective_surjective hf 2 P
  obtain ⟨y, hy, hxy⟩ := x.property
  apply Subtype.ext
  change (x : K) ^ 4 = 1
  rw [← hxy, ← map_pow, show y ^ 4 = 1 from congrArg (R : Subgroup G).subtype (h R ⟨y, hy⟩),
    map_one]

private theorem central_star {G : Type*} [Group G] (t : G) (hc : t ∈ Subgroup.center G) : Star t :=
  ⟨⊥, inferInstance, by simp, fun g ↦ by
    rw [(Subgroup.mem_center_iff.mp hc g), mul_inv_cancel_right, mul_inv_cancel]
    exact Subgroup.one_mem _⟩

private theorem cyclic_star {G : Type*} [Group G] [Finite G] (t : G) (ht : orderOf t = 2)
    (hi : Iso t) (P : Sylow 2 G) (hc : IsCyclic P) : Star t := by
  have hp : (Nat.card G).minFac = 2 := (Nat.minFac_eq_two_iff _).mpr (ht ▸ orderOf_dvd_natCard t)
  have hn := hc.normalizer_le_centralizer hp
  let v := MonoidHom.transferSylow P hn
  refine ⟨v.ker, inferInstance, Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp
    (MonoidHom.not_dvd_card_ker_transferSylow P hn)), fun g ↦ ?_⟩
  let x := g * t * g⁻¹ * t⁻¹
  have ho : Odd (orderOf x) := by
    rw [show x = g * t * g⁻¹ * t⁻¹ from rfl, inv_eq_self_of_orderOf_eq_two ht]
    exact odd_order_product_of_isolated ht (isConj_iff.mpr ⟨g, rfl⟩) hi
  change v x = 1
  exact by_contra fun he ↦ (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr
    ((P.isPGroup.dvd_orderOf he).trans (orderOf_map_dvd v x)))

private theorem sylow_centralizes {G : Type*} [Group G] [Finite G] (t : G) (ht : orderOf t = 2)
    (hi : Iso t) (P : Sylow 2 G) (hP : t ∈ P) : P ≤ Subgroup.centralizer ({t} : Set G) := by
  intro g hg
  let a : P := ⟨t, hP⟩
  let b : P := ⟨g, hg⟩
  let x := b * a * b⁻¹ * a
  have ho : Odd (orderOf x) := by
    rw [← Subgroup.orderOf_coe]
    exact odd_order_product_of_isolated ht (isConj_iff.mpr ⟨g, rfl⟩) hi
  have he : x = 1 := by_contra fun hx ↦ (Nat.not_even_iff_odd.mpr ho)
    (even_iff_two_dvd.mpr (P.isPGroup.dvd_orderOf hx))
  have h : g * t * g⁻¹ * t = 1 := congrArg (P : Subgroup G).subtype he
  have h' := mul_eq_one_iff_eq_inv.mp h
  rw [inv_eq_self_of_orderOf_eq_two ht, mul_inv_eq_iff_eq_mul] at h'
  exact Subgroup.mem_centralizer_singleton_iff.mpr h'

private abbrev Smaller (n : ℕ) := ∀ (G : Type) [Group G] [Finite G], Nat.card G < n →
  Four G → ∀ t : G, orderOf t = 2 → Iso t → Star t

private theorem restrict_smaller {G : Type} [Group G] [Finite G] (h4 : Four G) (t : G)
    (ht : orderOf t = 2) (hi : Iso t) (ih : Smaller (Nat.card G)) (H : Subgroup G) (hh : H ≠ ⊤)
    (a : H) (ha : (a : G) = t) : Star a := by
  apply ih H (by simpa only [Subgroup.card_top] using Subgroup.card_lt_of_lt hh.lt_top)
    (four_subgroup h4 H) a ((Subgroup.orderOf_coe a).symm.trans (ha ▸ ht))
  intro v hv hc
  apply Subtype.ext
  rw [ha]
  exact hi _ (ha ▸ H.subtype.map_isConj hv) (ha ▸ hc.map H.subtype)

private theorem central_quotient_step {G : Type} [Group G] [Finite G] (h4 : Four G) (t : G)
    (ht : orderOf t = 2) (hi : Iso t) (hnt : t ∉ Subgroup.center G) (ih : Smaller (Nat.card G))
    (w : G) (hw : orderOf w = 2) (hc : Subgroup.centralizer ({w} : Set G) = ⊤) : Star t := by
  let Z := Subgroup.zpowers w
  have hwc : w ∈ Subgroup.center G := Subgroup.mem_center_iff.mpr fun g ↦
    (Subgroup.mem_centralizer_singleton_iff.mp (hc ▸ Subgroup.mem_top g)).eq
  have hz : Z ≤ Subgroup.center G := Subgroup.zpowers_le.mpr hwc
  have normalZ := Subgroup.normal_of_le_center hz
  have hZ : Nat.card Z = 2 := (Nat.card_zpowers w).trans hw
  let f := QuotientGroup.mk' Z
  have he : orderOf (f t) = 2 := orderOf_eq_prime (by
    rw [← map_pow, (orderOf_eq_prime_iff.mp ht).1, map_one]) (fun h ↦
      hnt (hz ((QuotientGroup.eq_one_iff _).mp h)))
  have hlt : Nat.card (G ⧸ Z) < Nat.card G := by
    rw [Z.card_eq_card_quotient_mul_card_subgroup, hZ]
    have hpos := Nat.card_pos (α := G ⧸ Z)
    omega
  obtain ⟨M, hM, ho, hm⟩ := ih (G ⧸ Z) hlt (four_image h4 f (QuotientGroup.mk'_surjective Z))
    (f t) he (isolated_image f (QuotientGroup.mk'_surjective Z) t ht hi)
  exact lift_central_two Z hz hZ t ht hi M ho hm

private theorem induction_step {G : Type} [Group G] [Finite G] (h4 : Four G) (t : G)
    (ht : orderOf t = 2) (hi : Iso t) (ih : Smaller (Nat.card G)) : Star t := by
  classical
  by_cases hc : t ∈ Subgroup.center G
  · exact central_star t hc
  have ihH := restrict_smaller h4 t ht hi ih
  by_cases hgen : ∀ K : Subgroup G, K.Normal → t ∈ K → K = ⊤
  · by_cases hcen : ∀ w : G, orderOf w = 2 → Subgroup.centralizer ({w} : Set G) ≠ ⊤
    · have hP : IsPGroup 2 (Subgroup.zpowers t) := IsPGroup.of_card (n := 1)
        ((Nat.card_zpowers t).trans ht)
      obtain ⟨P, hle⟩ := hP.exists_le_sylow
      have hmem := hle (Subgroup.mem_zpowers t)
      by_cases hs : ∃ s ∈ P, orderOf s = 2 ∧ s ≠ t
      · exact selected_kernel_induction t ht hi P (sylow_centralizes t ht hi P hmem) hs
          hgen hcen ihH
      have hu (x : P) (hx : orderOf x = 2) : x = ⟨t, hmem⟩ := Subtype.ext (by
        by_contra hne
        exact hs ⟨x, x.property, (Subgroup.orderOf_coe x).trans hx, hne⟩)
      rcases cyclic_or_quaternion_of_unique (⟨t, hmem⟩ : P) (h4 P) hu with hcy | he
      · exact cyclic_star t ht hi P hcy
      · obtain ⟨N, hn, hnt, htm⟩ := quaternion_involution_in_proper_normal P (Classical.choice he)
          t hmem ht
        exact (hnt (hgen N hn htm)).elim
    · push Not at hcen
      obtain ⟨w, hw, hh⟩ := hcen
      exact central_quotient_step h4 t ht hi hc ih w hw hh
  · push Not at hgen
    obtain ⟨H, hn, hmem, hh⟩ := hgen
    let a : H := ⟨t, hmem⟩
    obtain ⟨M, hM, ho, hm⟩ := ihH H hh a rfl
    exact lift_normal_induction H a ht hi M ho hm

/-- **Isolated involutions when the Sylow exponent divides four.** Suppose $G$ is finite, every
member of every Sylow two-subgroup has fourth power one, and $t$ has order two. If no distinct
conjugate of $t$ commutes with it, then $t$ is central modulo a normal subgroup of odd order.
Cyclic Sylow subgroups and central involutions are allowed.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, Theorem 15.1, specialized to Sylow exponent dividing four, pp. 323–327)][dade1971simple]. -/
public theorem isolated_of_sylow_fourth_power {G : Type} [Group G] [Finite G]
    (h4 : ∀ (P : Sylow 2 G) (x : P), x ^ 4 = 1) (t : G) (ht : orderOf t = 2)
    (hi : ∀ u : G, IsConj t u → Commute u t → u = t) :
    ∃ N : Subgroup G, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : G, g * t * g⁻¹ * t⁻¹ ∈ N := by
  suffices hall : ∀ n : ℕ, Smaller n from hall _ G (Nat.lt_succ_self _) h4 t ht hi
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro K groupK finiteK hlt hk q hq hqi
    exact induction_step hk q hq hqi (ih (Nat.card K) hlt)

/-- **No finite simple group has a positive quaternion product as Sylow two-subgroup.** If
$G$ is finite and simple, no Sylow two-subgroup $P$ can be isomorphic to $Q_8^k$ for $k>0$.
The restriction on $k$ is essential: a group of odd prime order has trivial Sylow two-subgroup.

Source: [G. Glauberman, *Subgroups of finite groups*
(Theorem 3 and the quaternion-product application, p. 4)][glauberman1967subgroups]. -/
public theorem no_quaternion_product_sylow {G : Type} [Group G] [Finite G] [IsSimpleGroup G]
    (P : Sylow 2 G) {k : ℕ} (hk : 0 < k) (e : (P : Subgroup G) ≃* (Fin k → QuaternionGroup 2)) :
    False := by
  have h4 : Four G := by
    intro R x
    let f := (R.equiv P).trans e
    apply f.injective
    rw [map_pow, map_one]
    exact funext fun i ↦ (by decide : ∀ q : QuaternionGroup 2, q ^ 4 = 1) (f x i)
  apply refute_of_isolated_involution_theorem P hk e
  intro t hne hs hi
  apply isolated_of_sylow_fourth_power h4 t (orderOf_eq_prime (by simpa only [sq] using hs) hne)
  intro u hu hc
  obtain ⟨g, rfl⟩ := isConj_iff.mp hu
  exact hi g hc

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
