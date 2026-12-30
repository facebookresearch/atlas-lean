/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SimpleGroupQuaternionSylow.Products
public import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.Coset.Card
import Mathlib.GroupTheory.Exponent
import Mathlib.Tactic.Group

/-!
# Centralizers in the mixed-involution argument

An odd rotation conjugates the two generating reflections inside the dihedral subgroup. For an
even rotation its middle power is a central involution, giving the centralizer used in induction.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

private theorem conj_reflection {G : Type*} [Group G] (a b : G) (ha : a * a = 1) (hb : b * b = 1)
    (n : ℕ) : let r := b * a; r ^ n * a * (r ^ n)⁻¹ = r ^ (2 * n) * a := by
  intro r
  have hi : (MulAut.conj a) r = r⁻¹ := by
    simp only [r, MulAut.conj_apply, mul_inv_rev, inv_eq_of_mul_eq_one_right ha,
      inv_eq_of_mul_eq_one_right hb, mul_assoc, ha, mul_one]
  have hh := congrArg (· ^ n) hi
  rw [← map_pow, inv_pow, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at hh
  have hs := congrArg (fun z ↦ r ^ n * z * (r ^ n)⁻¹) hh
  have hf : r ^ n * a = a * (r ^ n)⁻¹ := by simpa [mul_assoc] using hs
  rw [mul_assoc, ← hf, ← mul_assoc, ← pow_add, two_mul]

private theorem conj_of_odd_rotation {G : Type*} [Group G] (a b : G) (ha : a * a = 1)
    (hb : b * b = 1) (hodd : Odd (orderOf (b * a))) : IsConj a b := by
  obtain ⟨m, hm⟩ := hodd
  refine isConj_iff.mpr ⟨(b * a) ^ (m + 1), ?_⟩
  rw [conj_reflection a b ha hb, show 2 * (m + 1) = orderOf (b * a) + 1 by omega,
    pow_succ, pow_orderOf_eq_one, one_mul, mul_assoc, ha, mul_one]

private theorem conjugate_in_centralizer {G : Type*} [Group G] [Finite G] {t v t' : G}
    (ht : orderOf t = 2) (hi : ∀ u : G, IsConj t u → Commute u t → u = t) (ht' : IsConj t t')
    (hc : Commute t v) (hc' : Commute t' v) :
    ∃ n : G, Commute n v ∧ n * t * n⁻¹ = t' := by
  let H := Subgroup.centralizer ({v} : Set G)
  let a : H := ⟨t, Subgroup.mem_centralizer_singleton_iff.mpr hc⟩
  let b : H := ⟨t', Subgroup.mem_centralizer_singleton_iff.mpr hc'⟩
  have haa : a * a = 1 := Subtype.ext (show t * t = 1 from (sq t) ▸ (orderOf_eq_prime_iff.mp ht).1)
  obtain ⟨g, hg⟩ := isConj_iff.mp ht'
  have hb' : orderOf t' = 2 := by rw [← hg, ← MulAut.conj_apply, MulEquiv.orderOf_eq, ht]
  have hbb : b * b = 1 :=
    Subtype.ext (show t' * t' = 1 from (sq t') ▸ (orderOf_eq_prime_iff.mp hb').1)
  have ho : Odd (orderOf (b * a)) := by
    rw [← Subgroup.orderOf_coe]
    exact odd_order_product_of_isolated ht ht' hi
  obtain ⟨n, hn⟩ := isConj_iff.mp (conj_of_odd_rotation a b haa hbb ho)
  exact ⟨n, Subgroup.mem_centralizer_singleton_iff.mp n.property, congrArg H.subtype hn⟩

/-- **Fusion of a commuting pair containing an isolated involution.** In a finite group $G$, let
$t$ be an involution commuting with no distinct conjugate. If $s,v$ are conjugate and both
commute with $t$, then $ts$ and $tv$ are conjugate. There is no order restriction on $s$ or $v$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, commuting case of Lemma 15.11, p. 326)][dade1971simple]. -/
public theorem mixed_conjugate_of_commute {G : Type*} [Group G] [Finite G] {t s v : G}
    (ht : orderOf t = 2) (hi : ∀ u : G, IsConj t u → Commute u t → u = t)
    (hsv : IsConj s v) (hs : Commute t s) (hv : Commute t v) : IsConj (t * s) (t * v) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hsv
  let f := MulAut.conj g
  have hfv : f s = v := hg
  have hc : Commute (f t) v := hfv ▸ hs.map f
  obtain ⟨n, hn, hnt⟩ := conjugate_in_centralizer ht hi (isConj_iff.mpr ⟨g, rfl⟩) hv hc
  have hnt' : (MulAut.conj n) t = f t := hnt
  have hnv : (MulAut.conj n) v = v := by rw [MulAut.conj_apply, hn.eq, mul_inv_cancel_right]
  have h1 : IsConj (t * s) (f t * v) := isConj_iff.mpr ⟨g, by
    change f (t * s) = _
    rw [map_mul, hfv]⟩
  apply h1.trans (IsConj.symm (isConj_iff.mpr ⟨n, ?_⟩))
  change (MulAut.conj n) (t * v) = _
  rw [map_mul, hnt', hnv]

private theorem conjugate_order {G : Type*} [Group G] {a b : G} (h : IsConj a b) :
    orderOf a = orderOf b := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  rw [← hg, ← MulAut.conj_apply, MulEquiv.orderOf_eq]

private theorem midpoint_data {G : Type*} [Group G] [Finite G] (t u : G)
    (ht : orderOf t = 2) (hu : orderOf u = 2) (hn : ¬ IsConj u t) :
    ∃ m : ℕ, orderOf (t * u) = m + m ∧ 0 < m ∧
      let w := (t * u) ^ m
      orderOf w = 2 ∧ Commute t w ∧ Commute u w := by
  have htt : t * t = 1 := (sq t) ▸ (orderOf_eq_prime_iff.mp ht).1
  have huu : u * u = 1 := (sq u) ▸ (orderOf_eq_prime_iff.mp hu).1
  obtain ⟨m, hm⟩ := Nat.not_odd_iff_even.mp (mt (conj_of_odd_rotation u t huu htt) hn)
  have hp := orderOf_pos (t * u)
  have hmpos : 0 < m := by omega
  let w := (t * u) ^ m
  have hww : w * w = 1 := by
    change (t * u) ^ m * (t * u) ^ m = 1
    rw [← pow_add, ← hm, pow_orderOf_eq_one]
  have hw : orderOf w = 2 := orderOf_eq_prime (by simpa only [sq] using hww) (by
    intro h
    have hle := Nat.le_of_dvd hmpos (orderOf_dvd_of_pow_eq_one h)
    omega)
  have hinv (x : G) (h : (MulAut.conj x) (t * u) = (t * u)⁻¹) : Commute x w := by
    have he := congrArg (· ^ m) h
    rw [← map_pow, inv_pow] at he
    change x * w * x⁻¹ = w⁻¹ at he
    rw [inv_eq_self_of_orderOf_eq_two hw, mul_inv_eq_iff_eq_mul] at he
    exact he
  have htinv := inv_eq_self_of_orderOf_eq_two ht
  have huinv := inv_eq_self_of_orderOf_eq_two hu
  refine ⟨m, hm, hmpos, hw, hinv t ?_, hinv u ?_⟩
  · simp only [MulAut.conj_apply, mul_inv_rev, htinv, huinv, ← mul_assoc, htt, one_mul]
  · simp only [MulAut.conj_apply, mul_inv_rev, htinv, huinv, mul_assoc, huu, mul_one]

private theorem square_mem_odd {H : Type*} [Group H] (t u : H) (ht : t * t = 1) (hu : u * u = 1)
    (N : Subgroup H) (hN : ∀ g : H, g * t * g⁻¹ * t⁻¹ ∈ N) : (t * u) ^ 2 ∈ N := by
  have h := N.inv_mem (hN u)
  simpa only [mul_inv_rev, inv_inv, inv_eq_of_mul_eq_one_right ht,
    inv_eq_of_mul_eq_one_right hu, sq, mul_assoc] using h

/-- **Reduction of a mixed product inside a proper centralizer.** Let $t$ be an isolated involution
of a finite group $G$. Suppose $s$ is a distinct involution commuting with $t$, and $u$ is any
conjugate of $s$. Suppose no involution is central in $G$, and in every proper subgroup containing
$t$ it is central modulo a normal subgroup of odd order. Then $tu=wp$, with $w$ an involution
conjugate to $ts$ and $p$ in an odd normal subgroup of $C_G(w)$. This includes commuting $t,u$;
the odd factor may be the identity. No character comparison is assumed.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, Lemma 15.11 and (15.13), p. 326)][dade1971simple]. -/
public theorem mixed_centralizer_factor {G : Type*} [Group G] [Finite G] {t s u : G}
    (ht : orderOf t = 2) (hs : orderOf s = 2) (hi : ∀ v : G, IsConj t v → Commute v t → v = t)
    (hst : Commute t s) (hne : s ≠ t) (hsu : IsConj s u)
    (hproper : ∀ w : G, orderOf w = 2 → Subgroup.centralizer {w} ≠ ⊤)
    (ih : ∀ (H : Subgroup G) (_ : H ≠ ⊤) (a : H), (a : G) = t →
      ∃ N : Subgroup H, N.Normal ∧ Odd (Nat.card N) ∧ ∀ g : H, g * a * g⁻¹ * a⁻¹ ∈ N) :
    ∃ (w : G) (_ : orderOf w = 2) (_ : IsConj (t * s) w)
      (N : Subgroup (Subgroup.centralizer ({w} : Set G))), N.Normal ∧ Odd (Nat.card N) ∧
      ∃ p : N, t * u = w * ((p.val : Subgroup.centralizer ({w} : Set G)) : G) := by
  have hu : orderOf u = 2 := (conjugate_order hsu).symm.trans hs
  have hnt : ¬ IsConj u t := fun h ↦ hne (hi s (hsu.trans h).symm hst.symm)
  obtain ⟨m, hm, hmpos, hw, htw, huw⟩ := midpoint_data t u ht hu hnt
  let r := t * u
  let w := r ^ m
  let H := Subgroup.centralizer ({w} : Set G)
  let a : H := ⟨t, Subgroup.mem_centralizer_singleton_iff.mpr htw⟩
  let b : H := ⟨u, Subgroup.mem_centralizer_singleton_iff.mpr huw⟩
  obtain ⟨N, hn, ho, hN⟩ := ih H (hproper w hw) a rfl
  have htt : t * t = 1 := (sq t) ▸ (orderOf_eq_prime_iff.mp ht).1
  have huu : u * u = 1 := (sq u) ▸ (orderOf_eq_prime_iff.mp hu).1
  have hsq := square_mem_odd a b (Subtype.ext htt) (Subtype.ext huu) N hN
  have hom : orderOf (r ^ 2) = m := by
    rw [orderOf_pow_of_dvd (by decide) ((even_iff_two_dvd.mp ⟨m, hm⟩)), hm]
    omega
  have hmo : Odd m := by
    have hd := Odd.of_dvd_nat ho (N.orderOf_dvd_natCard hsq)
    simpa only [← Subgroup.orderOf_coe, Subgroup.coe_pow, Subgroup.coe_mul, a, b, hom, r] using hd
  obtain ⟨k, hk⟩ := hmo
  have href : IsConj u (t * w) := isConj_iff.mpr ⟨(r ^ k)⁻¹, by
    have hr : (MulAut.conj u) r = r⁻¹ := by
      simp only [r, MulAut.conj_apply, mul_inv_rev, inv_eq_self_of_orderOf_eq_two hu,
        inv_eq_self_of_orderOf_eq_two ht, mul_assoc, huu, mul_one]
    have hflip (n : ℕ) : u * r ^ n = (r ^ n)⁻¹ * u := by
      have h := congrArg (· ^ n) hr
      rwa [← map_pow, inv_pow, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at h
    change (r ^ k)⁻¹ * u * ((r ^ k)⁻¹)⁻¹ = t * r ^ m
    rw [inv_inv, hk, pow_succ' r, ← mul_assoc t, show t * r = u by simp [r, ← mul_assoc, htt]]
    calc (r ^ k)⁻¹ * u * r ^ k = (r ^ k)⁻¹ * ((r ^ k)⁻¹ * u) := by rw [mul_assoc, hflip k]
         _ = (r ^ (2 * k))⁻¹ * u := by rw [two_mul, pow_add, mul_inv_rev, mul_assoc]
         _ = u * r ^ (2 * k) := (hflip _).symm⟩
  have hcomm : Commute t (t * w) := (Commute.refl t).mul_right htw
  have htst := mixed_conjugate_of_commute ht hi (hsu.trans href) hst hcomm
  have hws : t * (t * w) = w := by rw [← mul_assoc, htt, one_mul]
  refine ⟨w, hw, hws ▸ htst, N, hn, ho, ⟨((a * b) ^ 2) ^ (k+1), N.pow_mem hsq _⟩, ?_⟩
  change r = r ^ m * (r ^ 2) ^ (k + 1)
  have hlast : m + 2 * (k + 1) = orderOf r + 1 := by change _ = orderOf (t * u) + 1; omega
  rw [← pow_mul, ← pow_add, hlast, pow_succ, pow_orderOf_eq_one, one_mul]

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
