/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.PGroup

/-!
# Isolation inside a dihedral subgroup

Write $r=ut$ for the product of two conjugate involutions. The reflections $r^i t$
with even and odd exponents are conjugate to $t$ and $u$, respectively. If $r$ has
even order, the reflection half a turn away from $t$ contradicts isolation.
-/

namespace MathlibExt.GroupTheory.GlaubermanZStar

variable {G : Type*} [Group G]

private theorem reflection_conjugate {t u : G} (ht : t * t = 1) (hu : u * u = 1)
    (htu : IsConj t u) (n : ℕ) : IsConj t ((u * t) ^ n * t) := by
  have ht' : t⁻¹ = t := inv_eq_of_mul_eq_one_right ht
  have hu' : u⁻¹ = u := inv_eq_of_mul_eq_one_right hu
  have hturn : t * (u * t)⁻¹ = (u * t) * t := by
    simp [mul_inv_rev, ht', hu', mul_assoc, ← mul_assoc t t u, ht]
  induction n using Nat.twoStepInduction with
  | zero => simpa using IsConj.refl t
  | one => simpa [mul_assoc, ht] using htu
  | more n ih _ =>
    apply ih.trans (isConj_iff.mpr ⟨u * t, ?_⟩)
    calc
      u * t * ((u * t) ^ n * t) * (u * t)⁻¹ =
          (u * t) * (u * t) ^ n * (t * (u * t)⁻¹) := by simp only [mul_assoc]
      _ = (u * t) ^ (n + 2) * t := by rw [hturn, ← mul_assoc, ← pow_succ', ← pow_succ]

/-- **Odd order of a product of isolated conjugates.** In a finite group $G$, suppose $t^2=1$
    and that no conjugate of $t$ distinct from $t$ commutes with it. For any conjugate $u$ of
    $t$, the product $ut$ has odd order.

Source: Dihedral argument using [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(Prop. 5.20)][dade1971blocknotes]. -/
public theorem odd_orderOf_mul_of_isolated [Finite G] {t u : G} (ht : t * t = 1)
    (hiso : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t)
    (htu : IsConj t u) : Odd (orderOf (u * t)) := by
  have hu : u * u = 1 := by
    obtain ⟨g, rfl⟩ := isConj_iff.mp htu
    simpa only [map_mul, map_one, MulAut.conj_apply] using congrArg (MulAut.conj g) ht
  let r := u * t
  have hinv : SemiconjBy t r r⁻¹ := by
    have ht' := inv_eq_of_mul_eq_one_right ht
    have hu' := inv_eq_of_mul_eq_one_right hu
    simp only [SemiconjBy, r, mul_inv_rev, ht', hu', mul_assoc]
  by_contra hn
  obtain ⟨k, hk⟩ := Nat.not_odd_iff_even.mp hn
  have hpos := orderOf_pos r
  change orderOf r = k + k at hk
  have hhalf : r ^ k * r ^ k = 1 := by rw [← pow_add, ← hk, pow_orderOf_eq_one]
  have hinvk := inv_eq_of_mul_eq_one_right hhalf
  have hc : Commute t (r ^ k) := by
    change t * r ^ k = r ^ k * t
    simpa only [inv_pow, hinvk] using (hinv.pow_right k).eq
  obtain ⟨a, ha⟩ := isConj_iff.mp (reflection_conjugate ht hu htu k)
  have he := hiso a (ha ▸ (hc.symm.mul_left (Commute.refl t)).eq)
  have he' : r ^ k = 1 := mul_right_cancel (ha.symm.trans he |>.trans (one_mul t).symm)
  exact pow_ne_one_of_lt_orderOf (by omega) (by omega) he'

/-- **Uniqueness in a $2$-subgroup.** Let $G$ be finite and $t^2=1$. Assume no conjugate
of $t$ distinct from $t$ commutes with it. If a $2$-subgroup $P$ contains both $t$ and a
conjugate $u$ of $t$, then $u=t$.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, Lemma 15.9)][dade1971blocknotes]. -/
public theorem eq_of_mem_twoSubgroup [Finite G] {t u : G} (ht : t * t = 1)
    (hiso : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t)
    (htu : IsConj t u) {P : Subgroup G} (hP : IsPGroup 2 P) (htP : t ∈ P) (huP : u ∈ P) :
    u = t := by
  have ho := odd_orderOf_mul_of_isolated ht hiso htu
  have hmem := P.mul_mem huP htP
  have hone : (⟨u * t, hmem⟩ : P) = 1 := by
    by_contra hne
    have hd := hP.dvd_orderOf hne
    rw [Subgroup.orderOf_mk] at hd
    exact ho.not_two_dvd_nat hd
  have heq : u * t = 1 := congrArg Subtype.val hone
  exact mul_right_cancel (heq.trans ht.symm)

/-- **Centrality in a $2$-subgroup.** In a finite group $G$, suppose $t^2=1$ and no conjugate
of $t$ distinct from $t$ commutes with it. Then $t$ is central in every $2$-subgroup
containing it.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, condition (15.2) and Lemma 15.9)][dade1971blocknotes]. -/
public theorem mem_center_of_isolated [Finite G] {t : G} (ht : t * t = 1)
    (hiso : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t)
    {P : Subgroup G} (hP : IsPGroup 2 P) (htP : t ∈ P) : (⟨t, htP⟩ : P) ∈ Subgroup.center P := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  apply Subtype.ext
  exact mul_inv_eq_iff_eq_mul.mp (eq_of_mem_twoSubgroup ht hiso (isConj_iff.mpr ⟨g, rfl⟩) hP htP
    (P.mul_mem (P.mul_mem g.property htP) (P.inv_mem g.property)))

/-- **Isolation descends along a surjection.** Let $f:G\to H$ be a surjection of groups with
$G$ finite. Suppose $t^2=1$ and no conjugate of $t$ distinct from $t$ commutes with it.
Every conjugate of $f(t)$ commuting with $f(t)$ equals $f(t)$, even if $f(t)=1$.

Source: Consequence of the dihedral relation in [E. C. Dade, *Character Theory Pertaining to
Finite Simple Groups* (§5, Proposition 5.20; §15, p. 325)][dade1971blocknotes]. -/
public theorem isolated_map_of_surjective [Finite G] {H : Type*} [Group H] (f : G →* H)
    (hf : Function.Surjective f) {t : G} (ht : t * t = 1)
    (hiso : ∀ g : G, (g * t * g⁻¹) * t = t * (g * t * g⁻¹) → g * t * g⁻¹ = t)
    (a : H) (hc : Commute (a * f t * a⁻¹) (f t)) : a * f t * a⁻¹ = f t := by
  obtain ⟨g, rfl⟩ := hf a
  let u := g * t * g⁻¹
  have htu : IsConj t u := isConj_iff.mpr ⟨g, rfl⟩
  have hu : u * u = 1 := by
    simpa only [map_mul, map_one, MulAut.conj_apply, u] using congrArg (MulAut.conj g) ht
  have hodd := (odd_orderOf_mul_of_isolated ht hiso htu).of_dvd_nat (orderOf_map_dvd f (u * t))
  have hc' : Commute (f u) (f t) := by simpa only [u, map_mul, map_inv] using hc
  have ht' : f t * f t = 1 := by rw [← map_mul, ht, map_one]
  have hsq : f (u * t) ^ 2 = 1 := by
    rw [map_mul, hc'.mul_pow, sq, sq, ← map_mul, hu, map_one, ht', one_mul]
  have hd := orderOf_dvd_of_pow_eq_one hsq
  have hone := orderOf_eq_one_iff.mp ((Nat.dvd_prime Nat.prime_two).mp hd |>.resolve_right
    fun h ↦ hodd.not_two_dvd_nat (by rw [h]))
  rw [map_mul] at hone
  simpa only [u, map_mul, map_inv] using mul_right_cancel (hone.trans ht'.symm)

end MathlibExt.GroupTheory.GlaubermanZStar
