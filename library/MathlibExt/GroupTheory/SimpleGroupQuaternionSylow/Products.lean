/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.Exponent
import Mathlib.Tactic.Group

/-!
# Products of conjugates of an isolated involution

If a product of two conjugate involutions has even order, its middle power yields a
distinct commuting conjugate. Thus all such products have odd order in an isolated class.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

private theorem rotation_reflection {G : Type*} [Group G] {a b : G}
    (ha : orderOf a = 2) (hb : orderOf b = 2) (hab : IsConj a b) (n : ℕ) :
    IsConj a ((b * a) ^ n * a) := by
  let w := b * a
  have haa : a * a = 1 := by simpa only [sq] using orderOf_eq_prime_iff.mp ha |>.1
  have hbb := inv_eq_self_of_orderOf_eq_two hb
  have hf : a * w⁻¹ = w * a := by
    change a * (b * a)⁻¹ = (b * a) * a
    rw [mul_inv_rev, ← mul_assoc, mul_inv_cancel, one_mul, hbb, mul_assoc, haa, mul_one]
  change IsConj a (w ^ n * a)
  induction n using Nat.twoStepInduction with
  | zero => simpa only [pow_zero, one_mul] using IsConj.refl a
  | one => simpa only [pow_one, w, mul_assoc, haa, mul_one] using hab
  | more n ih _ =>
    apply ih.trans (isConj_iff.mpr ⟨w, ?_⟩)
    calc w * (w ^ n * a) * w⁻¹ = w * (w ^ n * (w * a)) := by simp only [mul_assoc, hf]
         _ = w ^ (n + 2) * a := by group

/-- **Odd-order products in an isolated class.** In a finite group $G$, suppose $a$ has order two
and no distinct conjugate commutes with $a$. For every conjugate $b$ of $a$, including $a$ itself,
$ba$ has odd order.

Source: [P. Flavell and G. R. Robinson, *Fixed Points of Coprime Automorphisms and
Generalizations of Glauberman's $Z^*$-Theorem* (p. 714)][flavellrobinson2000fixed]. -/
public theorem odd_order_product_of_isolated {G : Type*} [Group G] [Finite G] {a b : G}
    (ha : orderOf a = 2) (hab : IsConj a b)
    (hiso : ∀ u : G, IsConj a u → Commute u a → u = a) : Odd (orderOf (b * a)) := by
  obtain ⟨g, hg⟩ := isConj_iff.mp hab
  have hb : orderOf b = 2 := by
    rw [← hg, ← MulAut.conj_apply, MulEquiv.orderOf_eq, ha]
  apply Nat.not_even_iff_odd.mp
  rintro ⟨m, hm⟩
  let w := b * a
  have hpos : 0 < orderOf w := orderOf_pos w
  have hhalf : w ^ m * w ^ m = 1 := by rw [← pow_add, ← hm, pow_orderOf_eq_one]
  have hwInv : (w ^ m)⁻¹ = w ^ m := inv_eq_of_mul_eq_one_right hhalf
  let u := w ^ m * a
  have hu : IsConj a u := rotation_reflection ha hb hab m
  obtain ⟨d, hd⟩ := isConj_iff.mp hu
  have huInv : u⁻¹ = u := inv_eq_self_of_orderOf_eq_two (by
    rw [← hd, ← MulAut.conj_apply, MulEquiv.orderOf_eq, ha])
  have haInv := inv_eq_self_of_orderOf_eq_two ha
  have hua : u * a = w ^ m := by
    simp only [u, mul_assoc, show a * a = 1 by simpa only [sq] using (orderOf_eq_prime_iff.mp ha).1,
      mul_one]
  have hcomm : Commute u a := by
    calc u * a = (u * a)⁻¹ := by rw [hua, hwInv]
         _ = a * u := by rw [mul_inv_rev, huInv, haInv]
  have he : w ^ m = 1 := mul_right_cancel (b := a) (by simpa only [one_mul] using hiso u hu hcomm)
  have hdiv := orderOf_dvd_of_pow_eq_one he
  change orderOf w = m + m at hm
  have hmpos : 0 < m := by omega
  have hle := Nat.le_of_dvd hmpos hdiv
  omega

private theorem square_inj_on_odd {G : Type*} [Group G] (u v : G) (hu : Odd (orderOf u))
    (hv : Odd (orderOf v)) (he : u ^ 2 = v ^ 2) : u = v := by
  obtain ⟨m, hm⟩ := hu.mul hv
  have hpow (x : G) (hx : orderOf x ∣ orderOf u * orderOf v) : (x ^ 2) ^ (m + 1) = x := by
    rw [← pow_mul, show 2 * (m + 1) = orderOf u * orderOf v + 1 by omega,
      pow_succ, orderOf_dvd_iff_pow_eq_one.mp hx, one_mul]
  exact (hpow u (dvd_mul_right ..)).symm.trans
    ((congrArg (· ^ (m + 1)) he).trans (hpow v (dvd_mul_left ..)))

/-- **Midpoints on an isolated conjugacy class.** Let $a$ be an involution in a finite group $G$
that commutes with no distinct conjugate of itself. The map $u\mapsto uau^{-1}$ from the class
$a^G$ to itself is bijective. This includes the singleton class and follows from uniqueness of
odd-order square roots of the products $ua$.

Source: [P. Flavell and G. R. Robinson, *Fixed Points of Coprime Automorphisms and
Generalizations of Glauberman's $Z^*$-Theorem*
(odd-product criterion, p. 714)][flavellrobinson2000fixed]. -/
public theorem permutes_class_by_conjugating {G : Type*} [Group G] [Finite G] {a : G}
    (ha : orderOf a = 2) (hiso : ∀ u : G, IsConj a u → Commute u a → u = a) :
    Function.Bijective (fun u : {b : G // IsConj a b} ↦
      (⟨(u : G) * a * (u : G)⁻¹, isConj_iff.mpr ⟨u.val, rfl⟩⟩ : {b : G // IsConj a b})) := by
  apply Finite.injective_iff_bijective.mp
  intro u v huv
  have hinv (x : {b : G // IsConj a b}) : (x : G)⁻¹ = x := by
    obtain ⟨d, hd⟩ := isConj_iff.mp x.property
    exact inv_eq_self_of_orderOf_eq_two (by rw [← hd, ← MulAut.conj_apply, MulEquiv.orderOf_eq, ha])
  apply Subtype.ext
  apply mul_right_cancel (b := a)
  apply square_inj_on_odd _ _ (odd_order_product_of_isolated ha u.property hiso)
    (odd_order_product_of_isolated ha v.property hiso)
  have he : (u : G) * a * (u : G)⁻¹ = (v : G) * a * (v : G)⁻¹ := congrArg Subtype.val huv
  simpa only [sq, hinv, mul_assoc] using congrArg (· * a) he

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
