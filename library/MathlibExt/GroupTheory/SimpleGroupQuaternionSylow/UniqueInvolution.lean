/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SpecificGroups.Quaternion
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group

/-!
# Groups of exponent dividing four with a unique involution

A noncyclic group of exponent dividing four with unique involution has the eight quaternion
normal forms. This exponent bound suffices for every two-subgroup and quotient in the induction.
-/

namespace MathlibExt.GroupTheory.SimpleGroupQuaternionSylow

private abbrev Q := QuaternionGroup 2

private def axisPower {S : Type*} [Group S] (a : S) (i : ZMod 4) := a ^ i.val

private theorem axis_add {S : Type*} [Group S] (a : S) (ha : orderOf a = 4) (i j : ZMod 4) :
    axisPower a (i + j) = axisPower a i * axisPower a j := by
  simp only [axisPower, ZMod.val_add, ← pow_add, ← ha, pow_mod_orderOf]

private theorem axis_neg {S : Type*} [Group S] (a : S) (ha : orderOf a = 4) (i : ZMod 4) :
    axisPower a (-i) = (axisPower a i)⁻¹ := by
  symm
  apply inv_eq_of_mul_eq_one_left
  rw [← axis_add a ha, neg_add_cancel]
  exact pow_zero _

private def axisMap {S : Type*} [Group S] (a b : S) : Q → S
  | .a i => axisPower a i
  | .xa i => b * axisPower a i

private theorem quaternion_map {S : Type*} [Group S] (a b : S) (ha : orderOf a = 4)
    (hb : a ^ 2 = b * b) (hab : SemiconjBy b a⁻¹ a) :
    ∃ f : Q →* S, ∀ q, f q = axisMap a b q := by
  have hx (i : ZMod 4) : axisPower a i * b = b * axisPower a (-i) := by
    rw [axis_neg a ha]
    simpa only [axisPower, inv_pow] using (hab.pow_right i.val).eq.symm
  refine ⟨{ toFun := axisMap a b, map_one' := pow_zero a, map_mul' := ?_ }, fun _ ↦ rfl⟩
  rintro (i | i) (j | j)
  · exact axis_add a ha i j
  · change b * axisPower a (j - i) = axisPower a i * (b * axisPower a j)
    rw [show j - i = -i + j by abel, axis_add a ha, ← mul_assoc, ← hx i, mul_assoc]
  · change b * axisPower a (i + j) = b * axisPower a i * axisPower a j
    rw [axis_add a ha, mul_assoc]
  · change axisPower a (2 + j - i) = b * axisPower a i * (b * axisPower a j)
    rw [show 2 + j - i = 2 + (-i + j) by abel, axis_add a ha, axis_add a ha,
      show axisPower a 2 = b * b from hb, mul_assoc, ← mul_assoc b (axisPower a (-i)), ← hx i]
    simp only [mul_assoc]

private theorem quaternion_of_forms {S : Type*} [Group S] [Finite S] (a b : S)
    (ha : orderOf a = 4) (hb : a ^ 2 = b * b) (hab : SemiconjBy b a⁻¹ a)
    (hform : ∀ x : S, x ∈ Subgroup.zpowers a ∨ b⁻¹ * x ∈ Subgroup.zpowers a) :
    Nonempty (S ≃* Q) := by
  obtain ⟨f, hf⟩ := quaternion_map a b ha hb hab
  let z : Q := QuaternionGroup.a 2
  have hz : f z ≠ 1 := by
    rw [hf]
    change a ^ 2 ≠ 1
    intro h
    have hd := orderOf_dvd_of_pow_eq_one h
    rw [ha] at hd
    exact (by decide : ¬ 4 ∣ 2) hd
  have hfi : Function.Injective f := (injective_iff_map_eq_one f).mpr fun x hx ↦ by
    by_contra he
    obtain h | h := (by decide : ∀ q : Q, q ≠ 1 → q = QuaternionGroup.a 2 ∨
      q ^ 2 = QuaternionGroup.a 2) x he
    · exact hz ((congrArg f h).symm.trans hx)
    · exact hz (by rw [show z = x ^ 2 from h.symm, map_pow, hx, one_pow])
  have hp (x : S) (hx : x ∈ Subgroup.zpowers a) : ∃ i : ZMod 4, axisPower a i = x := by
    obtain ⟨n, rfl⟩ := mem_powers_iff_mem_zpowers.mpr hx
    exact ⟨n, by simp only [axisPower, ZMod.val_natCast, ← ha, pow_mod_orderOf]⟩
  have hfs : Function.Surjective f := by
    intro x
    rcases hform x with h | h
    · obtain ⟨i, hi⟩ := hp x h
      exact ⟨.a i, (hf _).trans hi⟩
    · obtain ⟨i, hi⟩ := hp _ h
      exact ⟨.xa i, (hf _).trans ((congrArg (b * ·) hi).trans (mul_inv_cancel_left b x))⟩
  exact ⟨(MulEquiv.ofBijective f ⟨hfi, hfs⟩).symm⟩

private theorem forms_of_unique {S : Type*} [Group S] (t a : S) (ha : a ^ 2 ≠ 1)
    (h4 : ∀ x : S, x ^ 4 = 1) (hu : ∀ x : S, orderOf x = 2 → x = t) :
    let A := Subgroup.zpowers a
    (∀ x : S, x ∉ A → x ^ 2 = a ^ 2) ∧ ∀ x : S, x ∉ A → SemiconjBy x a⁻¹ a := by
  intro A
  have hs (x : S) (hx : x ^ 2 ≠ 1) : x ^ 2 = t := hu _ (orderOf_eq_prime (by
    rw [← pow_mul]; exact h4 x) hx)
  have hz : t ∈ A := hs a ha ▸ A.pow_mem (Subgroup.mem_zpowers a) 2
  have hsq (x : S) (hx : x ∉ A) : x ^ 2 = a ^ 2 := by
    apply (hs x ?_).trans (hs a ha).symm
    intro h
    have hne : x ≠ 1 := fun he ↦ hx (he ▸ A.one_mem)
    exact hx (hu x (orderOf_eq_prime h hne) ▸ hz)
  refine ⟨hsq, fun x hx ↦ ?_⟩
  have hxa : x * a ∉ A := fun he ↦ hx ((A.mul_mem_cancel_right (Subgroup.mem_zpowers a)).mp he)
  have he := (hsq (x * a) hxa).trans (hsq x hx).symm
  have hh : a * x * a = x := mul_left_cancel (a := x) (by simpa only [sq, mul_assoc] using he)
  exact (eq_mul_inv_iff_mul_eq.mpr hh).symm

/-- **The unique-involution case in exponent four.** If $S$ is finite, $x^4=1$ for every
$x\in S$, and every involution of $S$ is equal to $t$, then $S$ is cyclic or isomorphic to $Q_8$.
The cyclic alternative includes the trivial group and the group of order two.

Source: [E. C. Dade, *Character Theory Pertaining to Finite Simple Groups*
(§15, Lemma 15.4 restricted to exponent dividing four, pp. 324–325)][dade1971simple]. -/
public theorem cyclic_or_quaternion_of_unique {S : Type*} [Group S] [Finite S] (t : S)
    (h4 : ∀ x : S, x ^ 4 = 1) (hu : ∀ x : S, orderOf x = 2 → x = t) :
    IsCyclic S ∨ Nonempty (S ≃* QuaternionGroup 2) := by
  classical
  by_cases hc : IsCyclic S
  · exact Or.inl hc
  right
  have hout (x : S) : ∃ b : S, b ∉ Subgroup.zpowers x := by
    by_contra! hh
    exact hc (isCyclic_iff_exists_zpowers_eq_top.mpr ⟨x, (Subgroup.eq_top_iff' _).mpr hh⟩)
  obtain ⟨a, ha⟩ := hout t
  have hne : a ≠ 1 := fun he ↦ ha (he ▸ (Subgroup.zpowers t).one_mem)
  have ha2 : a ^ 2 ≠ 1 := fun he ↦ ha (hu a (orderOf_eq_prime he hne) ▸ Subgroup.mem_zpowers _)
  have ha4 : orderOf a = 4 := orderOf_eq_prime_pow (p := 2) (n := 1) (by simpa using ha2) (h4 a)
  obtain ⟨hsq, hflip⟩ := forms_of_unique t a ha2 h4 hu
  obtain ⟨b, hb⟩ := hout a
  apply quaternion_of_forms a b ha4 (by rw [← sq, hsq b hb]) (hflip b hb)
  intro x
  by_cases hx : x ∈ Subgroup.zpowers a
  · exact Or.inl hx
  right
  by_contra hnx
  have hen := (hflip b hb).inv_symm_left.mul_left (hflip x hx)
  have he : a = a⁻¹ := mul_right_cancel ((hflip _ hnx).eq.symm.trans hen.eq)
  exact ha2 ((sq a).trans ((congrArg (a * ·) he).trans (mul_inv_cancel a)))

end MathlibExt.GroupTheory.SimpleGroupQuaternionSylow
