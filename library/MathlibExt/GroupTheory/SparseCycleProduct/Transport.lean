/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SparseCycleProduct.Tables
import Mathlib.Tactic.Group

/-!
# Independent conjugator signs for triples of marked permutations

We construct three reference 5-cycles admitting a product-one variant for each
choice of three conjugator signs. The conjugators fix the common mark, so they
extend by the identity over any tile. Rotation and reversed inversion permute the roles
of the three profiles.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.SparseCycleProduct

local notation "sg" => Equiv.Perm.sign

/-- On a common alphabet of size `n`, there are three marked permutations with
profiles `X, Y, Z` and a common mark. For every triple of signs they admit separate
conjugators fixing that mark with those signs, giving a product-one triple. -/
def Realized (n : ℕ) (X Y Z : Profile) : Prop :=
  ∃ (α : Type) (_ : Fintype α) (_ : DecidableEq α) (p : α) (A B C : Equiv.Perm α),
    Fintype.card α = n ∧ Marked A p X ∧ Marked B p Y ∧ Marked C p Z ∧
    ∀ i j k : ℤˣ, ∃ u v w : Equiv.Perm α,
      u p = p ∧ v p = p ∧ w p = p ∧ sg u = i ∧ sg v = j ∧ sg w = k ∧
      (u * A * u⁻¹) * (v * B * v⁻¹) * (w * C * w⁻¹) = 1

variable {n m : ℕ} {X Y Z : Profile}

/-- A realization of `X, Y, Z` gives one of `Y, Z, X` on the same number of letters,
by `mul_eq_one_comm` on the first factor and the product of the other two. -/
theorem Realized.rotate (h : Realized n X Y Z) : Realized n Y Z X := by
  obtain ⟨α, _, _, p, A, B, C, hn, hA, hB, hC, h⟩ := h
  refine ⟨α, _, _, p, B, C, A, hn, hB, hC, hA, ?_⟩
  intro i j k
  obtain ⟨u, v, w, hu, hv, hw, hi, hj, hk, he⟩ := h k i j
  rw [mul_assoc] at he
  exact ⟨v, w, u, hv, hw, hu, hj, hk, hi, mul_eq_one_comm.mp he⟩

/-- A realization of `X, Y, Z` gives one of `Z, Y, X` on the same number of letters
by inverting the three permutations. -/
theorem Realized.reverse (h : Realized n X Y Z) : Realized n Z Y X := by
  obtain ⟨α, _, _, p, A, B, C, hn, hA, hB, hC, h⟩ := h
  refine ⟨α, _, _, p, C⁻¹, B⁻¹, A⁻¹, hn, hC.inv, hB.inv, hA.inv, ?_⟩
  intro i j k
  obtain ⟨u, v, w, hu, hv, hw, hi, hj, hk, he⟩ := h k j i
  refine ⟨w, v, u, hw, hv, hu, hk, hj, hi, ?_⟩
  simpa only [mul_inv_rev, inv_inv, inv_one, mul_assoc] using congrArg Inv.inv he

variable {α β : Type} [DecidableEq α] [DecidableEq β] {p : α}

private theorem splice_product {A B C : Equiv.Perm α} {a b c : Equiv.Perm β}
    (p : α) {x y z : β} (h : A * B * C = 1) (ht : a * b * c = 1)
    (hx : a y = x) (hy : b z = y) (hz : c x = z) :
    splice p y A a * splice p z B b * splice p x C c = 1 := by
  have ht' : paste p y A a * paste p z B b * paste p x C c = 1 := by
    simp only [paste, hx, hy, hz, mul_assoc]
    rw [Equiv.swap_mul_self_mul, Equiv.swap_mul_self_mul,
      ← mul_assoc (A.sumCongr a), ← mul_assoc (A.sumCongr a * B.sumCongr b),
      Equiv.Perm.sumCongr_mul, Equiv.Perm.sumCongr_mul, h, ht,
      Equiv.Perm.sumCongr_one, one_mul, Equiv.swap_mul_self]
  ext i
  exact DFunLike.congr_fun ht' i.val

private def liftFix (β : Type) (u : Equiv.Perm α) (hu : u p = p) :
    Equiv.Perm (Next p β) :=
  (u.sumCongr 1).subtypePerm (off (congrArg Sum.inl hu))

private theorem lift_sign [Fintype α] [Fintype β] (u : Equiv.Perm α) (hu : u p = p) :
    sg (liftFix β u hu) = sg u := by
  unfold liftFix
  rw [Equiv.Perm.sign_subtypePerm, Equiv.Perm.sign_sumCongr, map_one, mul_one]
  rintro x hx rfl
  exact hx (congrArg Sum.inl hu)

private theorem splice_conj (A u : Equiv.Perm α) (a : Equiv.Perm β) (y : β) (hu : u p = p) :
    liftFix β u hu * splice p y A a * (liftFix β u hu)⁻¹ = splice p y (u * A * u⁻¹) a := by
  let U := u.sumCongr (1 : Equiv.Perm β)
  have commute (b : β) : U * Equiv.swap (.inl p) (.inr b) =
      Equiv.swap (.inl p) (.inr b) * U := by
    rw [Equiv.mul_swap_eq_swap_mul, show U (.inl p) = .inl p from congrArg Sum.inl hu,
      show U (.inr b) = .inr b from rfl]
  have he : U * paste p y A a = paste p y (u * A * u⁻¹) a * U := by
    unfold paste
    rw [← mul_assoc, ← mul_assoc, commute, mul_assoc, mul_assoc, mul_assoc,
      ← commute, mul_assoc (Equiv.swap _ _) (Equiv.Perm.sumCongr _ _),
      ← mul_assoc ((u * A * u⁻¹).sumCongr a), ← mul_assoc U]
    simp only [U, Equiv.Perm.sumCongr_mul, one_mul, mul_one, inv_mul_cancel_right]
  rw [mul_inv_eq_iff_eq_mul]
  ext i
  exact DFunLike.congr_fun he i.val

/-- Given a realization and a tile on `m + 1` letters, the profiles updated by
its three steps have a realization on `m` additional letters. -/
theorem Realized.extend {a b c : Step} (h : Realized n X Y Z) (t : Tile m a b c) :
    Realized (n + m) (a.act m X) (b.act m Y) (c.act m Z) := by
  obtain ⟨α, _, _, p, A, B, C, hn, hA, hB, hC, h⟩ := h
  obtain ⟨f, g, k, x, y, z, o, ht, hx, hy, hz, hf, hg, hk⟩ := t
  refine ⟨Next p (Fin (m + 1)), _, _, fresh p o, splice p y A f, splice p z B g,
    splice p x C k, ?_, hA.splice (by rwa [hx]), hB.splice (by rwa [hy]),
    hC.splice (by rwa [hz]), ?_⟩
  · unfold Next
    rw [Fintype.card_subtype_compl (fun x : α ⊕ Fin (m + 1) => x = Sum.inl p),
      Fintype.card_subtype_eq,
      Fintype.card_sum, Fintype.card_fin, hn]
    omega
  intro i j l
  obtain ⟨u, v, w, hu, hv, hw, hi, hj, hl, he⟩ := h i j l
  refine ⟨liftFix _ u hu, liftFix _ v hv, liftFix _ w hw, rfl, rfl, rfl,
    (lift_sign u hu).trans hi, (lift_sign v hv).trans hj, (lift_sign w hw).trans hl, ?_⟩
  rw [splice_conj, splice_conj, splice_conj]
  exact splice_product p he ht hx hy hz


private def five : Equiv.Perm (Fin 5) := [0, 1, 2, 3, 4].formPerm

-- The two permutations after the first are read in cyclic order from zero.
-- The swaps relabel the standard cycle in precisely these orders.
private theorem initial_pair (j k : ℤˣ) :
    ∃ v w : Equiv.Perm (Fin 5), v 0 = 0 ∧ w 0 = 0 ∧ sg v = j ∧ sg w = k ∧
      five * (v * five * v⁻¹) * (w * five * w⁻¹) = 1 := by
  let s : Fin 5 → Fin 5 → Equiv.Perm (Fin 5) := Equiv.swap
  rcases Int.units_eq_one_or j with rfl | rfl <;> rcases Int.units_eq_one_or k with rfl | rfl
  case' inl.inl => refine ⟨s 1 3 * s 2 3, s 1 2 * s 2 3, ?_⟩
  case' inl.inr => refine ⟨1, s 1 3 * s 2 3 * s 3 4, ?_⟩
  case' inr.inl => refine ⟨s 1 3 * s 2 3 * s 3 4, 1, ?_⟩
  case' inr.inr => refine ⟨s 1 2 * s 2 4 * s 3 4, s 1 2 * s 2 4 * s 3 4, ?_⟩
  all_goals
    simp only [s, map_mul, map_one, Equiv.Perm.sign_swap']
    decide +kernel

/-- On five letters three marked 5-cycles admit product-one variants with
all eight choices of conjugator signs. -/
theorem initial : Realized 5 (5, 0) (5, 0) (5, 0) := by
  have h : Marked five 0 (5, 0) :=
    ⟨[0, 1, 2, 3, 4], 1, by decide, by decide, rfl, (mul_one _).symm, fun _ _ => rfl, by simp⟩
  refine ⟨Fin 5, _, _, 0, five, five, five, Fintype.card_fin _, h, h, h, ?_⟩
  intro i j k
  rcases Int.units_eq_one_or i with rfl | rfl
  · obtain ⟨v, w, hv, hw, hj, hk, he⟩ := initial_pair j k
    exact ⟨1, v, w, rfl, hv, hw, map_one _, hj, hk, by simpa using he⟩
  · obtain ⟨v, w, hv, hw, hj, hk, he⟩ := initial_pair (-j) (-k)
    let u := Equiv.swap (1 : Fin 5) 2
    have hu : u 0 = 0 := by decide
    have hs : sg u = -1 := Equiv.Perm.sign_swap (by decide)
    refine ⟨u, u * v, u * w, hu, by rw [Equiv.Perm.mul_apply, hv, hu],
      by rw [Equiv.Perm.mul_apply, hw, hu], hs, by simp [hs, hj], by simp [hs, hk], ?_⟩
    calc
      _ = u * (five * (v * five * v⁻¹) * (w * five * w⁻¹)) * u⁻¹ := by group
      _ = 1 := by rw [he]; group

/-- In a realization, all three marked lengths and the alphabet size can be
increased by the same even number, keeping the unmarked profiles unchanged. -/
theorem Realized.fill (h : Realized n X Y Z) (he : m % 2 = 0) :
    Realized (n + m) (X.1 + m, X.2) (Y.1 + m, Y.2) (Z.1 + m, Z.2) := by
  obtain ⟨e, rfl⟩ : ∃ e, m = 2 * e := ⟨m / 2, by omega⟩
  clear he
  induction e with
  | zero => simpa
  | succ e ih =>
    simpa only [Nat.mul_succ, ← Nat.add_assoc, Step.act] using ih.extend filler

end MathlibExt.GroupTheory.SparseCycleProduct
