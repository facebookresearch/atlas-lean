/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.PresentedGroup
import MathlibExt.GroupTheory.FreeProductTorsion

/-!
# Orders of the generators in a free product of two cyclic groups

The group `⟨x, y | x ^ m, y ^ n⟩` maps to `ℤ/m * ℤ/n`, where the generators have the orders `m` and
`n`, the order `0` meaning infinite order. An element of finite order in this free product is
conjugate into one of the factors, so one of its two projections is trivial. Hence, if `m ≠ 1` and
`n ≠ 1`, the product of the two generators has infinite order.
-/

open Monoid.Coprod Multiplicative

/- The product of nontrivial elements of the two factors has infinite order. -/
private theorem not_isOfFinOrder_inl_mul_inr {G H : Type*} [Group G] [Group H] {g : G} {h : H}
    (hg : g ≠ 1) (hh : h ≠ 1) : ¬IsOfFinOrder (inl g * inr h : Monoid.Coprod G H) := by
  intro hf
  rcases isOfFinOrder_iff.mp hf with ⟨x, -, hx⟩ | ⟨x, -, hx⟩
  · exact hh (by simpa using ((snd : Monoid.Coprod G H →* H).map_isConj hx).symm)
  · exact hg (by simpa using ((fst : Monoid.Coprod G H →* G).map_isConj hx).symm)

/- The generator of the first factor has order `m`. -/
private theorem orderOf_inl (m n : ℕ) :
    orderOf (inl (ofAdd 1) : Monoid.Coprod (Multiplicative (ZMod m)) (Multiplicative (ZMod n))) =
      m := by
  rw [orderOf_injective _ inl_injective, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

/- The generator of the second factor has order `n`. -/
private theorem orderOf_inr (m n : ℕ) :
    orderOf (inr (ofAdd 1) : Monoid.Coprod (Multiplicative (ZMod m)) (Multiplicative (ZMod n))) =
      n := by
  rw [orderOf_injective _ inr_injective, orderOf_ofAdd_eq_addOrderOf, ZMod.addOrderOf_one]

/-- **Orders of the generators and of their product in a free product of cyclic groups.** Let $m$
and $n$ be natural numbers different from $1$, and let $G$ be the group with generators $x$ and $y$
and the relations $x^m = 1$ and $y^n = 1$. In $G$ the elements $x$ and $y$ have the orders $m$ and
$n$, where the order $0$ means infinite order, and $x y$ has infinite order. The letters $x$ and $y$
have the indices `false` and `true`.

See also J. S. Milne, Group Theory, version 4.01 (2025) (not read; unverified). This formalization
makes no claim of independence or priority. -/
public theorem PresentedGroup.orderOf_of_pow_eq_one {m n : ℕ} (hm : m ≠ 1) (hn : n ≠ 1) :
    let G := PresentedGroup ({.of false ^ m, .of true ^ n} : Set (FreeGroup Bool))
    let x : G := .of false
    let y : G := .of true
    orderOf x = m ∧ orderOf y = n ∧ ¬IsOfFinOrder (x * y) := by
  intro G x y
  have hx : x ^ m = 1 :=
    (map_pow (PresentedGroup.mk _) (.of false) m).symm.trans (PresentedGroup.one_of_mem (by simp))
  have hy : y ^ n = 1 :=
    (map_pow (PresentedGroup.mk _) (.of true) n).symm.trans (PresentedGroup.one_of_mem (by simp))
  let f : G →* Monoid.Coprod (Multiplicative (ZMod m)) (Multiplicative (ZMod n)) :=
    PresentedGroup.toGroup (f := fun i => if i then inr (ofAdd 1) else inl (ofAdd 1)) (by
      have h1 := orderOf_dvd_iff_pow_eq_one.mp (orderOf_inl m n).dvd
      have h2 := orderOf_dvd_iff_pow_eq_one.mp (orderOf_inr m n).dvd
      simp [h1, h2])
  have hfx : f x = inl (ofAdd 1) := PresentedGroup.toGroup.of _
  have hfy : f y = inr (ofAdd 1) := PresentedGroup.toGroup.of _
  refine ⟨Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hx) ?_,
    Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hy) ?_, fun h => ?_⟩
  · have h1 := orderOf_map_dvd f x
    rwa [hfx, orderOf_inl] at h1
  · have h1 := orderOf_map_dvd f y
    rwa [hfy, orderOf_inr] at h1
  · have : Nontrivial (ZMod m) := ZMod.nontrivial_iff.mpr hm
    have : Nontrivial (ZMod n) := ZMod.nontrivial_iff.mpr hn
    have h1 := f.isOfFinOrder h
    rw [map_mul, hfx, hfy] at h1
    exact not_isOfFinOrder_inl_mul_inr (ofAdd_eq_one.not.mpr one_ne_zero)
      (ofAdd_eq_one.not.mpr one_ne_zero) h1
