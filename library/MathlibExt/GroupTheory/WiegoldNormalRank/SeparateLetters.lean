/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Group.OrderIso

/-!
# Separating two letters in an action on an ordered field

One can prescribe the locations of two nearby points by an increasing affine change of coordinates.
Conjugation by a reflection allows either orientation of the original strict inequality.
-/

namespace MathlibExt.GroupTheory.WiegoldNormalRank

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

private theorem affine_pair {x y u v : K} (hxy : x < y) (huv : u < v) :
    ∃ e : K ≃o K, e x = u ∧ e y = v := by
  let k := (v - u) / (y - x)
  have hk : 0 < k := div_pos (sub_pos.mpr huv) (sub_pos.mpr hxy)
  let e := ((OrderIso.addRight (-x)).trans (OrderIso.mulLeft₀ k hk)).trans (OrderIso.addRight u)
  refine ⟨e, ?_, ?_⟩
  · change k * (x + -x) + u = u
    simp
  · change k * (y + -x) + u = v
    rw [← sub_eq_add_neg, div_mul_cancel₀ (v - u) (sub_ne_zero.mpr hxy.ne'), sub_add_cancel]

variable {S : Type*} [Monoid S]

/-- Transport an action through an order isomorphism, from its codomain to its domain. -/
@[expose] public def pullOrderAction {X Y : Type*} [Preorder X] [Preorder Y]
    (ρ : S →* Y ≃o Y) (e : X ≃o Y) : S →* X ≃o X where
  toFun s := e.trans ((ρ s).trans e.symm)
  map_one' := by
    apply RelIso.ext
    intro x
    change e.symm (ρ 1 (e x)) = x
    rw [map_one, RelIso.one_apply, e.symm_apply_apply]
  map_mul' s t := by
    apply RelIso.ext
    intro x
    change e.symm (ρ (s * t) (e x)) = e.symm (ρ s (e (e.symm (ρ t (e x)))))
    rw [map_mul, RelIso.mul_apply, e.apply_symm_apply]

/-- Reverse the coordinates of a line action. The resulting transformations are again increasing. -/
@[expose] public def reflectAction (ρ : S →* K ≃o K) : S →* K ≃o K where
  toFun s := (OrderIso.neg K).trans ((ρ s).dual.trans (OrderIso.neg K).symm)
  map_one' := by
    ext x
    change -(ρ 1 (-x)) = x
    rw [map_one, RelIso.one_apply, neg_neg]
  map_mul' s t := by
    ext x
    change -(ρ (s * t) (-x)) = -(ρ s (- -(ρ t (-x))))
    rw [map_mul, RelIso.mul_apply, neg_neg]

/-- If `f` and `g` act differently, there is an action on the same ordered field sending any
prescribed `y` by `g` strictly below the image of any prescribed `x < y` by `f`. -/
public theorem exists_action_separating_letters (ρ : S →* K ≃o K) {f g : S} (hfg : ρ f ≠ ρ g)
    {x y : K} (hxy : x < y) : ∃ σ : S →* K ≃o K, σ g y < σ f x := by
  obtain ⟨z, hz⟩ : ∃ z, ρ f z ≠ ρ g z := by
    by_contra! h
    exact hfg (RelIso.ext h)
  obtain ⟨τ, u, hu⟩ : ∃ (τ : S →* K ≃o K) (u : K), τ g u < τ f u := by
    rcases lt_or_gt_of_ne hz with h | h
    · refine ⟨reflectAction ρ, -z, ?_⟩
      change -(ρ g (- -z)) < -(ρ f (- -z))
      simpa using h
    · exact ⟨ρ, z, h⟩
  obtain ⟨v, huv, hv⟩ := exists_between ((τ g).lt_symm_apply.mpr hu)
  obtain ⟨e, hx, hy⟩ := affine_pair hxy huv
  refine ⟨pullOrderAction τ e, e.symm.strictMono ?_⟩
  change τ g (e y) < τ f (e x)
  rw [hx, hy]
  exact (τ g).lt_symm_apply.mp hv

/-- A nonidentity transformation can be made to move the first of two prescribed points past
the second, by a change of action. -/
public theorem exists_action_moving_past (ρ : S →* K ≃o K) {f : S} (hf : ρ f ≠ 1)
    {x y : K} (hxy : x < y) : ∃ σ : S →* K ≃o K, y < σ f x := by
  obtain ⟨σ, hσ⟩ := exists_action_separating_letters ρ (f := f) (g := 1) (by rwa [map_one]) hxy
  exact ⟨σ, by simpa only [map_one, RelIso.one_apply] using hσ⟩

/-- For a letter acting nontrivially on an ordered field, its action can be chosen to send one
prescribed point to another exactly. This also covers a step from right to left. -/
public theorem exists_action_step (ρ : S →* K ≃o K) {g : S} (hg : ρ g ≠ 1) (x y : K) :
    ∃ σ : S →* K ≃o K, σ g x = y := by
  obtain ⟨τ, hτ⟩ := exists_action_moving_past ρ hg (show (0 : K) < 1 from zero_lt_one)
  have hpos : 0 < τ g 0 := zero_lt_one.trans hτ
  rcases lt_trichotomy x y with h | rfl | h
  · obtain ⟨e, hx, hy⟩ := affine_pair h hpos
    refine ⟨pullOrderAction τ e, e.injective ?_⟩
    change e (e.symm (τ g (e x))) = e y
    rw [e.apply_symm_apply, hx, hy]
  · exact ⟨1, rfl⟩
  · obtain ⟨e, hy, hx⟩ := affine_pair h (neg_lt_zero.mpr hpos)
    refine ⟨pullOrderAction (reflectAction τ) e, e.injective ?_⟩
    change e (e.symm (-(τ g (-(e x))))) = e y
    rw [e.apply_symm_apply, hx, neg_zero, hy]

end MathlibExt.GroupTheory.WiegoldNormalRank
