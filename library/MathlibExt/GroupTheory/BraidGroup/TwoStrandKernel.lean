/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.BraidGroup.Winding
public import MathlibExt.GroupTheory.BraidGroup.TwistSupport
import Mathlib.Tactic.Group

/-!
# Pure braids that become trivial when either of two strands is forgotten

## Main definitions

* `act m q`: the action of a pure braid `q` by conjugation on the pure braids that become trivial
  when the first strand is forgotten.

## Main statements

* `eq_conj_pow`: let `𝒬` be a set of pure braids that, once the second strand is forgotten, do not
  all commute with a nontrivial winding of the first strand. A pure braid that commutes with `𝒬`,
  and that becomes trivial both when the first strand is forgotten and when the second strand is
  forgotten, is a conjugate of a power of the full twist of these two strands.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.BraidGroup

open FreeGroup (of)
open SemidirectProduct (inl inr)
open MatrixGroups
open scoped Pointwise

/-! ### The action of a pure braid on the winding part -/

/- The automorphism of the free group by which a braid acts on the kernel of forgetting the first
strand. -/
def act (m : ℕ) (q : Br (m + 1)) : FreeGroup ℕ →* FreeGroup ℕ :=
  (MulAut.conj (coc m q 0).left).toMonoidHom.comp (rho m (coc m q 0).right).toMonoidHom

theorem act_apply (m : ℕ) (q : Br (m + 1)) (v : FreeGroup ℕ) :
    act m q v = (coc m q 0).left * rho m (coc m q 0).right v * (coc m q 0).left⁻¹ := rfl

theorem eq_emb {m : ℕ} {q : Br (m + 1)} (hq : q ∈ Pu (m + 1)) :
    q = wind (m + 1) (coc m q 0).left * sh m (coc m q 0).right := by
  have h1 := reconstruct q 0 (by omega)
  rwa [mem_Pu.1 hq, inv_one, Equiv.Perm.one_apply, tt, mul_one, one_mul, emb_mk] at h1

theorem wind_act {m : ℕ} {q : Br (m + 1)} (hq : q ∈ Pu (m + 1)) (v : FreeGroup ℕ) :
    wind (m + 1) (act m q v) = q * wind (m + 1) v * q⁻¹ := by
  conv_rhs => rw [eq_emb hq]
  rw [act_apply, map_mul, map_mul, map_inv, wind_rho]
  group

theorem act_mem_FF {m : ℕ} (q : Br (m + 1)) {v : FreeGroup ℕ} (hv : v ∈ FF m) :
    act m q v ∈ FF m := by
  rw [act_apply]
  exact mul_mem (mul_mem (coc_left_mem q 0) (rho_mem_FF _ hv)) (inv_mem (coc_left_mem q 0))

/- The induced automorphism after forgetting a second strand. -/
def actBar (m : ℕ) (q : Br (m + 1 + 1)) : FreeGroup ℕ →* FreeGroup ℕ :=
  (MulAut.conj (piF (coc (m + 1) q 0).left)).toMonoidHom.comp
    (rho m (del m 0 (coc (m + 1) q 0).right)).toMonoidHom

theorem piF_act {m : ℕ} {q : Br (m + 1 + 1)} (hq : q ∈ Pu (m + 1 + 1)) (v : FreeGroup ℕ) :
    piF (act (m + 1) q v) = actBar m q (piF v) := by
  have hb : (coc (m + 1) q 0).right ∈ Pu (m + 1) := del_mem (j := 0) (by omega) hq
  rw [act_apply, map_mul, map_mul, map_inv, piF_rho hb]
  rfl

theorem actBar_injective (m : ℕ) (q : Br (m + 1 + 1)) : Function.Injective (actBar m q) :=
  fun _ _ h => (rho m (del m 0 (coc (m + 1) q 0).right)).injective ((MulAut.conj _).injective h)

theorem wind_actBar {m : ℕ} {q : Br (m + 1 + 1)} (hq : q ∈ Pu (m + 1 + 1)) (v : FreeGroup ℕ) :
    wind (m + 1) (actBar m q v) =
      del (m + 1) 1 q * wind (m + 1) v * (del (m + 1) 1 q)⁻¹ := by
  have h1 : del (m + 1) 1 (q * wind (m + 1 + 1) (shF v) * q⁻¹) =
      del (m + 1) 1 q * wind (m + 1) v * (del (m + 1) 1 q)⁻¹ := by
    have h2 := del_mul_pure (inv_mem hq) (h := q) 1
    rw [inv_mul_cancel, del, coc_one] at h2
    rw [del_mul_pure (mul_mem hq (wind_mem _)), del_mul_pure hq, del_one_wind, piF_shF,
      eq_inv_of_mul_eq_one_left h2.symm]
  rw [← h1, ← wind_act hq, del_one_wind, piF_act hq, piF_shF]

/- The element that conjugates `X₀` to its image. -/
theorem exists_act_zero {m : ℕ} {q : Br (m + 1)} (hq : q ∈ Pu (m + 1)) :
    ∃ v, act m q (of 0) = v * of 0 * v⁻¹ := by
  obtain ⟨κ, hκ⟩ := rho_of_conj (coc m q 0).right 0
  have hb : (coc m q 0).right ∈ Pu m := del_mem (j := 0) (by omega) hq
  rw [mem_Pu.1 hb, Equiv.Perm.one_apply] at hκ
  exact ⟨(coc m q 0).left * κ, by rw [act_apply, hκ]; group⟩

/- The action of a pure braid lifts along `thF`. -/
theorem exists_lift_act {m : ℕ} {q : Br (m + 1 + 1)} (hq : q ∈ Pu (m + 1 + 1)) :
    ∃ (v : FreeGroup ℕ) (X : FreeGroup (FreeGroup ℕ) →* FreeGroup (FreeGroup ℕ)),
      (∀ x, thF (X x) = act (m + 1) q (thF x)) ∧
      ∀ g, ∃ k, X (of g) = k * of (actBar m q g * v) * k⁻¹ := by
  obtain ⟨v, hv⟩ := exists_act_zero hq
  have hker : ∀ g, piF (act (m + 1) q (thF (of g))) = 1 := fun g => by
    have h1 : piF (thF (of g)) = 1 := by
      rw [thF_of, map_mul, map_mul, piF_zero, mul_one, map_inv, mul_inv_cancel]
    rw [piF_act hq, h1, map_one]
  let X : FreeGroup (FreeGroup ℕ) →* FreeGroup (FreeGroup ℕ) :=
    FreeGroup.lift fun g => (splitF (act (m + 1) q (thF (of g)))).left
  have hX : ∀ x, thF (X x) = act (m + 1) q (thF x) := by
    intro x
    have : thF.comp X = (act (m + 1) q).comp thF := FreeGroup.ext_hom _ _ fun g => by
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.lift_apply_of]
      conv_rhs => rw [split_eq (act (m + 1) q (thF (of g))), hker, map_one, mul_one]
    exact DFunLike.congr_fun this x
  refine ⟨piF v, X, hX, fun g => ?_⟩
  set h := act (m + 1) q (shF g) * v with hh
  have hp : piF h = actBar m q g * piF v := by rw [hh, map_mul, piF_act hq, piF_shF]
  refine ⟨(splitF h).left, thF_injective ?_⟩
  rw [hX, thF_of, map_mul, map_mul, map_inv, hv, map_mul, map_mul, map_inv, thF_of, ← hp]
  have h1 := split_eq h
  calc act (m + 1) q (shF g) * (v * of 0 * v⁻¹) * (act (m + 1) q (shF g))⁻¹ = h * of 0 * h⁻¹ := by
        rw [hh]; group
    _ = _ := by conv_lhs => rw [h1]
                group

/- **Conjugates of a power of a twist.** Let `𝒬` be a set of pure braids that, once the second
strand is forgotten, do not all commute with a nontrivial winding of the first strand. A pure braid
that commutes with `𝒬`, and that becomes trivial both when the first strand is forgotten and when
the second strand is forgotten, is conjugate, by a pure braid, to a power of the twist of these two
strands. -/
theorem eq_conj_pow {m : ℕ} {y : Br (m + 1 + 1)} (hy : y ∈ Pu (m + 1 + 1))
    (h0 : del (m + 1) 0 y = 1) (h1 : del (m + 1) 1 y = 1) (𝒬 : Set (Br (m + 1 + 1)))
    (hQ : ∀ q ∈ 𝒬, q ∈ Pu (m + 1 + 1) ∧ Commute q y)
    (huniq : ∀ δ ∈ FF m, (∀ q ∈ 𝒬, Commute (wind (m + 1) δ) (del (m + 1) 1 q)) → δ = 1) :
    ∃ k ∈ Pu (m + 1 + 1), ∃ a : ℤ,
      y = k * (s (m + 1 + 1) 0 * s (m + 1 + 1) 0) ^ a * k⁻¹ := by
  set w := (coc (m + 1) y 0).left with hw
  have hyw : y = wind (m + 1 + 1) w := eq_wind hy h0
  have hwF : w ∈ FF (m + 1) := coc_left_mem y 0
  have hpi : piF w = 1 := by
    rw [hyw, del_one_wind] at h1
    exact wind_injOn (piF_mem_FF hwF) (one_mem _) (by rw [h1, map_one])
  have hwx : thF (splitF w).left = w := by conv_rhs => rw [split_eq w, hpi, map_one, mul_one]
  have hxQ := split_left_mem hwF
  -- the family of endomorphisms
  choose v X hX hXc using fun q : 𝒬 => exists_lift_act (hQ q q.2).1
  have hfix : ∀ q : 𝒬, X q (splitF w).left = (splitF w).left := by
    intro q
    apply thF_injective
    rw [hX, hwx]
    refine wind_injOn (act_mem_FF _ hwF) hwF ?_
    rw [wind_act (hQ q q.2).1, ← hyw, (hQ q q.2).2.eq, mul_inv_cancel_right]
  have hinj : ∀ q : 𝒬, Function.Injective fun g => actBar m q g * v q := fun q a b h =>
    actBar_injective m q (mul_right_cancel h)
  have hiter : ∀ (q : 𝒬) (n : ℕ) (a b : FreeGroup ℕ),
      (fun g => actBar m q g * v q)^[n] a * ((fun g => actBar m q g * v q)^[n] b)⁻¹ =
        (actBar m q)^[n] (a * b⁻¹) := by
    intro q n a b
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', Function.iterate_succ_apply',
        ← ih, map_mul, map_inv]
      group
  have hwbar : ∀ (q : 𝒬) (n : ℕ) (a : FreeGroup ℕ), wind (m + 1) ((actBar m q)^[n] a) =
      del (m + 1) 1 q ^ n * wind (m + 1) a * (del (m + 1) 1 q ^ n)⁻¹ := by
    intro q n a
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', wind_actBar (hQ q q.2).1, ih, pow_succ']
      group
  rcases fixed_eq_conj X (fun q g => actBar m q g * v q) hinj hXc hfix hxQ (by
    intro g hg g' hg' hp hp'
    have h2 : g * g'⁻¹ = 1 := by
      refine huniq _ (mul_mem hg (inv_mem hg')) fun q hq => ?_
      obtain ⟨n, hn, hn'⟩ := hp ⟨q, hq⟩
      obtain ⟨n', hn1, hn1'⟩ := hp' ⟨q, hq⟩
      have e4 : (fun g => actBar m q g * v ⟨q, hq⟩)^[n * n'] g = g := by
        rw [Function.iterate_mul]; exact Function.iterate_fixed hn' n'
      have e5 : (fun g => actBar m q g * v ⟨q, hq⟩)^[n * n'] g' = g' := by
        rw [mul_comm n, Function.iterate_mul]; exact Function.iterate_fixed hn1' n
      have e1 : (actBar m q)^[n * n'] (g * g'⁻¹) = g * g'⁻¹ := by
        rw [← hiter ⟨q, hq⟩, e4, e5]
      have e2 := hwbar ⟨q, hq⟩ (n * n') (g * g'⁻¹)
      rw [e1] at e2
      have e3 : Commute (wind (m + 1) (g * g'⁻¹)) (del (m + 1) 1 q ^ (n * n')) :=
        (eq_mul_inv_iff_mul_eq.1 e2)
      refine commute_of_zpow (k := (n * n' : ℕ)) (by exact_mod_cast (Nat.mul_pos hn hn1).ne')
        (del_mem (by omega) (hQ q hq).1) (by rw [zpow_natCast]; exact e3)
    exact mul_inv_eq_one.1 h2) with h2 | ⟨g, k, a, _, h2⟩
  · refine ⟨1, one_mem _, 0, ?_⟩
    rw [hyw, ← hwx, h2]
    simp
  · refine ⟨wind (m + 1 + 1) (thF k * shF g), wind_mem _, a, ?_⟩
    have e1 : wind (m + 1 + 1) (of 0) = s (m + 1 + 1) 0 * s (m + 1 + 1) 0 := by
      rw [wind_of, tt, inv_one, one_mul, mul_one]
    have e2 : thF (k * of g ^ a * k⁻¹) = thF k * shF g * of 0 ^ a * (thF k * shF g)⁻¹ := by
      rw [map_mul, map_mul, map_inv, map_zpow, thF_of, conj_zpow]
      group
    rw [hyw, ← hwx, h2, e2, ← e1, ← map_zpow, map_mul, map_mul, map_inv]

end MathlibExt.GroupTheory.BraidGroup
