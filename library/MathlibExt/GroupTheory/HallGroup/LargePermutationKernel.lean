/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Basic
public import Mathlib.SetTheory.Cardinal.Arithmetic
public import Mathlib.Algebra.Group.Pi.Basic

/-!
# Small images of products of symmetric groups

A permutation of an uncountable set has as many orbits as points. Split these orbits into
halves. Each half can be moved to one level of one stripe, where a commutator of shifts
kills it in any sufficiently small image. All coordinates use the same pair of shifts.
-/

open Equiv Equiv.Perm Cardinal

namespace HallGroup

variable {X J : Type}

private theorem splitOrbits (f : Perm X) (h : ℵ₀ < #J) (hc : #X = #J) :
    ∃ (e : J ⊕ J ≃ X) (s t : Perm J),
      (∀ x, f (e (.inl x)) = e (.inl (s x))) ∧ (∀ x, f (e (.inr x)) = e (.inr (t x))) := by
  classical
  let Q := Quotient (SameCycle.setoid f)
  let q : X → Q := Quotient.mk _
  have hq : #Q = #J := by
    refine le_antisymm (mk_quotient_le.trans hc.le) (le_of_not_gt fun hlt => ?_)
    have hs : Function.Surjective (fun z : Q × ℤ => (f ^ z.2) z.1.out) := by
      intro x
      obtain ⟨n, hn⟩ : f.SameCycle (q x).out x := Quotient.mk_out (s := SameCycle.setoid f) x
      exact ⟨(q x, n), hn⟩
    have hl := mk_le_of_surjective hs
    rw [hc, mk_prod, lift_id, lift_id, mk_int] at hl
    exact (mul_lt_of_lt h.le hlt h).not_ge hl
  obtain ⟨u⟩ : Nonempty (J ⊕ J ≃ Q) := Cardinal.eq.mp (by
    rw [mk_sum, lift_id, add_eq_self h.le, hq])
  let p : X → Prop := fun x => ∃ j, q x = u (.inl j)
  have hp (x) : p (f x) ↔ p x := by
    have he : q (f x) = q x := Quotient.sound (SameCycle.refl f x).apply_left
    simp only [p, he]
  have half (r : X → Prop) (v : J → Q) (hv : Function.Injective v)
      (hr : ∀ j, r (v j).out) : Nonempty (J ≃ Subtype r) := by
    apply Cardinal.eq.mp
    refine le_antisymm (mk_le_of_injective (f := fun j => (⟨_, hr j⟩ : Subtype r)) ?_)
      ((mk_subtype_le r).trans hc.le)
    exact fun _ _ he => hv (Quotient.out_injective (congrArg Subtype.val he))
  obtain ⟨a⟩ := half p (u ∘ Sum.inl) (u.injective.comp Sum.inl_injective)
    (fun j => ⟨j, Quotient.out_eq _⟩)
  obtain ⟨b⟩ := half (fun x => ¬p x) (u ∘ Sum.inr) (u.injective.comp Sum.inr_injective) (by
    rintro j ⟨k, hk⟩
    have he := u.injective ((Quotient.out_eq (u (.inr j))).symm.trans hk)
    cases he)
  let l := f.subtypePerm hp
  let r := f.subtypePerm (p := fun x => ¬p x) (fun x => not_congr (hp x))
  refine ⟨(sumCongr a b).trans (sumCompl p), a.symm.permCongr l, b.symm.permCongr r, ?_, ?_⟩
  · intro x
    change f (a x) = (a (a.symm (l (a x)))).val
    rw [apply_symm_apply]; rfl
  · intro x
    change f (b x) = (b (b.symm (r (b x)))).val
    rw [apply_symm_apply]; rfl

private abbrev Space (J : Type) := J × ℤ × J

private theorem space_card (h : ℵ₀ ≤ #J) : #(Space J) = #J := by
  simp only [Space, mk_prod, lift_id, mk_int, mul_eq_max le_rfl h, max_eq_right h,
    mul_eq_self h]

open Classical in
private noncomputable def shift (i : J) : Perm (Space J) where
  toFun z := (z.1, if z.1 = i then z.2.1 + 1 else z.2.1, z.2.2)
  invFun z := (z.1, if z.1 = i then z.2.1 - 1 else z.2.1, z.2.2)
  left_inv := by rintro ⟨k, n, x⟩; by_cases hk : k = i <;> simp [hk]
  right_inv := by rintro ⟨k, n, x⟩; by_cases hk : k = i <;> simp [hk]

open Classical in
private noncomputable def levels (i : J) (p : ℤ → Prop) (s : Perm J) : Perm (Space J) where
  toFun z := (z.1, z.2.1, if z.1 = i ∧ p z.2.1 then s z.2.2 else z.2.2)
  invFun z := (z.1, z.2.1, if z.1 = i ∧ p z.2.1 then s.symm z.2.2 else z.2.2)
  left_inv := by rintro ⟨k, n, x⟩; by_cases hk : k = i ∧ p n <;> simp [hk]
  right_inv := by rintro ⟨k, n, x⟩; by_cases hk : k = i ∧ p n <;> simp [hk]

private noncomputable abbrev slice (i : J) := levels i (· = 0)

private theorem slice_shift (i : J) (s : Perm J) :
    slice i s * shift i * levels i (0 ≤ ·) s = levels i (0 ≤ ·) s * shift i := by
  ext ⟨k, n, x⟩ : 1
  by_cases hk : k = i
  · subst k
    rcases lt_trichotomy n (-1) with hn | hn | hn
    · simp [slice, shift, levels, show ¬0 ≤ n by omega, show ¬0 ≤ n + 1 by omega,
        show n + 1 ≠ 0 by omega]
    · subst n; simp [slice, shift, levels]
    · simp [slice, shift, levels, show 0 ≤ n by omega, show 0 ≤ n + 1 by omega,
        show n + 1 ≠ 0 by omega]
  · simp [slice, shift, levels, hk]

private theorem other_shift {i j : J} (h : i ≠ j) (s : Perm J) :
    shift j * levels i (0 ≤ ·) s = levels i (0 ≤ ·) s * shift j := by
  ext ⟨k, n, x⟩ : 1
  by_cases hk : k = i
  · subst k; simp [shift, levels, h]
  · simp [shift, levels, hk]

private theorem sliceChart (h : ℵ₀ ≤ #J) (i : J) :
    ∃ c : J ⊕ J ≃ Space J, ∀ (s : Perm J) (x : J),
      slice i s (c (.inl x)) = c (.inl (s x)) ∧ slice i s (c (.inr x)) = c (.inr x) := by
  classical
  let p : Space J → Prop := fun z => z.1 = i ∧ z.2.1 = 0
  let l : J ≃ Subtype p :=
    { toFun := fun x => ⟨(i, 0, x), rfl, rfl⟩
      invFun := fun z => z.val.2.2
      left_inv := fun _ => rfl
      right_inv := by
        rintro ⟨⟨k, n, x⟩, hk, hn⟩
        change k = i at hk
        change n = 0 at hn
        subst k n
        rfl }
  obtain ⟨r⟩ : Nonempty (J ≃ {z // ¬ p z}) := by
    apply Cardinal.eq.mp
    let u : J → {z // ¬ p z} := fun x => ⟨(i, 1, x), by simp [p]⟩
    refine le_antisymm (mk_le_of_injective (f := u) ?_)
      ((mk_subtype_le _).trans (space_card h).le)
    exact fun _ _ he => congrArg (fun z => z.val.2.2) he
  refine ⟨(sumCongr l r).trans (sumCompl p), fun s x => ⟨?_, ?_⟩⟩
  · change slice i s (i, 0, x) = (i, 0, s x)
    simp [slice, levels]
  · change slice i s (r x).val = (r x).val
    have hn : ¬((r x).val.1 = i ∧ (r x).val.2.1 = 0) := (r x).property
    simp [slice, levels, hn]

private theorem factor (h : ℵ₀ < #J) (i : J) (f : Perm (Space J)) :
    ∃ (a b : Perm (Space J)) (s t : Perm J),
      f = (a * slice i s * a⁻¹) * (b * slice i t * b⁻¹) := by
  obtain ⟨e, s, t, hs, ht⟩ := splitOrbits f h (space_card h.le)
  obtain ⟨c, hc⟩ := sliceChart h.le i
  let a := c.symm.trans e
  let b := c.symm.trans ((sumComm J J).trans e)
  refine ⟨a, b, s, t, ?_⟩
  have left (x) : a⁻¹ (e x) = c x := by simp [a]
  have right (x) : b⁻¹ (e x) = c (sumComm J J x) := by simp [b]
  have la (x) : a (c x) = e x := by simp [a]
  have rb (x) : b (c x) = e (sumComm J J x) := by simp [b]
  apply Perm.ext
  intro z
  obtain ⟨x, rfl⟩ := e.surjective z
  simp only [Perm.mul_apply]
  have sl (x) : sumComm J J (.inl x) = .inr x := rfl
  have sr (x) : sumComm J J (.inr x) = .inl x := rfl
  cases x with
  | inl x => rw [right, sl, (hc t x).2, rb, sr, left, (hc s x).1, la, hs]
  | inr x => rw [right, sr, (hc t x).1, rb, sl, left, (hc s (t x)).2, la, ht]

/-- **Small images of products of symmetric groups.** For uncountable `J`, any homomorphism
from a full product of symmetric groups on `J × ℤ × J` to a group smaller than `J` is trivial.
The set of coordinates is arbitrary. -/
public theorem small_image {K I : Type} [Group K] (h : ℵ₀ < #J) (hk : #K < #J)
    (φ : (I → Perm (J × ℤ × J)) →* K) (f : I → Perm (J × ℤ × J)) : φ f = 1 := by
  let T : J → I → Perm (Space J) := fun i _ => shift i
  have hn : ¬Function.Injective (fun i => φ (T i)) := fun hi => hk.not_ge (mk_le_of_injective hi)
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i, j, he, hij⟩ := hn
  have kill (s : I → Perm J) : φ (fun k => slice i (s k)) = 1 := by
    let U : I → Perm (Space J) := fun k => levels i (0 ≤ ·) (s k)
    have eq₁ : (fun k => slice i (s k)) * T i * U = U * T i :=
      funext fun k => slice_shift i (s k)
    have eq₂ : T j * U = U * T j := funext fun k => other_shift hij (s k)
    have ha := congrArg φ eq₁
    rw [map_mul, map_mul, he, mul_assoc, ← map_mul, eq₂] at ha
    rw [map_mul φ U (T i), he, ← map_mul φ U (T j)] at ha
    exact mul_right_cancel (ha.trans (one_mul _).symm)
  choose a b s t hf using fun k => factor h i (f k)
  have hf' : f = (a * (fun k => slice i (s k)) * a⁻¹) *
      (b * (fun k => slice i (t k)) * b⁻¹) := funext hf
  rw [hf']
  simp only [map_mul, map_inv, kill, mul_one, mul_inv_cancel]

end HallGroup
