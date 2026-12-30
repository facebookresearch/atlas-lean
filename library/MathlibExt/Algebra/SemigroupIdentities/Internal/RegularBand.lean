/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.SemigroupIdentities.Internal.CutsBasis
public import MathlibExt.Algebra.SemigroupIdentities.Internal.TwoLetter

/-!
# Idempotent monoids that detect the first and the last letter

An idempotent monoid with the law `x a x b x = x a b x` has a basis of identities in few letters if
`DetectsFirst` holds for the monoid and for its opposite.
-/

@[expose] public section

namespace MathlibExt.Algebra.SemigroupIdentities.Internal

variable {S T : Type} [Semigroup S] [Semigroup T]

-- The conditions that `o` is a unit, that all elements are idempotent, that `DropsMiddle` holds,
-- and that `DetectsFirst` holds for `S` and for its opposite.
structure RegularBandLaws (S : Type) [Semigroup S] (o : S) : Prop where
  -- The element `o` is a unit.
  unit : ∀ a : S, o * a = a ∧ a * o = a
  -- All elements are idempotent.
  idem : ∀ a : S, a * a = a
  -- The law `DropsMiddle` holds.
  drops : DropsMiddle S
  -- The condition `DetectsFirst` holds for `S`.
  first : DetectsFirst S
  -- The condition `DetectsFirst` holds for the opposite of `S`.
  last : DetectsFirst Sᵐᵒᵖ

-- At every assignment, the values of `u` and `v`, multiplied by `o` on the right, are equal.
private def SatO (o : S) (u v : List ℕ) : Prop := ∀ z : ℕ → S, ev z u * (o : WithOne S) = ev z v * o

private theorem ev_filter_unit {o : S} (ho : ∀ a : S, o * a = a ∧ a * o = a) (z : ℕ → S)
    (P : ℕ → Bool) (w : List ℕ) :
    ev (fun i => if P i then z i else o) w * (o : WithOne S) = ev z (w.filter P) * o := by
  rw [ev_mul_unit_eq_value, ev_mul_unit_eq_value,
    value_filter ho (fun i hi => by simp [hi]) (fun i hi => ite_eq_left hi)]

private theorem SatO.filter {o : S} (ho : ∀ a : S, o * a = a ∧ a * o = a) {u v : List ℕ}
    (h : SatO o u v) (P : ℕ → Bool) : SatO o (u.filter P) (v.filter P) := fun z => by
  rw [← ev_filter_unit ho, ← ev_filter_unit ho, h]

private theorem DetectsFirst.head_eq' (h : DetectsFirst S) {o : S}
    (ho : ∀ a : S, o * a = a ∧ a * o = a) {x y : ℕ} {u v : List ℕ}
    (huv : SatO o (x :: u) (y :: v)) : x = y := by
  refine h.head_eq (u := u) (v := v) fun z => ?_
  have h1 := huv z
  obtain ⟨a, ha⟩ := exists_ev_eq z (List.cons_ne_nil x u)
  obtain ⟨b, hb⟩ := exists_ev_eq z (List.cons_ne_nil y v)
  rw [ha, hb, ← WithOne.coe_mul, ← WithOne.coe_mul, (ho a).2, (ho b).2] at h1
  rw [ha, hb, h1]

-- If `S` satisfies `DetectsFirst` and `o` is a unit, then `SatO o` does not hold for a nonempty
-- word and the empty word.
private theorem DetectsFirst.ne_nil (h : DetectsFirst S) {o : S}
    (ho : ∀ a : S, o * a = a ∧ a * o = a) {x : ℕ} {u : List ℕ} : ¬ SatO o (x :: u) [] := by
  intro huv
  obtain ⟨p, q, P, Q, hp, hq, hPQ, hP, hQ⟩ := h
  obtain ⟨y, hy⟩ : ∃ y, y ∉ x :: u := by
    obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (x :: u).toFinset
    exact ⟨y, by simpa using hy⟩
  have hxy : x ≠ y := by rintro rfl; exact hy List.mem_cons_self
  -- all letters have the value `p`, or all have the value `q`
  have key : ∀ (p q : S) (P : Set S), p ∈ P → (∀ a ∈ P, a * q ∈ P ∧ a * p ∈ P) → o ∈ P := by
    intro p q P hp hP
    obtain ⟨a, ha, ha'⟩ := mem_of_first hP y u p hp
    have h1 := huv fun j => if j = y then q else p
    rw [ev_cons, ite_eq_right hxy, ha', ev_nil, one_mul, ← WithOne.coe_mul, (ho a).2] at h1
    exact (WithOne.coe_injective h1) ▸ ha
  exact hPQ o (key p q P hp fun a ha => (hP a ha).symm) (key q p Q hq fun a ha => hQ a ha)

-- If `DropsMiddle` holds, then the letters `x` of `C` can be left out between a letter `x` and a
-- word that contains `x`.
private theorem DropsMiddle.mul_filter (hT : DropsMiddle T) (t : ℕ → T) {x : ℕ} {w : List ℕ}
    (hx : x ∈ w) (C : List ℕ) : ∀ a : WithOne T,
      (t x : WithOne T) * a * ev t C * ev t w = t x * a * ev t (C.filter (· ≠ x)) * ev t w := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  induction C with
  | nil => intro a; rfl
  | cons c C ih =>
    intro a
    by_cases hc : c = x
    · subst hc
      have h1 := congrArg (· * ev t B) (hT (t c) a (ev t C * ev t A))
      have h2 : (c :: C).filter (· ≠ c) = C.filter (· ≠ c) := by simp
      rw [h2, ← ih a]
      simpa [mul_assoc] using h1
    · have h2 : (c :: C).filter (· ≠ x) = c :: C.filter (· ≠ x) := by simp [hc]
      have h1 := ih (a * t c)
      rw [h2]
      simpa [mul_assoc] using h1

-- Let `S` satisfy `DetectsFirst`, let `o` be a unit of `S`, and let `T` satisfy `DropsMiddle`. If
-- `SatO o u v` holds, then `u` and `v` have the same value in `T` before each word that contains
-- all their letters.
private theorem ev_mul_eq_of_first {o : S} (h : DetectsFirst S)
    (ho : ∀ a : S, o * a = a ∧ a * o = a) (hT : DropsMiddle T) (t : ℕ → T) (n : ℕ) :
    ∀ u v w : List ℕ, u.length ≤ n → SatO o u v → (∀ i ∈ u, i ∈ w) → (∀ i ∈ v, i ∈ w) →
      ev t u * ev t w = ev t v * ev t w := by
  induction n with
  | zero =>
    intro u v w hn huv _ _
    have hu : u = [] := List.length_eq_zero_iff.1 (by omega)
    subst hu
    cases v with
    | nil => rfl
    | cons y v => exact absurd (fun z => (huv z).symm) (h.ne_nil ho)
  | succ n ih =>
    intro u v w hn huv hu hv
    cases u with
    | nil => exact ih [] v w (by simp) huv hu hv
    | cons x u =>
      cases v with
      | nil => exact absurd huv (h.ne_nil ho)
      | cons y v =>
        obtain rfl := h.head_eq' ho huv
        have hx : x ∈ w := hu x List.mem_cons_self
        have h1 := huv.filter ho (fun j => decide (j ≠ x))
        have e : ∀ l : List ℕ, (x :: l).filter (fun j => decide (j ≠ x)) =
            l.filter (fun j => decide (j ≠ x)) := fun l => by simp
        rw [e, e] at h1
        have h2 := ih _ _ w ((List.length_filter_le _ u).trans (by simpa using hn)) h1
          (fun i hi => hu i (List.mem_cons_of_mem _ (List.mem_of_mem_filter hi)))
          (fun i hi => hv i (List.mem_cons_of_mem _ (List.mem_of_mem_filter hi)))
        have h3 := hT.mul_filter t hx u 1
        have h4 := hT.mul_filter t hx v 1
        rw [mul_one] at h3 h4
        rw [ev_cons, ev_cons, h3, h4, mul_assoc, h2, mul_assoc]

private theorem DropsMiddle.op (h : DropsMiddle S) : DropsMiddle Sᵐᵒᵖ := by
  intro x a b
  apply opHom_injective
  have key : ∀ c : WithOne Sᵐᵒᵖ, ∃ d : WithOne S, opHom S c = MulOpposite.op d := fun c =>
    ⟨(opHom S c).unop, rfl⟩
  obtain ⟨a', ha⟩ := key a
  obtain ⟨b', hb⟩ := key b
  have h1 := h x.unop b' a'
  simp only [map_mul, ha, hb, opHom_coe, ← MulOpposite.op_mul]
  rw [← mul_assoc, ← mul_assoc, ← mul_assoc, h1, mul_assoc, mul_assoc]

-- Let the opposite of `S` satisfy `DetectsFirst`, let `o` be a unit of `S`, and let `T` satisfy
-- `DropsMiddle`. If `S` satisfies `u = v`, then `u` and `v` have the same value in `T` after each
-- word that contains all their letters.
private theorem mul_ev_eq_of_last {o : S} (h : DetectsFirst Sᵐᵒᵖ)
    (ho : ∀ a : S, o * a = a ∧ a * o = a) (hT : DropsMiddle T) (t : ℕ → T) {u v w : List ℕ}
    (huv : Sat S u v) (hu : ∀ i ∈ u, i ∈ w) (hv : ∀ i ∈ v, i ∈ w) :
    ev t w * ev t u = ev t w * ev t v := by
  have ho' : ∀ a : Sᵐᵒᵖ, MulOpposite.op o * a = a ∧ a * MulOpposite.op o = a := fun a =>
    ⟨MulOpposite.unop_injective (ho a.unop).2, MulOpposite.unop_injective (ho a.unop).1⟩
  have h1 : SatO (MulOpposite.op o) u.reverse v.reverse := fun z => by
    rw [(sat_mulOpposite_iff u.reverse v.reverse).2 (by simpa using huv) z]
  have h2 := ev_mul_eq_of_first h ho' hT.op (fun i => MulOpposite.op (t i)) _ u.reverse v.reverse
    w.reverse le_rfl h1 (fun i hi => by simpa using hu i (by simpa using hi))
    (fun i hi => by simpa using hv i (by simpa using hi))
  have h3 := congrArg (opHom T) h2
  rw [map_mul, map_mul, opHom_ev, opHom_ev, opHom_ev, ← MulOpposite.op_mul,
    ← MulOpposite.op_mul] at h3
  simpa using MulOpposite.op_injective h3

-- A monoid that satisfies `RegularBandLaws` has a basis of identities in few letters.
theorem RegularBandLaws.fewLetterBased {o : S} (h : RegularBandLaws S o) : FewLetterBased S := by
  refine ⟨3, fun T _ hT u v huv t => ?_⟩
  have hD : DropsMiddle T := h.drops.of_follows hT
  have hT2 : ∀ a : WithOne T, a * a = a := by
    intro a
    induction a using WithOne.cases_on with
    | one => simp
    | coe a =>
      have hS : Sat S [0, 0] [0] := fun z => by
        simp only [ev_cons, ev_nil, mul_one, ← WithOne.coe_mul, h.idem]
      simpa using Follows.sat hT hS (by simp) (by simp) fun _ => a
  have hO : SatO o u v := fun z => by rw [huv z]
  have hmem : ∀ {u v : List ℕ}, SatO o u v → ∀ i ∈ u, i ∈ v := by
    intro u v huv i hi
    by_contra hv
    have h1 := huv.filter h.unit (fun j => decide (j = i))
    have h2 : v.filter (fun j => decide (j = i)) = [] := by
      simp only [List.filter_eq_nil_iff, decide_eq_true_eq]
      rintro j hj rfl
      exact hv hj
    have h3 : i ∈ u.filter (fun j => decide (j = i)) := List.mem_filter.2 ⟨hi, by simp⟩
    obtain ⟨x, R, hx⟩ := List.exists_cons_of_ne_nil (List.ne_nil_of_mem h3)
    rw [h2, hx] at h1
    exact h.first.ne_nil h.unit h1
  have hO' : SatO o v u := fun z => (hO z).symm
  have h1 := ev_mul_eq_of_first h.first h.unit hD t _ u v u le_rfl hO (fun _ => id) (hmem hO')
  have h2 := mul_ev_eq_of_last h.last h.unit hD t huv (hmem hO) (fun _ => id)
  rw [← hT2 (ev t u), h1, h2, hT2]

end MathlibExt.Algebra.SemigroupIdentities.Internal
