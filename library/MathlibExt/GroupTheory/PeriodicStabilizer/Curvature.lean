/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PeriodicStabilizer.Bounds

/-!
# The angle count for squares

Count a sum on the same set of darts twice, first by faces and then by
vertices. Under the local square rules each face supplies 77 units.
Euler's equality for a sphere with paired sides gives two more vertices
than faces. The vertex bound thus requires at least 78 units per face
in total.
-/

@[expose] public noncomputable section

namespace MathlibExt.GroupTheory.PeriodicStabilizer

open Equiv Equiv.Perm MulOpposite Finset

variable {D : Type} [Finite D] {s : Finset D} {F J : Perm D} {a : D} {xs : List D}

private theorem fiber_sum [DecidableEq (Quotient (SameCycle.setoid F))]
    (step : ∀ x, F x ∈ s ↔ x ∈ s) (ha : a ∈ s) (c : Circuit F a xs) (f : D → ℕ) :
    ∑ x ∈ s with Quotient.mk (SameCycle.setoid F) x = Quotient.mk _ a, f x =
      ((a :: xs).map f).sum := by
  classical
  have e : (s.filter fun x => Quotient.mk (SameCycle.setoid F) x = Quotient.mk _ a) =
      (a :: xs).toFinset := by
    ext d
    rw [mem_filter, List.mem_toFinset, c.mem_iff]
    exact ⟨fun h => SameCycle.symm (Quotient.exact h.2),
      fun h => ⟨face_mem step ha h, Quotient.sound h.symm⟩⟩
  rw [e, List.sum_toFinset _ c.nodup]

private theorem uniform_sum (step : ∀ x, F x ∈ s ↔ x ∈ s) (f : D → ℕ) (n : ℕ)
    (total : ∀ x ∈ s, ∃ l, Circuit F x l ∧ ((x :: l).map f).sum = n) :
    ∑ x ∈ s, f x = cycles s F * n := by
  classical
  let q := Quotient.mk (SameCycle.setoid F)
  have cover (x) (hx : x ∈ s) : q x ∈ s.image q := mem_image_of_mem _ hx
  rw [cycles, classes_image, ← sum_fiberwise_of_maps_to cover f, ← smul_eq_mul, ← sum_const]
  apply sum_congr rfl
  intro b hb
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
  obtain ⟨l, c, e⟩ := total x hx
  exact (fiber_sum step hx c f).trans e

private theorem lower_sum (step : ∀ x, F x ∈ s ↔ x ∈ s) (f : D → ℕ) (n : ℕ)
    (few : ∃ a b, ∀ x ∈ s, ∀ l, Circuit F x l → ((x :: l).map f).sum < n →
      F.SameCycle x a ∨ F.SameCycle x b) :
    (cycles s F - 2) * n ≤ ∑ x ∈ s, f x := by
  classical
  obtain ⟨a, b, bound⟩ := few
  let q := Quotient.mk (SameCycle.setoid F)
  let u := s.image q
  let t : Finset _ := {q a, q b}
  have card : t.card ≤ 2 := (card_insert_le _ _).trans (by simp)
  have cover (x) (hx : x ∈ s) : q x ∈ u := mem_image_of_mem _ hx
  rw [cycles, classes_image, ← sum_fiberwise_of_maps_to cover f]
  have lo : u.card - 2 ≤ (u \ t).card :=
    (Nat.sub_le_sub_left card u.card).trans (le_card_sdiff t u)
  refine (Nat.mul_le_mul_right n lo).trans ?_
  rw [← smul_eq_mul, ← sum_const]
  refine (sum_le_sum ?_).trans (sum_le_sum_of_subset (sdiff_subset (t := t)))
  intro z hz
  obtain ⟨hu, hn⟩ := mem_sdiff.mp hz
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
  obtain ⟨l, c⟩ := circuit_exists F x
  rw [fiber_sum step hx c f]
  by_contra! small
  exact hn (by
    rw [mem_insert, mem_singleton]
    exact (bound x hx l c small).imp Quotient.sound Quotient.sound)

variable {G H C L : Type*} [Group G] [Group H] [MulAction Gᵐᵒᵖ C]
  {j : Bool → H →* G} {S : Bool → G → G → G → G → Prop} {A : G → ℕ}
  {t : D → Bool} {v : Bool → C → L} {p : D → C} {w r : D → G} {g : D → H}

omit [Finite D] in
private theorem face_sum (h : Layout j S A v s F J t p w r g) (ha : a ∈ s) :
    angle A (t a) (r a) + angle A (t (F a)) (r (F a)) +
      angle A (t (F (F a))) (r (F (F a))) +
      angle A (t (F (F (F a)))) (r (F (F (F a)))) = 77 := by
  have hb := (h.face _).mpr ha
  have hc := (h.face _).mpr hb
  rw [Bool.eq_not_of_ne (h.faceType _ hc), Bool.eq_not_of_ne (h.faceType _ hb),
    Bool.eq_not_of_ne (h.faceType _ ha), Bool.not_not]
  cases e : t a with
  | false =>
    have sq := h.bare a ha
    rw [e] at sq
    have := h.rules.sum sq
    simp [angle]
    omega
  | true =>
    have sq := h.next ha
    rw [e] at sq
    have := h.rules.sum sq
    simp [angle]
    omega

/-- The square, compatibility and fold assumptions exclude a minimal
offending layout on a finite set of darts. -/
theorem Layout.impossible (h : Layout j S A v s F J t p w r g) : False := by
  let f (d) := angle A (t d) (r d)
  have hf : s.card = cycles s F * 4 := by
    simpa using uniform_sum h.face (fun _ => 1) 4
      (fun a ha => ⟨_, h.cycle a ha, by simp⟩)
  have hj : s.card = cycles s J * 2 := by
    have pair (a) (ha : a ∈ s) : Circuit J a [J a] := by
      have ne : a ≠ J a := fun e => h.partnerType a ha (congrArg t e.symm)
      exact ⟨by simp [ne], rfl, h.paired a ha⟩
    simpa using uniform_sum h.partner (fun _ => 1) 2 (fun a ha => ⟨_, pair a ha, by simp⟩)
  have upper : ∑ d ∈ s, f d = cycles s F * 77 := by
    apply uniform_sum h.face
    intro a ha
    exact ⟨_, h.cycle a ha, by simpa [f, add_assoc] using face_sum h ha⟩
  have low := lower_sum (F := F * J)
    (fun d => (h.face _).trans (h.partner d)) f 78 h.exceptions
  have he := h.count
  have pos := card_pos.mpr h.nonempty
  omega

/-- No offending finite diagram with a mosaic reading on every face
exists under the local square rules, compatibility and fold condition. -/
theorem Diagram.no_mosaic (h : Diagram s F J t p (values v t p) w)
    (rules : Rules j S A) (ok : Compatible j S v) (fold : FoldCondition S v)
    (all : ∀ d ∈ s, Reads (Mosaic (Tile j S) v) F t w d) : False := by
  obtain ⟨q, P, u, k⟩ := h.minimize all
  obtain ⟨r, g, sq⟩ := k.squares ok rules.inj rules.rot
  exact Layout.impossible (show Layout j S A v q P J t p u r g from ⟨k, sq, rules, ok, fold⟩)

end MathlibExt.GroupTheory.PeriodicStabilizer
