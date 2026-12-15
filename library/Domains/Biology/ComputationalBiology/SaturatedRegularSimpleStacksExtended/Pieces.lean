/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended.Local

/-!
# Tools for the classification of saturated extended stacks

The arcs at a terminal vertex, and the conditions under which a piece of a saturated extended
stack, cut out by the arcs at the terminals, is an ordinary stack.

## Main results

* `arcs_left_one`, `arcs_left_two`, `arcs_right_one`, `arcs_right_two`: the arcs at a terminal.
* `piece_base`: a piece of a saturated extended stack is a stack.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended

open Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacks

/-! ### The arcs at a terminal vertex -/

open Classical in
/-- The arcs of `D` that contain the left terminal all start there. -/
private theorem filter_left {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b) :
    (D.filter fun p => p.1 = a ∨ p.2 = a) = D.filter fun p => p.1 = a := by
  refine Finset.filter_congr fun p hp => ?_
  have := mem_box.mp (hD hp)
  constructor
  · rintro (h | h)
    · exact h
    · omega
  · exact fun h => _root_.Or.inl h

open Classical in
/-- The arcs of `D` that contain the right terminal all end there. -/
private theorem filter_right {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b) (hb : 1 ≤ b) :
    (D.filter fun p => p.1 = b - 1 ∨ p.2 = b - 1) = D.filter fun p => p.2 = b - 1 := by
  refine Finset.filter_congr fun p hp => ?_
  have := mem_box.mp (hD hp)
  constructor
  · rintro (h | h)
    · omega
    · exact h
  · exact fun h => _root_.Or.inr h

open Classical in
/-- **One arc at the left terminal.**

Source: derived here. -/
theorem arcs_left_one {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b)
    (h : degree D a = 1) : ∃ m, (a, m) ∈ D ∧ a + 2 ≤ m ∧ m < b ∧ ∀ r, (a, r) ∈ D → r = m := by
  rw [degree, filter_left hD, Finset.card_eq_one] at h
  obtain ⟨x, hx⟩ := h
  have hxD : x ∈ D ∧ x.1 = a := by
    have : x ∈ D.filter fun p => p.1 = a := by rw [hx]; exact Finset.mem_singleton_self x
    exact Finset.mem_filter.mp this
  obtain ⟨hb1, hb2, hb3⟩ := mem_box.mp (hD hxD.1)
  refine ⟨x.2, ?_, by omega, hb3, fun r hr => ?_⟩
  · have he : (a, x.2) = x := Prod.ext hxD.2.symm rfl
    rw [he]
    exact hxD.1
  · have : (a, r) ∈ D.filter fun p => p.1 = a := Finset.mem_filter.mpr ⟨hr, rfl⟩
    rw [hx, Finset.mem_singleton] at this
    exact congrArg Prod.snd this

open Classical in
/-- **Two arcs at the left terminal.**

Source: derived here. -/
theorem arcs_left_two {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b)
    (h : degree D a = 2) :
    ∃ p q, p < q ∧ (a, p) ∈ D ∧ (a, q) ∈ D ∧ a + 2 ≤ p ∧ q < b ∧
      ∀ r, (a, r) ∈ D → r = p ∨ r = q := by
  rw [degree, filter_left hD, Finset.card_eq_two] at h
  obtain ⟨x, y, hxy, hset⟩ := h
  have hmem : ∀ z, z ∈ D.filter (fun p => p.1 = a) ↔ z = x ∨ z = y := by
    intro z
    rw [hset, Finset.mem_insert, Finset.mem_singleton]
  have hxD := (hmem x).mpr (_root_.Or.inl rfl)
  have hyD := (hmem y).mpr (_root_.Or.inr rfl)
  rw [Finset.mem_filter] at hxD hyD
  obtain ⟨hb1, hb2, hb3⟩ := mem_box.mp (hD hxD.1)
  obtain ⟨hc1, hc2, hc3⟩ := mem_box.mp (hD hyD.1)
  have hex : (a, x.2) = x := Prod.ext hxD.2.symm rfl
  have hey : (a, y.2) = y := Prod.ext hyD.2.symm rfl
  have hne : x.2 ≠ y.2 := by
    intro he
    exact hxy (by rw [← hex, ← hey, he])
  rcases Nat.lt_or_ge x.2 y.2 with hlt | hge
  · refine ⟨x.2, y.2, hlt, by rw [hex]; exact hxD.1, by rw [hey]; exact hyD.1, by omega, hc3,
      fun r hr => ?_⟩
    rcases (hmem (a, r)).mp (Finset.mem_filter.mpr ⟨hr, rfl⟩) with h | h
    · exact _root_.Or.inl (by rw [← hex] at h; exact (Prod.mk.injEq _ _ _ _ ▸ h).2)
    · exact _root_.Or.inr (by rw [← hey] at h; exact (Prod.mk.injEq _ _ _ _ ▸ h).2)
  · refine ⟨y.2, x.2, by omega, by rw [hey]; exact hyD.1, by rw [hex]; exact hxD.1, by omega,
      hb3, fun r hr => ?_⟩
    rcases (hmem (a, r)).mp (Finset.mem_filter.mpr ⟨hr, rfl⟩) with h | h
    · exact _root_.Or.inr (by rw [← hex] at h; exact (Prod.mk.injEq _ _ _ _ ▸ h).2)
    · exact _root_.Or.inl (by rw [← hey] at h; exact (Prod.mk.injEq _ _ _ _ ▸ h).2)

open Classical in
/-- **One arc at the right terminal.**

Source: derived here. -/
theorem arcs_right_one {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b) (hb : 1 ≤ b)
    (h : degree D (b - 1) = 1) :
    ∃ m, (m, b - 1) ∈ D ∧ a ≤ m ∧ m + 2 ≤ b - 1 ∧ ∀ r, (r, b - 1) ∈ D → r = m := by
  rw [degree, filter_right hD hb, Finset.card_eq_one] at h
  obtain ⟨x, hx⟩ := h
  have hxD : x ∈ D ∧ x.2 = b - 1 := by
    have : x ∈ D.filter fun p => p.2 = b - 1 := by rw [hx]; exact Finset.mem_singleton_self x
    exact Finset.mem_filter.mp this
  obtain ⟨hb1, hb2, hb3⟩ := mem_box.mp (hD hxD.1)
  refine ⟨x.1, ?_, hb1, by omega, fun r hr => ?_⟩
  · have he : (x.1, b - 1) = x := Prod.ext rfl hxD.2.symm
    rw [he]
    exact hxD.1
  · have : (r, b - 1) ∈ D.filter fun p => p.2 = b - 1 := Finset.mem_filter.mpr ⟨hr, rfl⟩
    rw [hx, Finset.mem_singleton] at this
    exact congrArg Prod.fst this

open Classical in
/-- **Two arcs at the right terminal.**

Source: derived here. -/
theorem arcs_right_two {a b : ℕ} {D : Finset (ℕ × ℕ)} (hD : D ⊆ box a b) (hb : 1 ≤ b)
    (h : degree D (b - 1) = 2) :
    ∃ r s, r < s ∧ (r, b - 1) ∈ D ∧ (s, b - 1) ∈ D ∧ a ≤ r ∧ s + 2 ≤ b - 1 ∧
      ∀ t, (t, b - 1) ∈ D → t = r ∨ t = s := by
  rw [degree, filter_right hD hb, Finset.card_eq_two] at h
  obtain ⟨x, y, hxy, hset⟩ := h
  have hmem : ∀ z, z ∈ D.filter (fun p => p.2 = b - 1) ↔ z = x ∨ z = y := by
    intro z
    rw [hset, Finset.mem_insert, Finset.mem_singleton]
  have hxD := (hmem x).mpr (_root_.Or.inl rfl)
  have hyD := (hmem y).mpr (_root_.Or.inr rfl)
  rw [Finset.mem_filter] at hxD hyD
  obtain ⟨hb1, hb2, hb3⟩ := mem_box.mp (hD hxD.1)
  obtain ⟨hc1, hc2, hc3⟩ := mem_box.mp (hD hyD.1)
  have hex : (x.1, b - 1) = x := Prod.ext rfl hxD.2.symm
  have hey : (y.1, b - 1) = y := Prod.ext rfl hyD.2.symm
  have hne : x.1 ≠ y.1 := by
    intro he
    exact hxy (by rw [← hex, ← hey, he])
  rcases Nat.lt_or_ge x.1 y.1 with hlt | hge
  · refine ⟨x.1, y.1, hlt, by rw [hex]; exact hxD.1, by rw [hey]; exact hyD.1, hb1, by omega,
      fun t ht => ?_⟩
    rcases (hmem (t, b - 1)).mp (Finset.mem_filter.mpr ⟨ht, rfl⟩) with h | h
    · exact _root_.Or.inl (by rw [← hex] at h; exact (Prod.mk.injEq _ _ _ _ ▸ h).1)
    · exact _root_.Or.inr (by rw [← hey] at h; exact (Prod.mk.injEq _ _ _ _ ▸ h).1)
  · refine ⟨y.1, x.1, by omega, by rw [hey]; exact hyD.1, by rw [hex]; exact hxD.1, hc1,
      by omega, fun t ht => ?_⟩
    rcases (hmem (t, b - 1)).mp (Finset.mem_filter.mpr ⟨ht, rfl⟩) with h | h
    · exact _root_.Or.inr (by rw [← hex] at h; exact (Prod.mk.injEq _ _ _ _ ▸ h).1)
    · exact _root_.Or.inl (by rw [← hey] at h; exact (Prod.mk.injEq _ _ _ _ ▸ h).1)

/-- **A vertex of capacity one lies on at most one arc.**

Source: derived here. -/
theorem arc_unique_at {D : Finset (ℕ × ℕ)} {p q : ℕ × ℕ} {v : ℕ} (hp : p ∈ D) (hq : q ∈ D)
    (hne : p ≠ q) (hpv : p.1 = v ∨ p.2 = v) (h : degree D v ≤ 1) : ¬ (q.1 = v ∨ q.2 = v) := by
  classical
  intro hqv
  have : 2 ≤ degree D v := by
    rw [degree]
    exact Finset.one_lt_card.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, hpv⟩, q,
      Finset.mem_filter.mpr ⟨hq, hqv⟩, hne⟩
  omega

/-! ### Pieces of a saturated extended stack -/

/-- **A piece of a saturated extended stack is a stack.** `E` is the part of `D` inside the
subinterval $[a', b')$; the hypotheses say that no other arc of `D` touches the subinterval,
that only arcs of `E` cross a pair of its vertices, and that its vertices are not terminals.

Source: derived here. -/
theorem piece_base {a b a' b' : ℕ} {cap : ℕ → ℕ} {D E : Finset (ℕ × ℕ)} (hE : E ⊆ box a' b')
    (hED : E ⊆ D) (hnc : IsNoncrossing D) (hdeg : ∀ v, degree D v ≤ cap v) (hint : IntSat a b D)
    (ha' : a ≤ a') (hb' : b' ≤ b)
    (hfree : ∀ v, a' ≤ v → v < b' → Free E v → Free D v)
    (hcross : ∀ p ∈ D, ∀ u v, a' ≤ u → u < v → v < b' → Cross u v p → p ∈ E)
    (hcap : ∀ v, a' ≤ v → v < b' → cap v = 1) :
    Base a' b' E := by
  refine ⟨hE, isNoncrossing_mono hnc hED, simple_iff_degree_le_one.mpr fun v => ?_,
    fun u v hu hv huv fu fv => ?_⟩
  · by_cases hv : a' ≤ v ∧ v < b'
    · have h1 := degree_le_of_subset hED v
      have h2 := hdeg v
      rw [hcap v hv.1 hv.2] at h2
      omega
    · have : degree E v = 0 := by
        rw [degree_eq_zero_iff]
        intro p hp
        have := mem_box.mp (hE hp)
        constructor <;> omega
      omega
  · have fu' := hfree u hu (by omega) fu
    have fv' := hfree v (by omega) hv fv
    rcases hint u v (by omega) (by omega) huv fu' fv' with ⟨p, hp, hc⟩ | ⟨cu, cv⟩
    · exact _root_.Or.inl ⟨p, hcross p hp u v hu (by omega) hv hc, hc⟩
    · refine _root_.Or.inr ⟨fun hc => ?_, fun hc => ?_⟩
      · obtain ⟨p, hp, h⟩ := hc
        exact cu ⟨p, hED hp, h⟩
      · obtain ⟨p, hp, h⟩ := hc
        exact cv ⟨p, hED hp, h⟩

/-- **A covered piece of a saturated extended stack is a saturated stack.**

Source: derived here. -/
theorem piece_isS {a b a' b' : ℕ} {cap : ℕ → ℕ} {D E : Finset (ℕ × ℕ)} (hE : E ⊆ box a' b')
    (hED : E ⊆ D) (hnc : IsNoncrossing D) (hdeg : ∀ v, degree D v ≤ cap v) (hint : IntSat a b D)
    (ha' : a ≤ a') (hb' : b' ≤ b)
    (hfree : ∀ v, a' ≤ v → v < b' → Free E v → Free D v)
    (hcross : ∀ p ∈ D, ∀ u v, a' ≤ u → u < v → v < b' → Cross u v p → p ∈ E)
    (hcap : ∀ v, a' ≤ v → v < b' → cap v = 1)
    (hcov : ∀ v, a' ≤ v → v < b' → Free E v → Cov D v) :
    IsS a' b' E := by
  refine ⟨piece_base hE hED hnc hdeg hint ha' hb' hfree hcross hcap, fun u v hu hv huv => ?_⟩
  have fu' := hfree u hu.1 hu.2.1 hu.2.2.1
  have fv' := hfree v hv.1 hv.2.1 hv.2.2.1
  have hu1 := hu.1
  have hu2 := hu.2.1
  have hv1 := hv.1
  have hv2 := hv.2.1
  rcases hint u v (by omega) (by omega) huv fu' fv' with ⟨p, hp, hc⟩ | ⟨cu, -⟩
  · have hpE := hcross p hp u v hu.1 (by omega) hv.2.1 hc
    rcases hc.symm with ⟨h1, h2, -⟩ | ⟨-, h1, h2⟩
    · exact hu.2.2.2 ⟨p, hpE, h1, h2⟩
    · exact hv.2.2.2 ⟨p, hpE, h1, h2⟩
  · exact cu (hcov u hu1 hu2 hu.2.2.1)

end Domains.Biology.ComputationalBiology.SaturatedRegularSimpleStacksExtended
