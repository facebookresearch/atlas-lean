/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Computability.RE
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

/-!
# Shortening a finite family of exponents

A finite collection of natural numbers admits a uniformly bounded replacement that fixes zero
and one and preserves addition whenever all three terms of the equality belong to the collection.
-/

@[expose] public section

set_option autoImplicit false

namespace SignedWordSystem

def exponentBound (n : ℕ) : ℕ := 2 ^ (n * n)

theorem primrec_exponentBound : Primrec exponentBound := by
  have hp : Primrec₂ (fun a b : ℕ => a ^ b) := Primrec₂.unpaired'.1 Nat.Primrec.pow
  exact hp.comp (Primrec.const 2) (Primrec.nat_mul.comp Primrec.id Primrec.id)

private def part (m t x : ℕ) : ℕ := t * x / m

private theorem part_le {m t : ℕ} (ht : t < m) (x : ℕ) : part m t x ≤ x := by
  have hm : 0 < m := by omega
  unfold part
  exact (Nat.div_le_div_right (Nat.mul_le_mul_right x ht.le)).trans
    (by rw [Nat.mul_div_cancel_left _ hm])

private theorem carry {m : ℕ} (hm : 0 < m) (t x y : ℕ) :
    part m t (x + y) = part m t x + part m t y ∨
    part m t (x + y) = part m t x + part m t y + 1 := by
  have h₁ := Nat.mod_add_div (t * x) m
  have h₂ := Nat.mod_add_div (t * y) m
  have h₃ := Nat.mod_add_div (t * x + t * y) m
  have h₄ := Nat.mod_lt (t * x) hm
  have h₅ := Nat.mod_lt (t * y) hm
  have h₆ := Nat.mod_lt (t * x + t * y) hm
  have lo : m * (t * x / m + t * y / m) ≤ m * ((t * x + t * y) / m) := by
    by_contra! h
    have h' := Nat.mul_le_mul_left m (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left h))
    rw [Nat.mul_add, Nat.mul_succ] at h'
    omega
  have hi : m * ((t * x + t * y) / m) ≤ m * (t * x / m + t * y / m + 1) := by
    by_contra! h
    have h' := Nat.mul_le_mul_left m (Nat.succ_le_of_lt (Nat.lt_of_mul_lt_mul_left h))
    rw [Nat.mul_succ, Nat.mul_succ, Nat.mul_add] at h'
    omega
  have := Nat.le_of_mul_le_mul_left lo hm
  have := Nat.le_of_mul_le_mul_left hi hm
  unfold part
  rw [Nat.mul_add]
  omega

private theorem collision (l : List ℕ) {m : ℕ} (hm : exponentBound l.length < m) :
    ∃ s t : ℕ, s < t ∧ t < m ∧ ∀ x ∈ l, ∀ y ∈ l,
      part m s (x + y) + part m t x + part m t y =
        part m t (x + y) + part m s x + part m s y := by
  let label (t : Fin m) (p : Fin l.length × Fin l.length) :=
    decide (part m t (l.get p.1 + l.get p.2) = part m t (l.get p.1) + part m t (l.get p.2))
  have hc : Fintype.card (Fin l.length × Fin l.length → Bool) < Fintype.card (Fin m) := by
    simpa [Fintype.card_fun, Fintype.card_prod, exponentBound] using hm
  obtain ⟨s,t,hne,he⟩ := Fintype.exists_ne_map_eq_of_card_lt label hc
  have pair : ∃ s t : Fin m, s < t ∧ label s = label t := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact ⟨s,t,h,he⟩
    · exact ⟨t,s,h,he.symm⟩
  obtain ⟨s,t,h,he⟩ := pair
  refine ⟨s,t,h,t.isLt,fun x hx y hy => ?_⟩
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hx
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hy
  have hab := congrFun he (i,j)
  simp only [label, decide_eq_decide] at hab
  have ha := carry (Nat.zero_lt_of_lt hm) s (l.get i) (l.get j)
  have hb := carry (Nat.zero_lt_of_lt hm) t (l.get i) (l.get j)
  omega

/-- A uniform bound for a finite addition table, keeping the constants zero and one fixed. -/
theorem shorten (l : List ℕ) : ∃ f : ℕ → ℕ, f 0 = 0 ∧ f 1 = 1 ∧
    (∀ x, f x ≤ exponentBound l.length) ∧
    ∀ x ∈ l, ∀ y ∈ l, x + y ∈ l → f (x + y) = f x + f y := by
  suffices ∀ m, ∀ L : List ℕ, (∀ x ∈ L, x ≤ m) → ∃ f : ℕ → ℕ, f 0 = 0 ∧ f 1 = 1 ∧
      (∀ x, f x ≤ exponentBound L.length) ∧
      ∀ x ∈ L, ∀ y ∈ L, x + y ∈ L → f (x + y) = f x + f y by
    apply this l.sum l
    intro x hx
    obtain ⟨u,v,h⟩ := List.append_of_mem hx
    rw [h, List.sum_append, List.sum_cons]
    omega
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro L hL
    by_cases h : m ≤ exponentBound L.length
    · have hpos : 1 ≤ exponentBound L.length := Nat.pow_pos (by decide)
      refine ⟨fun x => min x (exponentBound L.length), Nat.zero_min _, min_eq_left hpos,
        fun _ => min_le_right _ _, fun x hx y hy hxy => ?_⟩
      simp only [min_eq_left ((hL _ hxy).trans h), min_eq_left ((hL _ hx).trans h),
        min_eq_left ((hL _ hy).trans h)]
    obtain ⟨s,t,hst,ht,he⟩ := collision L (Nat.lt_of_not_ge h)
    have hm : 0 < m := by omega
    let g := fun x => x - part m t x + part m s x
    have hg0 : g 0 = 0 := by simp [g, part]
    have hg1 : g 1 = 1 := by
      simp [g, part, Nat.div_eq_of_lt ht, Nat.div_eq_of_lt (hst.trans ht)]
    have hg (z) (hz : z ∈ L.map g) : z ≤ m - 1 := by
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
      have hle := hL x hx
      by_cases hxm : x = m
      · subst x
        simp only [g, part, Nat.mul_div_cancel _ hm]
        omega
      have h₁ : part m s x ≤ part m t x := Nat.div_le_div_right (Nat.mul_le_mul_right x hst.le)
      have h₂ := part_le ht x
      unfold g
      omega
    obtain ⟨f,h0,h1,hb,ha⟩ := ih (m-1) (by omega) (L.map g) hg
    rw [List.length_map] at hb
    refine ⟨f ∘ g, by simp [hg0, h0], by simp [hg1, h1], fun x => hb _, fun x hx y hy hxy => ?_⟩
    have hsum : g (x + y) = g x + g y := by
      have := he x hx y hy
      have hx' := part_le ht x
      have hy' := part_le ht y
      have hz' := part_le ht (x + y)
      unfold g
      omega
    simp only [Function.comp_apply, hsum]
    exact ha _ (List.mem_map_of_mem hx) _ (List.mem_map_of_mem hy)
      (hsum ▸ List.mem_map_of_mem (f := g) hxy)

end SignedWordSystem
