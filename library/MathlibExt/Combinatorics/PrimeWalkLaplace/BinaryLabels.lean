/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.Basic
public import Mathlib.Data.Nat.Prime.Basic
import MathlibExt.Combinatorics.PrimeWalkLaplace.PrimeRecurrence
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic

/-!
# Unbounded labels along monochromatic prime steps

For a two-coloring of the naturals, suppose bounded natural labels increase strictly on
each monochromatic prime step. Every sufficiently long block then contains a pair of
equal adjacent colors. Record the color and both labels there. A frequently occurring
triple gives a set of starts to which shifted prime recurrence applies. The order of the
two labels determines which shift gives a contradiction.
-/

open Finset

namespace MathlibExt.Combinatorics.PrimeWalk

variable {c : ℕ → Fin 2} {L : ℕ → ℕ}
  (h : ∀ x p, Nat.Prime p → c x = c (x + p) → L x < L (x + p))

include h in
private lemma alternating (a k : ℕ) (ha : ∀ i < 2 * k, c (a + i) ≠ c (a + i + 1)) :
    k ≤ L (a + 2 * k) := by
  induction k with
  | zero => omega
  | succ k ih =>
    have h₁ := ha (2 * k) (by omega)
    have h₂ := ha (2 * k + 1) (by omega)
    rw [← Nat.add_assoc] at h₂
    have he : c (a + 2 * k) = c (a + 2 * k + 2) := by
      rw [show a + 2 * k + 2 = a + 2 * k + 1 + 1 by omega]
      omega
    have := h (a + 2 * k) 2 Nat.prime_two he
    have := ih (fun i hi => ha i (by omega))
    rw [show a + 2 * (k + 1) = a + 2 * k + 2 by omega]
    omega

private lemma choose_starts {B : ℕ} (hb : 0 < B) (g : ℕ → Prop)
    (hg : ∀ a, ∃ i < B, g (a + i)) {α : Type} [Fintype α] [Nonempty α]
    (f : ℕ → α) (M : ℕ) :
    ∃ N ≥ M, ∃ A : Finset ℕ, A ⊆ range N ∧ N ≤ B * Fintype.card α * A.card ∧
      A.Nonempty ∧ (∀ x ∈ A, g x) ∧ ∀ x ∈ A, ∀ y ∈ A, f x = f y := by
  classical
  let T := Fintype.card α * (M + 1)
  choose i hi hg' using hg
  let x (j : Fin T) := B * j.val + i (B * j.val)
  have hlt {j k : Fin T} (hjk : j < k) : x j < B * k.val := by
    have h₁ : x j < B * (j.val + 1) := by
      rw [Nat.mul_succ]
      exact Nat.add_lt_add_left (hi _) _
    exact h₁.trans_le (Nat.mul_le_mul_left B hjk)
  have hinj : Function.Injective x := by
    intro j k he
    rcases lt_trichotomy j k with h | h | h
    · exact ((hlt h).trans_le (Nat.le_add_right _ _ : B * k.val ≤ x k)).ne he |>.elim
    · exact h
    exact ((hlt h).trans_le (Nat.le_add_right _ _ : B * j.val ≤ x j)).ne he.symm |>.elim
  obtain ⟨v, hv⟩ := Fintype.exists_le_card_fiber_of_mul_le_card (fun j => f (x j))
    (show Fintype.card α * (M + 1) ≤ Fintype.card (Fin T) by rw [Fintype.card_fin])
  let S := univ.filter fun j => f (x j) = v
  have hc : M + 1 ≤ (S.image x).card := by rw [card_image_of_injective _ hinj]; exact hv
  have he : M + 1 ≤ T := Nat.le_mul_of_pos_left _ Fintype.card_pos
  refine ⟨B * T, (Nat.le_succ M).trans (he.trans (Nat.le_mul_of_pos_left _ hb)), S.image x,
    ?_, ?_, card_pos.mp (by omega), ?_, ?_⟩
  · intro n hn
    obtain ⟨j, _, rfl⟩ := mem_image.mp hn
    have ht : x j < B * (j.val + 1) := by
      rw [Nat.mul_succ]
      exact Nat.add_lt_add_left (hi _) _
    exact mem_range.mpr (ht.trans_le (Nat.mul_le_mul_left B j.isLt))
  · unfold T
    rw [← Nat.mul_assoc]
    exact Nat.mul_le_mul_left _ hc
  · intro n hn
    obtain ⟨j, _, rfl⟩ := mem_image.mp hn
    exact hg' _
  intro n hn m hm
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hn
  obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
  exact (mem_filter.mp hj).2.trans (mem_filter.mp hk).2.symm

include h in
/-- For a two-coloring of the naturals, any natural labels increasing strictly along
each monochromatic prime step attain values at least as large as any prescribed bound. -/
public theorem unbounded_labels (k : ℕ) : ∃ n, k ≤ L n := by
  by_contra! hl
  have hk : 0 < k := (Nat.zero_le _).trans_lt (hl 0)
  let : NeZero k := ⟨hk.ne'⟩
  let α := Fin 2 × Fin k × Fin k
  let f (x : ℕ) : α := (c x, ⟨L x, hl x⟩, ⟨L (x + 1), hl _⟩)
  have hb : 0 < 2 * k := by omega
  have hg (a : ℕ) : ∃ i < 2 * k, c (a + i) = c (a + i + 1) := by
    by_contra! ha
    exact (hl _).not_ge (alternating h a k ha)
  have hd := Nat.mul_pos hb (Fintype.card_pos (α := α))
  obtain ⟨M, hM⟩ := shifted_pair hd (e := 0) (.inl rfl)
  obtain ⟨N, hN⟩ := shifted_pair hd (e := 2) (.inr rfl)
  obtain ⟨b, hmn, A, ha, hd', ⟨a, ha'⟩, hc, hf⟩ :=
    choose_starts hb (fun n => c n = c (n + 1)) hg f (max M N)
  have he (x) (hx : x ∈ A) : c x = c a ∧ L x = L a ∧ L (x + 1) = L (a + 1) := by
    have hxy := hf x hx a ha'
    exact ⟨congrArg Prod.fst hxy, congrArg (fun v : α => v.2.1.val) hxy,
      congrArg (fun v : α => v.2.2.val) hxy⟩
  rcases le_total (L (a + 1)) (L a) with hlo | hlo
  · obtain ⟨p, hp, x, hx, hy⟩ := hM b ((le_max_left ..).trans hmn) A ha hd'
    have h₀ := hp.two_le
    have h₁ := he x hx
    have h₂ := he _ hy
    have h₃ := hc _ hy
    rw [show x + (p + 0 - 1) + 1 = x + p by omega] at h₂ h₃
    exact (h x p hp (h₁.1.trans (h₂.1.symm.trans h₃))).not_ge (by omega)
  obtain ⟨p, hp, x, hx, hy⟩ := hN b ((le_max_right ..).trans hmn) A ha hd'
  have h₁ := he x hx
  have h₂ := he _ hy
  rw [show x + (p + 2 - 1) = x + 1 + p by omega] at h₂
  exact (h (x + 1) p hp ((hc x hx).symm.trans (h₁.1.trans h₂.1.symm))).not_ge (by omega)

end MathlibExt.Combinatorics.PrimeWalk
