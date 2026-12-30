/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.TriangleTreeLocalRamsey.Seeds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Triangulating a ring by successive halving

Keep every second vertex and triangulate the shorter ring first. Reinsert the omitted
vertices over its boundary edges. If neither side of a monochromatic boundary gives a
monochromatic triangle with its shortcut, all the shortcuts have the opposite color.
-/

open Finset Function

namespace MathlibExt.Combinatorics.TriangleTreeLocalRamsey

variable {V : Type} [DecidableEq V] {A E F : Finset (Sym2 V)} {d : ℕ}

/-- A seeded construction on exactly the endpoints of `A`, containing `A`, in which any
two-coloring of unordered pairs constant on `A` gives three pairs `ab,bc,ac` in the
construction of one color. The pairs are non-loops by `Seeded.facts`. -/
@[expose] public def Triangulates (A E : Finset (Sym2 V)) : Prop :=
  Seeded (ends A) E ∧ A ⊆ E ∧
    ∀ (χ : Sym2 V → Fin 2) (k : Fin 2), (∀ e ∈ A, χ e = k) →
      ∃ a b c : V, s(a, b) ∈ E ∧ s(b, c) ∈ E ∧ s(a, c) ∈ E ∧
        χ s(a, b) = χ s(b, c) ∧ χ s(a, b) = χ s(a, c)

private theorem triangle {f : Fin 3 → V} (hf : Injective f) :
    Triangulates (boundary f) (boundary f) := by
  have h01 : f 0 ≠ f 1 := hf.ne (by decide)
  have h02 : f 0 ≠ f 2 := hf.ne (by decide)
  have h12 : f 1 ≠ f 2 := hf.ne (by decide)
  have verts : ends (boundary f) = insert (f 2) {f 0, f 1} := by
    rw [ends_boundary, show (univ : Finset (Fin 3)) = {2, 0, 1} by decide]
    simp
  have edges : boundary f = {s(f 0, f 2), s(f 1, f 2), s(f 0, f 1)} := by
    rw [boundary, show (univ : Finset (Fin 3)) = {2, 1, 0} by decide]
    simp only [image_insert, image_singleton, show finRotate 3 2 = 0 by decide,
      show finRotate 3 1 = 2 by decide, show finRotate 3 0 = 1 by decide,
      Sym2.eq_swap (a := f 2) (b := f 0)]
  refine ⟨?_, subset_rfl, ?_⟩
  · rw [verts, edges]
    exact ⟨_, _, h01, .step .seed (by simp) (by simp) (by simp) h01
      (by simp [h02.symm, h12.symm])⟩
  intro χ c hc
  have ab : s(f 0, f 1) ∈ boundary f := by rw [edges]; simp
  have bc : s(f 1, f 2) ∈ boundary f := by rw [edges]; simp
  have ac : s(f 0, f 2) ∈ boundary f := by rw [edges]; simp
  exact ⟨_, _, _, ab, bc, ac, (hc _ ab).trans (hc _ bc).symm, (hc _ ab).trans (hc _ ac).symm⟩

private theorem insert_odd {f : Fin (2 * d) → V} (hf : Injective f)
    (h : Triangulates (boundary (f ∘ evenSlot)) E) (J : Finset (Fin d)) :
    ∃ F, Seeded (J.image (f ∘ oddSlot) ∪ univ.image (f ∘ evenSlot)) F ∧ E ⊆ F ∧
      ∀ i ∈ J, s(f (evenSlot i), f (oddSlot i)) ∈ F ∧
        s(f (oddSlot i), f (evenSlot (finRotate d i))) ∈ F := by
  induction J using Finset.induction_on with
  | empty =>
    refine ⟨E, ?_, subset_rfl, by simp⟩
    simpa [ends_boundary] using h.1
  | @insert i J hi ih =>
    obtain ⟨F, seed, sub, old⟩ := ih
    have chord : s(f (evenSlot i), f (evenSlot (finRotate d i))) ∈ F :=
      sub (h.2.1 (mem_image.mpr ⟨i, mem_univ _, rfl⟩))
    have fresh : f (oddSlot i) ∉ J.image (f ∘ oddSlot) ∪ univ.image (f ∘ evenSlot) := by
      intro hx
      rcases mem_union.mp hx with h1 | h2
      · obtain ⟨j, hj, he⟩ := mem_image.mp h1
        have hh := congrArg Fin.val (hf he)
        simp only [oddSlot] at hh
        exact hi ((show j = i by omega) ▸ hj)
      obtain ⟨j, _, he⟩ := mem_image.mp h2
      have hh := congrArg Fin.val (hf he)
      simp only [evenSlot, oddSlot] at hh
      omega
    rw [image_insert, insert_union, comp_apply]
    refine ⟨_, seed.add chord fresh, sub.trans ((subset_insert _ _).trans (subset_insert _ _)), ?_⟩
    intro j hj
    rcases mem_insert.mp hj with rfl | hj
    · rw [Sym2.eq_swap (a := f (oddSlot j))]
      exact ⟨mem_insert_self _ _, mem_insert_of_mem (mem_insert_self _ _)⟩
    obtain ⟨left, right⟩ := old j hj
    exact ⟨mem_insert_of_mem (mem_insert_of_mem left), mem_insert_of_mem (mem_insert_of_mem right)⟩

private theorem double {f : Fin (2 * d) → V} (hf : Injective f)
    (h : Triangulates (boundary (f ∘ evenSlot)) E) : ∃ F, Triangulates (boundary f) F := by
  obtain ⟨F, seed, sub, sides⟩ := insert_odd hf h univ
  have verts : ends (boundary f) = univ.image (f ∘ oddSlot) ∪ univ.image (f ∘ evenSlot) := by
    rw [ends_boundary]
    ext x
    simp only [mem_union, mem_image, mem_univ, true_and, comp_apply]
    constructor
    · rintro ⟨j, rfl⟩
      obtain ⟨i, rfl | rfl⟩ := slots j
      · exact .inr ⟨i, rfl⟩
      · exact .inl ⟨i, rfl⟩
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> exact ⟨_, rfl⟩
  refine ⟨F, by rw [verts]; exact seed, ?_, ?_⟩
  · intro e he
    obtain ⟨j, _, rfl⟩ := mem_image.mp he
    obtain ⟨i, rfl | rfl⟩ := slots j
    · rw [rotate_even]; exact (sides i (mem_univ _)).1
    · rw [rotate_odd]; exact (sides i (mem_univ _)).2
  intro χ k mono
  by_cases some : ∃ e ∈ boundary (f ∘ evenSlot), χ e = k
  · obtain ⟨e, he, hk⟩ := some
    have chord := sub (h.2.1 he)
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    obtain ⟨ab, bc⟩ := sides i (mem_univ _)
    have c (j : Fin (2 * d)) : χ s(f j, f (finRotate _ j)) = k :=
      mono _ (mem_image.mpr ⟨j, mem_univ _, rfl⟩)
    have c₁ := c (evenSlot i)
    have c₂ := c (oddSlot i)
    rw [rotate_even] at c₁
    rw [rotate_odd] at c₂
    exact ⟨_, _, _, ab, bc, chord, c₁.trans c₂.symm, c₁.trans hk.symm⟩
  obtain ⟨a, b, c, hab, hbc, hac, eq, eq'⟩ := h.2.2 χ (if k = 0 then 1 else 0) (by
    intro e he
    have ne : χ e ≠ k := fun heq => some ⟨e, he, heq⟩
    split <;> omega)
  exact ⟨a, b, c, sub hab, sub hbc, sub hac, eq, eq'⟩

/-- Every ring of length `3 · 2^k` has a triangulation forcing a monochromatic triangle
whenever its original boundary is monochromatic in a two-coloring. -/
public theorem triangulate (k : ℕ) (ha : IsRing (3 * 2 ^ k) A) : ∃ E, Triangulates A E := by
  induction k generalizing A with
  | zero =>
    rw [pow_zero, mul_one] at ha
    obtain ⟨_, f, hf, rfl⟩ := ha
    exact ⟨_, triangle hf⟩
  | succ k ih =>
    rw [show 3 * 2 ^ (k + 1) = 2 * (3 * 2 ^ k) by rw [pow_succ]; ring] at ha
    obtain ⟨_, f, hf, rfl⟩ := ha
    have hinj : Injective (evenSlot (d := 3 * 2 ^ k)) := by
      intro i j he
      simp only [evenSlot, Fin.ext_iff] at he
      omega
    have hl : 3 ≤ 3 * 2 ^ k := Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))
    obtain ⟨E, h⟩ := ih (A := boundary (f ∘ evenSlot)) ⟨hl, _, hf.comp hinj, rfl⟩
    exact double hf h

end MathlibExt.Combinatorics.TriangleTreeLocalRamsey
