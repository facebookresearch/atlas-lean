/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fin.Basic
import Mathlib.Tactic

/-! # Veto windows for a lottery over two stable assignments -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.StableEndpointVetoWindows

/-- **Utilities of a certain partnership in a three-seat district.** Both sides of the
market are indexed by a district and a position modulo three. In the first assignment
positions match identically, giving worker and seat utilities one and zero. In the
second the seat is one place ahead and utilities reverse. The third within-district
partnership pays $(b_i,1-a_i)$; moving across districts gives both sides minus one.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.10, p. 190, considers assignments
and blocking partners. The two assignments and cardinal utilities are specified here. -/
def certain {I : Type*} [DecidableEq I] (a b : I → ℝ) (w s : I × Fin 3) : ℝ × ℝ :=
  if w.1≠s.1 then (-1,-1) else if w.2=s.2 then (1, 0) else
    if s.2=w.2 + 1 then (0, 1) else (b w.1, 1 - a w.1)

/-- **Mixing stable assignments can create precisely a prescribed union of blocking windows.**
Choose an interval $(a_i,b_i)$ inside the unit interval for each district. Mix the
identity assignment with weight $x$ and the cyclic assignment with weight $1-x$.
Before the draw, a worker and a seat may take a certain partnership instead; blocking
requires a strict gain for *both*. Such a pair exists exactly when the mixing weight
belongs to the union of the specified open intervals. Both pure assignments are stable.
This allows disjoint veto windows and intervening unblocked mixtures without changing
which assignments are being mixed.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Exercise 10.10, p. 190, describes a blocking
pair. The lottery and its prescribed strict blocking regions are constructed here. -/
theorem windows {I : Type*} [DecidableEq I] (a b : I → ℝ)
    (bounds : ∀ i, 0 ≤ a i ∧ a i < b i ∧ b i ≤ 1) :
    let P := certain a b
    let next := fun w : I × Fin 3 => (w.1, w.2 + 1)
    let prev := fun s : I × Fin 3 => (s.1, s.2 - 1)
    let blocks := fun (x : ℝ) w s => x * (P w w).1 + (1 - x) * (P w (next w)).1 < (P w s).1 ∧
      x * (P s s).2 + (1 - x) * (P (prev s) s).2 < (P w s).2
    (∀ x ∈ Set.Icc (0 : ℝ) 1,∀ w s,
      blocks x w s ↔ w.1=s.1 ∧ s.2=w.2 + 2 ∧ x ∈ Set.Ioo (a w.1) (b w.1)) ∧
      (∀ x ∈ Set.Icc (0 : ℝ) 1, (∃ w s, blocks x w s) ↔ ∃ i, x ∈ Set.Ioo (a i) (b i)) ∧
      (¬∃ w s, blocks 0 w s) ∧ ¬∃ w s, blocks 1 w s := by
  intro P next prev blocks
  have own w : P w w=(1, 0) := by simp [P, certain]
  have forward (w : I × Fin 3) : P w (next w)=(0, 1) := by
    obtain ⟨i, j⟩ := w; fin_cases j <;> simp [P, certain, next]
  have back (s : I × Fin 3) : P (prev s) s=(0, 1) := by
    obtain ⟨i, j⟩ := s; fin_cases j <;> simp [P, certain, prev]
  have pair x (hx : x ∈ Set.Icc (0 : ℝ) 1) w s : blocks x w s ↔
      w.1=s.1 ∧ s.2=w.2 + 2 ∧ x ∈ Set.Ioo (a w.1) (b w.1) := by
    dsimp only [blocks]; rw [own, own, forward, back]; dsimp
    obtain ⟨i, j⟩ := w; obtain ⟨h, k⟩ := s; by_cases same : i=h
    · subst h; fin_cases j <;> fin_cases k <;> norm_num [P, certain, Set.mem_Ioo] <;>
        grind [hx.1, hx.2]
    · have stop : ¬x< -1 := by linarith only [hx.1]
      simp [P, certain, same, stop]
  have any x (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      (∃ w s, blocks x w s) ↔ ∃ i, x ∈ Set.Ioo (a i) (b i) := by
    constructor
    · rintro ⟨w, s, bs⟩; exact ⟨w.1, ((pair _ hx _ _).1 bs).2.2⟩
    · rintro ⟨i, ok⟩; exact ⟨(i, 0), (i, 2), (pair _ hx _ _).2 ⟨rfl, rfl, ok⟩⟩
  refine ⟨pair, any, ?_, ?_⟩
  · rw [any 0 ⟨le_rfl, zero_le_one⟩]; rintro ⟨i, z⟩; exact z.1.not_ge (bounds i).1
  · rw [any 1 ⟨zero_le_one, le_rfl⟩]; rintro ⟨i, z⟩; exact z.2.not_ge (bounds i).2.2

end MathlibExt.GameTheory.StableEndpointVetoWindows
