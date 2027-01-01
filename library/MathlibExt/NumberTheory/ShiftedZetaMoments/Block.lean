/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ShiftedZetaMoments.PrimePowers
public import MathlibExt.NumberTheory.ShiftedZetaMoments.Majorization

/-!
# Blocks of primes and their squares

For indices in a finite set, take both the term at the index and the term at its
square. When these indices are primes, their majorant on fourth roots of unity
depends only on those prime coordinates, provided the coordinates include all of them.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ShiftedZetaMoments

open Finset

/-- Dirichlet polynomial on a finite set of indices and their squares, counting each
contribution separately. -/
noncomputable def block (c : ℕ → ℂ) (S : Finset ℕ) (t : ℝ) : ℂ :=
  ∑ p ∈ S, (c p * wave p t + c (p ^ 2) * wave (p ^ 2) t)

/-- Majorant on fourth roots of unity for the block on `S`, with coefficient norms
at the indices and their squares. -/
noncomputable def rootBlock {P : Finset ℕ} (c : ℕ → ℂ) (S : Finset ℕ) (w : P → Fin 4) : ℂ :=
  ∑ p ∈ S, ((‖c p‖ : ℂ) * rootPhase p w + (‖c (p ^ 2)‖ : ℂ) * rootPhase (p ^ 2) w)

variable {P S : Finset ℕ}

/-- For positive indices whose logarithms are at most `l ≥ 0`, the block is majorized
with logarithmic index bound `2l` for any coordinate set. -/
theorem majorizes_block (P : Finset ℕ) (c : ℕ → ℂ) {l : ℝ} (hl : 0 ≤ l)
    (hs : ∀ p ∈ S, 0 < p ∧ Real.log p ≤ l) :
    Majorizes (2 * l) (block c S) (rootBlock (P := P) c S) := by
  unfold block rootBlock
  refine Majorizes.sum (F := fun p t => c p * wave p t + c (p ^ 2) * wave (p ^ 2) t)
    (G := fun p w => (‖c p‖ : ℂ) * rootPhase p w +
      (‖c (p ^ 2)‖ : ℂ) * rootPhase (p ^ 2) w) _ (by positivity) ?_
  intro p hp
  obtain ⟨h, h'⟩ := hs p hp
  refine ((Majorizes.term P h (c p)).mono (by linarith)).add
    ((Majorizes.term P (pow_pos h 2) _).mono ?_)
  rw [Nat.cast_pow, Real.log_pow]
  push_cast
  linarith

/-- At a prime in the coordinate set, the two multiplicative phases are a fourth root
and its square, by `rootPhase_prime` and `rootPhase_mul`. -/
theorem root_pair {p : ℕ} (hp : p.Prime) (h : p ∈ P) (w : P → Fin 4) (a b : ℂ) :
    a * rootPhase p w + b * rootPhase (p ^ 2) w =
      a * Complex.I ^ (w ⟨p, h⟩).val + b * (Complex.I ^ (w ⟨p, h⟩).val) ^ 2 := by
  rw [sq, rootPhase_mul hp.pos hp.pos, rootPhase_prime hp h, sq]

/-- For a set of primes contained in the coordinate set, the majorant depends only
on the coordinates in that set. -/
theorem rootBlock_depends (c : ℕ → ℂ) (hs : ∀ p ∈ S, p.Prime) (h : S ⊆ P) :
    DependsOn (rootBlock (P := P) c S) {p : P | (p : ℕ) ∈ S} := by
  intro x y hxy
  refine sum_congr rfl fun p hp => ?_
  rw [root_pair (hs p hp) (h hp), root_pair (hs p hp) (h hp), hxy ⟨p, h hp⟩ hp]

end MathlibExt.NumberTheory.ShiftedZetaMoments
