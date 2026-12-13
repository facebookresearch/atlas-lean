/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Int.Basic
import Mathlib.Tactic

/-! # Scored takeaway when every turn incurs a charge -/

@[expose] public section
namespace MathlibExt.GameTheory.ChargedTakeawayTransient

/-- **Mover's optimal final cash margin.** A common heap is emptied by taking
one or two units at a time, with no passing. A player earns one per unit it takes
and pays the fixed charge $f$ on each turn, including the last. Both maximize their
own cash minus their opponent's; the empty position adds nothing. Thus the other
player's best remaining margin is subtracted from the mover's net receipt.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 1.1.1, p. 13, illustrates alternating
heap removal. The two sizes and cash scoring convention are specified here. -/
def margin (f : ℤ) : ℕ → ℤ
  | 0 => 0
  | 1 => 1 - f
  | n + 2 => max (1 - f - margin f (n + 1)) (2 - f - margin f n)

/-- **The start of periodic scoring can be delayed arbitrarily without changing moves.**
For any natural $m$, set the turn charge to $2m+3$. Starting at heap $3m+4$ the
optimal margin repeats the four values $-m-1,-m-1,-m,-m$. No earlier cutoff works
for period four. Before that tail the margins on heaps $3i+1,3i+2,3i+3$ follow
an affine three-step progression through $i=m+1$, overlapping the tail. On each
of those $3i+2$ heaps, even though two units fit, taking one gives a strictly larger
final margin than taking two.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Example 1.1.1, p. 13, gives a normal-play
subtraction example. The scoring transient and strict choice are derived here. -/
theorem transition (m : ℕ) :
    let f : ℤ := 2 * m + 3; let V := margin f; let N := 3 * m + 4
    (∀ i≤m + 1, V (3 * i + 1)=(i:ℤ) + 1 - f ∧ V (3 * i + 2)=-(i:ℤ) ∧ V (3 * i + 3)=1 - i ∧
      2 - f - V (3 * i)<1 - f - V (3 * i + 1)) ∧
      (∀ j, V (N + 4 * j)=-(m:ℤ) - 1 ∧ V (N + 4 * j + 1)=-(m:ℤ) - 1 ∧
        V (N + 4 * j + 2)=-(m:ℤ) ∧ V (N + 4 * j + 3)=-(m:ℤ)) ∧
        ∀ a : ℕ, (∀ n≥a, V (n + 4)=V n) ↔ N≤a := by
  intro f V N
  have step n : V (n + 2)=max (1 - f - V (n + 1)) (2 - f - V n) := rfl
  have early i (bound : i≤m + 1) : V (3 * i + 1)=(i:ℤ) + 1 - f ∧ V (3 * i + 2)=-(i:ℤ) ∧
      V (3 * i + 3)=1 - i ∧ 2 - f - V (3 * i)<1 - f - V (3 * i + 1) := by
    induction i with
    | zero =>
      change V 1=_ ∧ V 2=_ ∧ V 3=_ ∧ 2 - f - V 0<1 - f - V 1
      have a : V 0=0 := rfl; have b : V 1=1 - f := rfl
      have c := step 0; have d := step 1; dsimp [f] at *; omega
    | succ i ih =>
      obtain ⟨a, b, c, _⟩ := ih (by omega)
      have x := step (3 * i + 2); have y := step (3 * i + 3); have z := step (3 * i + 4)
      simp only [Nat.mul_succ, Nat.add_assoc, Nat.reduceAdd, Int.natCast_succ] at *
      dsimp [f] at *; omega
  have base := early (m + 1) le_rfl
  have atN : V N=-(m:ℤ) - 1 ∧ V (N + 1)=-(m:ℤ) - 1 ∧ V (N + 2)=-(m:ℤ) := by
    obtain ⟨a, b, c, _⟩ := base
    rw [show 3 * (m + 1) + 1=N by dsimp [N]; omega] at a
    rw [show 3 * (m + 1) + 2=N + 1 by dsimp [N]; omega] at b
    rw [show 3 * (m + 1) + 3=N + 2 by dsimp [N]; omega] at c
    dsimp [f] at a; omega
  obtain ⟨a₀, a₁, a₂⟩ := atN
  have a₃ := step (N + 1); simp only [Nat.add_assoc, Nat.reduceAdd, a₁, a₂] at a₃
  have d₃ : V (N + 3)=-(m:ℤ) := by dsimp [f] at a₃; omega
  have a₄ := step (N + 2); simp only [Nat.add_assoc, Nat.reduceAdd, a₂, d₃] at a₄
  have d₄ : V (N + 4)=-(m:ℤ) - 1 := by dsimp [f] at a₄; omega
  have a₅ := step (N + 3); simp only [Nat.add_assoc, Nat.reduceAdd, d₃, d₄] at a₅
  have d₅ : V (N + 5)=-(m:ℤ) - 1 := by dsimp [f] at a₅; omega
  have pair k : V (N + k + 4)=V (N + k) ∧ V (N + k + 5)=V (N + k + 1) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using And.intro (d₄.trans a₀.symm) (d₅.trans a₁.symm)
    | succ k ih =>
      obtain ⟨l, r⟩ := ih
      have next := step (N + k + 4)
      simp only [Nat.add_assoc, Nat.reduceAdd] at l r next ⊢
      rw [r, l] at next
      have old := step (N + k); simp only [Nat.add_assoc] at old
      exact ⟨r, next.trans old.symm⟩
  have period (n : ℕ) (ge : N≤n) : V (n + 4)=V n := by
    have key := (pair (n - N)).1; rwa [show N + (n - N)=n by omega] at key
  have shiftBlock (i j : ℕ) : V (N + i + 4 * j)=V (N + i) := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Nat.mul_succ,← Nat.add_assoc, period _ (by omega), ih]
  have tail j : V (N + 4 * j)=-(m:ℤ) - 1 ∧ V (N + 4 * j + 1)=-(m:ℤ) - 1 ∧
      V (N + 4 * j + 2)=-(m:ℤ) ∧ V (N + 4 * j + 3)=-(m:ℤ) := by
    have transfer i : V (N + 4 * j + i)=V (N + i) := by
      rw [show N + 4 * j + i=N + i + 4 * j by omega, shiftBlock]
    exact ⟨by simpa only [Nat.add_zero] using (transfer 0).trans (by simpa using a₀),
      (transfer 1).trans a₁, (transfer 2).trans a₂, (transfer 3).trans d₃⟩
  refine ⟨early, tail, ?_⟩; intro a; constructor
  · intro cycle; by_contra! small
    have near := (early m (by omega)).2.2.1
    have bad := cycle (3 * m + 3) (by dsimp [N] at small; omega)
    have other := (tail 0).2.2.2
    simp only [Nat.mul_zero, Nat.add_zero] at other
    rw [show 3 * m + 3 + 4=N + 3 by rfl] at bad; omega
  · intro bound n covered; exact period n (bound.trans covered)

end MathlibExt.GameTheory.ChargedTakeawayTransient
