/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Complexity.TwoStateParityTests
import Mathlib.Tactic

/-! # Full parity versus a genuine state reset

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §7.1.1, p. 214 and §8.2.1, pp. 291–292. The finite examples and
separation of permutation and unrestricted width-two advantages below are supplied here.
-/

open TwoStateParityTests Finset

-- Keeping/flipping the state on false/true reads the full parity, not just one coordinate.
example : ∀ x : Fin 3 → Bool, run 3 (fun _ b s => xor b s) false x =
    xor (xor (x 0) (x 1)) (x 2) := by decide +kernel

private def andProg (_ : Fin 2) (b s : Bool) := b && s
private def atom (x : Fin 2 → Bool) : ℝ := if x = (fun _ => true) then 1 else 0
private theorem sumTwo (F : (Fin 2 → Bool) → ℝ) :
    (∑ x, F x) = ∑ a : Bool, ∑ b : Bool, F ![a, b] := by
  let e := piFinTwoEquiv (fun _ => Bool)
  rw [← e.symm.sum_comp F, Fintype.sum_prod_type]; rfl

-- On actual input false, AND resets both states; on true, the previous state survives.
-- A point mass on 11 is accepted surely by AND but uniform is accepted only 1/4 of the time.
example : reset (andProg 1 false) = 1 ∧ slope (andProg 1 false) = 0 ∧
    slope (andProg 1 true) = 1 ∧ advantage atom andProg true = 3 / 4 := by
  have h (x : Fin 2 → Bool) : run 2 andProg true x = (x 0 && x 1) := by revert x; decide
  norm_num [reset, TwoStateParityTests.slope, stateSign, StatMech.Probability.khc_sign,
    andProg, advantage,
    gap, dotProduct, sumTwo, h, atom, funext_iff,
    Fin.forall_fin_two, Fintype.sum_bool]

-- For the same point mass the maximum over permutation programs is only 1/2. This is less
-- than the 3/4 witnessed above by an unrestricted width-two program on the same two bits.
example : IsGreatest {v | ∃ (T : Fin 2 → Bool → Bool → Bool) (s : Bool),
    (∀ j b, Function.Bijective (T j b)) ∧ advantage atom T s = v} (1 / 2) := by
  have norm : ∑ x, atom x = 1 := by simp [atom]
  obtain ⟨M, _, _, h⟩ := maximum atom (fun x => by simp [atom]; split_ifs <;> norm_num) norm
    (by decide)
  have one : |gap atom (chi M)| = 1 := by
    have ev : gap atom (chi M) = chi M (fun _ => true) := by
      simp only [gap, dotProduct, atom, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
    rw [ev, chi, Finset.abs_prod]; simp [apply_ite abs]
  rwa [one] at h

-- At length zero even a point mass cannot produce an advantage: both measures coincide.
example (T : Fin 0 → Bool → Bool → Bool) (s : Bool) : advantage (fun _ => 1) T s = 0 := by
  simp [advantage, gap, dotProduct]

-- Read order matters: reset to false, then flip, accepts every input; the same two layers
-- read in reverse order (flip, then reset to false) reject every input.
private def resetFlip (j : Fin 2) (_ s : Bool) : Bool := if j = 0 then false else !s

example : ∀ (s : Bool) (x : Fin 2 → Bool), run 2 resetFlip s x = true := by decide +kernel

example : ∀ (s : Bool) (x : Fin 2 → Bool), run 2 (fun j => resetFlip (Fin.rev j)) s x = false := by
  decide +kernel

private theorem chiTwo (M : Fin 2 → Bool) (a b : Bool) :
    chi M ![a, b] = (if M 0 && a then -1 else 1) * (if M 1 && b then -1 else 1) := by
  rw [chi, Fin.prod_univ_two]; rfl

private theorem nonempty_mask (M : Fin 2 → Bool) (hM : M ≠ fun _ => false) :
    M = ![true, false] ∨ M = ![false, true] ∨ M = ![true, true] := by
  have e : M = ![M 0, M 1] := by funext j; fin_cases j <;> rfl
  cases h0 : M 0 <;> cases h1 : M 1 <;> rw [h0, h1] at e
  · exact absurd (e.trans (by funext j; fin_cases j <;> rfl)) hM
  · exact Or.inr (Or.inl e)
  · exact Or.inl e
  · exact Or.inr (Or.inr e)

-- Zero bias: under the uniform law every nonempty parity has bias zero, so `small_bias` with
-- `ε = 0` bounds the advantage of every two-state program by zero.
private noncomputable def unif (_ : Fin 2 → Bool) : ℝ := 1 / 4

example (T : Fin 2 → Bool → Bool → Bool) (s : Bool) : advantage unif T s ≤ 0 := by
  have hb (M : Fin 2 → Bool) (hM : M ≠ fun _ => false) : |gap unif (chi M)| ≤ 0 := by
    rcases nonempty_mask M hM with rfl | rfl | rfl <;>
      norm_num [gap, dotProduct, unif, sumTwo, chiTwo, Fintype.sum_bool]
  simpa using small_bias unif (fun _ => by norm_num [unif]) (by simp [unif]) 0 le_rfl
    hb T s

-- A nonuniform law: half uniform, half the point mass at `11`. Every nonempty parity has bias
-- exactly `1/2`, AND has advantage `3/8`, and `small_bias` gives the bound `3 * (1/2) / 2 = 3/4`.
private noncomputable def halfAtom (x : Fin 2 → Bool) : ℝ := 1 / 8 + atom x / 2

example : (∀ M : Fin 2 → Bool, M ≠ (fun _ => false) → |gap halfAtom (chi M)| = 1 / 2) ∧
    advantage halfAtom andProg true = 3 / 8 ∧ advantage halfAtom andProg true ≤ 3 / 4 := by
  have bias (M : Fin 2 → Bool) (hM : M ≠ fun _ => false) : |gap halfAtom (chi M)| = 1 / 2 := by
    rcases nonempty_mask M hM with rfl | rfl | rfl <;>
      norm_num [gap, dotProduct, halfAtom, atom, sumTwo, chiTwo, Fintype.sum_bool, funext_iff,
        Fin.forall_fin_two]
  have h (x : Fin 2 → Bool) : run 2 andProg true x = (x 0 && x 1) := by revert x; decide
  have adv : advantage halfAtom andProg true = 3 / 8 := by
    norm_num [advantage, gap, dotProduct, halfAtom, atom, sumTwo, h, funext_iff, Fin.forall_fin_two,
      Fintype.sum_bool]
  refine ⟨bias, adv, ?_⟩
  have z := small_bias halfAtom
    (fun x => by unfold halfAtom atom; split_ifs <;> norm_num)
    (by norm_num [halfAtom, atom, sumTwo, funext_iff, Fin.forall_fin_two, Fintype.sum_bool])
    (1 / 2) (by norm_num) (fun M hM => (bias M hM).le) andProg true
  norm_num at z; linarith
