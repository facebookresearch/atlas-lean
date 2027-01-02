/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.MachineLearning.Bandit.CascadingLists

/-!
# Tests for cascading lists

* One position: the success of a list of one item is the probability that the user likes it,
  and the optimistic choice loses at most the error of its upper bound, as in the usual bandit.
* All the items: when the lists contain every item exactly once, all of them have the same success.
* Exact fractions: two items liked with probabilities $1/2$ and $1/4$; the list $(0, 1)$ succeeds
  with probability $5/8$, and its second position is read with probability $1/2$.
* Many rounds with one item: with errors $1$ and then $1 / \sqrt{n}$, the total over $T$ rounds is
  at most $1 + 2 \sqrt{T}$.
-/

open Finset Cslib.MachineLearning.Bandit.CascadingLists

namespace CSLibExtTest.MachineLearning.Bandit.CascadingLists

/-- **One position.** A list of one item succeeds with the probability that the item is liked,
its position is always read, and if an item $a$ has an upper bound $u(a)$ at least that of
another item $b$, then $w(b) - w(a) \le u(a) - w(a)$. -/
theorem one_position {α : Type*} {w u : α → ℝ} (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 1)
    (hu : ∀ c, w c ≤ u c) {a b : α} (hab : ∀ c, c ≠ a → u c ≤ u a) :
    success w ![a] = w a ∧ examined w ![a] 0 = 1 ∧ w b - w a ≤ u a - w a := by
  refine ⟨by simp [success], by simp [examined], ?_⟩
  have h := optimistic_list hw hu (A := ![a]) (B := ![b]) (fun p j _ => Subsingleton.elim p j)
    (fun p c hc => by
      have : c ≠ a := fun h => hc ⟨0, by simp [h]⟩
      simpa using hab c this)
  simpa [success, examined] using h

/-- **All the items.** If two lists both contain every item exactly once, they have the same
success. -/
theorem all_items {α : Type*} [Fintype α] {w : α → ℝ} (hw : ∀ c, 0 ≤ w c ∧ w c ≤ 1)
    {A B : Fin (Fintype.card α) → α} (hA : Function.Injective A)
    (hB : Function.Injective B) : success w A = success w B := by
  have hsurj : ∀ C : Fin (Fintype.card α) → α, Function.Injective C → ∀ b, b ∈ Set.range C :=
    fun C hC => ((Fintype.bijective_iff_injective_and_card C).2 ⟨hC, by simp⟩).2
  have h1 := optimistic_list hw (fun c => le_rfl) hB fun p b hb => absurd (hsurj A hA b) hb
  have h2 := optimistic_list hw (fun c => le_rfl) hA fun p b hb => absurd (hsurj B hB b) hb
  simp only [sub_self, mul_zero, sum_const_zero] at h1 h2
  linarith

/-- The probabilities of liking two items. -/
noncomputable def twoItems : Fin 2 → ℝ := ![1 / 2, 1 / 4]

/-- **Exact fractions.** The list $(0, 1)$ succeeds with probability
$1 - \frac12 \cdot \frac34 = \frac58$, and its second position is read with probability
$\frac12$. -/
theorem exact_fractions :
    success twoItems ![0, 1] = 5 / 8 ∧ examined twoItems ![0, 1] 1 = 1 / 2 := by
  have hf : (univ.filter fun j : Fin 2 => j < 1) = {0} := by decide
  refine ⟨?_, ?_⟩
  · simp only [success, Fin.prod_univ_two, twoItems]
    norm_num
  · simp only [examined, hf, prod_singleton, twoItems]
    norm_num

/-- One item shown in every round. -/
def oneList : ℕ → Fin 1 → Unit := fun _ _ => ()

/-- The one position is read in every round. -/
def oneRead : ℕ → ℕ := fun _ => 1

/-- Upper bounds with error `1` before the first read and `1 / √n` after `n ≥ 1` reads. -/
noncomputable def oneBound (w : Unit → ℝ) : ℕ → Unit → ℝ := fun t a =>
  w a + if count oneList oneRead t a = 0 then 1 else 1 / √(count oneList oneRead t a : ℝ)

/-- **Many rounds with one item.** One item is shown and read in every round, with the bound
$u_t - w = 1$ before its first read and $1 / \sqrt{n}$ after $n \ge 1$ reads. Over $T$ rounds the
errors add up to at most $1 + 2 \sqrt{T}$. -/
theorem one_item_rounds (T : ℕ) (w : Unit → ℝ) :
    ∑ t ∈ range T, ∑ p ∈ univ.filter (fun p : Fin 1 => (p : ℕ) < oneRead t),
        (oneBound w t (oneList t p) - w (oneList t p)) ≤ 1 + 2 * √(T : ℝ) := by
  have h := cascade_total (C := 1) zero_le_one (T := T) (A := oneList) (k := oneRead) (w := w)
    (u := oneBound w) (fun _ _ _ _ _ _ _ => Subsingleton.elim _ _)
    (fun t _ a _ => by
      simp only [oneBound, add_sub_cancel_left]
      split_ifs with h0
      · exact le_rfl
      · have h1 : (1 : ℝ) ≤ √(count oneList oneRead t a : ℝ) :=
          Real.one_le_sqrt.2 (by exact_mod_cast Nat.one_le_iff_ne_zero.2 h0)
        rw [div_le_one (by linarith)]
        exact h1)
    (fun t _ a _ h1 => by
      simp only [oneBound, add_sub_cancel_left]
      split_ifs with h0
      · omega
      · exact le_rfl)
  simpa [oneRead] using h

end CSLibExtTest.MachineLearning.Bandit.CascadingLists
