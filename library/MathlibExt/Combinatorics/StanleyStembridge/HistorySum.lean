/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.StanleyStembridge.HistoryTypeI
public import MathlibExt.Combinatorics.StanleyStembridge.HistoryTypeII
public import MathlibExt.Combinatorics.StanleyStembridge.ModularChains
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Summing rational Maya weights over column histories

Pairing words by a transposition proves both modular laws for any terminal observation
unchanged by permuting entries. The outputs may lie in any rational vector space.
-/

namespace StanleyStembridge.History

variable {n : ℕ}

/-- A word on `Fin n` represents positive column indices by adding one to its entries. -/
@[expose] public def columns (w : Fin n → Fin n) (j : Fin n) : ℕ := (w j).val + 1

/-- Sum the terminal observations of all length-`n` column words against their rational
transition weights for a conjugate Hessenberg function. -/
@[expose] public noncomputable def observe {A : Type*} [AddCommGroup A] [Module ℚ A]
    (e : Hessenberg n) (O : (Fin n → Fin n) → A) : A := ∑ w, weight e (columns w) • O w

private theorem scalar_law (O : (Fin n → Fin n) → ℚ)
    (hinv : ∀ w (s : Equiv.Perm (Fin n)), O (w ∘ s) = O w) :
    Hessenberg.SatisfiesModularLaw (fun e : Hessenberg n => observe e O) := by
  intro lo mid hi ht
  have paired : ∃ a b : Fin n, ∀ w : Fin n → Fin n,
      2 * (weight mid (columns w) + weight mid (columns (w ∘ Equiv.swap a b))) =
      (weight lo (columns w) + weight lo (columns (w ∘ Equiv.swap a b))) +
      (weight hi (columns w) + weight hi (columns (w ∘ Equiv.swap a b))) := by
    cases ht with
    | neighboringInputs i j t hj hn hl hh =>
      exact ⟨i, j, fun w => neighboring_pair _ (fun k => Nat.succ_ne_zero _) hj hn hl hh⟩
    | consecutiveCuts i a b hb he hl hh =>
      exact ⟨a, b, fun w => consecutive_pair _ (fun k => Nat.succ_ne_zero _) hb he hl hh⟩
  obtain ⟨a, b, hp⟩ := paired
  let s := Equiv.swap a b
  let τ : Equiv.Perm (Fin n → Fin n) := s.symm.arrowCongr (Equiv.refl _)
  let v (e : Hessenberg n) (w : Fin n → Fin n) := weight e (columns w) * O w
  have he (w : Fin n → Fin n) : 2 * (v mid w + v mid (τ w)) =
      (v lo w + v lo (τ w)) + (v hi w + v hi (τ w)) := by
    change 2 * (v mid w + v mid (w ∘ s)) = (v lo w + v lo (w ∘ s)) + (v hi w + v hi (w ∘ s))
    simp only [v, hinv]
    linear_combination O w * hp w
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun w _ => he w)
  simp only [← Finset.mul_sum, Finset.sum_add_distrib] at hsum
  rw [Equiv.sum_comp τ (v mid), Equiv.sum_comp τ (v lo), Equiv.sum_comp τ (v hi)] at hsum
  change (∑ w, v mid w) + (∑ w, v mid w) = (∑ w, v lo w) + ∑ w, v hi w
  linarith

/-- For a terminal observation invariant under permutations of the word positions, the weighted
history sum satisfies both modular laws on conjugate Hessenberg functions. -/
public theorem observe_modular {A : Type*} [AddCommGroup A] [Module ℚ A] (O : (Fin n → Fin n) → A)
    (hinv : ∀ w (s : Equiv.Perm (Fin n)), O (w ∘ s) = O w) :
    Hessenberg.SatisfiesModularLaw (fun e : Hessenberg n => observe e O) := by
  intro lo mid hi h
  apply Module.eval_apply_injective ℚ
  apply LinearMap.ext
  intro L
  change L (observe mid O + observe mid O) = L (observe lo O + observe hi O)
  have hm := scalar_law (L ∘ O) (fun w s => congrArg L (hinv w s)) _ _ _ h
  simpa only [observe, map_add, map_sum, map_smul, Function.comp_apply] using hm

end StanleyStembridge.History
