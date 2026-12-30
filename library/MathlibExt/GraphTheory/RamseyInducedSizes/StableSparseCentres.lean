/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.RamseyInducedSizes.RobustSwitches
import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-!
# Stability of separated centres on a sparse set of times

Passing to increasing ranks in the retained set of times turns perturbations of consecutive
retained centres into differences of one cumulative error function. Those differences telescope.
-/

namespace MathlibExt.GraphTheory.RamseyInducedSizes

open Finset

/-- On `S`, unperturbed centres are separated by `u`. If their perturbation can lose at most
`E j - E i` from time `i` to `j`, where `E` is nondecreasing and ranges from zero to at most
`(|S|-1)u/100`, there is a subset at least `|S|/40` as large whose actual centres are separated
by `u/100`. Here `|S| ≥ 101`. -/
public theorem stable_sparse_centres (S : Finset ℕ) (p q E : ℕ → ℝ) (t : ℕ) {u : ℝ}
    (hcard : 101 ≤ S.card) (hu : 0 < u) (ht : ∀ i ∈ S, i ≤ t)
    (hE : Monotone E) (hzero : 0 ≤ E 0) (hcost : E t ≤ ((S.card : ℝ) - 1) * u / 100)
    (hgap : ∀ i ∈ S, ∀ j ∈ S, i < j → p i + u ≤ p j)
    (hloss : ∀ i ∈ S, ∀ j ∈ S, i < j → p j - p i - (E j - E i) ≤ q j - q i) :
    ∃ J ⊆ S, S.card ≤ 40 * J.card ∧ ∀ i ∈ J, ∀ j ∈ J, i < j → q i + u / 100 ≤ q j := by
  let N := S.card - 1
  have hn : S.card = N+1 := by dsimp only [N]; omega
  let idx (i : ℕ) := if hi : i < S.card then S.orderEmbOfFin rfl ⟨i,hi⟩ else t
  have hmem (i : ℕ) (hi : i ≤ N) : idx i ∈ S := by
    simp only [idx, dite_eq_left (show i < S.card by omega)]
    exact S.orderEmbOfFin_mem ..
  have hlt (i j : ℕ) (hj : j ≤ N) (hij : i < j) : idx i < idx j := by
    dsimp only [idx]
    rw [dite_eq_left (show i < S.card by omega), dite_eq_left (show j < S.card by omega)]
    exact (S.orderEmbOfFin rfl).strictMono
      (show (⟨i,by omega⟩ : Fin S.card) < ⟨j,by omega⟩ from hij)
  let err i := E (idx (i+1)) - E (idx i)
  have hN : 100 ≤ N := by omega
  have herrors : ∑ i ∈ range N, err i ≤ N*u/100 := by
    rw [sum_range_sub (fun i => E (idx i))]
    have he₁ := hzero.trans (hE (Nat.zero_le (idx 0)))
    have he₂ := hE (ht _ (hmem N le_rfl))
    rw [hn,Nat.cast_add_one] at hcost
    linarith only [he₁,he₂,hcost]
  obtain ⟨J,hJ,hJc,hsep⟩ := robust_good_switches (q ∘ idx) err N (range (N+1)) hu hN Subset.rfl
    (by rw [card_range]; omega) (fun i hi => sub_nonneg.mpr (hE (hlt i (i+1) hi (by omega)).le))
    (fun i hi => by
      have h := hlt i (i+1) hi (by omega)
      have hi₁ := hmem i hi.le
      have hi₂ := hmem (i+1) hi
      have h₁ := hgap _ hi₁ _ hi₂ h
      have h₂ := hloss _ hi₁ _ hi₂ h
      dsimp only [Function.comp_apply, err]
      linarith only [h₁,h₂]) herrors
  have hjN {i : ℕ} (hi : i ∈ J) : i ≤ N := Nat.le_of_lt_succ (mem_range.mp (hJ hi))
  have hinj : Set.InjOn idx J := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h | h | h
    · exact ((hlt i j (hjN hj) h).ne he).elim
    · exact h
    · exact ((hlt j i (hjN hi) h).ne he.symm).elim
  refine ⟨J.image idx,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact hmem i (hjN hi)
  · rw [card_image_of_injOn hinj]
    omega
  · intro x hx y hy hxy
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    apply hsep i hi j hj
    rcases lt_trichotomy i j with h | h | h
    · exact h
    · exact (hxy.ne (congrArg idx h)).elim
    · exact (hxy.asymm (hlt j i (hjN hi) h)).elim

end MathlibExt.GraphTheory.RamseyInducedSizes
