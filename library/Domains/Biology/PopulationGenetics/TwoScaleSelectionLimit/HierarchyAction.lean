/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Hierarchy
public import Domains.Biology.PopulationGenetics.TwoScaleSelectionLimit.Monomials

/-!
# Linear operations on a moment row

Both the merger sum and the full generator row are finite linear combinations of
evaluations. Induction over those operations lets us pull out a fixed factor and later
commute the row with an expectation difference.
-/

open MeasureTheory
open WantedExt.Biology.TwoScaleSelectionFlemingViotWanted

noncomputable section

namespace Domains.Biology.PopulationGenetics.TwoScaleSelection

/-- Product of moments with the positive exponents stored as their predecessors. -/
@[expose] public def word : List ℕ → State → ℝ
  | [], _ => 1
  | a :: l, x => powerMoment a x * word l x

/-- Concatenation of exponent lists multiplies the moment products. -/
public lemma word_append (l r : List ℕ) (x : State) : word (l ++ r) x = word l x * word r x := by
  induction l with
  | nil => simp [word]
  | cons a l ih => simp only [List.cons_append, word, ih, mul_assoc]

/-- Every moment product is a continuous state test. -/
public lemma continuous_word (l : List ℕ) : Continuous (word l) := by
  induction l with
  | nil => exact continuous_const
  | cons a l ih =>
    exact (continuous_pairing (f := fun z => z ^ (a + 1)) (by fun_prop)).mul ih

/-- A property of real-valued operations on moment vectors which holds for every coordinate
and is preserved by addition, subtraction and real scaling also holds for the merger sums
and generator rows for arbitrary coefficients. -/
public lemma row_induction (P : ((List ℕ → ℝ) → ℝ) → Prop)
    (hev : ∀ l, P (fun g => g l))
    (hadd : ∀ A B, P A → P B → P (fun g => A g + B g))
    (hsub : ∀ A B, P A → P B → P (fun g => A g - B g))
    (hmul : ∀ (c : ℝ) A, P A → P (fun g => c * A g)) (σ γ β : ℝ) :
    (∀ a l, P (mergeSum a l)) ∧ (∀ l, P (momentRow σ γ β l)) := by
  have hz : P (fun _ => 0) := by simpa only [zero_mul] using hmul 0 _ (hev [])
  have aux (a : ℕ) (l : List ℕ) (r : List ℕ → List ℕ) :
      P (fun g => mergeSum a l (fun u => g (r u))) := by
    induction l generalizing r with
    | nil => simpa only [mergeSum] using hz
    | cons b l ih =>
      simp only [mergeSum]
      exact hadd _ _ (hev _) (ih (fun u => r (b :: u)))
  have main (l : List ℕ) (r : List ℕ → List ℕ) :
      P (fun g => momentRow σ γ β l (fun u => g (r u))) := by
    induction l generalizing r with
    | nil => simpa only [momentRow] using hz
    | cons a l ih =>
      simp only [momentRow]
      exact hadd _ _ (hadd _ _ (hadd _ _ (hadd _ _
        (hmul _ _ (hsub _ _ (hev _) (hev _)))
        (hmul _ _ (hsub _ _ (hev _) (hev _))))
        (hmul _ _ (hsub _ _ (hev _) (hev _))))
        (hmul _ _ (hsub _ _ (aux a l r) (hmul _ _ (hev _)))))
        (ih (fun u => r (a :: u)))
  exact ⟨fun a l => aux a l id, fun l => main l id⟩

/-- Both types of rows commute with multiplication of a moment vector by a real constant. -/
public lemma row_scale (σ γ β c : ℝ) (g : List ℕ → ℝ) :
    (∀ a l, mergeSum a l (fun u => c * g u) = c * mergeSum a l g) ∧
    (∀ l, momentRow σ γ β l (fun u => c * g u) = c * momentRow σ γ β l g) := by
  exact row_induction (fun A => A (fun u => c * g u) = c * A g) (fun _ => rfl)
    (fun _ _ ha hb => by simp only [ha, hb, mul_add])
    (fun _ _ ha hb => by simp only [ha, hb, mul_sub])
    (fun _ _ ha => by dsimp only; rw [ha, mul_left_comm]) σ γ β

end Domains.Biology.PopulationGenetics.TwoScaleSelection
