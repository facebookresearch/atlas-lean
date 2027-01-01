/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace InformationTheory

/-- **One tied transcript raises the worst error for two anonymous opposite extrema.**
Two batches lie in the same interval with unknown center and known width $a+b$. Their
observed ranges are $a,b$, with $0<2a<b$. One batch reports its maximum and the other its
minimum; which is which is hidden. Conditional on those ranges, the displacements of the
reported endpoints from the center obey the two closed bounds below. The smallest uniform
absolute error over all estimators is $(b-a)/2$. If the two reports are unequal it drops to
$a/2$, sharply. Thus discarding only ties changes the deterministic guarantee at the
critical total range, even though a tie has probability zero for independent continuous draws.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise I.18, p. 178, considers independent uniform interval observations.
Proved here: the tie penalty for opposite unlabeled endpoints at the critical pair of spans.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem opposite_extrema_tie_penalty (a b : ℝ) (ap : 0 < a) (wide : 2 * a < b) :
    let fit := fun (θ z w : ℝ) =>
      (|z-θ-a/2|≤b/2 ∧ |w-θ+b/2|≤a/2) ∨ (|z-θ+a/2|≤b/2 ∧ |w-θ-b/2|≤a/2)
    let price := fun (allow : ℝ → ℝ → Prop) => {v : ℝ | ∃ f : ℝ → ℝ → ℝ,
      ∀ θ z w,allow z w → fit θ z w → |f z w-θ|≤v}
    IsLeast (price (fun _ _ => True)) ((b-a)/2) ∧ IsLeast (price (fun z w => z≠w)) (a/2) := by
  intro fit price
  let f := fun z w : ℝ => if z=w then z else if z<w then w-b/2 else w+b/2
  have ab : a<b := by linarith only [wide,ap]
  have upper θ z w (fits : fit θ z w) : |f z w-θ| ≤ (if z=w then (b-a)/2 else a/2) := by
    by_cases eq : z=w
    · subst w; rw [ite_eq_left rfl]; dsimp only [f]; rw [ite_eq_left rfl]; apply abs_le.mpr
      rcases fits with ⟨p,q⟩|⟨p,q⟩ <;> obtain ⟨l,u⟩ := abs_le.mp p <;>
        obtain ⟨j,k⟩ := abs_le.mp q <;> constructor <;> linarith only [l,u,j,k,ab]
    · dsimp only [f]; rw [ite_eq_right eq,ite_eq_right eq]; rcases lt_or_gt_of_ne eq with lt|gt
      · rw [ite_eq_left lt]; rcases fits with ⟨p,q⟩|⟨_,q⟩
        · obtain ⟨l,u⟩ := abs_le.mp p; obtain ⟨j,k⟩ := abs_le.mp q; exfalso; linarith only [l,k,lt]
        · simpa only [show w-b/2-θ=w-θ-b/2 by ring] using q
      · rw [ite_eq_right gt.not_gt]; rcases fits with ⟨_,q⟩|⟨p,q⟩
        · simpa only [show w+b/2-θ=w-θ+b/2 by ring] using q
        · obtain ⟨l,u⟩ := abs_le.mp p; obtain ⟨j,k⟩ := abs_le.mp q; exfalso; linarith only [u,j,gt]
  have tie₁ : fit ((b-a)/2) 0 0 := by
    left; constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [ap,ab]
  have tie₂ : fit (-(b-a)/2) 0 0 := by
    right; constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [ap,ab]
  have lo (x θ Θ v : ℝ) (p : |x-θ|≤v) (q : |x-Θ|≤v) : Θ-θ≤2*v := by
    linarith only [(abs_le.mp p).2,(abs_le.mp q).1]
  constructor
  · constructor
    · refine ⟨f,?_⟩; intro θ z w _ fits; apply le_trans (upper _ _ _ fits); split_ifs
      · exact le_rfl
      · linarith only [wide]
    · rintro v ⟨g,h⟩; have pos := h _ 0 0 trivial tie₁; have neg := h _ 0 0 trivial tie₂
      linarith only [lo _ _ _ _ neg pos]
  · constructor
    · refine ⟨f,?_⟩; intro θ z w ne fits; simpa only [ite_eq_right ne] using upper _ _ _ fits
    · rintro v ⟨g,h⟩; have ne : a/2≠ -b/2 := by linarith only [wide,ap]
      have p : fit (a/2) (a/2) (-b/2) := by
        left; constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [ab,ap]
      have q : fit (-a/2) (a/2) (-b/2) := by
        left; constructor <;> apply abs_le.mpr <;> constructor <;> linarith only [ab,ap]
      linarith only [lo _ _ _ _ (h _ _ _ ne q) (h _ _ _ ne p)]

end InformationTheory
