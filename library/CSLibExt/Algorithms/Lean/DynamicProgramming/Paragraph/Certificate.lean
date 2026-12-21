/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Paragraph.OptimalEdges

/-!
# Independent checking of submitted original break offsets

For a proposed end list, reject malformed positions rather than accepting what a
truncating list split happened to render. A legal re-scored partition and local lower
bounds attaining that score form a complete optimum certificate. The labels can come
from an independent implementation; verifying them does not run the DAG relaxation.
-/

public section
namespace Cslib.Algorithms.Lean.Paragraph
open BellmanFord DAGShortestPaths
variable {α : Type*}

private theorem lengths_back (ls : List (List (Word α))) (s : ℕ) :
    List.endLengths s (List.factorEnds s ls) = ls.map List.length := by
  induction ls generalizing s with
  | nil => rfl
  | cons l ls ih => simp [List.factorEnds,List.endLengths,ih]

/-- **Check proposed break offsets on the original words and return their literal price.**
The requested lengths must cover exactly the input and the reconstructed ends must equal
the submitted ones. The line checker then rejects empty, overfull or illegally broken
lines. Payload equality is not required.

Source: original-offset certificate reader defined here. -/
def replay (r : Style) (xs : List (Word α)) (cuts : List ℕ) :=
  let ls := xs.splitAtEnds 0 cuts
  if (List.endLengths 0 cuts).sum = xs.length ∧ List.factorEnds 0 ls = cuts then
    assess r ls else none

/-- **Replay succeeds exactly for actual feasible layouts with that price.** Thus a
clipped, repeated, decreasing, or incomplete boundary list cannot masquerade as a legal
layout by claiming the price of the truncated rendering.

Source: equivalence proved here using the factorization/reconstruction identity. -/
theorem replay_iff (r : Style) (xs : List (Word α)) (cuts : List ℕ) (v : ℤ) :
    replay r xs cuts = some v ↔ Layout r xs cuts v := by
  constructor
  · intro h; simp only [replay] at h; split at h
    next both => exact ⟨_,List.flatten_splitLengths xs _ both.1.ge,both.2,h⟩
    next => contradiction
  · rintro ⟨ls,rfl,rfl,ok⟩
    simp [replay,lengths_back,List.splitAtEnds_factorEnds,List.length_flatten,ok]

/-- **Verify a claimed global optimum from breaks and boundary potentials.** The
candidate must replay to the claimed price; the locally checked lower bound at the final
boundary must equal that price. This checks the witness and optimality separately.

Source: primal layout and local edge-inequality certificate defined here. -/
def verify (r : Style) (xs : List (Word α)) (cuts : List ℕ) (v : ℤ)
    (d : Fin (xs.length + 1) → Option ℤ) : Bool :=
  replay r xs cuts == some v && checkBounds r xs d && d (Fin.last xs.length) == some v

/-- **The local certificate is sound and complete, including for tied answers.** The
claimed offsets attain the least demerit exactly when some boundary labels verify them.
The existence direction may take the true prefix distances; the checked labels need not
agree with the solver at irrelevant boundaries.

Source: optimality certificate theorem proved here for the fixed-width model. -/
theorem verified_iff (r : Style) (xs : List (Word α)) (cuts : List ℕ) (v : ℤ) :
    (∃ d, verify r xs cuts v d = true) ↔
      Layout r xs cuts v ∧ IsLeast {t | ∃ c, Layout r xs c t} v := by
  constructor
  · rintro ⟨d,check⟩; simp only [verify,Bool.and_eq_true,beq_iff_eq] at check
    have ok := (replay_iff ..).mp check.1.1
    refine ⟨ok,⟨cuts,ok⟩,?_⟩; rintro t ⟨c,layout⟩
    obtain ⟨b,eq,le⟩ := bounds_sound check.1.2 layout
    rw [check.2,Option.some.injEq] at eq; exact eq ▸ le
  · rintro ⟨layout,least⟩; let d := prefixBounds r xs
    obtain ⟨b,hd,le⟩ := bounds_sound (prefixBounds_check r xs) layout
    obtain ⟨p,legal,price⟩ := run_distance_realized (edges r xs) 0 (List.finRange _)
      (order_valid r xs) (Fin.last xs.length) b hd
    have witness := (layout_iff_path r xs _ b).mpr ⟨p,legal,price,rfl⟩
    have eq := le_antisymm le (least.2 ⟨_,witness⟩)
    exact ⟨d,by simp [verify,(replay_iff ..).mpr layout,prefixBounds_check,hd,eq,d]⟩

end Cslib.Algorithms.Lean.Paragraph
