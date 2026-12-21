/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.Ring.Int
public import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic

/-! # Least travel to inspect a known interval of tape marks -/

@[expose] public section
namespace TrackTour

/-- **Measure travel along a sequence of prescribed tape waypoints and on to a final cell.**
Each leg follows the integer line without a detour. A leg may inspect all cells along it;
the metric counts head moves and not symbol-processing time.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.6, multiple heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>, motivates this
measure but does not define it; it is defined here. -/
def cost (x y : Int) : List Int → Int
  | [] => |x-y| | a::s => |x-a|+cost a y s

/-- **Inspect markers in ascending or descending order, whichever gives shorter travel.**
A nonempty sorted list supplies its endpoints. The starting and finishing cells need not
lie between them, and several marks can occupy the same address. Every feasible waypoint
list is allowed extra visits and arbitrary order.

Source: J. Erickson, Models of Computation, Fall 2016 lecture, compilation updated 28 December
2018, Lecture 6, §6.6, multiple heads, pp. 11–12,
<https://jeffe.cs.illinois.edu/teaching/algorithms/models/all-models.pdf>. The lecture
simulates several heads by scanning from the left end of the tape to each head's mark and back;
it does not state a least-travel bound. The least-travel value stated here is derived here. -/
theorem optimum (x y lo hi : Int) (middle : List Int)
    (sorted : (lo::(middle++[hi])).Pairwise (· ≤ ·)) :
    let marks := lo::(middle++[hi])
    IsLeast {d | ∃ tour : List Int, (∀ a ∈ marks, a ∈ tour) ∧ d=cost x y tour}
      (min (|x-lo|+(hi-lo)+|hi-y|) (|x-hi|+(hi-lo)+|lo-y|)) := by
  have direct (s : List Int) (i j : Int) : |i-j|≤cost i j s := by
    induction s generalizing i with
    | nil => rfl
    | cons a s ih => simp only [cost]; have := ih a; simp only [abs_eq_max_neg] at *; omega
  have via (s : List Int) (a i j : Int) (mem : a ∈ s) : |i-a|+|a-j|≤cost i j s := by
    induction s generalizing i with
    | nil => simp at mem
    | cons b s ih => rcases List.mem_cons.mp mem with rfl|h
                     · simp only [cost]; have := direct s a j
                       simp only [abs_eq_max_neg] at *; omega
                     · simp only [cost]; have := ih b h; simp only [abs_eq_max_neg] at *; omega
  have two (s : List Int) (i : Int) (l : lo ∈ s) (h : hi ∈ s) :
      min (|i-lo|+|lo-hi|+|hi-y|) (|i-hi|+|hi-lo|+|lo-y|)≤cost i y s := by
    induction s generalizing i with
    | nil => simp at l
    | cons b s ih => simp only [cost]; rcases List.mem_cons.mp l with eq|l
                     · subst b; by_cases e : lo=hi
                       · subst hi; have := direct s lo y; simp only [abs_eq_max_neg] at *; omega
                       · have := via s hi lo y (by simpa [Ne.symm e] using h)
                         simp only [abs_eq_max_neg] at *; omega
                     · rcases List.mem_cons.mp h with eq|h
                       · subst b; have := via s lo hi y (by grind)
                         simp only [abs_eq_max_neg] at *; omega
                       · have := ih b l h; simp only [abs_eq_max_neg] at *; omega
  have endLeg (s : List Int) (a b c : Int) : cost a c (s++[b])=cost a b s+|b-c| := by
    induction s generalizing a with | nil => simp [cost] | cons k s ih => simp [cost,ih,add_assoc]
  have mono (i j : Int) (s : List Int) (sort : (i::(s++[j])).Pairwise (· ≤ ·)) :
      cost i j s=j-i ∧ cost j i s.reverse=j-i := by
    induction s generalizing i with
    | nil => have le : i≤j := by simpa using sort
             simp [cost]; simp only [abs_eq_max_neg] at *; omega
    | cons b s ih =>
      have le := List.pairwise_cons.mp sort
      have ib : i≤b := le.1 b (by simp); have ⟨f,g⟩ := ih b le.2
      simp [cost,f,List.reverse_cons,endLeg,g]; simp only [abs_eq_max_neg] at *; omega
  intro marks; have ⟨f,g⟩ := mono lo hi middle sorted
  have lh : lo≤hi := (List.pairwise_cons.mp sorted).1 hi (by simp)
  constructor
  · cases le_total (|x-lo|+(hi-lo)+|hi-y|) (|x-hi|+(hi-lo)+|lo-y|) with
    | inl h =>
      exact ⟨marks,fun _ a => a,by rw [min_eq_left h]; simp [marks,cost,endLeg,f,add_assoc]⟩
    | inr h => refine ⟨hi::(middle.reverse++[lo]),?_,?_⟩
               · simp [marks]; grind
               · rw [min_eq_right h]; simp [cost,endLeg,g,add_assoc]
  · rintro d ⟨s,vis,rfl⟩; have h := two s x (vis lo (by simp [marks])) (vis hi (by simp [marks]))
    simp only [abs_eq_max_neg] at *; omega

end TrackTour
