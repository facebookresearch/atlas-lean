/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Capacity and clipping for finite half-open time intervals

Disjoint positive intervals in a window have total length at most its width. Clipping
a coordinate to successive equal-width windows gives a telescoping decomposition.
The statements are about interval lengths, not particular schedules.
-/

public section

namespace StripIntervals

open Finset

variable {K ι : Type*}

/-- **Capacity of a time window.** A finite collection of pairwise nonoverlapping
positive half-open intervals inside `[L,R)` has total length at most `R-L`, regardless
of the order in which the intervals are indexed. Touching endpoints are permitted.

Source: the processor and job nonoverlap constraints in M. Thammawichai and E. C. Kerrigan,
*Feedback Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*,
arXiv:1606.02635v1 (2016), [§III, Algorithm 1](https://arxiv.org/pdf/1606.02635v1#page=3); the
interval bound is proved here. -/
theorem sum_lengths_le [AddCommGroup K] [LinearOrder K] [IsOrderedAddMonoid K]
    (S : Finset ι) (a b : ι → K) {L R : K} (hr : L ≤ R)
    (bounds : ∀ i ∈ S, L ≤ a i ∧ a i < b i ∧ b i ≤ R)
    (apart : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → b i ≤ a j ∨ b j ≤ a i) :
    ∑ i ∈ S, (b i - a i) ≤ R-L := by
  classical
  induction S using Finset.strongInductionOn generalizing L with
  | _ S ih =>
    rcases S.eq_empty_or_nonempty with rfl | ne
    · simpa using sub_nonneg.mpr hr
    · obtain ⟨x,mx,least⟩ := S.exists_min_image a ne
      have bx := bounds x mx; have small := erase_ssubset mx
      have rest := ih _ small bx.2.2 (by
        intro y my; obtain ⟨neq,mem⟩ := mem_erase.mp my; obtain ⟨_,pos,upper⟩ := bounds y mem
        refine ⟨(apart x mx y mem neq.symm).resolve_right ?_,pos,upper⟩
        exact not_le_of_gt ((least y mem).trans_lt pos))
        (fun i mi j mj => apart i (mem_of_mem_erase mi) j (mem_of_mem_erase mj))
      rw [← add_sum_erase S _ mx]; calc
        _ ≤ (b x - a x) + (R - b x) := add_le_add_right rest _
        _ = R - a x := by abel
        _ ≤ _ := sub_le_sub_left bx.1 R

variable [Field K] [LinearOrder K] [IsStrictOrderedRing K]

/-- **Local coordinate in a strip.** Subtract the left boundary and clamp to the interval
from zero to `T`. A job lying outside the strip has two identical clipped endpoints.

Source: scaled strip coordinates for McNaughton's wraparound construction, illustrated in M.
Thammawichai and E. C. Kerrigan, *Feedback Scheduling for Energy-Efficient Real-Time Homogeneous
Multiprocessor Systems*, arXiv:1606.02635v1 (2016), [Algorithm 1 and Fig.
1](https://arxiv.org/pdf/1606.02635v1#page=4). Reference: R. McNaughton, *Scheduling with
Deadlines and Loss Functions*, Management Science 6(1) (1959), 1–12, doi:10.1287/mnsc.6.1.1 (not
read; unverified). -/
@[expose] def clip (T x : K) (j : ℕ) := max 0 (min T (x - (j : K)*T))

private theorem credit (T x : K) (j : ℕ) (h : 0 ≤ T) :
    clip T x j = min x ((j+1 : ℕ)*T) - min x ((j : K)*T) := by
  rw [clip,Nat.cast_add,Nat.cast_one,add_mul,one_mul];
  rcases le_total x ((j:K)*T) with a | a
  · rw [min_eq_left a,min_eq_left (by linarith : x ≤ (j:K)*T+T),
      min_eq_right (by linarith : x-(j:K)*T ≤ T),max_eq_left (by linarith)]; simp
  · rcases le_total x ((j:K)*T+T) with c | c
    · rw [min_eq_right a,min_eq_left c,min_eq_right (by linarith : x-(j:K)*T ≤ T),
        max_eq_right (by linarith)]
    · rw [min_eq_right a,min_eq_right c,min_eq_left (by linarith : T ≤ x-(j:K)*T),max_eq_right h]
      linarith

/-- **Sum of clipped coordinates.** Within the entire strip of width `m*T`, the sum
of all local coordinates equals the original coordinate. Subtracting this identity for
a job's start and finish recovers its exact processing requirement.

Source: proved here for the strip construction of M. Thammawichai and E. C. Kerrigan, *Feedback
Scheduling for Energy-Efficient Real-Time Homogeneous Multiprocessor Systems*,
arXiv:1606.02635v1 (2016), [Algorithm 1, pp. 3–4](https://arxiv.org/pdf/1606.02635v1#page=3). -/
theorem sum_clip (m : ℕ) (T x : K) (h : 0 ≤ T) (lo : 0 ≤ x) (hi : x ≤ (m : K) * T) :
    ∑ j ∈ range m, clip T x j = x := by
  have all (n : ℕ) : ∑ j ∈ range n, clip T x j = min x ((n:K)*T) := by
    induction n with
    | zero => simp [min_eq_right lo]
    | succ n ih => rw [sum_range_succ,ih,credit T x n h]; linarith
  rw [all,min_eq_left hi]

end StripIntervals
