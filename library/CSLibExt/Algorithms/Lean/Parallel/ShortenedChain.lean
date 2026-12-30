/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Preorder.Chain

public section

open Finset
open scoped NNReal

namespace Cslib.Algorithms.Lean.Parallel

/-- **A shortened chain fits within the original finishing time.** Let $T$ be a finite
nonempty task set with strict partial orders $r'\subseteq r$. Task $a$ runs without
interruption on $[s(a),s(a)+p(a))$ with nonnegative real start time and duration.
Whenever $a$ precedes $b$ under $r$, task $a$ finishes by the start of $b$. Let $p'$
be nonnegative real durations with $p'(a)\le p(a)$ for every task.

For any nonempty chain $c$ under $r'$, its total shortened duration is at most its
original duration, which is at most the latest original finish over all tasks.
The finite set $c$ counts each task once, so its size lies between one and $|T|$.
Strictness and nonemptiness specify the chains under consideration. The proof uses
only pairwise comparability to order the intervals.

Source: R. L. Graham, *Bounds on Multiprocessing Timing Anomalies*, SIAM Journal on
Applied Mathematics 17(2), March 1969 journal version, pp. 416–429, §3, proof of Theorem 1,
p. 420, inequalities (3)–(4) (not read; unverified). -/
theorem shortened_chain_duration_bound {T : Type*} [Fintype T] [Nonempty T]
    (r r' : T → T → Prop) [_hr : IsStrictOrder T r] [_hr' : IsStrictOrder T r']
    (hsub : ∀ a b, r' a b → r a b) (p p' s : T → ℝ≥0) (hp : ∀ a, p' a ≤ p a)
    (hprec : ∀ a b, r a b → s a + p a ≤ s b)
    (c : Finset T) (_hc : c.Nonempty) (hchain : IsChain r' (c : Set T)) :
    (∑ a ∈ c, p' a) ≤ ∑ a ∈ c, p a ∧
      (∑ a ∈ c, p a) ≤ univ.sup' univ_nonempty (fun a => s a + p a) := by
  classical
  refine ⟨sum_le_sum (fun a _ => hp a), ?_⟩
  have hc := hchain.mono_rel hsub
  clear hchain _hc
  suffices ∀ t : ℝ≥0, (∀ a ∈ c, s a + p a ≤ t) → (∑ a ∈ c, p a) ≤ t from
    this _ fun a _ => le_sup' (fun b => s b + p b) (mem_univ a)
  -- Order the intervals by twice their midpoint so ties also allow zero durations.
  induction c using induction_on_max_value (fun a => s a + (s a + p a)) with
  | empty => simp
  | insert a c ha hmax ih =>
    intro t ht
    have hbefore (b : T) (hb : b ∈ c) : s b + p b ≤ s a := by
      rcases hc (mem_insert_of_mem hb) (mem_insert_self a c) (ne_of_mem_of_not_mem hb ha) with h | h
      · exact hprec b a h
      · apply le_of_add_le_add_left (a := s b)
        refine (hmax b hb).trans ?_
        rw [add_comm (s b)]
        exact add_le_add le_rfl (hprec a b h)
    have hsum := ih (hc.mono (coe_subset.mpr (subset_insert a c))) (s a) hbefore
    rw [sum_insert ha, add_comm]
    exact (add_le_add hsum le_rfl).trans (ht a (mem_insert_self a c))

end Cslib.Algorithms.Lean.Parallel
