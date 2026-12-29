/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.RomanLabeling
public import Mathlib.Data.List.MinMax
public import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Four boundary states for Roman domination

A root can have label one or two, or can be zero. A zero at the root distinguishes whether
its obligation has already been met in the attached part. Every other zero in that part
has already been checked. This is ordinary Roman domination, not independent domination.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.ForestRoman

/-- **State exposed by an attached component.** Only an unprotected required zero needs
a remaining neighbor. A zero outside the required set may start in the settled state.

Source: boundary representation here for the Roman functions of J. D. Alvarado, S. Dantas and D.
Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1
(2015), [§1, p. 1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
inductive Mark where
  /-- **Zero still requiring an adjacent two.**

Source: distinction here for J. D. Alvarado, S. Dantas and D. Rautenbach, *Strong Equality of
Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1 (2015),
[§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
  | need
  /-- **Zero with no remaining obligation.**

Source: distinction here for J. D. Alvarado, S. Dantas and D. Rautenbach, *Strong Equality of
Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1 (2015),
[§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
  | settled
  /-- **Label one, independent of its neighbors.**

Source: J. D. Alvarado, S. Dantas and D. Rautenbach, *Strong Equality of Roman and Weak Roman
Domination in Trees*, arXiv:1507.04902v1 (2015),
[§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
  | one
  /-- **Label two, able to protect any adjacent zero.**

Source: J. D. Alvarado, S. Dantas and D. Rautenbach, *Strong Equality of Roman and Weak Roman
Domination in Trees*, arXiv:1507.04902v1 (2015),
[§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
  | two
  deriving DecidableEq, Repr, Inhabited

/-- **Original Roman label of a boundary state.** The two zero states differ only in
what still has to be proved, not in their value at the original vertex.

Source: J. D. Alvarado, S. Dantas and D. Rautenbach, *Strong Equality of Roman and Weak Roman
Domination in Trees*, arXiv:1507.04902v1 (2015), [§1, p.
1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
def Mark.label : Mark → ℕ | .need | .settled => 0 | .one => 1 | .two => 2

/-- **Combine the parent state with one finished child root.** Along an actual edge a
child labeled two settles an outstanding zero at the parent. With no edge the parent
state is unchanged (this also allows previously disconnected components to be combined).

Source: recurrence derived here for the Roman model of J. D. Alvarado, S. Dantas and D.
Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1
(2015), [§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
def merge (edge : Bool) (p c : Mark) : Mark :=
  if edge ∧ p = .need ∧ c = .two then .settled else p

/-- **Exactly which obligations survive a join.** A parent stays labeled two precisely
when it was two. An outstanding zero remains outstanding unless a real child edge gives
it a two-neighbor.

Source: consequence of the Roman condition in J. D. Alvarado, S. Dantas and D. Rautenbach,
*Strong Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1 (2015),
[§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
theorem merge_spec (e : Bool) (p c : Mark) :
    (merge e p c = .two ↔ p = .two) ∧ (merge e p c = .need ↔ p = .need ∧ ¬(e ∧ c = .two)) := by
  cases e <;> cases p <;> cases c <;> decide

/-- **A boundary row:** the exposed mark and the attained cumulative charge of the
component. The parent and child rows that produce it are retained separately for decoding.

Source: row representation here for Alvarado et al.'s model,
[§1](https://arxiv.org/pdf/1507.04902v1#page=1). Reference: J. D. Alvarado, S. Dantas and D.
Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1
(2015). -/
abbrev Cell := Mark × ℕ

/-- **Charge and boundary of a parent-child row pair.** The components carry disjoint
original labels, so the new cumulative charge is the sum of their charges.

Source: recurrence given here for J. D. Alvarado, S. Dantas and D. Rautenbach, *Strong Equality
of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1 (2015),
[§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
def fused (e : Bool) (z : Cell × Cell) : Cell := (merge e z.1.1 z.2.1,z.1.2+z.2.2)

/-- **Permitted child closure.** When the child has an outstanding zero, it may be
removed only against a parent labeled two joined by an actual edge.

Source: the adjacent-two condition of J. D. Alvarado, S. Dantas and D. Rautenbach, *Strong
Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1 (2015),
[§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
def Closes (e : Bool) (p c : Cell) := c.1 = .need → e = true ∧ p.1 = .two

private def candidates (e : Bool) (ps cs : List Cell) (s : Mark) :=
  (ps.product cs).filter fun z => decide ((z.2.1 = .need → e = true ∧ z.1.1 = .two) ∧
    (fused e z).1 = s)

/-- **Materialize at most four parent-child choices.** For each possible outgoing
state, keep a cheapest compatible pair of incoming rows, or no entry if it is impossible.
The actual incoming rows, rather than just their costs, support backtracking.

Source: four-state exact join given here for the problem defined by J. D. Alvarado, S. Dantas
and D. Rautenbach, *Strong Equality of Roman and Weak Roman Domination in Trees*,
arXiv:1507.04902v1 (2015), [§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
@[no_expose] def joinRows (e : Bool) (ps cs : List Cell) : List (Cell × Cell) :=
  [Mark.need,.settled,.one,.two].filterMap fun s =>
    (candidates e ps cs s).minOn? (fun z => (fused e z).2)

/-- **Sound and complete local minimization by boundary state.** Every saved pair is
permitted; every permitted pair is represented at the same exposed state without a
larger cost. This bound also holds if some or all states are impossible.

Source: proved here for the Roman condition of J. D. Alvarado, S. Dantas and D. Rautenbach,
*Strong Equality of Roman and Weak Roman Domination in Trees*, arXiv:1507.04902v1 (2015),
[§1](https://arxiv.org/pdf/1507.04902v1#page=1). -/
theorem join_spec (e : Bool) (ps cs : List Cell) :
    (joinRows e ps cs).length ≤ 4 ∧
    (∀ z ∈ joinRows e ps cs, z.1 ∈ ps ∧ z.2 ∈ cs ∧ Closes e z.1 z.2) ∧
    ∀ p ∈ ps, ∀ c ∈ cs, Closes e p c → ∃ z ∈ joinRows e ps cs,
      (fused e z).1 = (fused e (p,c)).1 ∧ (fused e z).2 ≤ (fused e (p,c)).2 := by
  refine ⟨List.length_filterMap_le ..,?_,?_⟩
  · intro z m; obtain ⟨s,_,ret⟩ := List.mem_filterMap.mp m
    let ls := candidates e ps cs s
    change ls.minOn? _ = some z at ret
    by_cases h : ls = []
    · simp [h] at ret
    rw [List.minOn?_eq_some_minOn h,Option.some.injEq] at ret
    have m : z ∈ ls := ret ▸ List.minOn_mem
    obtain ⟨pair,ok⟩ := List.mem_filter.mp m
    exact ⟨(List.mem_product.mp pair).1,(List.mem_product.mp pair).2,(of_decide_eq_true ok).1⟩
  · intro p mp c mc ok; let s := (fused e (p,c)).1; let l := candidates e ps cs s
    have m : (p,c) ∈ l := List.mem_filter.mpr ⟨List.mem_product.mpr ⟨mp,mc⟩,decide_eq_true ⟨ok,rfl⟩⟩
    have ne := List.ne_nil_of_mem m; let z := l.minOn (fun x => (fused e x).2) ne
    have mz : z ∈ l := List.minOn_mem
    have tag := (of_decide_eq_true (List.mem_filter.mp mz).2).2
    refine ⟨z,List.mem_filterMap.mpr ⟨s,?_,List.minOn?_eq_some_minOn ne⟩,tag,?_⟩
    · cases s <;> simp
    · exact List.apply_minOn_le_of_mem (f := fun x => (fused e x).2) m

end Cslib.Algorithms.Lean.ForestRoman
