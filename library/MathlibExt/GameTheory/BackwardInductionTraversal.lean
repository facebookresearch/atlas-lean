/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.BackwardInduction
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Group.List.Basic

@[expose] public section

namespace MathlibExt.GameTheory.PerfectInfoGame.Traversal

variable {ι : Type*}

/-- **Number of positions in an explicit game tree.** Count the root and each position in every
child subtree, including positions off the path of play.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent
Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §5.1.4, discussion
of Figure 5.6. -/
def nodes : PerfectInfoGame ι → ℕ
  | .leaf _ => 1
  | .node _ children => 1 + ∑ i, nodes (children i)

private abbrev Result (ι : Type*) := (ι → ℝ) × ℕ

-- First coordinate: incumbent payoff. Second: work already performed. Each remaining
-- child contributes its own work plus one comparison with the incumbent (ties keep it).
private noncomputable def scan (i : ι) (a : Result ι) : List (Result ι) → Result ι
  | [] => a
  | b :: tail => scan i
      (if a.1 i < b.1 i then b.1 else a.1, a.2 + b.2 + 1) tail

private theorem scan_work (i : ι) (a : Result ι) (l : List (Result ι)) :
    (scan i a l).2 = a.2 + (l.map Prod.snd).sum + l.length := by
  induction l generalizing a with
  | nil => simp [scan]
  | cons b l ih => rw [scan, ih]; simp; omega

private theorem scan_max (i : ι) (a : Result ι) (l : List (Result ι)) :
    (scan i a l).1 ∈ (a :: l).map Prod.fst ∧ ∀ b ∈ a :: l, b.1 i ≤ (scan i a l).1 i := by
  induction l generalizing a with
  | nil => simp [scan]
  | cons b l ih =>
    let c : Result ι := (if a.1 i < b.1 i then b.1 else a.1, a.2 + b.2 + 1)
    change (scan i c l).1 ∈ (a :: b :: l).map Prod.fst ∧
      ∀ d ∈ a :: b :: l, d.1 i ≤ (scan i c l).1 i
    obtain ⟨hm, hmax⟩ := ih c
    have hc := hmax c (List.mem_cons_self ..)
    have hle : a.1 i ≤ c.1 i ∧ b.1 i ≤ c.1 i := by
      by_cases h : a.1 i < b.1 i
      · simpa [c, h] using h.le
      · simpa [c, h] using le_of_not_gt h
    constructor
    · simp only [List.map_cons, List.mem_cons] at hm ⊢
      rcases hm with eq | rest
      · rw [eq]; dsimp [c]; split <;> simp
      · exact Or.inr (Or.inr rest)
    · intro d hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hle.1.trans hc
      rcases List.mem_cons.mp hd with rfl | hd
      · exact hle.2.trans hc
      · exact hmax d (List.mem_cons_of_mem _ hd)

/-- **Costed backward induction.** Evaluate every child of a decision node once, scanning their
values in action order. Return the payoff vector of the first child that maximizes the mover's
payoff, along with the total number of node visits and payoff comparisons. At a leaf the value
is its payoff vector and the cost is one. Payoffs are compared as real numbers at unit cost.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent
Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §5.1.4, Figure 5.6;
the explicit unit-cost operation count is this definition's. -/
@[no_expose] noncomputable def evaluate : PerfectInfoGame ι → (ι → ℝ) × ℕ
  | .leaf v => (v, 1)
  | .node p (n := n) child =>
    let a := evaluate (child 0)
    let r := scan p a (List.ofFn fun j : Fin n => evaluate (child j.succ))
    (r.1, r.2 + 1)

/-- **Linear-work backward induction.** On every finite, explicitly represented perfect-information
game tree, the scan returns the payoff vector of a pure subgame-perfect equilibrium. Counting
one operation per node visit or comparison of two continuation payoffs, it takes at most
$2N-1$ operations on a tree with $N$ positions; ties do not require exploring a subtree again.

Source: Y. Shoham and K. Leyton-Brown, [*Multiagent
Systems*](https://www.masfoundations.org/download.html), Revision 1.1 (2010), §5.1.4, pp.
124–125, describes a linear traversal for an equilibrium payoff vector. Here the bound $2N-1$
counts the full evaluator’s node visits and payoff comparisons. -/
theorem evaluate_spec (t : PerfectInfoGame ι) :
    (∃ σ : Profile t, Profile.IsSubgamePerfect σ ∧ σ.outcome = (evaluate t).1) ∧
    (evaluate t).2 + 1 ≤ 2 * nodes t := by
  suffices h : ∀ t : PerfectInfoGame ι,
      (∃ σ : Profile t, Profile.IsBackwardInduction σ ∧ σ.outcome = (evaluate t).1) ∧
      (evaluate t).2 + 1 ≤ 2 * nodes t by
    obtain ⟨⟨σ, hs, hv⟩, hw⟩ := h t
    exact ⟨⟨σ, hs.isSubgamePerfect, hv⟩, hw⟩
  intro tree
  induction tree with
  | leaf v => exact ⟨⟨.leaf v, .leaf v, rfl⟩, by simp [nodes, evaluate]⟩
  | @node p n child ih =>
    let r (j : Fin (n + 1)) := evaluate (child j)
    let tail := List.ofFn fun j : Fin n => r j.succ
    have hm := scan_max p (r 0) tail
    have mem (j : Fin (n + 1)) : r j ∈ r 0 :: tail := by
      cases j using Fin.cases with
      | zero => simp
      | succ j => exact List.mem_cons_of_mem _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
    obtain ⟨a, ha, hv⟩ := List.mem_map.mp hm.1
    obtain ⟨j, hj⟩ : ∃ j, r j = a := by
      rcases List.mem_cons.mp ha with h | h
      · exact ⟨0, h.symm⟩
      · obtain ⟨k, hk⟩ := List.mem_ofFn.mp h; exact ⟨k.succ, hk⟩
    have he : (r j).1 = (scan p (r 0) tail).1 := hj ▸ hv
    choose σ hσ out using fun k => (ih k).1
    constructor
    · refine ⟨.node p child j σ, .node (fun k => ?_) hσ, ?_⟩
      · rw [out, out]; exact he ▸ hm.2 (r k) (mem k)
      · exact (out j).trans he
    · have work := Finset.sum_le_sum (s := Finset.univ) (fun k _ => (ih k).2)
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, mul_one, ← Finset.mul_sum] at work
      rw [Fin.sum_univ_succ (f := fun i => (evaluate (child i)).2)] at work
      simp only [evaluate, nodes, scan_work, List.map_ofFn, List.sum_ofFn, List.length_ofFn,
        Function.comp_def]
      omega

end MathlibExt.GameTheory.PerfectInfoGame.Traversal
