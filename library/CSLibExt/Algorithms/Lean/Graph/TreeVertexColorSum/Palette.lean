/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.PNat.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Positive color labels and finite palettes

An arbitrary proper coloring by positive integers can be lowered, one vertex at a time,
without creating a conflict. A vertex of degree $d$ has at most $d$ forbidden neighbor
labels, so a label at most $d+1$ is available. This bounds the finite search palette without
assuming that an optimal color-sum coloring uses only the graph's chromatic number.
-/

public section

namespace Cslib.Algorithms.Lean.TreeVertexColorSum

open Finset SimpleGraph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- **Weighted sum of positive vertex colors.** Each vertex pays its nonnegative
integer weight times its positive color index. The objective is to minimize the weighted
sum of the chosen indices, not the number of distinct colors. Unit weights give the
chromatic-sum objective.

Source: Ito, Kakimura, Kamiyama, Kobayashi and Okamoto,
[§§1–2, pp. 2, 5](https://arxiv.org/pdf/2509.15080v1#page=5), restricted to singleton bundles.
Zero vertex weights are also allowed here. -/
@[expose] def weightedSum (w : Fin n → ℕ) (c : G.Coloring ℕ+) : ℕ := ∑ v, w v * (c v : ℕ)

/-- **Lower labels to the local degree bound.** Any proper positive-integer coloring
admits another on the same vertices that is no larger at any vertex and at most the local
degree plus one everywhere. Thus this restriction cannot increase a nonnegatively weighted sum.

Source: Ito et al., [§2, Observation 1, p. 5](https://arxiv.org/pdf/2509.15080v1#page=5),
for the local degree bound on an optimal coloring. Pointwise lowering is proved here. -/
theorem lower_labels (c : G.Coloring ℕ+) : ∃ d : G.Coloring ℕ+,
    (∀ v, d v ≤ c v) ∧ ∀ v, (d v : ℕ) ≤ G.degree v + 1 := by
  classical
  have improve (S : Finset (Fin n)) : ∃ d : G.Coloring ℕ+,
      (∀ v, d v ≤ c v) ∧ ∀ v ∈ S, (d v : ℕ) ≤ G.degree v + 1 := by
    induction S using Finset.induction_on with
    | empty => exact ⟨c,fun _ => le_rfl,by simp⟩
    | @insert x S _ ih =>
      obtain ⟨d,le,bound⟩ := ih
      by_cases low : (d x : ℕ) ≤ G.degree x + 1
      · exact ⟨d,le,fun v m => (mem_insert.mp m).elim (fun eq => eq ▸ low) (bound v)⟩
      let forbidden := (G.neighborFinset x).image (fun v => (d v : ℕ)-1)
      have count : forbidden.card ≤ G.degree x := card_image_le
      have free : ∃ t ∈ range (G.degree x + 1), t ∉ forbidden := by
        by_contra! full; have sz := card_le_card (show range (G.degree x + 1) ⊆ forbidden from full)
        rw [card_range] at sz; omega
      obtain ⟨t,small,unused⟩ := free; have ts := mem_range.mp small
      let color : ℕ+ := ⟨t+1,by omega⟩
      let f := Function.update d x color
      have diff {v} (adj : G.Adj x v) : color ≠ d v := by
        intro same; have h := congrArg PNat.val same
        change t+1 = (d v : ℕ) at h
        have m : (d v : ℕ)-1 ∈ forbidden := mem_image_of_mem _ ((G.mem_neighborFinset _ _).mpr adj)
        exact unused ((show (d v : ℕ)-1 = t by omega) ▸ m)
      have proper {u v} (adj : G.Adj u v) : f u ≠ f v := by
        by_cases a : u = x
        · subst u; simpa [f,Function.update_of_ne adj.ne.symm] using diff adj
        by_cases b : v = x
        · subst v; simpa [f,Function.update_of_ne adj.ne] using Ne.symm (diff adj.symm)
        simpa [f,Function.update_of_ne a,Function.update_of_ne b] using d.valid adj
      refine ⟨Coloring.mk f proper,?_,?_⟩
      · intro v; change f v ≤ c v; by_cases e : v = x
        · subst v; apply le_trans _ (le x)
          rw [show f x = color from Function.update_self ..]
          change t+1 ≤ (d x : ℕ); omega
        · simpa [f,Function.update_of_ne e] using le v
      · intro v m; change (f v : ℕ) ≤ _; rcases mem_insert.mp m with rfl | mv
        · change ((Function.update d v color v : ℕ+) : ℕ) ≤ _; rw [Function.update_self]
          change t+1 ≤ _; omega
        · by_cases e : v = x
          · subst v; rw [show f x = color from Function.update_self ..]; change t+1 ≤ _; omega
          · simpa [f,Function.update_of_ne e] using bound v mv
  obtain ⟨d,le,h⟩ := improve univ; exact ⟨d,le,fun v => h v (mem_univ _)⟩

end Cslib.Algorithms.Lean.TreeVertexColorSum
