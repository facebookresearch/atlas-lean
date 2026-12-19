/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.MinimumFill.Chordal

/-!
# Independent verification of fill edges and the selected order

Check the actual augmented graph for a later-neighbor clique at each position. Do not
invoke the dynamic program or assume the proposed pairs came from the elimination
recurrence. Edges need not be canonically oriented in a submitted certificate, but
must be new, in bounds, loopless, and free of duplicates in either orientation.
-/

public section
namespace Cslib.Algorithms.Lean.MinimumFill
open Finset MetaMathlibExt.Complexity.NPComplete.MinimumFillIn

/-- **The supplied edge list encodes legal insertions, counting each pair only once.** For an
instance with `n` vertices, `NewEdges i A` holds when `A` has no repeated entries and each `(u, v)`
in `A` has $u,v<n$, $u\ne v$, `(v, u)` not in `A`, and neither `(u, v)` nor `(v, u)` in the edge
list of `i`.

Source: edge-list conditions of `MinimumFillInFeasible`, unchanged. -/
@[expose] def NewEdges (i : MinimumFillInInstance) (A : List (ℕ × ℕ)) := A.Nodup ∧
  ∀ e ∈ A, e.1 < i.1 ∧ e.2 < i.1 ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ A ∧ e ∉ i.2.1 ∧ (e.2, e.1) ∉ i.2.1

private instance (i : MinimumFillInInstance) (A : List (ℕ × ℕ)) : Decidable (NewEdges i A) := by
  unfold NewEdges; infer_instance

/-- **Check a claimed edge count and completed elimination order.** `verify i k l A` returns
`true` exactly when `A` has `k` entries, `NewEdges i A` holds, `l` is a permutation of all
vertices, and `l` satisfies the positional later-neighbour clique test in the graph whose
edges are those of `i` together with `A` (the conditions of `verify_iff`).

Source: direct replay of the repository's positional definition. -/
def verify (i : MinimumFillInInstance) (k : ℕ) (l : List (Fin i.1)) (A : List (ℕ × ℕ)) :=
  let E : Edges i.1 := input (i.1,i.2.1++A,0)
  decide (A.length = k ∧ NewEdges i A ∧ l.Perm (List.finRange i.1)) &&
    l.all (fun v => l.all (fun a => l.all (fun b => decide (a ≠ b → l.idxOf v < l.idxOf a →
      l.idxOf v < l.idxOf b → (v, a) ∈ E → (v, b) ∈ E → (a, b) ∈ E))))

/-- **The verifier checks exactly the legal augmentation, claimed count and perfect
order on `GraphAug`.** Acceptance alone is a feasibility certificate, not a proof that
no smaller augmentation could succeed.

Source: literal `MinimumFillIn.GraphAug` and the `perfect_iff` bridge here. -/
theorem verify_iff (i : MinimumFillInInstance) (k : ℕ) (l : List (Fin i.1)) (A) : verify i k l A ↔
    A.length = k ∧ NewEdges i A ∧ l.Perm (List.finRange i.1) ∧ Perfect (GraphAug i A).Adj l := by
  have eq : (fun a b : Fin i.1 => (a, b) ∈ input (i.1,i.2.1++A,0)) = (GraphAug i A).Adj := by
    funext a b; apply propext; rw [aug_adj]; simp [input]; tauto
  simp only [verify,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  change ((_ ∧ _ ∧ _) ∧ Positional (fun a b => (a, b) ∈ input (i.1,i.2.1++A,0)) l) ↔ _
  rw [eq]; constructor
  · rintro ⟨⟨sz,added,perm⟩,pos⟩
    exact ⟨sz,added,perm,(perfect_iff _ _ (lists_univ.mpr perm).1).mpr pos⟩
  · rintro ⟨sz,added,perm,pe⟩
    exact ⟨⟨sz,added,perm⟩,(perfect_iff _ _ (lists_univ.mpr perm).1).mp pe⟩

/-- **The actual generated edge list passes direct validation.** For `(k, l, A) = solve i`,
`verify i k l A` returns `true`; that is, `A` has `k` entries, `NewEdges i A` holds, `l` is a
permutation of all vertices, and `l` is perfect for `GraphAug i A`.

Source: independent validation and `solve_spec`. -/
theorem verify_solve (i : MinimumFillInInstance) :
    verify i (solve i).1 (solve i).2.1 (solve i).2.2 := by
  obtain ⟨p,nd,len,legal,ok,_,_⟩ := solve_spec i; exact (verify_iff ..).mpr ⟨len,⟨nd,legal⟩,p,ok⟩

private instance (i : MinimumFillInInstance) : Decidable (WellFormed i) := by
  unfold WellFormed; infer_instance

/-- **Checked input.** `checked i` is `some (solve i)` when `WellFormed i` holds and `none`
otherwise. Malformation includes loops, out-of-bounds endpoints, duplicates, and pairs
repeated in reverse orientation.

Source: existing `WellFormed` and `minimumFillInDec`. -/
def checked (i : MinimumFillInInstance) :=
  if WellFormed i then some (solve i) else none

/-- **Acceptance of the checked optimizer and the decoded decision threshold.** If the bit
string $x$ decodes to the instance $i$, then `minimumFillInDec` accepts $x$ if and only if
`checked i` is `some out` for an `out` whose score is at most the budget of $i$.

Source: `minimumFillInDec` applied to its actual decoded instance. -/
theorem checked_decision {bits i} (decoded : MetaMathlibExt.BitstringEncoding.bitDecode
    (α := MinimumFillInInstance) bits = some i) : minimumFillInDec bits ↔
    ∃ out, checked i = some out ∧ out.1 ≤ i.2.2 := by
  classical
  simp only [minimumFillInDec,decoded,decide_eq_true_eq,← budget_iff]
  by_cases h : WellFormed i <;> simp [checked,h]

end Cslib.Algorithms.Lean.MinimumFill
