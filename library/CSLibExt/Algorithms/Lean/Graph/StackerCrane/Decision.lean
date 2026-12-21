/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.StackerCrane.Cut

/-!
# Independent replay and the existing bitstring decision problem

An optimal move list and an infeasibility cut can each be checked against the input
without rerunning the optimization. Raw routing ignores the numerical budget; the
bitstring decision checks decoding, well-formedness, coverage and affordability.
-/

public section
namespace Cslib.Algorithms.Lean.StackerCrane
open Finset MetaMathlibExt.Complexity.NPComplete.StackerCrane

/-- **Check a purported service tour independently of the dynamic program.** Return
its actual traversal bill, or `none` when a join or a required ID is missing.

Source: direct replay for the cyclic-index specification in `StackerCraneDefs`. -/
def replay (M : Catalog) (S : Finset (Id M)) (c : List (Id M)) : Option ℕ :=
  let s := (c.head?.map (src M)).getD 0
  if (s :: c.map (dst M) = c.map (src M) ++ [s]) ∧ (∀ j ∈ S, j ∈ c) then some (charge M c) else none

/-- **Replay accepts exactly the tours with the claimed bill.** Equality on move IDs
prevents an undirected parallel move from being credited as a required directed service.

Source: faithful verification of the existing move representation, proved here. -/
theorem replay_iff {M S c v} : replay M S c = some v ↔ Tour M S c ∧ charge M c = v := by
  have start : Walk M ((c.head?.map (src M)).getD 0) ((c.head?.map (src M)).getD 0) c ↔
      ∃ s, Walk M s s c := by
    constructor
    · intro h; exact ⟨_,h⟩
    · rintro ⟨s,h⟩; cases c with
      | nil => rfl
      | cons e l => obtain ⟨eq,_⟩ := List.cons.inj h; subst s; exact h
  unfold replay; dsimp only; split <;> rename_i test
  · have t : Tour M S c := ⟨start.mp test.1,test.2⟩; simp [t]
  · constructor
    · intro no; cases no
    · rintro ⟨⟨w,cover⟩,_⟩; exact (test ⟨start.mpr w,cover⟩).elim

-- The cut witness may come from any source: only its memberships and forward-closure property are
-- used, not the table that produced it.
/-- **A directed cut independently rules out every closed service tour.** If `a, b ∈ S` and
`Cut M a b U`, then no closed walk traverses every move of `S`.

Source: induction along a replay prefix proved here. -/
theorem cut_refutes {M : Catalog} {S : Finset (Id M)} {a b U} (ma : a ∈ S) (mb : b ∈ S)
    (h : Cut M a b U) : ¬∃ c, Tour M S c := by
  intro existsTour; obtain ⟨p,run⟩ := (tour_iff_connectors ..).mp existsTour a ma b mb
  have closed {s t : ℕ} (q : List (Id M)) (walk : Walk M s t q) (mem : s ∈ U) : t ∈ U := by
    induction q generalizing s with
    | nil => exact (List.cons.inj walk).1 ▸ mem
    | cons e l ih =>
      obtain ⟨eq,rest⟩ := List.cons.inj walk; exact ih rest (h.2.2 e (eq ▸ mem))
  exact h.2.1 (closed p run h.1)

private instance (i : StackerCraneInstance) : Decidable (WellFormed i) := by
  unfold WellFormed; infer_instance

/-- **Decide a decoded mixed-graph instance.** Check the repository's structural rules
(including a positive bound) separately from the raw walk optimum.

Source: `WellFormed` and `StackerCraneFeasible` of `StackerCraneDefs`. -/
def accepts (i : StackerCraneInstance) : Bool := decide (WellFormed i) &&
  (solve i).any (fun p => decide (p.1 ≤ i.2.2.2))

-- A low-cost walk on a malformed catalog does not make its encoded instance a yes-instance.
/-- **Exact agreement for raw input, including rejected malformed data.** `accepts i` holds exactly
when `WellFormed i` and `StackerCraneFeasible i`.

Source: the existing budget predicate and `threshold_iff` proved here. -/
theorem accepts_iff (i : StackerCraneInstance) :
    accepts i ↔ WellFormed i ∧ StackerCraneFeasible i := by
  rw [← threshold_iff]; cases h : solve i with
  | none => simp [accepts,h]
  | some p => obtain ⟨v,c⟩ := p; simp [accepts,h]

/-- **Executable decision on the original bitstring encoding.** Undecodable strings
are rejected; valid inputs are optimized on their original move IDs.

Source: canonical bitstring decoding from the pre-existing `stackerCraneDec`. -/
def decideBits (x : List Bool) : Bool :=
  (MetaMathlibExt.BitstringEncoding.bitDecode (α := StackerCraneInstance) x).any accepts

/-- **The executable decision procedure equals `stackerCraneDec` on every bitstring.**
This is semantic equality, not a polynomial-time or NP-completeness claim.

Source: decoding case split and the threshold theorem here. -/
theorem decideBits_eq : decideBits = stackerCraneDec := by
  funext x; unfold decideBits stackerCraneDec
  cases h : MetaMathlibExt.BitstringEncoding.bitDecode (α := StackerCraneInstance) x with
  | none => rfl
  | some i => simp only [Option.any_some]; apply Bool.eq_iff_iff.mpr; simp [accepts_iff]

end Cslib.Algorithms.Lean.StackerCrane
