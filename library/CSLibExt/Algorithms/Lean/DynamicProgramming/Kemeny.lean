/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.Kemeny.Table
public import CSLibExt.Algorithms.Lean.DynamicProgramming.Kemeny.Ballots
public import CSLibExt.Complexity.NPComplete.KemenyScoreFourVotersDefs

/-!
# A Kemeny consensus ranking and its exact disagreement score

Convert complete ranking ballots to a directed matrix giving the price of putting each
candidate ahead of each other one. Return an attaining order and its minimum total Kendall
distance. Malformed ballots are rejected, even if a list-based inversion count could be
computed for them. The decision bridge uses the repository's existing raw instance API.
-/

public section
namespace Cslib.Algorithms.Lean.Kemeny
open Finset List.PairPenalty Online.ListUpdate
open MetaMathlibExt.Complexity.NPComplete.KemenyScore

/-- **Cache every directed penalty for original in-range candidates.** The fallback
outside the finite square preserves the total mathematical function; the subset solver
only visits subsets of `range m`.

Source: tabulation of the profile's pairwise disagreement counts here. -/
def cached (m : ℕ) (votes : List (List ℕ)) : ℕ → ℕ → ℕ :=
  let mat := Array.ofFn (fun x : Fin m => Array.ofFn (fun y : Fin m => penalty votes x y))
  fun x y => if x < m ∧ y < m then (mat[x]!.getD y 0) else penalty votes x y

/-- **The stored directed matrix is exactly the pairwise voter tally.** No term from
a repeated ballot is removed when precomputing entries.

Source: correctness of finite-array tabulation of `penalty`. -/
theorem cached_eq (m : ℕ) (votes : List (List ℕ)) : cached m votes = penalty votes := by
  funext x y; by_cases h : x < m ∧ y < m
  · obtain ⟨hx,hy⟩ := h; simp [cached,hx,hy,Array.getD,getElem!_pos]
  · simp [cached,h]

/-- **The checked exact solver.** `solve m votes` is `none` unless every ballot in `votes`
is a permutation of `List.range m` (the candidates `0, …, m − 1`). In that case it is
`some (readRow (table (cached m votes) (Finset.range m) m) (Finset.range m))`: the stored row
of the subset table for the full candidate set `Finset.range m`, a pair of a score and a
ranking.

Source: Wikipedia, *Kemeny method*, “Description” (Kendall tau objective),
https://en.wikipedia.org/wiki/Kemeny%E2%80%93Young_method; subset recurrence proved here. -/
@[expose] def solve (m : ℕ) (votes : List (List ℕ)) : Option (ℕ × List ℕ) :=
  if ∀ v ∈ votes, v.Perm (List.range m) then
    let U := range m; some (readRow (table (cached m votes) U m) U)
  else none

/-- **`Lists (Finset.range m) l` holds if and only if `l` is a permutation of `List.range m`.**

Source: nodup lists and `List.perm_ext_iff_of_nodup`. -/
theorem lists_iff {m : ℕ} {l : List ℕ} : Lists (range m) l ↔ l.Perm (List.range m) := by
  constructor
  · rintro ⟨nd,eq⟩; apply (List.perm_ext_iff_of_nodup nd List.nodup_range).mpr
    intro i; simpa only [List.mem_toFinset,List.mem_range,mem_range] using
      (show i ∈ l.toFinset ↔ i ∈ range m by rw [eq])
  · intro h; refine ⟨h.nodup_iff.mpr List.nodup_range,?_⟩; ext i
    simpa only [List.mem_toFinset,mem_range,List.mem_range] using (h.mem_iff (a := i))

/-- **Acceptance, attainment and optimality on the existing inversion-count objective.**
`solve m votes` is `some` exactly when every ballot is a permutation of `0, …, m − 1`
(`WellFormed (m, votes, 0)`). If `solve m votes = some (s, l)`, then `l` is a permutation of
`List.range m`, the sum over the ballots `v` of `inv v l` is `s`, and no permutation `q` of
`List.range m` has a smaller sum of `inv v q`.

Source: `KemenyScore.WellFormed`, `ListUpdate.inv`, and exactness of the last-candidate DP. -/
theorem solve_spec (m : ℕ) (votes : List (List ℕ)) :
    ((solve m votes).isSome ↔ WellFormed (m,votes,0)) ∧ ∀ s l, solve m votes = some (s,l) →
      l.Perm (List.range m) ∧ (votes.map (fun v => inv v l)).sum = s ∧
      ∀ q, q.Perm (List.range m) → s ≤ (votes.map (fun v => inv v q)).sum := by
  by_cases well : ∀ v ∈ votes, v.Perm (List.range m)
  · rw [solve,ite_eq_left well]; refine ⟨⟨fun _ => well,fun _ => rfl⟩,?_⟩; rintro s l ret
    let U := range m; have row := read_best (cached m votes) U m U Subset.rfl (by simp [U])
    rw [Option.some.inj ret] at row
    have perm := lists_iff.mp row.1
    have eq (q : List ℕ) (hq : q.Perm (List.range m)) : total (cached m votes) q =
        (votes.map (fun v => inv v q)).sum := by
      rw [cached_eq]; apply penalty_eq_score _ _ (hq.nodup_iff.mpr List.nodup_range)
      exact fun v mv => hq.trans (well v mv).symm
    exact ⟨perm,(eq _ perm).symm.trans row.2.1,
      fun q h => (row.2.2 _ (lists_iff.mpr h)).trans_eq (eq q h)⟩
  · simp [solve,well,WellFormed]

/-- **Executable budget acceptance matches `WellFormed ∧ KemenyScoreFeasible`.** The
feasibility predicate by itself intentionally does not validate the supplied ballots;
no equivalence for malformed elections is silently assumed.

Source: repository `CSLibExt/Complexity/NPComplete/KemenyScoreDefs.lean`. -/
theorem budget_iff (m : ℕ) (votes : List (List ℕ)) (b : ℕ) :
    (∃ s l, solve m votes = some (s,l) ∧ s ≤ b) ↔
      WellFormed (m,votes,b) ∧ KemenyScoreFeasible (m,votes,b) := by
  obtain ⟨present,spec⟩ := solve_spec m votes; constructor
  · rintro ⟨s,l,ret,le⟩; obtain ⟨perm,sc,_⟩ := spec s l ret
    exact ⟨present.mp (Option.isSome_iff_exists.mpr ⟨_,ret⟩),l,perm,sc.le.trans le⟩
  · rintro ⟨wf,l,perm,le⟩; obtain ⟨⟨s,q⟩,ret⟩ := Option.isSome_iff_exists.mp (present.mpr wf)
    exact ⟨_,_,ret,((spec _ _ ret).2.2 l perm).trans le⟩

end Cslib.Algorithms.Lean.Kemeny
