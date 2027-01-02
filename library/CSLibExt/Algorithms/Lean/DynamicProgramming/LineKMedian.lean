/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.LineKMedian.Partition
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.FinRange

/-!
# Exact weighted k-median on a line

The input gives sorted integral coordinates and a nonnegative demand at each original site.
Open at most the supplied number of sites; every client must be assigned to an opened site.
The returned plan gives the chosen site and the original clients it serves in each nonempty
block. Global optimality does not assume that a competing assignment has contiguous blocks.
-/

public section

namespace Cslib.Algorithms.Lean.LineKMedian

open Finset

variable {n : ℕ}

/-- **Open original facilities of a plan.** Read the distinct indices named as block
centers, not coordinates; sites with equal coordinates still have their original identities.

Source: Grønlund et al., [§4.2](https://arxiv.org/pdf/1701.07204v4#page=10), for line medians.
Here facilities are original site indices. -/
@[expose] def facilities (B : Plan n) := (B.map Prod.fst).toFinset

private def pairs (B : Plan n) := B.flatMap fun b => b.2.map fun i => (i,b.1)
private lemma keys (B : Plan n) : (pairs B).map Prod.fst = clients B := by
  induction B with
  | nil => rfl
  | cons b B ih => simp [pairs,clients,List.map_flatMap,List.map_map,Function.comp_def]

/-- **Assigned center of an original client.** Look up its block in the plan; for a
missing client use its own index. Every index occurs exactly once in a successful answer,
so the fallback is never used there.

Source: the contiguous clustering in Grønlund et al., [§§2.1, 4.2](https://arxiv.org/pdf/1701.07204v4#page=10),
with explicit client assignments here. -/
def assigned (B : Plan n) (i : Fin n) := ((pairs B).lookup i).getD i

/-- **Cost of an arbitrary client assignment.** Sum the weighted distances from every
original client to its assigned original facility, without any monotonicity restriction.

Source: Grønlund et al., [§4.2, p. 10](https://arxiv.org/pdf/1701.07204v4#page=10), for the
absolute-distance objective, with discrete sites and weighted clients here. -/
@[expose] def assignmentCost (p : Fin n → ℤ) (w : Fin n → ℕ) (a : Fin n → Fin n) :=
  ∑ i, price p w i (a i)

private lemma list_sum (f : Fin n → ℕ) : ((List.finRange n).map f).sum = ∑ i, f i := by
  rw [← List.sum_toFinset f (List.nodup_finRange _)]; simp

private lemma lookup_pair (ps : List (Fin n × Fin n)) (nd : (ps.map Prod.fst).Nodup)
    {i j} (m : (i, j) ∈ ps) : ps.lookup i = some j := by
  induction ps with
  | nil => simp at m
  | cons e ps ih =>
    obtain ⟨x,y⟩ := e; rcases List.mem_cons.mp m with same | old
    · cases same; simp
    · have h := List.nodup_cons.mp nd
      have mi : i ∈ ps.map Prod.fst := List.mem_map.mpr ⟨(i,j),old,rfl⟩
      have ne : i ≠ x := fun eq => h.1 (eq ▸ mi)
      simpa [List.lookup,beq_eq_false_iff_ne.mpr ne] using ih h.2 old

private theorem read_plan (p : Fin n → ℤ) (w : Fin n → ℕ) {B : Plan n} {k}
    (part : Partition k (List.finRange n) B) :
    (facilities B).card ≤ k ∧ (∀ i, assigned B i ∈ facilities B) ∧
      assignmentCost p w (assigned B) = planCost p w B := by
  have all : (pairs B).map Prod.fst = List.finRange n := (keys B).trans part.1
  have unique : ((pairs B).map Prod.fst).Nodup := all ▸ List.nodup_finRange n
  have byBlock {b} (mb : b ∈ B) {i} (mi : i ∈ b.2) : assigned B i = b.1 := by
    have m : (i,b.1) ∈ pairs B := List.mem_flatMap.mpr ⟨b,mb,List.mem_map.mpr ⟨i,mi,rfl⟩⟩
    simp [assigned,lookup_pair _ unique m]
  constructor
  · exact (List.toFinset_card_le _).trans (by simpa using part.2.1)
  constructor
  · intro i; have m : i ∈ clients B := part.1 ▸ List.mem_finRange i
    obtain ⟨b,mb,mi⟩ := List.mem_flatMap.mp m; rw [byBlock mb mi]
    exact List.mem_toFinset.mpr (List.mem_map_of_mem (f := Prod.fst) mb)
  · rw [assignmentCost,← list_sum,← part.1]
    exact (planCost_eq p w B (assigned B) (fun _ m _ h => byBlock m h)).symm

private theorem ordered : (List.finRange n).Pairwise (· ≤ ·) := by
  rw [List.pairwise_iff_getElem]; intro i j hi hj le
  simpa using le.le

/-- **Minimum weighted k-median plan on the line.** For sorted coordinates, return the
minimum and the consecutive blocks paired with their chosen original facilities, opening
at most $k$. Reject unsorted input rather than optimizing in an invalid order. An empty
input needs no facility; a nonempty one cannot be served with budget zero.

Source: Grønlund et al., [§§2.1, 4.2](https://arxiv.org/pdf/1701.07204v4#page=10), for the
ordered prefix algorithm. Original demand weights, site witnesses and budget cases are
proved here. -/
def solve (p : Fin n → ℤ) (w : Fin n → ℕ) (k : ℕ) : Option (ℕ × Plan n) :=
  if (List.finRange n).Pairwise (fun i j => p i ≤ p j) then
    partition p w (List.finRange n) (min k n) else none

/-- **Optimum over all assignments to at most the allowed number of original sites.**
On sorted input, every returned plan covers the original indices in order, picks each
center from its block and realizes its reported cost. Any competing choice of facilities
and any assignment to them guarantee an answer no more expensive, even if assignments cross.

Source: Grønlund et al., [§2.1, (2), and §4.2](https://arxiv.org/pdf/1701.07204v4#page=4).
The discrete weighted witness and unrestricted comparison are proved here. -/
theorem solve_spec (p : Fin n → ℤ) (w : Fin n → ℕ) (sorted : Monotone p) (k) :
    (∀ z, solve p w k = some z → Partition k (List.finRange n) z.2 ∧
      (∀ b ∈ z.2, b.1 ∈ b.2 ∧ blockMedian w b.2 = some b.1) ∧ (facilities z.2).card ≤ k ∧
      (∀ i, assigned z.2 i ∈ facilities z.2) ∧ assignmentCost p w (assigned z.2) = z.1) ∧
    ∀ (S : Finset (Fin n)) (a : Fin n → Fin n), S.card ≤ k → (∀ i, a i ∈ S) →
      ∃ z, solve p w k = some z ∧ z.1 ≤ assignmentCost p w a := by
  have ord : (List.finRange n).Pairwise (fun i j => p i ≤ p j) := ordered.imp (fun h => sorted h)
  simp only [solve,ite_eq_left ord]
  obtain ⟨sound,best⟩ := partition_spec p w _ ord (min k n); constructor
  · intro z eq; obtain ⟨part,inside,cost⟩ := sound z eq
    obtain ⟨size,mem,actual⟩ := read_plan p w part
    exact ⟨⟨part.1,part.2.1.trans (min_le_left ..),part.2.2⟩,inside,size.trans (min_le_left ..),
      mem,actual.trans cost.symm⟩
  · intro S a size mem; rcases S.eq_empty_or_nonempty with empty | non
    · have h : n = 0 := by by_contra nz; have m := mem (⟨0,by omega⟩ : Fin n); simp [empty] at m
      have xs : List.finRange n = [] := by subst n; rfl
      obtain ⟨z,eq,le⟩ := best [] ⟨by simp [xs,clients],Nat.zero_le _,by simp⟩
      exact ⟨z,eq,le.trans (Nat.zero_le _)⟩
    · obtain ⟨B,cov,len,full,le⟩ := contiguous p w sorted _ ordered S non a (fun i _ => mem i)
      have cap : S.card ≤ n := by simpa using card_le_univ S
      obtain ⟨z,eq,better⟩ := best B ⟨cov,len.trans (le_min size cap),fun b m => (full b m).1⟩
      exact ⟨z,eq,better.trans (le.trans_eq (list_sum _))⟩

/-- **The reported cost is globally least.** It is attained by the returned facilities
and assignment and is no greater than the cost of any assignment to at most $k$ original
sites, whether contiguous or not.

Source: Grønlund et al., [§4.2](https://arxiv.org/pdf/1701.07204v4#page=10), for the minimum
line-distance objective. This statement uses weighted costs on original discrete sites. -/
theorem isLeast_cost {p : Fin n → ℤ} {w k z} (sorted : Monotone p) (ok : solve p w k = some z) :
    IsLeast {t | ∃ (S : Finset (Fin n)) (a : Fin n → Fin n), S.card ≤ k ∧
      (∀ i, a i ∈ S) ∧ assignmentCost p w a = t} z.1 := by
  obtain ⟨sound,best⟩ := solve_spec p w sorted k
  obtain ⟨_,_,size,mem,cost⟩ := sound z ok
  refine ⟨⟨_,_,size,mem,cost⟩,?_⟩; rintro _ ⟨S,a,h,m,rfl⟩
  obtain ⟨y,found,le⟩ := best S a h m; rw [ok] at found; exact Option.some.inj found ▸ le

/-- **Only a nonempty input with no available center budget is infeasible when sorted.**
A positive budget is an upper bound, so coincident clients need not each open a site.
A zero-demand client still needs an open site; if another one is open it may be assigned there
at zero cost.

Source: boundary conventions for the at-most version of Grønlund et al.,
[§4.2](https://arxiv.org/pdf/1701.07204v4#page=10), are proved here. -/
theorem solve_eq_none_iff (p : Fin n → ℤ) (w : Fin n → ℕ) (sorted : Monotone p) (k) :
    solve p w k = none ↔ n ≠ 0 ∧ k = 0 := by
  obtain ⟨sound,best⟩ := solve_spec p w sorted k; constructor
  · intro fail; constructor
    · rintro rfl; obtain ⟨_,yes,_⟩ := best ∅ (fun i => i) (by simp) (fun i => i.elim0)
      rw [fail] at yes; contradiction
    · by_contra! pos; by_cases nz : n = 0
      · subst n; obtain ⟨_,yes,_⟩ := best ∅ id (by simp) (fun i => i.elim0)
        rw [fail] at yes; contradiction
      · let x : Fin n := ⟨0,by omega⟩
        obtain ⟨_,yes,_⟩ := best {x} (fun _ => x) (by rw [card_singleton]; omega) (by simp)
        rw [fail] at yes; contradiction
  · rintro ⟨nz,rfl⟩; cases eq : solve p w 0 with
    | none => rfl
    | some z =>
      obtain ⟨_,_,size,mem,_⟩ := sound _ eq
      have empty := card_eq_zero.mp (by omega : (facilities z.2).card = 0)
      have m := mem (⟨0,by omega⟩ : Fin n); simp [empty] at m

end Cslib.Algorithms.Lean.LineKMedian
