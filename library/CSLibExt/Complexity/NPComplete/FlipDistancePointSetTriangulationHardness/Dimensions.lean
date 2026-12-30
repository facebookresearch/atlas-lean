/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.CliqueComplete
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

/-!
# The size of the point set and the three cost scales

Use all vertex pairs, so the dimensions do not depend on which edges are present. The
cost of an additional round trip through the shields dominates the core and bridge
allowance. When `k ≤ n`, a cost of `span n ^ 2` flips already exceeds the budget.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness

open Cslib.Complexity.Karp

/-- Number of potential edges, in the pair order of the source graph codec. -/
def pairsCount (n : ℕ) := (pairs n).length

/-- One lens index for each ordered slot of the pair encoding. -/
abbrev Slot (n : ℕ) := Fin (pairsCount n)

/-- The upper bound on the number of core vertices, including one exposed hub. -/
def coreBound (n : ℕ) := 2*n + 4*pairsCount n + 1

/-- Each of the two chains in a lens has this many intervals. -/
def span (n : ℕ) := 100 * coreBound n ^ 4

/-- Number of barriers shielding a hub. -/
def depth (n : ℕ) := 10 * coreBound n * span n

/-- The flip allowance for the source graph on `n` vertices and target cover size `k`. -/
def allowance (n k : ℕ) := 2 * depth n * k + 5 * coreBound n * span n

/-- The caps have `depth n + 2` points each. Each pair contributes two chains. -/
def count (n : ℕ) := n * (depth n + 2) + pairsCount n * (2 * (span n + 1))

variable {n k : ℕ}

/-- Each chain has at least one interval. -/
theorem span_pos (n : ℕ) : 0 < span n := by
  unfold span coreBound
  positivity

/-- Every hub has a positive number of shields. -/
theorem depth_pos (n : ℕ) : 0 < depth n := by
  have := span_pos n
  unfold depth coreBound
  positivity

/-- The target allowance is positive, including when `k = 0`. -/
theorem allowance_pos (n k : ℕ) : 0 < allowance n k := by
  have := span_pos n
  unfold allowance coreBound
  positivity

/-- A quadratic number of flips in one lens exceeds the budget when `k ≤ n`. -/
theorem lens_cost (hk : k ≤ n) : allowance n k < span n * span n := by
  have hp : 0 < coreBound n := Nat.succ_pos _
  have hv : k ≤ coreBound n := by unfold coreBound; omega
  have h₁ := Nat.mul_le_mul_left (coreBound n) hv
  have h₂ := Nat.mul_le_mul_left (coreBound n) hp
  have h₃ := Nat.pow_le_pow_right hp (by decide : 2 ≤ 4)
  rw [pow_two] at h₃
  have he : 20 * (coreBound n * k) + 5 * coreBound n < span n := by
    unfold span
    omega
  calc
    allowance n k = (20 * (coreBound n * k) + 5 * coreBound n) * span n := by
      unfold allowance depth
      ring
    _ < _ := Nat.mul_lt_mul_of_pos_right he (span_pos n)

/-- Paying for removing and restoring all barriers of `s` hubs within the budget
implies that there are at most `k` such hubs. -/
theorem hubs_le {s : ℕ} (h : 2 * depth n * s ≤ allowance n k) : s ≤ k := by
  by_contra! hs
  have h₀ := Nat.mul_le_mul_left (2 * depth n) hs
  rw [Nat.mul_succ] at h₀
  have hd := depth_pos n
  unfold allowance at h
  rw [show 2 * depth n = 4 * (5 * coreBound n * span n) by unfold depth; ring] at h₀ h
  unfold depth at hd
  have he : 0 < 5 * coreBound n * span n := by
    have := span_pos n
    unfold coreBound
    positivity
  omega

/-- The budget covers `k` round trips through the shields and two descending walks
and four chain traversals per pair. -/
theorem total_cost (n k : ℕ) : 2 * depth n * k + pairsCount n *
    (4 * span n + 2 * (coreBound n).choose 2) ≤ allowance n k := by
  have hp : 0 < coreBound n := Nat.succ_pos _
  have h₁ := Nat.pow_le_pow_right hp (by decide : 2 ≤ 4)
  have h₂ := Nat.mul_le_mul_left (coreBound n) (Nat.sub_le (coreBound n) 1)
  rw [pow_two] at h₁
  have he : 2 * (coreBound n).choose 2 ≤ span n := by
    rw [Nat.choose_two_right]
    unfold span
    omega
  apply Nat.add_le_add_left
  calc
    _ ≤ coreBound n * (5 * span n) := Nat.mul_le_mul (by unfold coreBound; omega) (by omega)
    _ = _ := by ring

namespace Slot

/-- The source encoding lists the smaller of the two endpoints first. -/
theorem valid (e : Slot n) : (pairs n)[e.val].1 < (pairs n)[e.val].2 ∧
    (pairs n)[e.val].2 < n := by
  exact mem_pairs.mp (List.getElem_mem (l := pairs n) e.isLt)

/-- The smaller endpoint of the pair indexed by `e`. -/
def lo (e : Slot n) : Fin n := ⟨(pairs n)[e.val].1, (valid e).1.trans (valid e).2⟩

/-- The larger endpoint of the pair indexed by `e`. -/
def hi (e : Slot n) : Fin n := ⟨(pairs n)[e.val].2, (valid e).2⟩

/-- The two endpoints of a pair have strictly increasing indices. -/
theorem lt (e : Slot n) : lo e < hi e := by
  exact (valid e).1

/-- Different slots cannot represent the same ordered pair, by `Karp.pairs_nodup`. -/
theorem unique {e f : Slot n} (h : lo e = lo f) (h' : hi e = hi f) : e = f := by
  apply List.nodup_iff_injective_get.mp (pairs_nodup n)
  exact Prod.ext (congrArg Fin.val h) (congrArg Fin.val h')

/-- Every pair in increasing order has a slot, by `Karp.mem_pairs`. -/
theorem exists_pair {a b : Fin n} (h : a < b) : ∃ e : Slot n, lo e = a ∧ hi e = b := by
  obtain ⟨e, he⟩ := List.mem_iff_get.mp (mem_pairs.mpr ⟨(h : a.val < b.val), b.isLt⟩)
  exact ⟨e, Fin.ext (congrArg Prod.fst he), Fin.ext (congrArg Prod.snd he)⟩

/-- By `Karp.adjBits_eq_getElem`, a bit of a full-length pair word specifies the edge
between the corresponding hubs. -/
theorem active {bs : List Bool} (h : bs.length = pairsCount n) (e : Slot n) :
    (toGraph n bs).Adj (lo e) (hi e) ↔ bs.getD e.val false = true := by
  change (lo e ≠ hi e ∧ adjBits n bs (lo e) (hi e) = true) ↔ _
  rw [and_iff_right (lt e).ne, adjBits_eq_getElem h (lt e) (hi e).isLt,
    List.getD_eq_getElem _ _ (by rw [h]; exact e.isLt)]
  simp only [lo, hi, Prod.mk.eta, (pairs_nodup n).idxOf_getElem]

end Slot

/-- For a full pair word and `k ≤ n`, the exact-size vertex-cover decision is positive
if and only if a set of at most `k` hubs meets each active pair. -/
theorem cover_iff {bs : List Bool} (h : bs.length = pairsCount n) (hk : k ≤ n) :
    vertexCoverDec (encodeKG k n bs) = true ↔ ∃ S : Finset (Fin n), S.card ≤ k ∧
      ∀ e : Slot n, bs.getD e.val false = true → e.lo ∈ S ∨ e.hi ∈ S := by
  rw [vertexCoverDec, kgDec_encodeKG_eq_true,
    and_iff_right (show bs.length = (pairs n).length from h)]
  constructor
  · rintro ⟨S, hs, hc⟩
    exact ⟨S, hs.le, fun e he => hc ((Slot.active h e).mpr he)⟩
  · rintro ⟨S, hs, hc⟩
    obtain ⟨T, ht, ht'⟩ := Finset.exists_superset_card_eq hs (by simpa using hk)
    refine ⟨T, ht', ?_⟩
    have ho (u v : Fin n) (hu : u < v) (he : (toGraph n bs).Adj u v) : u ∈ T ∨ v ∈ T := by
      obtain ⟨e,rfl,rfl⟩ := Slot.exists_pair hu
      exact (hc e ((Slot.active h e).mp he)).imp (fun h => ht h) (fun h => ht h)
    intro u v he
    rcases lt_or_gt_of_ne he.ne with huv | hvu
    · exact ho _ _ huv he
    · exact (ho _ _ hvu he.symm).symm

end MetaMathlibExt.Complexity.NPComplete.FlipDistancePointSetTriangulation.Hardness
