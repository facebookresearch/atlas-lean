/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.Breaks
public import CSLibExt.Complexity.NPComplete.PancakeFlippingDefs

/-!
# Short certificates for prefix reversals

Place the largest entry last with two reversals, then work on the remaining
prefix. This gives a certificate of length at most twice the number of entries
for every feasible permutation, even if the budget is much larger. Checking
the final list against its indices also certifies that the input was a
permutation, since the flips preserve multiplicities.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

private theorem short_sort (n : ℕ) (p : List ℕ) (hp : p.Perm (List.range' 1 n)) :
    ∃ rs : List ℕ, rs.length ≤ 2 * n ∧ (∀ r ∈ rs, 1 ≤ r ∧ r ≤ n) ∧
      rs.foldl (fun x r => flip r x) p = List.range' 1 n := by
  induction n generalizing p with
  | zero =>
    have h : p = [] := by simpa using hp
    exact ⟨[], by simp, by simp, h⟩
  | succ n ih =>
    rw [List.range'_1_concat, Nat.add_comm 1] at hp ⊢
    obtain ⟨u, v, rfl⟩ := List.mem_iff_append.mp (hp.mem_iff.mpr (by simp : n + 1 ∈ _))
    have hl : u.length + v.length = n := by
      have he := hp.length_eq
      simp at he
      omega
    let q := v.reverse ++ u
    have hq : q.length = n := by simp [q]; omega
    have step : flip (n + 1) (flip (u.length + 1) (u ++ (n + 1) :: v)) =
        q ++ [n + 1] := by
      have hu : u ++ (n + 1) :: v = (u ++ [n + 1]) ++ v := by simp
      have he : flip (u.length + 1) (u ++ (n + 1) :: v) = (n + 1) :: u.reverse ++ v := by
        rw [hu, show u.length + 1 = (u ++ [n + 1]).length by simp]
        rw [flip, List.take_left, List.drop_left]
        simp
      rw [he]
      have hw : ((n + 1) :: u.reverse ++ v).length ≤ n + 1 := by simp; omega
      rw [flip, List.take_of_length_le hw, List.drop_eq_nil_of_le hw]
      simp [q]
    have hperm : q.Perm (List.range' 1 n) := by
      apply (List.perm_append_right_iff [n + 1]).mp
      rw [← step]
      exact (run_perm _ [u.length + 1, n + 1]).trans hp
    obtain ⟨rs, hs, hr, he⟩ := ih q hperm
    refine ⟨(u.length + 1) :: (n + 1) :: rs, by simp; omega, ?_, ?_⟩
    · intro r h
      simp only [List.mem_cons] at h
      rcases h with rfl | rfl | h
      · omega
      · omega
      · have := hr r h
        omega
    · rw [List.foldl_cons, List.foldl_cons, step, run_append, he]
      exact fun r h => by rw [hq]; exact (hr r h).2

/-- Check the budget, legal lengths, and final order of the entries after replay. -/
def verify (t : PancakeFlippingInstance × List ℕ) : Bool :=
  !decide (t.1.2 < t.2.length) &&
  t.2.all (fun r => decide (0 < r) && !decide (t.1.1.length < r)) &&
  (t.2.foldl (fun x r => flip r x) t.1.1).zipIdx.all (fun z => decide (z.1 = z.2 + 1))

private theorem indices (p : List ℕ) :
    (p.zipIdx.all fun z => decide (z.1 = z.2 + 1)) = true ↔ p = List.range' 1 p.length := by
  rw [List.all_eq_true, List.forall_mem_iff_getElem]
  simp only [List.getElem_zipIdx, List.length_zipIdx, Nat.zero_add, decide_eq_true_eq]
  constructor
  · intro h
    apply List.ext_getElem (by simp)
    intro i hi _
    rw [h i hi, List.getElem_range']
    omega
  · intro h i hi
    have he := congrArg (fun l => (l : List ℕ)[i]?) h
    rw [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (by simpa using hi),
      List.getElem_range', Option.some.injEq] at he
    omega

/-- The verifier accepts exactly the sequences meeting the budget, using only
lengths in `1..n`, and sorting the given list. -/
theorem verify_iff (i : PancakeFlippingInstance) (rs : List ℕ) :
    verify (i, rs) = true ↔ rs.length ≤ i.2 ∧ (∀ r ∈ rs, 1 ≤ r ∧ r ≤ i.1.length) ∧
      rs.foldl (fun x r => flip r x) i.1 = List.range' 1 i.1.length := by
  simp only [verify, Bool.and_eq_true, indices, (run_perm i.1 rs).length_eq, and_assoc]
  simp [List.all_eq_true, Nat.succ_le_iff]

/-- Acceptance implies both well-formedness and feasibility, with no bound
on certificate length required in advance. -/
theorem verify_sound {i : PancakeFlippingInstance} {rs : List ℕ} (h : verify (i, rs)) :
    WellFormed i ∧ PancakeFlippingFeasible i := by
  have hs := (verify_iff i rs).mp h
  exact ⟨(run_perm i.1 rs).symm.trans (.of_eq hs.2.2), rs, hs⟩

/-- Every well-formed feasible instance has an accepted sequence of at most
twice the input list length. -/
theorem verify_short {i : PancakeFlippingInstance} (h : WellFormed i)
    (hf : PancakeFlippingFeasible i) :
    ∃ rs : List ℕ, rs.length ≤ 2 * i.1.length ∧ verify (i, rs) := by
  rcases le_total i.2 (2 * i.1.length) with hk | hk
  · obtain ⟨rs, hs⟩ := hf
    exact ⟨rs, hs.1.trans hk, (verify_iff _ _).mpr hs⟩
  · obtain ⟨rs, hs, hr⟩ := short_sort _ _ h
    exact ⟨rs, hs, (verify_iff _ _).mpr ⟨hs.trans hk, hr⟩⟩

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
