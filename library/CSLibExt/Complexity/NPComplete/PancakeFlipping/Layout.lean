/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PancakeFlipping.Run

/-!
# The initial permutation and its exact budget

For a packed layout with distinct labels covering every occurrence,
changing every literal to positive moves each key to the positive arm
of its column without changing the multiset of entries. The all-positive
rows have a satisfying assignment, hence their word can be sorted.
This proves that the original word is a permutation even for
unsatisfiable rows.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PancakeFlipping

private theorem sorted_perm {p : List ℕ} {k : ℕ} {rs : List ℕ}
    (h : Sorts (p ++ [k]) rs) : p.Perm (List.range' 1 p.length) ∧ k = p.length + 1 := by
  have hs : ∀ r ∈ rs, r ≤ p.length := by
    intro r hr
    simpa [Nat.lt_succ_iff] using (h.1 r hr).2
  have he := h.2
  rw [run_append _ _ _ hs, List.length_append, List.length_singleton, List.range'_1_concat] at he
  have hp := run_perm p rs
  obtain ⟨hl, hr⟩ := List.append_inj he (by simp [hp.length_eq])
  exact ⟨hp.symm.trans (.of_eq hl), by simpa [Nat.add_comm] using hr⟩

private def positive (r : Row) : Row :=
  ⟨r.base, (r.a.1, true), (r.b.1, true), (r.c.1, true)⟩

private theorem keys_count (c : Column) (rs : List Row) (n : ℕ) :
    (Rows.keys rs (c.request false)).count n + (Rows.keys rs (c.request true)).count n =
    (Rows.keys (rs.map positive) (c.request false)).count n +
      (Rows.keys (rs.map positive) (c.request true)).count n := by
  have one (l : ℕ × Bool) (b : ℕ) :
      (Routes.send b l (c.request false)).count n + (Routes.send b l (c.request true)).count n =
      (Routes.send b (l.1, true) (c.request false)).count n +
        (Routes.send b (l.1, true) (c.request true)).count n := by
    rcases l with ⟨i, _ | _⟩ <;> simp [Routes.send, Column.request, Nat.add_comm]
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have h₁ := one r.a (r.base + 114)
    have h₂ := one r.b (r.base + 126)
    have h₃ := one r.c (r.base + 138)
    simp only [Rows.keys, List.map_cons, List.flatMap_cons, List.count_append,
      Row.keys, positive] at ih ⊢
    omega

private theorem fresh_perm (rs : List Row) (cs : List Column) :
    (Columns.fresh rs cs).Perm (Columns.fresh (rs.map positive) cs) := by
  induction cs with
  | nil => exact List.Perm.refl _
  | cons c cs ih =>
    apply List.Perm.append _ ih
    apply List.perm_iff_count.mpr
    intro n
    have he := keys_count c rs n
    simp only [Column.gate, Switch.fresh, Switch.left, Switch.right, Switch.guards, wrap,
      List.count_append, List.count_cons]
    omega

private theorem program_perm_positive (rs : List Row) (cs : List Column) :
    (program cs rs).Perm (program cs (rs.map positive)) := by
  have hs : Rows.starts (rs.map positive) = Rows.starts rs := by
    unfold Rows.starts
    rw [List.flatMap_map]
    rfl
  have hd : Rows.stops (rs.map positive) = Rows.stops rs := by
    unfold Rows.stops
    rw [List.flatMap_map]
    rfl
  have hr : Rows.ready (rs.map positive) (fun _ => false) = Rows.ready rs (fun _ => false) := by
    unfold Rows.ready
    rw [List.flatMap_map]
    rfl
  unfold program
  rw [hs, hd, hr]
  exact ((fresh_perm rs cs).append_left _).append_right _


/-- The columns and rows cover exactly the first `n` positions in sorted order. -/
def Packed (cs : List Column) (rs : List Row) (n : ℕ) : Prop :=
  Columns.sorted cs ++ Rows.sorted rs = List.range' 1 n

private theorem with_sentinel {cs : List Column} {rs : List Row} {n : ℕ}
    (hd : (Columns.labels cs).Nodup) (hc : Columns.Covers cs rs) (hp : Packed cs rs n)
    (a : ℕ → Bool) (ha : Rows.Satisfied rs (truth a)) :
    Wins (program cs rs ++ [n + 1]) := by
  apply run_assignment hd hc a ha
  rw [show Columns.sorted cs ++ Rows.sorted rs = List.range' 1 n from hp, Nat.add_comm n,
    ← List.range'_1_concat]
  exact ⟨[], Nat.zero_le _, by simp [Sorts]⟩

/-- With distinct column labels covering every occurrence, a packed layout
produces a permutation of `1,…,n`, even without a satisfying assignment. -/
theorem program_perm {cs : List Column} {rs : List Row} {n : ℕ}
    (hd : (Columns.labels cs).Nodup) (hc : Columns.Covers cs rs) (hp : Packed cs rs n) :
    (program cs rs).Perm (List.range' 1 n) := by
  have hc' : Columns.Covers cs (rs.map positive) := by
    intro r hr a
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    rcases a with _ | (_ | _)
    · exact hc t ht none
    · exact hc t ht (some false)
    · exact hc t ht (some true)
  have hp' : Packed cs (rs.map positive) n := by
    unfold Packed Rows.sorted
    rw [List.flatMap_map]
    exact hp
  have ha : Rows.Satisfied (rs.map positive) (truth (fun _ => true)) := by
    intro r hr
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hr
    exact ⟨none, rfl⟩
  obtain ⟨_, _, h⟩ := with_sentinel hd hc' hp' _ ha
  obtain ⟨hq, hk⟩ := sorted_perm h
  rw [← Nat.succ.inj hk] at hq
  exact (program_perm_positive rs cs).trans hq

/-- At the exact breakpoint budget on a packed layout with distinct labels
covering the occurrences, feasibility is equivalent to a satisfying assignment. -/
theorem program_feasible {cs : List Column} {rs : List Row} {n : ℕ}
    (hd : (Columns.labels cs).Nodup) (hc : Columns.Covers cs rs) (hp : Packed cs rs n) :
    PancakeFlippingFeasible (program cs rs, budget (program cs rs)) ↔
      ∃ a, Rows.Satisfied rs (truth a) := by
  rw [feasible_budget, (program_perm hd hc hp).length_eq, List.length_range']
  exact ⟨read_assignment hd hc, fun ⟨a, ha⟩ => with_sentinel hd hc hp a ha⟩

end MetaMathlibExt.Complexity.NPComplete.PancakeFlipping
