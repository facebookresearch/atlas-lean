/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.PipeManiaDefs
public import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-!
# Projecting a circuit to a PIPE MANIA route

A state represents one visit, so a crossing has a separate state for each axis. Link the last
state back to the source. This single artificial step needs no geometric adjacency. Enumerate the
orbit from the source, omitting the artificial step, and project the visits to tiles.
-/

namespace MetaMathlibExt.Complexity.NPComplete.PipeMania

private theorem count_le_two {n : ℕ} (p : ℕ → ℕ × ℕ) (b : ℕ → Bool)
    (h : ∀ j < n, ∀ k < n, p j = p k → b j = b k → j = k) (x : ℕ × ℕ) :
    ((List.range n).map p).count x ≤ 2 := by
  let l := (List.range n).filter fun k => p k == x
  have hm (k : ℕ) : k ∈ l.toFinset ↔ k < n ∧ p k = x := by simp [l]
  have hinj : Set.InjOn b l.toFinset := by
    intro j hj k hk e
    obtain ⟨a, u⟩ := (hm j).mp hj
    obtain ⟨c, v⟩ := (hm k).mp hk
    exact h j a k c (u.trans v.symm) e
  have hn : l.Nodup := List.nodup_range.filter _
  have hc := (l.toFinset.image b).card_le_univ
  rw [Finset.card_image_of_injOn hinj, List.toFinset_card_of_nodup hn, Fintype.card_bool] at hc
  rw [List.count_eq_length_filter, List.filter_map, List.length_map]
  exact hc

/-- A cyclic ordering of the visits gives a solution if the jump to the source is the sole
omitted step, all other steps obey the local rules, and different visits to a common tile pass
straight along perpendicular axes. -/
public theorem feasible_of_cycle {α : Type} [Fintype α] (i : PipeManiaInstance)
    (f : α → α) (v : α → ℕ × ℕ) (a : α)
    (hf : Function.Bijective f)
    (hc : ∀ P : α → Prop, (∀ x, P (f x) ↔ P x) → ∀ x y, P x ↔ P y)
    (hn : Fintype.card α = target i + 1)
    (ha : v a = source i)
    (hfree : ∀ x, x ≠ a → IsFree i (v x) ∧ v x ≠ source i)
    (hout : Toward (source i) (outlet i) (v (f a)))
    (hadj : ∀ x, f x ≠ a → Adjacent (v x) (v (f x)))
    (hback : ∀ x, f x ≠ a → f (f x) ≠ a → v x ≠ v (f (f x)))
    (hcross : ∀ x y, x ≠ y → v (f x) = v (f y) →
      Straight (v x) (v (f x)) (v (f (f x))) ∧ ((v x).1 = (v (f x)).1 ↔
        (v y).1 ≠ (v (f y)).1)) : PipeManiaFeasible i := by
  let g : Equiv.Perm α := Equiv.ofBijective f hf
  have cyc : g.IsCycleOn (↑(Finset.univ : Finset α) : Set α) := by
    rw [Finset.coe_univ]
    refine ⟨Set.bijOn_univ.mpr g.bijective, ?_⟩
    intro x _ y _
    exact (hc (g.SameCycle x) (fun _ => Equiv.Perm.sameCycle_apply_right) x y).mp
      Equiv.Perm.SameCycle.rfl
  let u := fun k : ℕ => (g ^ k) a
  have hz : u 0 = a := rfl
  have step (k : ℕ) : u (k + 1) = f (u k) := by
    unfold u
    rw [pow_succ', Equiv.Perm.mul_apply]
    rfl
  have inj {j k : ℕ} (hj : j ≤ target i) (hk : k ≤ target i) (e : u j = u k) : j = k := by
    have hi := cyc.injOn_pow_apply (Finset.mem_univ a)
    rw [Finset.card_univ, hn] at hi
    exact hi (Nat.lt_succ_of_le hj) (Nat.lt_succ_of_le hk) e
  have ns {k : ℕ} (hk : k < target i) : f (u k) ≠ a := by
    rw [← step, ← hz]
    exact fun h => Nat.succ_ne_zero k (inj hk (Nat.zero_le _) h)
  let w := (List.range (target i)).map fun k => v (u (k + 1))
  have val (k : ℕ) (hk : k ≤ target i) : tile i w k = v (u k) := by
    cases k with
    | zero => exact ha.symm
    | succ k =>
      have hw : k < w.length := by simpa [w] using hk
      rw [tile, List.getD_cons_succ, List.getD_eq_getElem _ _ hw]
      simp [w]
  refine ⟨w, by simp [w], ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    rw [step]
    exact hfree _ (ns (List.mem_range.mp hk))
  · intro h
    rw [val _ h, step 0, hz]
    exact hout
  · intro k hk
    rw [val _ hk.le, val _ hk, step]
    exact hadj _ (ns hk)
  · intro k hk
    have h : k + 1 < target i := by omega
    have h' := ns h
    rw [step] at h'
    rw [val _ (by omega), val _ h, step (k + 1), step k]
    exact hback _ (ns (by omega)) h'
  · intro x _
    apply count_le_two (b := fun j => decide ((v (u j)).1 = (v (u (j + 1))).1))
    intro j hj k hk e b
    by_contra hne
    have h := hcross (u j) (u k) (fun h => hne (inj hj.le hk.le h))
      (by simpa only [step] using e)
    rw [Bool.eq_iff_iff, decide_eq_true_iff, decide_eq_true_iff] at b
    simp only [step] at b
    exact iff_not_self (b.symm.trans h.2)
  · intro k hk j hj hpos e
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    have hne : u j ≠ u k := fun he => by have := inj (by omega) (by omega) he; omega
    rw [val _ (by omega), val _ hk, step, step] at e
    obtain ⟨hstraight, hdir⟩ := hcross _ _ hne e
    simp only [Nat.succ_eq_add_one, Nat.add_sub_cancel]
    rw [val j (by omega), val (j + 1) (by omega), val (j + 1 + 1) (by omega),
      val k (by omega), val (k + 1) hk, step (j + 1), step j, step k]
    refine ⟨hstraight, hdir, fun h => ?_⟩
    rw [val _ h, step (k + 1), step k]
    exact (hcross _ _ hne.symm e.symm).1

end MetaMathlibExt.Complexity.NPComplete.PipeMania
