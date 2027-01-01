/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Chronology
import Mathlib.Tactic.Ring

/-!
# Walks and arrival times for clustered tree vertices
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads

open Finset SimpleGraph

/-- A short name for the instances of minimum latency on weighted trees. -/
abbrev Instance := MinimumLatencyWeightedTreesInstance

variable {n m : ℕ} {v t g : Token n m → ℕ} {w : Fin n → ℕ} {P C : ℕ} {I : Instance}

open Classical in
/-- The scaled travel cost from `x` to `y`: both legs, and both anchors when the owners differ. It
is the tree distance `dist` when `x ≠ y`, but it need not be zero when `x = y`. -/
noncomputable def between (P C : ℕ) (w : Fin n → ℕ) (v : Token n m → ℕ) (x y : Token n m) :=
  C * (P * (leg v x + leg v y) + if owner x = owner y then 0 else anchor w x + anchor w y)

/-- A division of the vertices of `I` into a root and one block per job, with distance bounds. -/
structure Layout (I : Instance) (P C : ℕ) (w : Fin n → ℕ) (v : Token n m → ℕ) where
  /-- The root vertex. -/
  root : Fin I.1
  /-- The root is the one named by the instance. -/
  root_val : root.val = I.2.2.1
  /-- The main vertex of a job. -/
  center : Token n m → Fin I.1
  /-- The vertices that belong to a job. -/
  block : Token n m → Finset (Fin I.1)
  /-- The main vertex of a job lies in its block. -/
  center_mem : ∀ x, center x ∈ block x
  /-- The block of a job has as many vertices as the job has mass. -/
  size : ∀ x, #(block x) = v x
  /-- The root and the blocks together contain every vertex exactly once. -/
  census : ∀ F : Fin I.1 → ℕ, (∑ u, F u) = F root + ∑ x, ∑ u ∈ block x, F u
  /-- Every vertex of a block is within distance one of the main vertex. -/
  small : ∀ x, ∀ z ∈ block x, ∃ p : (Graph I).Walk (center x) z, walkLength I p ≤ 1
  /-- Some walk from the root to the main vertex of a job has at most the expected length. -/
  leave : ∀ x, ∃ p : (Graph I).Walk root (center x), walkLength I p ≤ fromRoot P C w v x
  /-- Some walk between two main vertices has at most the expected length. -/
  move : ∀ x y, ∃ p : (Graph I).Walk (center x) (center y), walkLength I p ≤ between P C w v x y
  /-- Every walk from the root to a block has at least the expected length. -/
  lower : ∀ x, ∀ z ∈ block x, ∀ p : (Graph I).Walk root z, fromRoot P C w v x ≤ walkLength I p
  /-- Every walk between two different blocks has at least the expected length. -/
  cross : ∀ x y, x ≠ y → ∀ u ∈ block x, ∀ z ∈ block y, ∀ p : (Graph I).Walk u z,
    between P C w v x y ≤ walkLength I p

variable {a b c u z : Fin I.1}

/-- The length of a concatenation of walks is the sum of their lengths. -/
theorem join_len (p : (Graph I).Walk a b) (q : (Graph I).Walk b c) :
    walkLength I (p.append q) = walkLength I p + walkLength I q := by simp [walkLength]

/-- Reversing a walk preserves its length. -/
theorem rev_len (p : (Graph I).Walk a b) : walkLength I p.reverse = walkLength I p := by
  simp [walkLength]

private theorem either_way (p : (Graph I).Walk a b) (hu : u ∈ p.support) (hz : z ∈ p.support) :
    (∃ q : (Graph I).Walk u z, walkLength I (p.takeUntil u hu) + walkLength I q =
      walkLength I (p.takeUntil z hz)) ∨
    (∃ q : (Graph I).Walk z u, walkLength I (p.takeUntil z hz) + walkLength I q =
      walkLength I (p.takeUntil u hu)) := by
  induction p with
  | @nil a =>
    simp only [Walk.support_nil, List.mem_singleton] at hu hz
    subst u z
    exact .inl ⟨.nil, rfl⟩
  | @cons a b c e p ih =>
    by_cases ha : a = u
    · subst u
      left
      exact ⟨(p.cons e).takeUntil z hz, by simp [walkLength]⟩
    by_cases hb : a = z
    · subst z
      right
      exact ⟨(p.cons e).takeUntil u hu, by simp [walkLength]⟩
    have hu' := (List.mem_cons.mp hu).resolve_left (Ne.symm ha)
    have hz' := (List.mem_cons.mp hz).resolve_left (Ne.symm hb)
    rw [Walk.takeUntil_cons hu' ha, Walk.takeUntil_cons hz' hb]
    rcases ih hu' hz' with ⟨q,h⟩ | ⟨q,h⟩
    · left; exact ⟨q, by simp only [walkLength, Walk.edges_cons, List.map_cons, List.sum_cons,
        add_assoc] at h ⊢; rw [h]⟩
    · right; exact ⟨q, by simp only [walkLength, Walk.edges_cons, List.map_cons, List.sum_cons,
        add_assoc] at h ⊢; rw [h]⟩

private theorem positive_between (hp : 0 < P) (hc : 0 < C) (hw : ∀ i, 0 < w i)
    (hv : ∀ x, 0 < v x) {x y : Token n m} (h : x ≠ y) : 0 < between P C w v x y := by
  classical
  have z (x : Token n m) (hx : leg v x = 0) : owner x = x ∧ 0 < anchor w x := by
    have hr : ratio x = 0 := (Nat.mul_eq_zero.mp hx).resolve_right (hv x).ne'
    rcases x with ⟨i,k⟩ | ⟨d,c⟩ | ⟨⟩
    · simp only [ratio, mul_eq_zero, OfNat.ofNat_ne_zero, Fin.val_eq_zero_iff, false_or] at hr
      exact ⟨by simp [owner, point, hr], hw i⟩
    · simp only [ratio] at hr; split at hr <;> omega
    · simp [ratio] at hr
  apply Nat.mul_pos hc
  by_cases hz : leg v x = 0 ∧ leg v y = 0
  · obtain ⟨e,hx⟩ := z x hz.1
    obtain ⟨e',-⟩ := z y hz.2
    rw [e,e',ite_eq_right h]
    omega
  · exact Nat.add_pos_left (Nat.mul_pos hp (by omega)) _

/-- For positive data, a feasible instance gives an order with weighted due times in the bound. -/
theorem schedule_from_walk (L : Layout I P C w v) (hp : 0 < P) (hc : 0 < C)
    (hw : ∀ i, 0 < w i) (hv : ∀ x, 0 < v x) (h : MinimumLatencyWeightedTreesFeasible I) :
    ∃ g t : Token n m → ℕ, Exclusive g ∧ Function.Injective t ∧ Refines t g ∧
      (∑ y, v y * due P C w v t g y) ≤ I.2.2.2 := by
  classical
  obtain ⟨r,hr,z,p,hp',hcost⟩ := h
  obtain rfl : r = L.root := Fin.ext (hr.trans L.root_val.symm)
  let F := fun u => walkLength I (p.takeUntil u (hp' u))
  choose u hu hmin using fun x => exists_min_image (L.block x) F ⟨_,L.center_mem x⟩
  let T (x : Token n m) := F (u x)
  have gap (x y) (hxy : x ≠ y) (hle : T x ≤ T y) : T x + between P C w v x y ≤ T y := by
    rcases either_way p (hp' (u x)) (hp' (u y)) with ⟨q,hq⟩ | ⟨q,hq⟩
    · exact (Nat.add_le_add_left (L.cross x y hxy _ (hu x) _ (hu y) q) _).trans_eq hq
    · have hq' := L.cross y x hxy.symm _ (hu y) _ (hu x) q
      have hpos := positive_between hp hc hw hv hxy.symm
      change T y + walkLength I q = T x at hq
      omega
  have ht : Function.Injective T := by
    intro x y e
    by_contra hne
    have := gap _ _ hne e.le
    have := positive_between hp hc hw hv hne
    omega
  obtain ⟨g, he, hr, ha⟩ := make_groups ht
  have hd (y) : due P C w v T g y ≤ T y := by
    induction y using WellFounded.induction (measure T).wf with
    | h y ih =>
      rcases first_or_prev T y with h | ⟨x,hx⟩
      · rw [due_first hr h]
        exact L.lower _ _ (hu _) _
      · rw [due_next ht he hr hx]
        have eq : g x = g y ↔ owner x = owner y := ⟨owner_eq he, ha x y hx⟩
        have htrav : travel P C w v g x y = between P C w v x y := by
          simp only [travel, between, eq]
        rw [htrav]
        exact (Nat.add_le_add_right (ih x hx.1) _).trans (gap x y (ht.ne_iff.mp hx.1.ne) hx.1.le)
  refine ⟨g,T,he,ht,hr,le_trans ?_ hcost⟩
  change _ ≤ ∑ x, F x
  rw [L.census]
  apply le_trans _ (Nat.le_add_left _ _)
  refine sum_le_sum fun y _ => ?_
  have hb := sum_le_sum (s := L.block y) fun a ha => (hd y).trans (hmin y a ha)
  simpa only [sum_const, L.size, smul_eq_mul] using hb

private theorem prefix_cost (p : (Graph I).Walk a b) (h : u ∈ p.support) :
    walkLength I (p.takeUntil u h) ≤ walkLength I p := by
  induction p with
  | nil => simp only [Walk.support_nil, List.mem_singleton] at h; subst u; simp [walkLength]
  | @cons x y z e p ih =>
    by_cases hx : x = u
    · subst u; simp [walkLength]
    have hm := (List.mem_cons.mp h).resolve_left (Ne.symm hx)
    rw [Walk.takeUntil_cons hm hx]
    simpa only [walkLength, Walk.edges_cons, List.map_cons, List.sum_cons, Nat.add_le_add_iff_left]
      using ih hm

private theorem prefix_kept (p : (Graph I).Walk a b) (q : (Graph I).Walk b c) (h : u ∈ p.support) :
    (p.append q).takeUntil u ((Walk.mem_support_append_iff p q).mpr (.inl h)) =
      p.takeUntil u h := by
  induction p with
  | nil => simp only [Walk.support_nil,List.mem_singleton] at h; subst u; simp
  | @cons x y z e p ih =>
    by_cases hx : x = u
    · subst u; simp
    have hm := (List.mem_cons.mp h).resolve_left (Ne.symm hx)
    have hm' := (Walk.mem_support_append_iff p q).mpr (.inl hm)
    change ((p.append q).cons e).takeUntil u (List.mem_cons_of_mem _ hm') = _
    rw [Walk.takeUntil_cons hm' hx, Walk.takeUntil_cons hm hx, ih q hm]

private theorem visit_block (S : Finset (Fin I.1)) (a : Fin I.1)
    (h : ∀ z ∈ S, ∃ p : (Graph I).Walk a z, walkLength I p ≤ 1) :
    ∃ p : (Graph I).Walk a a, walkLength I p ≤ 2 * #S ∧ ∀ z ∈ S, z ∈ p.support := by
  induction S using Finset.induction_on with
  | empty => exact ⟨.nil, by simp [walkLength], by simp⟩
  | @insert z s hz ih =>
    obtain ⟨p,hp,hm⟩ := ih fun x hx => h _ (mem_insert_of_mem hx)
    obtain ⟨q,hq⟩ := h z (mem_insert_self _ _)
    refine ⟨p.append (q.append q.reverse), ?_, ?_⟩
    · rw [join_len, join_len, rev_len, card_insert_of_notMem hz]; omega
    · intro x hx
      rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff]
      rcases mem_insert.mp hx with rfl | hx
      · exact .inr (.inl q.end_mem_support)
      · exact .inl (hm _ hx)

private theorem covers (L : Layout I P C w v) (z : Fin I.1) :
    z = L.root ∨ ∃ x, z ∈ L.block x := by
  classical
  by_contra! h
  have hc := L.census (fun u => if z = u then 1 else 0)
  simp [h.1, h.2] at hc

private theorem visits_all (L : Layout I P C w v) (he : Exclusive g) (ht : Function.Injective t)
    (hr : Refines t g) (y : Token n m) :
    ∃ p : (Graph I).Walk L.root (L.center y),
      walkLength I p ≤ due P C w v t g y + 2 * ((∑ x, if t x < t y then v x else 0) + v y) ∧
      ∀ x, t x ≤ t y → ∀ a ∈ L.block x, ∃ h : a ∈ p.support,
        walkLength I (p.takeUntil a h) ≤ due P C w v t g x + 2 * ∑ z, v z := by
  classical
  induction y using WellFounded.induction (measure t).wf with
  | h y ih =>
    have hin : ∃ p : (Graph I).Walk L.root (L.center y),
        walkLength I p ≤ due P C w v t g y + 2 * (∑ x, if t x < t y then v x else 0) ∧
        ∀ x, t x < t y → ∀ a ∈ L.block x, ∃ h : a ∈ p.support,
          walkLength I (p.takeUntil a h) ≤ due P C w v t g x + 2 * ∑ z, v z := by
      rcases first_or_prev t y with h | ⟨x,h⟩
      · obtain ⟨q,hq⟩ := L.leave y
        rw [due_first hr h]
        exact ⟨q, hq.trans (Nat.le_add_right _ _), fun z hz => ((h z).not_gt hz).elim⟩
      · obtain ⟨p, hp, H⟩ := ih x h.1
        obtain ⟨q,hq⟩ := L.move x y
        have hq' : walkLength I q ≤ travel P C w v g x y := by
          refine hq.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left ?_ _))
          by_cases e : g x = g y
          · rw [ite_eq_left e, ite_eq_left (owner_eq he e)]
          · rw [ite_eq_right e]; split <;> omega
        refine ⟨p.append q, ?_, fun z hz a ha => ?_⟩
        · rw [join_len, due_next ht he hr h, prev_sum ht h]
          omega
        · obtain ⟨hm,hb⟩ := H z (h.2 z hz) a ha
          exact ⟨_, by rw [prefix_kept p q hm]; exact hb⟩
    obtain ⟨p,hp,H⟩ := hin
    obtain ⟨q,hq,hm⟩ := visit_block (L.block y) _ (L.small y)
    rw [L.size] at hq
    have hlen : walkLength I (p.append q) ≤
        due P C w v t g y + 2 * ((∑ x, if t x < t y then v x else 0) + v y) := by
      rw [join_len]; omega
    refine ⟨p.append q,hlen,fun z hz a ha => ?_⟩
    rcases hz.eq_or_lt with hz | hz
    · obtain rfl := ht hz
      have hsum : (∑ x, if t x < t z then v x else 0) + v z ≤ ∑ x, v x := by
        have e : (∑ x, if z = x then v z else 0) = v z := by simp
        conv => lhs; arg 2; rw [← e]
        rw [← sum_add_distrib]
        exact sum_le_sum fun x _ => by
          by_cases h : z = x <;> simp [h]
          split <;> omega
      have hmem := (Walk.mem_support_append_iff p q).mpr (.inr (hm a ha))
      exact ⟨hmem, (prefix_cost _ hmem).trans (hlen.trans (by omega))⟩
    · obtain ⟨h',hb⟩ := H z hz a ha
      refine ⟨(Walk.mem_support_append_iff p q).mpr (.inl h'), ?_⟩
      rwa [prefix_kept]

/-- An order whose due times, with slack, fit the latency bound makes the instance feasible. -/
theorem walk_from_schedule (L : Layout I P C w v) (he : Exclusive g) (ht : Function.Injective t)
    (hr : Refines t g) (hc : (∑ y, v y * (due P C w v t g y + 2 * ∑ z, v z)) ≤ I.2.2.2) :
    MinimumLatencyWeightedTreesFeasible I := by
  classical
  obtain ⟨y, -, hmax⟩ := exists_max_image univ t ⟨lastJob, mem_univ _⟩
  obtain ⟨p, -, hh⟩ := visits_all L he ht hr y
  have hm (a) : a ∈ p.support := by
    rcases covers L a with rfl | ⟨x,hx⟩
    · exact p.start_mem_support
    · exact (hh x (hmax x (mem_univ _)) a hx).choose
  refine ⟨L.root,L.root_val,_,p,hm,le_trans ?_ hc⟩
  rw [L.census]
  have h0 : walkLength I (p.takeUntil L.root (hm _)) = 0 := by simp [walkLength]
  rw [h0, zero_add]
  refine sum_le_sum fun x _ => ?_
  have H := sum_le_sum (s := L.block x) (f := fun a => walkLength I (p.takeUntil a (hm a)))
    (g := fun _ => due P C w v t g x + 2 * ∑ z, v z) fun a ha =>
      (hh x (hmax x (mem_univ _)) a ha).choose_spec
  simpa only [sum_const, L.size, smul_eq_mul] using H

end MetaMathlibExt.Complexity.NPComplete.MinimumLatencyWeightedTrees.Loads
