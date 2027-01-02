/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.AmalgamSQ.Splicing

/-!
# Extending a rigid chord periodically

The two translates adjacent to the origin meet without backtracking.
Interpolate at integer distances on one chord and extend by powers of the
translation. Every interval of length two periods contains a full translate
of the chord, so it has trivial pointwise stabilizer.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.AmalgamSQ

variable {V G : Type*} [Group G] [MulAction G V] {T : Tree V} {o : V} {p : G}

/-- A segment from `o` to `p • o` of positive length with trivial pointwise
stabilizer and no backtracking at the join with its preceding translate. -/
structure RigidChord (T : Tree V) (o : V) (p : G) : Prop where
  /-- Isometric action. -/
  iso : T.Isometric G
  /-- The period is positive. -/
  pos : 0 < T.dist o (p • o)
  /-- No reversal at the origin. -/
  straight : T.On (p⁻¹ • o) o (p • o)
  /-- Fixing the two endpoints suffices. -/
  rigid : ∀ g : G, g • o = o → g • p • o = p • o → g = 1

namespace RigidChord

variable (D : RigidChord T o p)

local notation "L" => (T.dist o (p • o) : ℤ)

private theorem split_index (i : ℤ) (hl : 0 < L) :
    ∃ n j : ℤ, 0 ≤ j ∧ j < L ∧ i = j + n * L :=
  ⟨i / L, i % L, Int.emod_nonneg _ hl.ne', Int.emod_lt_of_pos _ hl,
    by rw [mul_comm, Int.emod_add_mul_ediv]⟩

include D

private theorem interpolate :
    ∃ x : ℤ → V, Shifts x p L ∧ ∀ i : ℤ, 0 ≤ i → i ≤ L →
      T.On o (x i) (p • o) ∧ (T.dist o (x i) : ℤ) = i := by
  have hl : 0 < L := by have := D.pos; omega
  choose f hf hg using fun i : ℤ =>
    T.cut o (p • o) (min i.toNat (T.dist o (p • o))) (min_le_right _ _)
  let x (i : ℤ) := p ^ (i / L) • f (i % L)
  have shift : Shifts x p L := by
    intro i
    unfold x
    rw [show i + L = i + 1 * L by rw [one_mul], Int.add_mul_ediv_right _ _ hl.ne',
      Int.add_mul_emod_self_right, add_comm (i / L), zpow_add, zpow_one, mul_smul]
  have start : ∀ i, 0 ≤ i → i < L → T.On o (x i) (p • o) ∧ (T.dist o (x i) : ℤ) = i := by
    intro i hi hi'
    have he : x i = f i := by
      simp only [x, Int.ediv_eq_zero_of_lt hi hi', Int.emod_eq_of_lt hi hi', zpow_zero, one_smul]
    rw [he, hf]
    exact ⟨hg i, by omega⟩
  refine ⟨x, shift, fun i hi hi' => ?_⟩
  rcases hi'.eq_or_lt with rfl | h
  · have hx : x 0 = o := by
      have := (start 0 le_rfl hl).2
      exact ((T.zero _ _).mp (by omega)).symm
    rw [← zero_add L, ← shift, hx, zero_add]
    exact ⟨T.on_right _ _, rfl⟩
  · exact start i hi h

private theorem is_line {x : ℤ → V} (shift : Shifts x p L)
    (h : ∀ i : ℤ, 0 ≤ i → i ≤ L → T.On o (x i) (p • o) ∧ (T.dist o (x i) : ℤ) = i) :
    Line T x := by
  have hl : 0 < L := by have := D.pos; omega
  have hneg : T.On (p⁻¹ • o) (x (-1)) o ∧ T.dist (x (-1)) o = 1 := by
    obtain ⟨hu, hd⟩ := h (-1 + L) (by omega) (by omega)
    have ht := hu.smul D.iso p⁻¹
    rw [← shift, inv_smul_smul, inv_smul_smul] at ht
    have ha := hu.dist_eq
    rw [← shift, D.iso] at ha
    rw [← shift] at hd
    exact ⟨ht, by omega⟩
  have cross : T.dist (x (-1)) (x 1) = 2 := by
    obtain ⟨hu, hd⟩ := h 1 (by omega) (by omega)
    have := (((D.straight.split hneg.1).2.symm.split hu.symm).2.symm).dist_eq
    have := hneg.2
    omega
  have aux (i j : ℤ) (hj : 1 ≤ j) (hj' : j ≤ 2) : T.dist (x i) (x (i + j)) = j.toNat := by
    obtain ⟨n, k, hk, hk', rfl⟩ := split_index (T := T) (p := p) (o := o) i hl
    rw [show k + n * L + j = k + j + n * L by omega,
      ← shift.power n, ← shift.power n, D.iso]
    by_cases he : k + j ≤ L
    · obtain ⟨hu, hd⟩ := h k hk hk'.le
      obtain ⟨hv, hd'⟩ := h (k + j) (by omega) he
      have := (hu.before hv (by omega)).dist_eq
      omega
    · rw [show k + j = 1 + L by omega, show k = -1 + L by omega, ← shift, ← shift, D.iso, cross]
      omega
  exact Line.of_local (fun i => aux i 1 le_rfl (by decide))
    (fun i => aux i 2 (by decide) le_rfl)

private theorem rigid_period {x : ℤ → V} (shift : Shifts x p L) (hx : x 0 = o) :
    RigidPeriod G L x := by
  have hl : 0 < L := by have := D.pos; omega
  refine ⟨hl, ⟨p, shift⟩, fun a g h he => ?_⟩
  obtain ⟨n, j, hj, hj', rfl⟩ := split_index (T := T) (p := p) (o := o) a hl
  let u := p ^ (n + 1)
  have eq (i : ℤ) (hi : 0 ≤ i) (hi' : i ≤ L) : (g * u) • x i = (h * u) • x i := by
    rw [mul_smul, mul_smul]
    unfold u
    rw [shift.power, add_mul, one_mul]
    exact he _ (by omega) (by omega)
  have h1 := eq 0 le_rfl hl.le
  have h2 := eq L hl.le le_rfl
  rw [hx] at h1
  rw [show x L = p • o by have t := shift 0; rw [hx, zero_add] at t; exact t.symm] at h2
  have hid := D.rigid ((h * u)⁻¹ * (g * u))
    (by rw [mul_smul, h1, inv_smul_smul]) (by rw [mul_smul, h2, inv_smul_smul])
  exact mul_right_cancel (inv_mul_eq_one.mp hid).symm

/-- The periodic extension starts at the prescribed origin and uses the given
translation. The point at `-1` is the neighbor towards the previous translate. -/
theorem model : ∃ M : Model T G L, M.move = p ∧ M.path 0 = o ∧
    T.On o (M.path (-1)) (p⁻¹ • o) := by
  obtain ⟨x, hs, h⟩ := D.interpolate
  have hl : 0 < L := by have := D.pos; omega
  have hx : x 0 = o := by
    have := (h 0 le_rfl hl.le).2
    exact ((T.zero _ _).mp (by omega)).symm
  have line := D.is_line hs h
  refine ⟨⟨D.iso, x, line, p, hs, D.rigid_period hs hx⟩, rfl, hx, ?_⟩
  have ht := (line.on (a := -L) (k := -1) (b := 0) (by omega) (by decide)).symm
  rw [show x (-L) = p⁻¹ • x 0 by rw [hs.inv, zero_add], hx] at ht
  exact ht

end RigidChord

namespace Model

variable {L : ℤ} {M : Model T G L} {t : G}

/-- In a clique of incident edges, moving each endpoint of the cut to a different
neighbor and keeping the new joining step nontrivial gives a genuine break. -/
theorem break_of_dist (h0 : T.dist (M.path 0) (t • M.path 0) = 1)
    (h1 : T.dist (M.path (-1)) (t • M.path (-1)) = 1)
    (hs : T.dist (M.path (-1)) (t • M.path 0) = 1) : M.Break t := by
  refine ⟨hs, ?_, ?_, fun e => ?_, fun e => ?_⟩
  · have ht := M.line.on (a := -2) (k := -1) (b := 0) (by decide) (by decide)
    rcases ht.branch (t • M.path 0) with h | h
    · rw [h.dist_eq, hs, M.line.dist]
      rfl
    · rw [Tree.On, T.symm _ (M.path 0), h0, T.symm _ (M.path (-1)), hs, M.line.dist] at h
      omega
  · have ht := (M.line.on (a := -1) (k := 0) (b := 1) (by decide) (by decide)).smul M.iso t
    rcases ht.branch (M.path (-1)) with h | h
    · rw [Tree.On, T.symm _ (M.path (-1)), h1, T.symm _ (M.path (-1)), hs,
        M.iso, M.line.dist] at h
      omega
    · rw [h.dist_eq, hs, M.iso, M.line.dist]
      rfl
  · simp [e] at h0
  · simp [e] at h1

end Model
end MathlibExt.GroupTheory.AmalgamSQ
