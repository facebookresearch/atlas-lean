/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ConvexPosition3D.ProtectingGroups
import MathlibExt.Combinatorics.ConvexPosition3D.OrderedRamsey
import Mathlib.Tactic.FinCases

/-!
# Ramsey gluing of protected middle groups

A homogeneous clique on $2L+2$ groups has $L$ interior odd-indexed groups. A preceding or
following even neighbor and one endpoint provide the two guards for each protected cap.
-/

namespace MathlibExt.Combinatorics.ConvexPosition3D

open Set

/-- **Ramsey gluing of caps.** For any $L$ there exists a positive number of ordered groups
$N$ with the following property. Suppose the finite groups are pairwise disjoint and the middle
group of each increasing triple contains an $a$-point cap protected by either its red or its blue
union. Then the union of all groups contains $La$ points in convex position. -/
public theorem exists_ramsey_cap_bound {E : Type*} [AddCommGroup E] [Module ℝ E] (L : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (X : Fin N → Finset E) (a : ℕ),
      (Pairwise fun i j ↦ Disjoint (X i) (X j)) →
      (∀ i j k : Fin N, i < j → j < k → HasCap (X j : Set E) (sideUnion X i j k true) a ∨
        HasCap (X j : Set E) (sideUnion X i j k false) a) →
      HasConvex (⋃ i, (X i : Set E)) (L * a) := by
  classical
  let T := 2 * L + 2
  obtain ⟨N, hN⟩ := finite_ordered_ramsey Bool 3 T
  obtain ⟨g₀, _, _⟩ := hN (fun _ ↦ true)
  refine ⟨N, (g₀ ⟨0, by dsimp [T]; omega⟩).isLt.trans_le' (Nat.zero_le _), ?_⟩
  intro X a hdis hcap
  let color (t : Fin 3 → Fin N) :=
    decide (HasCap (X (t 1) : Set E) (sideUnion X (t 0) (t 1) (t 2) true) a)
  obtain ⟨g, hg, col, hcol⟩ := hN color
  have extract (i j k : Fin T) (hij : i < j) (hjk : j < k) :
      HasCap (X (g j) : Set E) (sideUnion X (g i) (g j) (g k) col) a := by
    have hmono : StrictMono ![i,j,k] := Fin.strictMono_iff_lt_succ.mpr (by
      intro i; fin_cases i <;> assumption)
    have he : decide (HasCap (X (g j) : Set E) (sideUnion X (g i) (g j) (g k) true) a) = col :=
      hcol _ hmono
    cases hside : col
    · obtain h | h := hcap _ _ _ (hg hij) (hg hjk)
      · simp [h, hside] at he
      · exact h
    · exact of_decide_eq_true (he.trans hside)
  let mid (i : Fin L) : Fin T := ⟨2 * i + 1, by dsimp [T]; omega⟩
  let prev (i : Fin L) : Fin T := ⟨2 * i, by dsimp [T]; omega⟩
  let nextIdx (i : Fin L) : Fin T := ⟨2 * i + 2, by dsimp [T]; omega⟩
  let last : Fin T := ⟨2 * L + 1, by dsimp [T]; omega⟩
  let first : Fin T := ⟨0, by dsimp [T]; omega⟩
  have hmid : Function.Injective mid := by
    intro i j he; apply Fin.ext; have hv := congrArg Fin.val he
    change 2 * i.val + 1 = 2 * j.val + 1 at hv; omega
  let Y (i : Fin L) := X (g (mid i))
  have hall := convex_of_protected_groups Y (fun _ _ h ↦ hdis ((hg.injective.comp hmid).ne h)) a (by
    intro l
    cases hc : col
    · have h := extract first (mid l) (nextIdx l) (by change 0 < 2 * l.val + 1; omega)
        (by change 2 * l.val + 1 < 2 * l.val + 2; omega)
      rw [hc] at h
      apply h.mono Subset.rfl
      apply iUnion_subset
      rintro ⟨j, hj⟩ z hz
      apply mem_sideUnion.mpr
      refine ⟨g (mid j), ?_, hz⟩
      simp only [Bool.false_eq_true, ite_false, hg.lt_iff_lt, hg.le_iff_le, hg.injective.ne_iff,
        hmid.ne_iff]
      have hval : j.val ≠ l.val := fun he ↦ hj (Fin.ext he)
      change j ≠ l ∧ ¬ (2 * j.val + 1 < 0 ∨ 2 * l.val + 1 < 2 * j.val + 1 ∧
        2 * j.val + 1 ≤ 2 * l.val + 2)
      exact ⟨hj, by omega⟩
    · have h := extract (prev l) (mid l) last (by change 2 * l.val < 2 * l.val + 1; omega)
        (by change 2 * l.val + 1 < 2 * L + 1; omega)
      rw [hc] at h
      apply h.mono Subset.rfl
      apply iUnion_subset
      rintro ⟨j, hj⟩ z hz
      apply mem_sideUnion.mpr
      refine ⟨g (mid j), ?_, hz⟩
      simp only [ite_true, hg.lt_iff_lt, hg.le_iff_le]
      have hval : j.val ≠ l.val := fun he ↦ hj (Fin.ext he)
      change 2 * j.val + 1 < 2 * l.val ∨ 2 * l.val + 1 < 2 * j.val + 1 ∧ 2 * j.val + 1 ≤ 2 * L + 1
      omega)
  exact hall.mono (iUnion_subset fun i ↦ subset_iUnion (fun j ↦ (X j : Set E)) (g (mid i)))

end MathlibExt.Combinatorics.ConvexPosition3D
