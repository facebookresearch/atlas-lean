/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

/-!
# Periods and subgroups of the integer plane

Lattice arithmetic used in the proof of Bhattacharya's periodic tiling theorem.
-/

-- The containing proof uses private declarations from this module through `import all`.
set_option linter.privateModule false

local notation "G" => ℤ × ℤ

namespace MathlibExt.PeriodicZ2

/-- The subgroup of translations fixing a function on the integer plane. -/
private def periods {A : Type*} (f : G → A) : AddSubgroup G where
  carrier := {g | Function.Periodic f g}
  zero_mem' := by intro x; rw [add_zero]
  add_mem' := by
    intro a b ha hb x
    rw [← add_assoc, hb, ha]
  neg_mem' := by
    intro a ha x
    have hh := ha (x - a)
    simpa [sub_eq_add_neg] using hh.symm

/-- The determinant of the two column vectors in the integer plane. -/
private def det (a b : G) : ℤ := a.1 * b.2 - a.2 * b.1

/-- Scaling the second column scales the determinant. -/
private lemma det_right_smul (n : ℤ) (a b : G) : det a (n • b) = n * det a b := by
  simp only [det, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- The determinant times a vector lies in the integer span of its columns. -/
private lemma det_combination (a b x : G) :
    det a b • x = (x.1 * b.2 - x.2 * b.1) • a +
      (a.1 * x.2 - a.2 * x.1) • b := by
  ext <;> simp only [Prod.smul_fst, Prod.smul_snd, Prod.fst_add,
    Prod.snd_add, smul_eq_mul, det] <;> ring

/-- A subgroup containing two independent vectors has finite index. -/
private lemma finiteIndex_of_det {H : AddSubgroup G} {a b : G}
    (ha : a ∈ H) (hb : b ∈ H) (hd : det a b ≠ 0) : H.FiniteIndex := by
  let n := (det a b).natAbs
  have hn : n ≠ 0 := Int.natAbs_ne_zero.mpr hd
  let L := (nsmulAddMonoidHom (α := G) n).range
  have hL : L.FiniteIndex := AddSubgroup.finiteIndex_range_nsmulAddMonoidHom_of_fg G hn
  let : L.FiniteIndex := hL
  apply AddSubgroup.finiteIndex_of_le (H := L)
  rintro _ ⟨x, rfl⟩
  change n • x ∈ H
  have hx : det a b • x ∈ H := by
    rw [det_combination]
    exact H.add_mem (H.zsmul_mem ha _) (H.zsmul_mem hb _)
  have he : n • x = (Int.sign (det a b)) • (det a b • x) := by
    rw [smul_smul]
    rw [Int.sign_mul_self]
    rfl
  rw [he]
  exact H.zsmul_mem hx _

/-- Two parallel nonzero vectors have a common nonzero multiple. -/
private lemma common_period_of_det_zero (p q : G) (hp : p ≠ 0) (hq : q ≠ 0)
    (hd : det p q = 0) : ∃ a b : ℤ, a ≠ 0 ∧ b ≠ 0 ∧ a • p = b • q := by
  by_cases hx : p.1 = 0
  · have hy : p.2 ≠ 0 := by
      intro he
      exact hp (Prod.ext hx he)
    have hqx : q.1 = 0 := by
      dsimp [det] at hd
      rw [hx, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at hd
      exact hd.resolve_left hy
    have hqy : q.2 ≠ 0 := by
      intro he
      exact hq (Prod.ext hqx he)
    refine ⟨q.2, p.2, hqy, hy, ?_⟩
    ext <;> simp [hx, hqx, mul_comm]
  · have hqx : q.1 ≠ 0 := by
      intro he
      dsimp [det] at hd
      rw [he, mul_zero, sub_zero, mul_eq_zero] at hd
      exact hq (Prod.ext he (hd.resolve_left hx))
    refine ⟨q.1, p.1, hqx, hx, ?_⟩
    ext
    · simp [mul_comm]
    · dsimp [det] at hd
      simp only [Prod.smul_snd, smul_eq_mul]
      nlinarith

/-- A vector in the join of two cyclic subgroups is an integer combination of their generators. -/
private lemma two_span_decompose {p a u : G}
    (hu : u ∈ AddSubgroup.zmultiples p ⊔ AddSubgroup.zmultiples a) :
    ∃ r s : ℤ, u = r • p + s • a := by
  obtain ⟨y, hy, z, hz, he⟩ := AddSubgroup.mem_sup.mp hu
  obtain ⟨r, hr⟩ := AddSubgroup.mem_zmultiples_iff.mp hy
  obtain ⟨s, hs⟩ := AddSubgroup.mem_zmultiples_iff.mp hz
  exact ⟨r, s, by rw [hr, hs, he]⟩

end MathlibExt.PeriodicZ2
