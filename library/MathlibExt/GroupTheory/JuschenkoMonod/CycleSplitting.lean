/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.JuschenkoMonod.ConsecutiveTowers
public import MathlibExt.GroupTheory.JuschenkoMonod.TowerIntersection

/-! # Splitting a consecutive cycle by intersecting two bases

The middle three-cycle on the intersection is a word in the cycles on the two end triples
of a common five-level chart.
-/

public section

namespace MathlibExt.GroupTheory.JuschenkoMonod

open Set Equiv

variable {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X)

/-- Consecutive tower cycle on `U` when it is a clopen base with three disjoint levels;
the identity when it is not such a base. -/
noncomputable def consecutiveCycle (U : Set X) : alternatingFullGroup T := by
  classical
  exact if h : ∃ t : TripleTower T, t.base = U ∧ t.a = 1 ∧ t.b = 2 then h.choose.gen else 1

/-- On a valid consecutive tower the total cycle operation agrees with its generator. -/
theorem consecutiveCycle_eq (t : TripleTower T) (ha : t.a = 1) (hb : t.b = 2) :
    consecutiveCycle T t.base = t.gen := by
  classical
  let h : ∃ u : TripleTower T, u.base = t.base ∧ u.a = 1 ∧ u.b = 2 := ⟨t, rfl, ha, hb⟩
  have he : h.choose = t := TripleTower.eq_of_data h.choose_spec.1 (h.choose_spec.2.1.trans ha.symm)
    (h.choose_spec.2.2.trans hb.symm)
  simp [consecutiveCycle, h, he]

private theorem perm_eq_consecutive {I : Type*} [Finite I] [DecidableEq I] (q : ClopenTower T I)
    (i j k : I) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (h₁ : q.time j - q.time i = 1)
    (h₂ : q.time k - q.time i = 2) :
    q.permHom (cycleThree i j k) = (consecutiveCycle T (q.level i)).val := by
  let t := q.triple i j k hij hik hjk
  rw [q.permHom_cycleThree i j k hij hik hjk]
  change t.cycle = (consecutiveCycle T t.base).val
  rw [consecutiveCycle_eq T t h₁ h₂]
  rfl

/-- If `P` has five disjoint consecutive levels, and `A` and `B` are clopen subbases, the
cycle on their intersection lies in any subgroup containing the consecutive cycles based
at `T⁻¹ A` and `T B`. -/
theorem consecutiveCycle_inter_mem (H : Subgroup (alternatingFullGroup T)) {P A B : Set X}
    (hp : IsClopen P) (ha : IsClopen A) (hb : IsClopen B) (sa : A ⊆ P) (sb : B ⊆ P)
    (sep : ∀ ⦃i j : Fin 5⦄, i ≠ j →
      Disjoint ((T ^ ((i.val : ℤ) - 1)) '' P) ((T ^ ((j.val : ℤ) - 1)) '' P))
    (hL : consecutiveCycle T ((T ^ (-1 : ℤ)) '' A) ∈ H)
    (hR : consecutiveCycle T ((T ^ (1 : ℤ)) '' B) ∈ H) : consecutiveCycle T (A ∩ B) ∈ H := by
  let q : ClopenTower T (Fin 5) := ⟨P, hp, fun i => i.val - (1 : ℤ), sep⟩
  let L := cycleThree (0 : Fin 5) 1 2
  let R := cycleThree (2 : Fin 5) 3 4
  let M := cycleThree (1 : Fin 5) 2 3
  let qa := q.onBase A ha sa
  let qb := q.onBase B hb sb
  let qc := q.onBase (A ∩ B) (ha.inter hb) (inter_subset_left.trans sa)
  have hA : qa.permHom L = (consecutiveCycle T ((T ^ (-1 : ℤ)) '' A)).val :=
    perm_eq_consecutive T qa 0 1 2 (by decide) (by decide) (by decide) rfl rfl
  have hB : qb.permHom R = (consecutiveCycle T ((T ^ (1 : ℤ)) '' B)).val :=
    perm_eq_consecutive T qb 2 3 4 (by decide) (by decide) (by decide) rfl rfl
  have hc : qc.level 1 = A ∩ B := by change (T ^ (0 : ℤ)) '' _ = _; rw [zpow_zero]; exact image_id _
  have hC := perm_eq_consecutive T qc 1 2 3 (by decide) (by decide) (by decide) rfl rfl
  rw [hc] at hC
  have he : qb.permHom R * qa.permHom L⁻¹ * qb.permHom R⁻¹ * qa.permHom L = qc.permHom M := by
    have hm : R * L⁻¹ * R⁻¹ * L = M := (five_level_identities (MonoidHom.id _)).1
    exact (q.intersection_word A B ha hb sa sb L R).trans (congrArg qc.permHom hm)
  rw [map_inv, map_inv, hA, hB, hC] at he
  let a := consecutiveCycle T ((T ^ (-1 : ℤ)) '' A)
  let b := consecutiveCycle T ((T ^ (1 : ℤ)) '' B)
  have he' : b * a⁻¹ * b⁻¹ * a = consecutiveCycle T (A ∩ B) := Subtype.ext he
  exact he' ▸ H.mul_mem (H.mul_mem (H.mul_mem hR (H.inv_mem hL)) (H.inv_mem hR)) hL

end MathlibExt.GroupTheory.JuschenkoMonod
