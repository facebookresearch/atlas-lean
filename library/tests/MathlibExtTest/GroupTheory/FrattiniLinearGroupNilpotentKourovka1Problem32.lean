/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.GroupTheory.FrattiniLinearGroupNilpotentKourovka1Problem32

/-!
# A finitely generated linear group with a nontrivial Frattini subgroup

A rotation of order four and a shear generate a nonabelian subgroup of `GL_2(ℚ)`. The square of
the rotation is the central matrix `-1`, which lies in every maximal subgroup, so the theorem
applies to a nontrivial Frattini subgroup.
-/

namespace MathlibExtTest.GroupTheory.FrattiniLinearGroupNilpotentKourovka1Problem32

open MathlibExt.GroupTheory.FrattiniLinearGroupNilpotentKourovka1Problem32Wanted

private noncomputable def rotation : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![0, -1; 1, 0] (by norm_num [Matrix.det_fin_two_of])

private noncomputable def shear : GL (Fin 2) ℚ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, 1; 0, 1] (by norm_num [Matrix.det_fin_two_of])

private noncomputable def matrixGroup : Subgroup (GL (Fin 2) ℚ) :=
  Subgroup.closure {rotation, shear}

private theorem rotation_sq : rotation ^ 2 = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [rotation, pow_two, Matrix.mul_apply, Fin.sum_univ_two]

/-- If `s ^ 2` is central and `s ^ 4 = 1`, then every maximal subgroup contains `s ^ 2`. -/
private theorem sq_mem_frattini {G : Type*} [Group G] {s : G} (hs : s ^ 2 ∈ Subgroup.center G)
    (h : s ^ 4 = 1) : s ^ 2 ∈ frattini G := by
  simp only [frattini, Order.radical, Subgroup.mem_iInf]
  intro M hM
  by_contra hsM
  have hnormal : (Subgroup.zpowers (s ^ 2)).Normal :=
    Subgroup.normal_of_le_center (Subgroup.zpowers_le.mpr hs)
  have htop : M ⊔ Subgroup.zpowers (s ^ 2) = ⊤ :=
    hM.2 _ (lt_of_le_of_ne le_sup_left fun he =>
      hsM (he ▸ (le_sup_right : _ ≤ M ⊔ _) (Subgroup.mem_zpowers _)))
  have hsmem : s ∈ (↑(M ⊔ Subgroup.zpowers (s ^ 2)) : Set G) := htop ▸ Subgroup.mem_top s
  rw [Subgroup.mul_normal] at hsmem
  obtain ⟨m, hm, z, ⟨i, hi⟩, hmz⟩ := hsmem
  have hz : z ∈ Subgroup.center G := hi ▸ zpow_mem hs i
  have hz2 : z ^ 2 = 1 := by
    rw [← hi, ← zpow_natCast, zpow_comm, zpow_natCast, ← pow_mul, h, one_zpow]
  refine hsM ?_
  rw [← hmz, Commute.mul_pow (Subgroup.mem_center_iff.mp hz m), hz2, mul_one]
  exact pow_mem hm 2

example : rotation * shear ≠ shear * rotation := by
  intro h
  have he := congrArg (fun A : GL (Fin 2) ℚ => (A : Matrix (Fin 2) (Fin 2) ℚ) 0 0) h
  norm_num [rotation, shear, Matrix.mul_apply, Fin.sum_univ_two] at he

example : frattini matrixGroup ≠ ⊥ ∧ Group.IsNilpotent (frattini matrixGroup) := by
  refine ⟨fun hbot => ?_, frattiniOfFGLinearGroupNilpotent_holds ℚ 2 matrixGroup
    ((Subgroup.fg_iff _).mpr ⟨_, rfl, (Set.finite_singleton shear).insert rotation⟩)⟩
  let s : matrixGroup := ⟨rotation, Subgroup.subset_closure (Set.mem_insert _ _)⟩
  have hs : s ^ 2 ∈ Subgroup.center matrixGroup :=
    Subgroup.mem_center_iff.mpr fun g => Subtype.ext (by
      change g.val * rotation ^ 2 = rotation ^ 2 * g.val
      simp [rotation_sq])
  have hs4 : s ^ 4 = 1 := Subtype.ext (by
    change rotation ^ (2 * 2) = 1
    rw [pow_mul, rotation_sq, neg_one_sq])
  have h := (Subgroup.eq_bot_iff_forall _).mp hbot _ (sq_mem_frattini hs hs4)
  have h1 : rotation ^ 2 = 1 := congrArg Subtype.val h
  rw [rotation_sq] at h1
  have he := congrArg (fun A : GL (Fin 2) ℚ => (A : Matrix (Fin 2) (Fin 2) ℚ) 0 0) h1
  norm_num at he

end MathlibExtTest.GroupTheory.FrattiniLinearGroupNilpotentKourovka1Problem32
