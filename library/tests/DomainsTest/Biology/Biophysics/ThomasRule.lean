/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.ThomasRule

/-! A test for `eq_of_principalMinors_nonneg`: on `Ω = ℝ`, `F := fun x => -x` has `-J ≡ 1`
(nonnegative principal minors), and its only nondegenerate zero is `0`, so any two
nondegenerate zeros of `F` must coincide. -/

open WantedExt.Biology.Biophysics.ThomasRuleWanted

namespace DomainsTest.Biology.Biophysics.ThomasRule

example {a b : Fin 1 → ℝ} (ha0 : IsNondegenerateZero (fun x : Fin 1 → ℝ => -x) a)
    (hb0 : IsNondegenerateZero (fun x : Fin 1 → ℝ => -x) b) : a = b := by
  have hopen : ∀ _ : Fin 1, IsOpen (Set.univ : Set ℝ) := fun _ => isOpen_univ
  have hconn : ∀ _ : Fin 1, (Set.univ : Set ℝ).OrdConnected := fun _ => Set.ordConnected_univ
  have hF : ∀ x ∈ Set.univ.pi (fun _ : Fin 1 => (Set.univ : Set ℝ)),
      DifferentiableAt ℝ (fun x : Fin 1 → ℝ => -x) x := fun x _ => differentiableAt_id.neg
  have hJ : ∀ x : Fin 1 → ℝ, jacobian (fun x : Fin 1 → ℝ => -x) x = -1 := by
    intro x
    funext i j
    show (fderiv ℝ (fun x : Fin 1 → ℝ => -x) x) (Pi.single j 1) i =
      (-1 : Matrix (Fin 1) (Fin 1) ℝ) i j
    have hd : HasFDerivAt (fun x : Fin 1 → ℝ => -x) (-(ContinuousLinearMap.id ℝ (Fin 1 → ℝ))) x :=
      (hasFDerivAt_id x).neg
    rw [hd.fderiv]
    simp only [neg_apply, ContinuousLinearMap.id_apply, Pi.neg_apply,
      Matrix.neg_apply, Matrix.one_apply]
    by_cases h : i = j <;> simp [h]
  have hminor : ∀ x ∈ Set.univ.pi (fun _ : Fin 1 => (Set.univ : Set ℝ)), ∀ I : Finset (Fin 1),
      0 ≤ ((-jacobian (fun x : Fin 1 → ℝ => -x) x).submatrix (fun i : I => (i : Fin 1))
        (fun i : I => (i : Fin 1))).det := by
    intro x _ I
    rw [hJ x]
    simp only [neg_neg]
    rcases I.eq_empty_or_nonempty with hI | hI
    · subst hI; simp
    · obtain ⟨i, hi⟩ := hI
      have : I = {i} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hi, fun j _ => Subsingleton.elim j i⟩
      subst this
      simp [Matrix.det_unique, Matrix.submatrix_apply]
  exact eq_of_principalMinors_nonneg (fun _ => Set.univ) hopen hconn hF hminor
    (Set.mem_univ_pi.mpr (fun _ => Set.mem_univ _)) (Set.mem_univ_pi.mpr (fun _ => Set.mem_univ _))
    ha0 hb0

end DomainsTest.Biology.Biophysics.ThomasRule
