/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import PhyslibExt.QuantumInfo.AntidegradableChoiExtension

open Matrix PhyslibExt.QuantumInfo.Channels PhyslibExt.QuantumInfo.Channels.SymmetricExtension
open scoped Matrix

namespace PhyslibExtTest.QuantumInfo.AntidegradableChoiExtension

/-- The computational basis of a qubit. -/
private abbrev Q := Fin 2

/-- Copy the computational basis label into the environment. -/
private def copy : Matrix (Q × Q) Q ℂ := of fun p i ↦ if p = (i, i) then 1 else 0

private lemma copy_iso : copyᴴ * copy = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      conjTranspose_apply, copy]

/-- Leave the qubit intact and always prepare the same basis vector in a spare qubit. -/
private def keep : Matrix (Q × Q) Q ℂ := of fun p i ↦ if p = (i, 0) then 1 else 0

private lemma keep_iso : keepᴴ * keep = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      conjTranspose_apply, keep]

/-- The channel obtained by discarding the environment qubit. -/
private noncomputable abbrev out (V : Matrix (Q × Q) Q ℂ) (h : Vᴴ * V = 1) :=
  CPTPMap.traceRight∘ₘisometryChannel V h
/-- The complementary channel obtained by discarding the output qubit. -/
private noncomputable abbrev env (V : Matrix (Q × Q) Q ℂ) (h : Vᴴ * V = 1) :=
  CPTPMap.traceLeft∘ₘisometryChannel V h

private lemma joint (V : Matrix (Q × Q) Q ℂ) (h : Vᴴ * V = 1) (X : Matrix Q Q ℂ) :
    (isometryChannel V h).map X = V * X * Vᴴ := by
  rw [isometryChannel, ofKraus_map]; simp [MatrixMap.of_kraus]

private lemma copy_marginals : env copy copy_iso = out copy copy_iso := by
  apply CPTPMap.choi_ext; ext ⟨b, a⟩ ⟨b', a'⟩
  change ((isometryChannel copy copy_iso).map (single a a' 1)).traceLeft b b' =
    ((isometryChannel copy copy_iso).map (single a a' 1)).traceRight b b'
  rw [joint]; fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    norm_num [Matrix.traceLeft, Matrix.traceRight, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply, copy, Matrix.single]

-- Both marginals are the dephasing channel; the identity on the environment degrades it.
example : (out copy copy_iso).IsAntidegradable ∧
    HasSymmetricOutputExtension (normalizedChoi (out copy copy_iso)) := by
  have ext := (antidegradable_iff_symmetricOutputExtension (out copy copy_iso) copy copy_iso rfl).mp
    ⟨CPTPMap.id, by
      change CPTPMap.id∘ₘenv copy copy_iso = _
      rw [copy_marginals]; apply CPTPMap.choi_ext; rfl⟩
  exact ⟨(isAntidegradable_iff_symmetricOutputExtension _).mpr ext, ext⟩

private lemma keep_outputs (a : Q) :
    (out keep keep_iso).map (single a a 1) = single a a 1 ∧
    (env keep keep_iso).map (single a a 1) = single 0 0 1 := by
  change ((isometryChannel keep keep_iso).map (single a a 1)).traceRight = _ ∧
    ((isometryChannel keep keep_iso).map (single a a 1)).traceLeft = _
  rw [joint]; constructor <;> ext i j <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.traceLeft, Matrix.traceRight, Matrix.mul_apply, Fin.sum_univ_two,
      conjTranspose_apply, keep, Matrix.single]

private lemma keep_id : out keep keep_iso = (CPTPMap.id : CPTPMap Q Q) := by
  apply CPTPMap.choi_ext; ext ⟨b, a⟩ ⟨b', a'⟩
  change ((isometryChannel keep keep_iso).map (single a a' 1)).traceRight b b' =
    single a a' (1 : ℂ) b b'
  rw [joint]; fin_cases a <;> fin_cases a' <;> fin_cases b <;> fin_cases b' <;>
    norm_num [Matrix.traceRight, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply,
      keep, Matrix.single]

-- A normalized Bell-state coherence is one half, not the unnormalized Choi entry one.
example : (normalizedChoi (CPTPMap.id : CPTPMap Q Q)).m (0, 0) (1, 1) = 1 / 2 := by
  rw [normalizedChoi_apply]; change _ * single (0 : Q) 1 (1 : ℂ) 0 1 = _
  norm_num [Q, Matrix.single]

-- The two orthogonal basis inputs have identical environment states but distinct outputs.
-- No CPTP postprocessing can recover both, hence the normalized Choi state is not extendible.
example : ¬HasSymmetricOutputExtension (normalizedChoi (CPTPMap.id : CPTPMap Q Q)) ∧
    ¬(CPTPMap.id : CPTPMap Q Q).IsAntidegradable := by
  rw [← keep_id]
  have no : ¬HasSymmetricOutputExtension (normalizedChoi (out keep keep_iso)) := by
    intro he
    obtain ⟨D, h⟩ := (antidegradable_iff_symmetricOutputExtension (out keep keep_iso) keep
      keep_iso rfl).mpr he
    have p (a : Q) := congrArg (fun Ψ : CPTPMap Q Q ↦ Ψ.map (single a a 1)) h
    have eq (a : Q) : D.map (single 0 0 1) = single a a 1 := by
      have h₁ : D.map ((env keep keep_iso).map (single a a 1)) =
          (out keep keep_iso).map (single a a 1) := p a
      simpa only [(keep_outputs a).2, (keep_outputs a).1] using h₁
    have clash := congrFun₂ ((eq 0).symm.trans (eq 1)) 0 0
    norm_num [Matrix.single] at clash
  exact ⟨no, fun h ↦ no ((isAntidegradable_iff_symmetricOutputExtension _).mp h)⟩

end PhyslibExtTest.QuantumInfo.AntidegradableChoiExtension
