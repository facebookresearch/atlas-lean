/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.LinearAlgebra.Matrix.ElfvingDesign
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

open Matrix Finset LinearMap ElfvingDesign

namespace ElfvingExamples

variable {ι : Type*} [Fintype ι] {d : ℕ}
private abbrev Prob (w : ι → ℝ) := (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1
private noncomputable abbrev gram (x : ι → Fin d → ℝ) (w : ι → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i, w i • vecMulVec (x i) (x i)
private noncomputable abbrev synth (x : ι → Fin d → ℝ) (b : ι → ℝ) : Fin d → ℝ := ∑ i, b i • x i
private abbrev Signed (x : ι → Fin d → ℝ) (w : ι → ℝ) (c : Fin d → ℝ) (t : ℝ) :=
  ∃ e : ι → ℝ, (∀ i, e i = 1 ∨ e i = -1) ∧ synth x (fun i => w i * e i) = t • c

private abbrev Ax := Fin 2 → ℝ
private noncomputable def axes : Fin 2 → Ax := ![![1, 0], ![0, 1]]
private noncomputable def twiceFirst : Ax := ![2, 0]
private noncomputable def difference : Ax := ![1, -1]
private noncomputable def firstMass : Ax := ![1, 0]
private noncomputable def secondMass : Ax := ![0, 1]
private noncomputable def balanced : Ax := fun _ => 1 / 2

private lemma axes_span : Submodule.span ℝ (Set.range axes) = ⊤ := by
  apply Submodule.eq_top_iff'.2
  intro v
  have hi (i : Fin 2) : axes i ∈ Submodule.span ℝ (Set.range axes) :=
    Submodule.subset_span (Set.mem_range_self i)
  have hv : v 0 • axes 0 + v 1 • axes 1 = v := by
    funext j; fin_cases j <;> simp [axes]
  rw [← hv]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (hi 0)) (Submodule.smul_mem _ _ (hi 1))

/-- Both rays hit the same supporting face of the diamond: `v₀ − v₁ ≤ 1`. -/
private lemma face_bound {v : Ax} (hv : v ∈ elfvingSet axes) : v 0 - v 1 ≤ 1 := by
  let H : Set Ax := {z | z 0 - z 1 ≤ 1}
  have vertices : Set.range axes ∪ Set.range (fun i => -axes i) ⊆ H := by
    intro z hz
    change z 0 - z 1 ≤ 1
    rcases hz with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> fin_cases i <;> norm_num [axes]
  have convex : Convex ℝ H := by
    intro z hz y hy a b ha hb hab
    change z 0 - z 1 ≤ 1 at hz
    change y 0 - y 1 ≤ 1 at hy
    change a * z 0 + b * y 0 - (a * z 1 + b * y 1) ≤ 1
    nlinarith [mul_le_mul_of_nonneg_left hz ha, mul_le_mul_of_nonneg_left hy hb]
  exact convexHull_min vertices convex hv

private lemma pos_vertex (i : Fin 2) : axes i ∈ elfvingSet axes :=
  subset_convexHull ℝ _ (Or.inl (Set.mem_range_self i))

private lemma neg_vertex (i : Fin 2) : -axes i ∈ elfvingSet axes :=
  subset_convexHull ℝ _ (Or.inr ⟨i, rfl⟩)

private lemma first_radius : IsGreatest {u : ℝ | u • twiceFirst ∈ elfvingSet axes} (1 / 2) := by
  constructor
  · change (1 / 2 : ℝ) • twiceFirst ∈ elfvingSet axes
    have hit : (1 / 2 : ℝ) • twiceFirst = axes 0 := by
      funext j; fin_cases j <;> norm_num [twiceFirst, axes]
    exact hit ▸ pos_vertex 0
  · intro u hu
    have h := face_bound hu
    change u * 2 - u * 0 ≤ 1 at h
    linarith

private lemma mixed_radius : IsGreatest {u : ℝ | u • difference ∈ elfvingSet axes} (1 / 2) := by
  constructor
  · change (1 / 2 : ℝ) • difference ∈ elfvingSet axes
    have hit : (1 / 2 : ℝ) • difference = (1 / 2 : ℝ) • axes 0 + (1 / 2 : ℝ) • (-axes 1) := by
      funext j; fin_cases j <;> norm_num [difference, axes]
    rw [hit]
    exact convex_convexHull ℝ _ (pos_vertex 0) (neg_vertex 1)
      (by norm_num) (by norm_num) (by norm_num)
  · intro u hu
    have h := face_bound hu
    change u * 1 - u * (-1) ≤ 1 at h
    linarith

private lemma synth_axes (b : Ax) : synth axes b = b := by
  funext j; fin_cases j <;> simp [synth, axes, Fin.sum_univ_two]

private lemma weights_of_signed {w c : Ax} {t : ℝ} (hw : Prob w) (hs : Signed axes w c t)
    (i : Fin 2) : w i = |t * c i| := by
  obtain ⟨e, he, h⟩ := hs
  rw [synth_axes] at h
  have hi : w i * e i = t * c i := congrFun h i
  rw [← hi, abs_mul, abs_of_nonneg (hw.1 i)]
  rcases he i with h | h <;> simp [h]

private lemma first_prob : Prob firstMass := by
  constructor
  · intro i; fin_cases i <;> norm_num [firstMass]
  · norm_num [firstMass, Fin.sum_univ_two]

private lemma second_prob : Prob secondMass := by
  constructor
  · intro i; fin_cases i <;> norm_num [secondMass]
  · norm_num [secondMass, Fin.sum_univ_two]

private lemma balanced_prob : Prob balanced := by
  constructor
  · intro i; norm_num [balanced]
  · norm_num [balanced, Fin.sum_univ_two]

private lemma first_signed {w : Ax} (hw : Prob w) :
    Signed axes w twiceFirst (1 / 2) ↔ w = firstMass := by
  constructor
  · intro h
    funext i
    rw [weights_of_signed hw h]
    fin_cases i <;> norm_num [firstMass, twiceFirst]
  · rintro rfl
    refine ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩
    rw [synth_axes]
    funext j; fin_cases j <;> norm_num [firstMass, twiceFirst]

private lemma mixed_signed {w : Ax} (hw : Prob w) :
    Signed axes w difference (1 / 2) ↔ w = balanced := by
  constructor
  · intro h
    funext i
    rw [weights_of_signed hw h]
    fin_cases i <;> norm_num [balanced, difference]
  · rintro rfl
    refine ⟨difference, ?_, ?_⟩
    · intro i; fin_cases i <;> simp [difference]
    · rw [synth_axes]; rfl

/-- The singularity check does not use Elfving's theorem. -/
private lemma first_singular : (gram axes firstMass).det = 0 := by
  norm_num [Matrix.det_fin_two, gram, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
    Matrix.vecMulVec_apply, axes, firstMass]

private def P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, 0]

private lemma first_gram : gram axes firstMass = P := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [P, gram, Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply,
      Matrix.vecMulVec_apply, axes, firstMass]

/-- The singular Gram matrix is its own generalized inverse. -/
private lemma first_variance : HasVariance (gram axes firstMass) twiceFirst 4 := by
  rw [first_gram]
  have hc : P *ᵥ twiceFirst = twiceFirst := by
    funext i; fin_cases i <;> norm_num [P, Matrix.mulVec, dotProduct, Fin.sum_univ_two, twiceFirst]
  refine ⟨LinearMap.mem_range.mpr ⟨twiceFirst, hc⟩, P, ?_, ?_⟩
  · have hPP : P * P = P := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [P, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hPP, hPP]
  · rw [hc]
    norm_num [dotProduct, Fin.sum_univ_two, twiceFirst]

-- Nonsymmetric generalized inverses also give the very same variance.
example (a b z : ℝ) :
    twiceFirst ⬝ᵥ ((!![1, a; b, z] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ twiceFirst) = 4 := by
  apply first_variance.eq_of_innerInverse
  · rw [first_gram]; exact Matrix.IsSymm.ext fun i j => by fin_cases i <;> fin_cases j <;> rfl
  · rw [first_gram]
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, Matrix.mul_apply, Fin.sum_univ_two]

/-- The other point mass cannot estimate the first contrast, at any variance. -/
private lemma second_no_variance : ¬ ∃ q, HasVariance (gram axes secondMass) twiceFirst q := by
  rintro ⟨q, hr, _⟩
  obtain ⟨v, hv⟩ := LinearMap.mem_range.mp hr
  have h := congrFun hv 0
  norm_num [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, gram, Fin.sum_univ_two,
    Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, axes, secondMass, twiceFirst] at h

private lemma transfer {c : Ax} (hc : c ≠ 0)
    (hr : IsGreatest {u : ℝ | u • c ∈ elfvingSet axes} (1 / 2)) :
    IsLeast {q : ℝ | ∃ w, Prob w ∧ HasVariance (gram axes w) c q} 4 ∧
    ∀ w, Prob w → (HasVariance (gram axes w) c 4 ↔ Signed axes w c (1 / 2)) := by
  obtain ⟨t, _, ht, hmin, hiff⟩ := ElfvingDesign.elfving axes axes_span c hc
  have heq := ht.unique hr
  subst t
  rw [show ((1 / 2 : ℝ)⁻¹ ^ 2) = 4 by norm_num] at hmin hiff
  exact ⟨hmin, hiff⟩

example :
    IsGreatest {u : ℝ | u • twiceFirst ∈ elfvingSet axes} (1 / 2) ∧
    IsLeast {q : ℝ | ∃ w, Prob w ∧ HasVariance (gram axes w) twiceFirst q} 4 ∧
    (gram axes firstMass).det = 0 ∧ Prob firstMass ∧
    HasVariance (gram axes firstMass) twiceFirst 4 ∧
    (∀ w, Prob w → (HasVariance (gram axes w) twiceFirst 4 ↔ w = firstMass)) ∧
    Prob secondMass ∧ ¬ ∃ q, HasVariance (gram axes secondMass) twiceFirst q := by
  have hc : twiceFirst ≠ 0 := by
    intro h
    have h₀ := congrFun h 0
    norm_num [twiceFirst] at h₀
  obtain ⟨hmin, hiff⟩ := transfer hc first_radius
  have char (w) (hw : Prob w) := (hiff w hw).trans (first_signed hw)
  exact ⟨first_radius, hmin, first_singular, first_prob, first_variance, char,
    second_prob, second_no_variance⟩

example :
    IsGreatest {u : ℝ | u • difference ∈ elfvingSet axes} (1 / 2) ∧
    IsLeast {q : ℝ | ∃ w, Prob w ∧ HasVariance (gram axes w) difference q} 4 ∧
    Prob balanced ∧ HasVariance (gram axes balanced) difference 4 ∧
    ∀ w, Prob w → (HasVariance (gram axes w) difference 4 ↔ w = balanced) := by
  have hc : difference ≠ 0 := by
    intro h
    have h₀ := congrFun h 0
    norm_num [difference] at h₀
  obtain ⟨hmin, hiff⟩ := transfer hc mixed_radius
  have char (w) (hw : Prob w) := (hiff w hw).trans (mixed_signed hw)
  exact ⟨mixed_radius, hmin, balanced_prob, (char _ balanced_prob).2 rfl, char⟩

end ElfvingExamples
