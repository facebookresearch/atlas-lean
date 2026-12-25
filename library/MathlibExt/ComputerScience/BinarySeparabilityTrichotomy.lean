/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Affine.AddTorsorBases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Separability trichotomy for binary data

`Cslib.MachineLearning.BinarySeparability.signedVec` defines signed feature vectors.
`Cslib.MachineLearning.BinarySeparability.IsCompletelySeparable`,
`Cslib.MachineLearning.BinarySeparability.IsQuasiSeparated`, and
`Cslib.MachineLearning.BinarySeparability.HasStrictOverlap` describe the three separation cases.

## Main results

`Cslib.MachineLearning.BinarySeparability.binary_separability_trichotomy` proves that, for
`d ≥ 1` and `n ≥ 1`, binary labels and features spanning the ambient Euclidean space give exactly
one of these cases, and that strict overlap is equivalent to the origin lying in the ordinary
interior of the convex hull of the signed feature vectors. The proof uses convex separation,
the Fréchet–Riesz representation, and the full affine span after establishing hull membership.

## References

* A. Albert and J. A. Anderson, *On the existence of maximum likelihood estimates in logistic
  regression models*, Biometrika 71(1) (1984), 1–10, §2 (background on logistic separation;
  not read; unverified), https://doi.org/10.1093/biomet/71.1.1.
* Z. Ji and M. Telgarsky, *The implicit bias of gradient descent on nonseparable data*,
  COLT 2019, PMLR 99, 1772–1798, §2, pp. 1774–1776 (background on signed margins and
  separable-data decomposition), https://proceedings.mlr.press/v99/ji19a.html.
-/

@[expose] public section

set_option autoImplicit false

open scoped InnerProductSpace

namespace Cslib.MachineLearning.BinarySeparability

/-- The signed feature vector `z i = (y i) • x i`. -/
def signedVec (d n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) (i : Fin n) : EuclideanSpace ℝ (Fin d) :=
  (y i) • (x i)

/-- Complete linear separability: some weight vector gives every example a
strictly positive signed margin. -/
def IsCompletelySeparable (d n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) : Prop :=
  ∃ w, ∀ i, 0 < (y i) * ⟪w, x i⟫_ℝ

/-- Quasi-complete separation: the dataset is not completely linearly separable,
yet some nonzero weight vector gives every example a nonnegative signed margin. -/
def IsQuasiSeparated (d n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) : Prop :=
  ¬ IsCompletelySeparable d n x y ∧ ∃ w ≠ 0, ∀ i, 0 ≤ (y i) * ⟪w, x i⟫_ℝ

/-- Strict overlap: every nonzero weight vector gives some example a strictly
negative signed margin. -/
def HasStrictOverlap (d n : ℕ) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (y : Fin n → ℝ) : Prop :=
  ∀ w ≠ 0, ∃ i, (y i) * ⟪w, x i⟫_ℝ < 0

/-- **Separability trichotomy for binary data.** Let `d ≥ 1` and `n ≥ 1`. For `n` observations with
features spanning `ℝ ^ d` and labels in `{−1, +1}`, exactly one of complete linear separability,
quasi-complete separation, and strict overlap holds.
Moreover, strict overlap holds if and only if the origin lies in the interior of
the convex hull of the signed feature vectors `z i = (y i) • x i`.

The statement assumes that the feature vectors span the ambient space. The equivalence between
strict overlap and membership of the origin in the ordinary interior of the convex hull of the
signed feature vectors is derived here in Lean.

Source: A. Albert and J. A. Anderson, *On the existence of maximum likelihood estimates in logistic
regression models*, Biometrika 71(1) (1984), 1–10, §2 (background on logistic separation;
not read; unverified), https://doi.org/10.1093/biomet/71.1.1.

Source: Z. Ji and M. Telgarsky, *The implicit bias of gradient descent on nonseparable data*,
COLT 2019, PMLR 99, 1772–1798, §2, pp. 1774–1776 (background on signed margins and
separable-data decomposition; the ordinary-interior equivalence is derived here),
https://proceedings.mlr.press/v99/ji19a.html. -/
public theorem binary_separability_trichotomy
    (d n : ℕ) (hd : 1 ≤ d) (hn : 1 ≤ n)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (hy : ∀ i, y i = 1 ∨ y i = -1)
    (hspan : Submodule.span ℝ (Set.range x) = ⊤) :
    ((IsCompletelySeparable d n x y ∧
        ¬ IsQuasiSeparated d n x y ∧ ¬ HasStrictOverlap d n x y) ∨
      (¬ IsCompletelySeparable d n x y ∧
        IsQuasiSeparated d n x y ∧ ¬ HasStrictOverlap d n x y) ∨
      (¬ IsCompletelySeparable d n x y ∧
        ¬ IsQuasiSeparated d n x y ∧ HasStrictOverlap d n x y)) ∧
    (HasStrictOverlap d n x y ↔
      0 ∈ interior (convexHull ℝ (Set.range (signedVec d n x y)))) := by
  classical
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  let d := 1 + k
  have hnot : (∃ w ≠ 0, ∀ i, 0 ≤ (y i) * ⟪w, x i⟫_ℝ) ↔
      ¬ HasStrictOverlap d n x y := by
    constructor
    · rintro ⟨w, hw, hm⟩ ho
      obtain ⟨i, hi⟩ := ho w hw
      exact hi.not_ge (hm i)
    · intro ho
      unfold HasStrictOverlap at ho
      push Not at ho
      exact ho
  have hcno : IsCompletelySeparable d n x y → ¬ HasStrictOverlap d n x y := by
    rintro ⟨w, hm⟩
    have hw : w ≠ 0 := by
      intro hw
      have hi := hm ⟨0, hn⟩
      simp [hw] at hi
    exact hnot.mp ⟨w, hw, fun i => (hm i).le⟩
  constructor
  · by_cases hc : IsCompletelySeparable d n x y
    · exact Or.inl ⟨hc, fun hq => hq.1 hc, hcno hc⟩
    · by_cases ho : HasStrictOverlap d n x y
      · exact Or.inr (Or.inr ⟨hc, fun hq => hnot.mp hq.2 ho, ho⟩)
      · exact Or.inr (Or.inl ⟨hc, ⟨hc, hnot.mpr ho⟩, ho⟩)
  · constructor
    · intro ho
      have hzero : (0 : EuclideanSpace ℝ (Fin d)) ∈
          convexHull ℝ (Set.range (signedVec d n x y)) := by
        by_contra hz
        obtain ⟨f, c, hc, hf⟩ := geometric_hahn_banach_point_closed
          (convex_convexHull ℝ _) ((Set.finite_range _).isClosed_convexHull (𝕜 := ℝ)) hz
        let w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm f
        have hm : ∀ i, 0 < ⟪w, signedVec d n x y i⟫_ℝ := by
          intro i
          have hc0 : 0 < c := by simpa using hc
          simpa [w] using hc0.trans (hf _ (subset_convexHull ℝ _ (Set.mem_range_self i)))
        have hw : w ≠ 0 := by
          intro hw
          have hi := hm ⟨0, hn⟩
          simp [hw] at hi
        obtain ⟨i, hi⟩ := ho w hw
        exact (hm i).not_ge (by simpa [signedVec, real_inner_smul_right] using hi.le)
      have hs : Submodule.span ℝ (Set.range (signedVec d n x y)) = ⊤ := by
        apply top_unique
        rw [← hspan]
        apply Submodule.span_le.mpr
        rintro _ ⟨i, rfl⟩
        have hi : signedVec d n x y i ∈ Submodule.span ℝ
            (Set.range (signedVec d n x y)) :=
          Submodule.subset_span (Set.mem_range_self i)
        rcases hy i with hyi | hyi
        · simpa [signedVec, hyi] using hi
        · simpa [signedVec, hyi] using (Submodule.span ℝ
            (Set.range (signedVec d n x y))).neg_mem hi
      have ha : affineSpan ℝ (Set.range (signedVec d n x y)) = ⊤ := by
        rw [affineSpan_eq_span_of_zero_mem
          (convexHull_subset_affineSpan (Set.range (signedVec d n x y)) hzero), hs]
        rfl
      have hint := interior_convexHull_nonempty_iff_affineSpan_eq_top.mpr ha
      by_contra hz
      obtain ⟨f, hfne, hf⟩ := geometric_hahn_banach_of_nonempty_interior_point
        (convex_convexHull ℝ _) hz hint
      let w := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (-f)
      have hw : w ≠ 0 := by
        intro hw
        apply hfne
        have hf0 : -f = 0 := by
          simpa [w] using congrArg (InnerProductSpace.toDual ℝ
            (EuclideanSpace ℝ (Fin d))) hw
        simpa using hf0
      obtain ⟨i, hi⟩ := ho w hw
      have hm : 0 ≤ ⟪w, signedVec d n x y i⟫_ℝ := by
        have hf0 : f (signedVec d n x y i) ≤ 0 := by
          simpa using hf _ (subset_convexHull ℝ _ (Set.mem_range_self i))
        simpa [w] using neg_nonneg.mpr hf0
      exact hi.not_ge (by simpa [signedVec, real_inner_smul_right] using hm)
    · intro hz
      by_contra ho
      obtain ⟨w, hw, hm⟩ := hnot.mpr ho
      have hhalf : convexHull ℝ (Set.range (signedVec d n x y)) ⊆
          {v | 0 ≤ ⟪w, v⟫_ℝ} := by
        apply convexHull_min _ (convex_halfSpace_ge (innerSL ℝ w).isLinear 0)
        rintro _ ⟨i, rfl⟩
        simpa [signedVec, real_inner_smul_right] using hm i
      obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz)
      let a : ℝ := ε / (2 * ‖w‖)
      have hnw : 0 < ‖w‖ := norm_pos_iff.mpr hw
      have ha : 0 < a := by dsimp [a]; positivity
      have hv : ‖(-a) • w‖ < ε := by
        rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos ha]
        dsimp [a]
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < 2 * ‖w‖)]
        nlinarith
      have hmem : (-a) • w ∈ convexHull ℝ (Set.range (signedVec d n x y)) :=
        hball (by simpa [Metric.mem_ball, dist_zero_right] using hv)
      have hinner := hhalf hmem
      change 0 ≤ ⟪w, (-a) • w⟫_ℝ at hinner
      rw [real_inner_smul_right] at hinner
      have hpos := real_inner_self_pos.mpr hw
      nlinarith

end Cslib.MachineLearning.BinarySeparability
