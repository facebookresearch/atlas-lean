/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Gaussian elastic-net regression with an unpenalized intercept

A finite design matrix and response vector determine a least-squares criterion with a mixture
of squared and absolute slope penalties. The input matrix is used as supplied, without centering
or scaling its columns. With a nonempty sample, positive penalty weight and `0 ≤ α < 1`, the
criterion attains a unique minimum jointly in the intercept and slopes, even for singular designs.

## References

* H. Zou and T. Hastie, “Regularization and variable selection via the elastic net”,
  *Journal of the Royal Statistical Society: Series B* 67 (2005), 301–320.
* J. Friedman, T. Hastie and R. Tibshirani, “Regularization Paths for Generalized Linear Models
  via Coordinate Descent”, *Journal of Statistical Software* 33 (2010), §2, equations (1)–(2).
  <https://doi.org/10.18637/jss.v033.i01>.
-/

@[expose] public section

open Set Matrix

namespace MathlibExt.Probability.Statistics.ElasticNet

variable {ι : Type*} [Fintype ι]

/-- For a finite feature set, the affine score at a row `x` with intercept `c` and slopes `b` is
`c + x ⬝ᵥ b = c + ∑ j, x j * b j`. -/
noncomputable def linearScore (θ : ℝ × (ι → ℝ)) (x : ι → ℝ) : ℝ := θ.1 + x ⬝ᵥ θ.2

/-- For any real mixing parameter `α` and slopes `b` indexed by a finite feature set,
`Pα(b) = ((1 − α)/2) ∑ j, (b j)² + α ∑ j, |b j|`. No intercept enters the penalty. -/
noncomputable def elasticNetPenalty (α : ℝ) (b : ι → ℝ) : ℝ :=
  ((1 - α) / 2) * ∑ j, (b j) ^ 2 + α * ∑ j, |b j|

/-- For a real design matrix `X` with `N` rows and finitely many features, responses `y`, and
real weights `lam, α`, the raw-scale criterion at an intercept `c` and slopes `b` is
`(1/(2N)) ∑ i, (y i − (c + (X *ᵥ b) i))² + lam * Pα(b)`, with `Pα` the elastic-net penalty.
The intercept is unpenalized. If `N = 0`, division by zero gives `1/(2N) = 0`: the loss vanishes
and only `lam * Pα(b)` remains. -/
noncomputable def elasticNetObjective {N : ℕ} (X : Matrix (Fin N) ι ℝ) (y : Fin N → ℝ)
    (lam α : ℝ) (θ : ℝ × (ι → ℝ)) : ℝ :=
  (1 / (2 * N)) * ∑ i, (y i - linearScore θ (X i)) ^ 2 + lam * elasticNetPenalty α θ.2

private theorem linearScore_mix (p q : ℝ × (ι → ℝ)) (x : ι → ℝ) (u v : ℝ) :
    linearScore (u • p + v • q) x = u * linearScore p x + v * linearScore q x := by
  change u * p.1 + v * q.1 + ∑ j, x j * (u * p.2 j + v * q.2 j) = _
  simp only [linearScore, dotProduct, mul_add, mul_left_comm (x _) u, mul_left_comm (x _) v,
    Finset.sum_add_distrib, Finset.mul_sum]
  ring

private theorem squares_mix (f g : ι → ℝ) {u v : ℝ} (huv : u + v = 1) :
    ∑ i, (u * f i + v * g i) ^ 2 = u * ∑ i, (f i) ^ 2 + v * ∑ i, (g i) ^ 2 -
      u * v * ∑ i, (f i - g i) ^ 2 := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [show v = 1 - u by linarith]
  ring

private theorem abs_mix (f g : ι → ℝ) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∑ i, |u * f i + v * g i| ≤ u * ∑ i, |f i| + v * ∑ i, |g i| := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simpa only [abs_mul, abs_of_nonneg hu, abs_of_nonneg hv] using abs_add_le (u * f i) (v * g i)

private noncomputable def curvature {N : ℕ} (X : Matrix (Fin N) ι ℝ) (lam α : ℝ)
    (p q : ℝ × (ι → ℝ)) : ℝ :=
  (1 / (2 * N)) * ∑ i, (linearScore p (X i) - linearScore q (X i)) ^ 2 +
    lam * ((1 - α) / 2) * ∑ j, (p.2 j - q.2 j) ^ 2

private theorem objective_gap {N : ℕ} (X : Matrix (Fin N) ι ℝ) (y : Fin N → ℝ)
    {lam α u v : ℝ} (hl : 0 ≤ lam) (hα : 0 ≤ α) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v = 1)
    (p q : ℝ × (ι → ℝ)) :
    elasticNetObjective X y lam α (u • p + v • q) + u * v * curvature X lam α p q ≤
      u * elasticNetObjective X y lam α p + v * elasticNetObjective X y lam α q := by
  let r (θ : ℝ × (ι → ℝ)) (i : Fin N) := y i - linearScore θ (X i)
  have hr (i : Fin N) : r (u • p + v • q) i = u * r p i + v * r q i := by
    dsimp [r]; rw [linearScore_mix]; linear_combination -(y i) * huv
  have hd (i : Fin N) : (r p i - r q i) ^ 2 = (linearScore p (X i) - linearScore q (X i)) ^ 2 := by
    dsimp [r]; ring
  unfold elasticNetObjective elasticNetPenalty curvature
  change (1 / (2 * N)) * ∑ i, r (u • p + v • q) i ^ 2 +
    lam * (((1 - α) / 2) * ∑ j, (u * p.2 j + v * q.2 j) ^ 2 +
      α * ∑ j, |u * p.2 j + v * q.2 j|) + _ ≤ _
  simp_rw [hr]
  rw [squares_mix (r p) (r q) huv, squares_mix p.2 q.2 huv]
  simp_rw [hd]
  dsimp [r]
  linarith only [mul_le_mul_of_nonneg_left (abs_mix p.2 q.2 hu hv) (mul_nonneg hl hα)]

private theorem curvature_nonneg {N : ℕ} (X : Matrix (Fin N) ι ℝ) {lam α : ℝ}
    (hl : 0 ≤ lam) (hα : α ≤ 1) (p q : ℝ × (ι → ℝ)) : 0 ≤ curvature X lam α p q := by
  unfold curvature
  have : 0 ≤ 1 - α := sub_nonneg.mpr hα
  positivity

private theorem curvature_pos {N : ℕ} (hN : 0 < N) (X : Matrix (Fin N) ι ℝ) {lam α : ℝ}
    (hl : 0 < lam) (hα : α < 1) (p q : ℝ × (ι → ℝ)) (hpq : p ≠ q) :
    0 < curvature X lam α p q := by
  have hN' : 0 < (N : ℝ) := by exact_mod_cast hN
  have hα' : 0 < 1 - α := sub_pos.mpr hα
  unfold curvature
  by_cases h : p.2 = q.2
  · have hi : p.1 ≠ q.1 := fun hh => hpq (Prod.ext hh h)
    have hs (i : Fin N) : linearScore p (X i) - linearScore q (X i) = p.1 - q.1 := by
      simp [linearScore, h]
    have hpos : 0 < ∑ i, (linearScore p (X i) - linearScore q (X i)) ^ 2 :=
      Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨⟨0, hN⟩, Finset.mem_univ _, by
        rw [hs]; exact sq_pos_of_ne_zero (sub_ne_zero.mpr hi)⟩
    exact add_pos_of_pos_of_nonneg (mul_pos (by positivity) hpos) (by positivity)
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    have hpos : 0 < ∑ i, (p.2 i - q.2 i) ^ 2 := Finset.sum_pos' (fun _ _ => sq_nonneg _)
      ⟨j, Finset.mem_univ _, sq_pos_of_ne_zero (sub_ne_zero.mpr hj)⟩
    exact add_pos_of_nonneg_of_pos (by positivity) (mul_pos (by positivity) hpos)

/-- For any real design and response with finitely many features, `0 ≤ lam` and `0 ≤ α ≤ 1`,
the Gaussian elastic-net objective is jointly convex in the intercept and slopes. This includes
both the ridge (`α = 0`) and lasso (`α = 1`) endpoints and allows an empty sample. -/
theorem convexOn_elasticNetObjective {N : ℕ} (X : Matrix (Fin N) ι ℝ) (y : Fin N → ℝ)
    {lam α : ℝ} (hl : 0 ≤ lam) (hα : α ∈ Icc (0 : ℝ) 1) :
    ConvexOn ℝ univ (elasticNetObjective X y lam α) := by
  refine ⟨convex_univ, fun p _ q _ u v hu hv huv => ?_⟩
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hu hv)
    (curvature_nonneg X hl hα.2 p q))).trans (objective_gap X y hl hα.1 hu hv huv p q)

/-- For any real design and response with `0 < N` observations and finitely many features,
if `0 < lam` and `0 ≤ α < 1`, the Gaussian elastic-net objective is strictly convex jointly in
the intercept and slopes. No rank assumption on the design is needed. -/
theorem strictConvexOn_elasticNetObjective {N : ℕ} (hN : 0 < N) (X : Matrix (Fin N) ι ℝ)
    (y : Fin N → ℝ) {lam α : ℝ} (hl : 0 < lam) (hα : α ∈ Ico (0 : ℝ) 1) :
    StrictConvexOn ℝ univ (elasticNetObjective X y lam α) := by
  refine ⟨convex_univ, fun p _ q _ hpq u v hu hv huv => ?_⟩
  have hgap := mul_pos (mul_pos hu hv) (curvature_pos hN X hl hα.2 p q hpq)
  exact (lt_add_of_pos_right _ hgap).trans_le (objective_gap X y hl.le hα.1 hu.le hv.le huv p q)


private theorem sublevel_sq_bounds {N : ℕ} (X : Matrix (Fin N) ι ℝ) (y : Fin N → ℝ)
    {lam α C : ℝ} (hl : 0 < lam) (hα : α ∈ Ico (0 : ℝ) 1) {θ : ℝ × (ι → ℝ)}
    (hθ : elasticNetObjective X y lam α θ ≤ C) :
    (1 / (2 * N)) * ∑ i, (y i - linearScore θ (X i)) ^ 2 ≤ C ∧
      (lam * ((1 - α) / 2)) * ∑ j, θ.2 j ^ 2 ≤ C := by
  have hR : 0 ≤ (1 / (2 * (N : ℝ))) * ∑ i, (y i - linearScore θ (X i)) ^ 2 := by positivity
  have hmix : 0 < 1 - α := sub_pos.mpr hα.2
  have hB : 0 ≤ (lam * ((1 - α) / 2)) * ∑ j, θ.2 j ^ 2 := by positivity
  have hL : 0 ≤ lam * α * ∑ j, |θ.2 j| := mul_nonneg (mul_nonneg hl.le hα.1) (by positivity)
  unfold elasticNetObjective elasticNetPenalty at hθ
  constructor <;> linarith only [hθ, hR, hB, hL]

private theorem coord_abs_bound (v : ι → ℝ) {w C : ℝ} (hw : 0 < w)
    (hv : w * ∑ k, v k ^ 2 ≤ C) (k : ι) : |v k| ≤ Real.sqrt (C / w) := by
  have h := Finset.single_le_sum (fun j _ => sq_nonneg (v j)) (Finset.mem_univ k)
  rw [← Real.sqrt_sq_eq_abs]
  apply Real.sqrt_le_sqrt ((le_trans h) ((le_div_iff₀ hw).mpr _))
  simpa only [mul_comm w] using hv

private theorem intercept_abs_bound (θ : ℝ × (ι → ℝ)) (x : ι → ℝ)
    (y B R : ℝ) (hb : ∀ j, |θ.2 j| ≤ B) (hr : |y - linearScore θ x| ≤ R) :
    |θ.1| ≤ |y| + R + ∑ j, B * |x j| := by
  have hdot : |∑ j, x j * θ.2 j| ≤ ∑ j, B * |x j| :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_right (hb j) (abs_nonneg _))
  calc
    |θ.1| = |(y - (y - linearScore θ x)) - ∑ j, x j * θ.2 j| := by
      congr 1; unfold linearScore dotProduct; ring
    _ ≤ |y - (y - linearScore θ x)| + |∑ j, x j * θ.2 j| := abs_sub _ _
    _ ≤ (|y| + |y - linearScore θ x|) + ∑ j, B * |x j| := add_le_add (abs_sub _ _) hdot
    _ ≤ _ := by linarith

private theorem continuous_objective {N : ℕ} (X : Matrix (Fin N) ι ℝ) (y : Fin N → ℝ)
    (lam α : ℝ) : Continuous (elasticNetObjective X y lam α) := by
  unfold elasticNetObjective elasticNetPenalty linearScore dotProduct
  fun_prop

private theorem isCompact_objective_sublevel {N : ℕ} (hN : 0 < N) (X : Matrix (Fin N) ι ℝ)
    (y : Fin N → ℝ) {lam α : ℝ} (hl : 0 < lam) (hα : α ∈ Ico (0 : ℝ) 1) (C : ℝ) :
    IsCompact {θ | elasticNetObjective X y lam α θ ≤ C} := by
  let i : Fin N := ⟨0, hN⟩
  let B := Real.sqrt (C / (lam * ((1 - α) / 2)))
  let R := Real.sqrt (C / (1 / (2 * (N : ℝ))))
  let A := |y i| + R + ∑ j, B * |X i j|
  have hbox : IsCompact (Icc (-A) A ×ˢ {b : ι → ℝ | ∀ j, b j ∈ Icc (-B) B}) :=
    isCompact_Icc.prod (isCompact_pi_infinite fun _ => isCompact_Icc)
  apply hbox.of_isClosed_subset (isClosed_le (continuous_objective X y lam α) continuous_const)
  intro θ hθ
  obtain ⟨hr, hb⟩ := sublevel_sq_bounds X y hl hα hθ
  have hmix : 0 < 1 - α := sub_pos.mpr hα.2
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hb' : ∀ j, |θ.2 j| ≤ B := coord_abs_bound θ.2 (by positivity) hb
  have hr' := coord_abs_bound (fun k => y k - linearScore θ (X k)) (by positivity) hr i
  exact ⟨abs_le.mp (intercept_abs_bound θ (X i) (y i) B R hb' hr'), fun j => abs_le.mp (hb' j)⟩

/-- For any real design matrix and response with `0 < N` observations and finitely many features,
if `0 < lam` and `0 ≤ α < 1`, exactly one intercept-and-slope pair globally minimizes the raw-scale
Gaussian elastic-net objective. No rank assumption on the design is needed. -/
theorem existsUnique_isMinOn_elasticNetObjective {N : ℕ} (hN : 0 < N) (X : Matrix (Fin N) ι ℝ)
    (y : Fin N → ℝ) {lam α : ℝ} (hl : 0 < lam) (hα : α ∈ Ico (0 : ℝ) 1) :
    ∃! θ, IsMinOn (elasticNetObjective X y lam α) univ θ := by
  let f := elasticNetObjective X y lam α
  let s := {θ | f θ ≤ f 0}
  have hs : IsCompact s := isCompact_objective_sublevel hN X y hl hα (f 0)
  have hz : 0 ∈ s := (le_rfl : f 0 ≤ f 0)
  obtain ⟨p, hp, hmin⟩ := hs.exists_isMinOn ⟨0, hz⟩ (continuous_objective X y lam α).continuousOn
  have hglob : IsMinOn f univ p := isMinOn_iff.mpr fun q _ => by
    by_cases hq : q ∈ s
    · exact isMinOn_iff.mp hmin q hq
    · exact le_trans hp (le_of_not_ge hq)
  exact ⟨p, hglob, fun q hq =>
    (strictConvexOn_elasticNetObjective hN X y hl hα).eq_of_isMinOn hq hglob trivial trivial⟩

/-- If the finite feature type is nonempty and `0 < α`, the elastic-net penalty on the slopes is
not differentiable at `b = 0`. This conclusion needs no upper bound on `α`. -/
theorem not_differentiableAt_elasticNetPenalty [Nonempty ι] {α : ℝ} (hα : 0 < α) :
    ¬ DifferentiableAt ℝ (elasticNetPenalty (ι := ι) α) 0 := by
  classical
  intro h
  let j : ι := Classical.arbitrary ι
  let line (s : ℝ) (k : ι) := if k = j then s else 0
  have hline : DifferentiableAt ℝ line 0 := differentiableAt_pi.mpr fun k => by
    by_cases hk : k = j <;> simp [line, hk]
  have h0 : line 0 = 0 := by ext; simp [line]
  have hc := (h0 ▸ h : DifferentiableAt ℝ (elasticNetPenalty α) (line 0)).comp 0 hline
  have heq : elasticNetPenalty α ∘ line = fun s => (1 - α) / 2 * s ^ 2 + α * |s| := by
    funext s
    simp [elasticNetPenalty, line, apply_ite, abs_zero]
  rw [heq] at hc
  have hquad : DifferentiableAt ℝ (fun s : ℝ => (1 - α) / 2 * s ^ 2) 0 := by fun_prop
  apply not_differentiableAt_abs_zero
  simpa [Pi.sub_def, hα.ne'] using (hc.sub hquad).div_const α

end MathlibExt.Probability.Statistics.ElasticNet
