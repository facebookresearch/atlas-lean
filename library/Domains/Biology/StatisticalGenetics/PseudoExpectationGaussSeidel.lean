/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.MixedModelEquations
public import MathlibExt.Probability.Statistics.ElasticNet
public import Mathlib.Analysis.Convex.Function
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Real.Sqrt
import MathlibExt.LinearAlgebra.Matrix.Centering
import MathlibExt.LinearAlgebra.Matrix.StrictConvexQuadratic

/-!
# Gauss–Seidel sweeps for ridge regression with an intercept

For fixed positive variances, completing a square gives both the coordinate minimizer and
its exact decrease in the objective. For a nonempty sample, fixed positive variances, and an
initial state whose stored residual equals the regression residual, an unchanged objective after a
complete sweep implies that every coordinate is stationary. Compactness then gives convergence even
when successive permutations differ.

## References

* [A. Xavier, D. Runcie and D. Habier, *Megavariate methods capture complex
  genotype-by-environment interactions*][xavier2025megavariate].
-/

namespace WantedExt.Biology.PseudoExpectationGaussSeidelWanted

open Matrix Set Filter
open scoped Topology
open MathlibExt.Probability.Statistics.ElasticNet
open MathlibExt.Biology.StatisticalGenetics.MixedModel

@[expose] public section

/-- Intercept, marker effects, and the maintained residual in an SNP-BLUP iteration. -/
structure State (n p : ℕ) where
  intercept : ℝ
  effects : Fin p → ℝ
  residual : Fin n → ℝ

/-- Residual of the unpenalized-intercept regression model. -/
noncomputable def residual {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (θ : ℝ × (Fin p → ℝ)) : Fin n → ℝ :=
  fun i => y i - linearScore θ (Z i)

/-- The ridge endpoint of the existing elastic-net criterion, scaled to the source's `Q`.
For `n > 0` this is the residual sum of squares plus `lam` times the squared marker norm. -/
noncomputable def objective {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam : ℝ) (θ : ℝ × (Fin p → ℝ)) : ℝ :=
  (2 * n : ℝ) * elasticNetObjective Z y (lam / n) 0 θ

/-- Equations (34)–(35): update one marker and its contribution to the stored residual.
With $z_j$ the $j$-th column of $Z$, the effect $\beta_j$ becomes
$b = (z_j^\top r + \beta_j z_j^\top z_j)/(z_j^\top z_j + \lambda)$, the other effects and the
intercept are unchanged, and the residual $r$ becomes $r - z_j (b - \beta_j)$. These are
equations (34)–(35) of Xavier, Runcie and Habier (2024), where
$\lambda = \hat\sigma_e^2/\hat\sigma_\beta^2 > 0$; here $\lambda$ is any real number. -/
noncomputable def markerStep {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (lam : ℝ) (j : Fin p) (s : State n p) : State n p :=
  let d := ∑ i, Z i j ^ 2
  let b := ((∑ i, Z i j * s.residual i) + s.effects j * d) / (d + lam)
  ⟨s.intercept, Function.update s.effects j b,
    fun i => s.residual i - Z i j * (b - s.effects j)⟩

/-- Intercept update followed by its residual update, after equations (36)–(37) of Xavier,
Runcie and Habier (2024): the intercept $\mu$ becomes $\mu' = \mu + n^{-1} \sum_i r_i$, the
marker effects are unchanged, and the residual $r$ becomes $r - (\mu' - \mu)\mathbf{1}$. -/
noncomputable def interceptStep {n p : ℕ} (s : State n p) : State n p :=
  let μ := s.intercept + (∑ i, s.residual i) / n
  ⟨μ, s.effects, fun i => s.residual i - (μ - s.intercept)⟩

/-- A sweep visits every marker once in the supplied permutation, then the intercept. -/
noncomputable def sweep {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (order : Equiv.Perm (Fin p)) (s : State n p) : State n p :=
  interceptStep ((List.finRange p).foldl (fun t j => markerStep Z lam (order j) t) s)

/-- Fixed-variance iterates; each sweep may use a different marker permutation. -/
noncomputable def iterates {n p : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (orders : ℕ → Equiv.Perm (Fin p)) (s : State n p) : ℕ → State n p
  | 0 => s
  | k + 1 => sweep Z lam (orders k) (iterates Z lam orders s k)

/-- Fixed-effect absorption matrix `S = I - X (Xᵀ X)⁻¹ Xᵀ`.
Its projection interpretation requires `Xᵀ X` to be invertible. -/
noncomputable def absorption {n q : ℕ} (X : Matrix (Fin n) (Fin q) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  1 - X * (Xᵀ * X)⁻¹ * Xᵀ

/-- Equations (32)–(33) of Xavier, Runcie and Habier (2024), in marker-variance,
residual-variance order: with $S$ the absorption matrix of $X$,
$\hat\sigma_\beta^2 = (Z^\top S y)^\top \beta / \operatorname{tr}(Z^\top S Z)$ and
$\hat\sigma_e^2 = y^\top r/(n - 1)$, where $\beta$ and $r$ are the state's marker effects and
residual.
The source uses these pseudo-expectation estimates to approximate REML. Their statistical
interpretation requires `n > 1` and a positive marker-variance denominator. -/
noncomputable def pseudoVariances {n p q : ℕ} (X : Matrix (Fin n) (Fin q) ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (s : State n p) : ℝ × ℝ :=
  (((Zᵀ *ᵥ (absorption X *ᵥ y)) ⬝ᵥ s.effects) / (Zᵀ * absorption X * Z).trace,
    (y ⬝ᵥ s.residual) / (n - 1 : ℝ))

/-- One sweep at the supplied variance ratio, followed by pseudo-expectation re-estimation. -/
noncomputable def pseudoSweep {n p q : ℕ} (X : Matrix (Fin n) (Fin q) ℝ)
    (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (σβ2 σe2 : ℝ)
    (order : Equiv.Perm (Fin p)) (s : State n p) : State n p × (ℝ × ℝ) :=
  let t := sweep Z (σe2 / σβ2) order s
  (t, pseudoVariances X Z y t)

/-- Marker design for responses indexed by individual/environment observations.
An effect vector has one entry per environment; a row selects its own environment. -/
noncomputable def environmentDesign {n p K : ℕ} (Z : Matrix (Fin n) (Fin p) ℝ)
    (env : Fin n → Fin K) (j : Fin p) : Matrix (Fin n) (Fin K) ℝ :=
  fun i k => if env i = k then Z i j else 0

/-- The `K × K` mixed-model block update for one marker:
$b \mapsto (W^\top R^{-1} W + G^{-1})^{-1} (W^\top R^{-1} r + W^\top R^{-1} W b)$, the form of
equation (40) of Xavier, Runcie and Habier (2024), with $W$ the marker's environment design.
Here `R` is the response-error covariance and `G` the environment-effect covariance;
`r` is the current residual and `b` the current marker-effect vector. -/
noncomputable def blockMarkerStep {n K : ℕ} (W : Matrix (Fin n) (Fin K) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin K) (Fin K) ℝ)
    (r : Fin n → ℝ) (b : Fin K → ℝ) : Fin K → ℝ :=
  (Wᵀ * R⁻¹ * W + G⁻¹)⁻¹ *ᵥ
    ((Wᵀ * R⁻¹) *ᵥ r + (Wᵀ * R⁻¹ * W) *ᵥ b)

end

variable {n p : ℕ}

private theorem objective_eq (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) (lam : ℝ) (θ : ℝ × (Fin p → ℝ)) :
    objective Z y lam θ = (∑ i, residual Z y θ i ^ 2) + lam * ∑ j, θ.2 j ^ 2 := by
  have h : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  simp [objective, elasticNetObjective, elasticNetPenalty, residual]
  field_simp

private noncomputable def fit (Z : Matrix (Fin n) (Fin p) ℝ) (v : ℝ × (Fin p → ℝ)) : Fin n → ℝ :=
  fun i => linearScore v (Z i)

private noncomputable def grad (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (θ v : ℝ × (Fin p → ℝ)) : ℝ :=
  fit Z v ⬝ᵥ residual Z y θ - lam * (v.2 ⬝ᵥ θ.2)

private noncomputable def curv (Z : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ)
    (v : ℝ × (Fin p → ℝ)) : ℝ := fit Z v ⬝ᵥ fit Z v + lam * (v.2 ⬝ᵥ v.2)

private theorem residual_line (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (θ v : ℝ × (Fin p → ℝ)) (a : ℝ) :
    residual Z y (θ + a • v) = residual Z y θ - a • fit Z v := by
  funext i
  change y i - ((θ.1 + a * v.1) + Z i ⬝ᵥ (θ.2 + a • v.2)) =
    y i - (θ.1 + Z i ⬝ᵥ θ.2) - a * (v.1 + Z i ⬝ᵥ v.2)
  rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
  ring

private theorem energy_line (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (θ v : ℝ × (Fin p → ℝ)) (a : ℝ) :
    objective Z y lam (θ + a • v) = objective Z y lam θ + curv Z lam v * a ^ 2 -
      2 * grad Z y lam θ v * a := by
  have hd (x : ℝ × (Fin p → ℝ)) : objective Z y lam x =
      residual Z y x ⬝ᵥ residual Z y x + lam * (x.2 ⬝ᵥ x.2) := by
    simp [objective_eq hn, dotProduct, sq]
  rw [hd, hd, residual_line]
  change _ + lam * ((θ.2 + a • v.2) ⬝ᵥ (θ.2 + a • v.2)) = _
  simp only [curv, grad, sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add,
    smul_dotProduct, dotProduct_smul, smul_eq_mul, dotProduct_comm (residual Z y θ) (fit Z v),
    dotProduct_comm θ.2 v.2]
  ring

private noncomputable def axis : Option (Fin p) → ℝ × (Fin p → ℝ)
  | none => (1, 0)
  | some j => (0, Pi.single j 1)

private theorem fit_marker (Z : Matrix (Fin n) (Fin p) ℝ) (j : Fin p) :
    fit Z (axis (some j)) = fun i => Z i j := by
  funext i
  simp [fit, linearScore, axis, dotProduct_single]

private theorem fit_intercept (Z : Matrix (Fin n) (Fin p) ℝ) :
    fit Z (axis none) = fun _ => 1 := by
  funext i
  simp [fit, linearScore, axis]

private theorem curv_marker (Z : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) (j : Fin p) :
    curv Z lam (axis (some j)) = (∑ i, Z i j ^ 2) + lam := by
  rw [curv, fit_marker]
  simp [axis, dotProduct, sq, Pi.single_apply]

private theorem curv_intercept (Z : Matrix (Fin n) (Fin p) ℝ) (lam : ℝ) :
    curv Z lam (axis none) = n := by
  rw [curv, fit_intercept]
  simp [axis, dotProduct]

private theorem grad_marker (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (θ : ℝ × (Fin p → ℝ)) (j : Fin p) : grad Z y lam θ (axis (some j)) =
      (∑ i, Z i j * residual Z y θ i) - lam * θ.2 j := by
  rw [grad, fit_marker]
  simp [axis, dotProduct, Pi.single_apply, ite_mul]

private theorem grad_intercept (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (θ : ℝ × (Fin p → ℝ)) : grad Z y lam θ (axis none) = ∑ i, residual Z y θ i := by
  rw [grad, fit_intercept]
  simp [axis, dotProduct]

private theorem curv_pos (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ) {lam : ℝ}
    (hl : 0 < lam) (c : Option (Fin p)) : 0 < curv Z lam (axis c) := by
  cases c with
  | none => rw [curv_intercept]; exact_mod_cast hn
  | some j =>
    rw [curv_marker]
    exact add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => sq_nonneg _) hl

private noncomputable def step (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (θ : ℝ × (Fin p → ℝ)) (c : Option (Fin p)) : ℝ × (Fin p → ℝ) :=
  θ + (grad Z y lam θ (axis c) / curv Z lam (axis c)) • axis c

-- Completing the square gives a strict decrease unless the coordinate is stationary.
private theorem coordinate_gap (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hl : 0 < lam) (θ : ℝ × (Fin p → ℝ)) (c : Option (Fin p)) (a : ℝ) :
    objective Z y lam (θ + a • axis c) - objective Z y lam (step Z y lam θ c) =
      curv Z lam (axis c) * (a - grad Z y lam θ (axis c) / curv Z lam (axis c)) ^ 2 := by
  rw [step, energy_line hn, energy_line hn]
  field_simp [(curv_pos hn Z hl c).ne']
  ring

private theorem descends (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hl : 0 < lam) (θ : ℝ × (Fin p → ℝ)) (c : Option (Fin p)) :
    objective Z y lam (step Z y lam θ c) ≤ objective Z y lam θ := by
  have h := coordinate_gap hn Z y hl θ c 0
  simp only [zero_smul, add_zero] at h
  exact sub_nonneg.mp (h.trans_ge (mul_nonneg (curv_pos hn Z hl c).le (sq_nonneg _)))

private theorem stationary_of_equal (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hl : 0 < lam) (θ : ℝ × (Fin p → ℝ)) (c : Option (Fin p))
    (h : objective Z y lam (step Z y lam θ c) = objective Z y lam θ) :
    grad Z y lam θ (axis c) = 0 ∧ step Z y lam θ c = θ := by
  have hd := (curv_pos hn Z hl c).ne'
  have he := coordinate_gap hn Z y hl θ c 0
  have hg : grad Z y lam θ (axis c) = 0 := by simpa [h, hd] using he
  exact ⟨hg, by simp [step, hg]⟩

private noncomputable def pack (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (θ : ℝ × (Fin p → ℝ)) : State n p := ⟨θ.1, θ.2, residual Z y θ⟩

private theorem marker_line (θ : ℝ × (Fin p → ℝ)) (j : Fin p) (a : ℝ) :
    θ + a • axis (some j) = (θ.1, Function.update θ.2 j (θ.2 j + a)) := by
  refine Prod.ext (by simp [axis]) (funext fun k => ?_)
  by_cases h : k = j <;> simp [axis, Function.update, h]

private theorem intercept_line (θ : ℝ × (Fin p → ℝ)) (a : ℝ) :
    θ + a • axis none = (θ.1 + a, θ.2) := by
  exact Prod.ext (by simp [axis]) (by simp [axis])

private theorem markerStep_pack (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hl : 0 < lam) (θ : ℝ × (Fin p → ℝ)) (j : Fin p) :
    markerStep Z lam j (pack Z y θ) = pack Z y (step Z y lam θ (some j)) := by
  let a := grad Z y lam θ (axis (some j)) / curv Z lam (axis (some j))
  let d := ∑ i, Z i j ^ 2
  let b := ((∑ i, Z i j * residual Z y θ i) + θ.2 j * d) / (d + lam)
  have hd : d + lam ≠ 0 := by simpa [curv_marker, d] using (curv_pos hn Z hl (some j)).ne'
  have hb : θ.2 j + a = b := by
    dsimp only [a, b]
    rw [grad_marker, curv_marker]
    change θ.2 j + (_ - lam * θ.2 j) / (d + lam) = (_ + θ.2 j * d) / (d + lam)
    field_simp [hd]
    ring
  change State.mk θ.1 (Function.update θ.2 j b)
      (fun i => residual Z y θ i - Z i j * (b - θ.2 j)) =
    ⟨(θ + a • axis (some j)).1, (θ + a • axis (some j)).2,
      residual Z y (θ + a • axis (some j))⟩
  rw [residual_line, fit_marker, marker_line, ← hb]
  congr 1
  funext i
  simp [mul_comm]

private theorem interceptStep_pack (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    (lam : ℝ) (θ : ℝ × (Fin p → ℝ)) :
    interceptStep (pack Z y θ) = pack Z y (step Z y lam θ none) := by
  let a := (∑ i, residual Z y θ i) / n
  have ha : grad Z y lam θ (axis none) / curv Z lam (axis none) = a := by
    rw [grad_intercept, curv_intercept]
  change State.mk (θ.1 + a) θ.2 (fun i => residual Z y θ i - (θ.1 + a - θ.1)) = _
  simp only [pack, step, ha, intercept_line]
  congr 1
  funext i
  simp [residual, linearScore]
  ring

private theorem line_min (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hl : 0 < lam) (θ : ℝ × (Fin p → ℝ)) (c : Option (Fin p)) (a : ℝ) :
    objective Z y lam (step Z y lam θ c) ≤ objective Z y lam (θ + a • axis c) := by
  exact sub_nonneg.mp ((coordinate_gap hn Z y hl θ c a).trans_ge
    (mul_nonneg (curv_pos hn Z hl c).le (sq_nonneg _)))

private theorem normal_iff (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (θ : ℝ × (Fin p → ℝ)) : (∀ c, grad Z y lam θ (axis c) = 0) ↔
      (∑ i, residual Z y θ i) = 0 ∧ Zᵀ *ᵥ residual Z y θ = lam • θ.2 := by
  constructor
  · intro h
    refine ⟨by simpa only [grad_intercept] using h none, funext fun j => ?_⟩
    exact sub_eq_zero.mp (grad_marker Z y lam θ j ▸ h (some j))
  · rintro ⟨hμ, hb⟩ (_ | j)
    · rwa [grad_intercept]
    · rw [grad_marker, sub_eq_zero]
      exact congrFun hb j

private theorem isMin_iff_stationary (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ)
    (y : Fin n → ℝ) {lam : ℝ} (hl : 0 < lam) (θ : ℝ × (Fin p → ℝ)) :
    IsMinOn (objective Z y lam) univ θ ↔ ∀ c, grad Z y lam θ (axis c) = 0 := by
  rw [isMinOn_univ_iff]
  constructor
  · intro h c
    exact (stationary_of_equal hn Z y hl θ c ((descends hn Z y hl θ c).antisymm (h _))).1
  intro h x
  obtain ⟨hμ, hb⟩ := (normal_iff Z y lam θ).mp h
  let v := x - θ
  have hf : fit Z v = (fun _ => v.1) + Z *ᵥ v.2 := rfl
  have hg : grad Z y lam θ v = 0 := by
    rw [grad, hf, add_dotProduct, dotProduct_comm (Z *ᵥ v.2), ← dotProduct_transpose_mulVec, hb,
      dotProduct_smul, smul_eq_mul]
    simp [dotProduct, ← Finset.mul_sum, hμ]
  have hc : 0 ≤ curv Z lam v := by
    unfold curv dotProduct
    exact add_nonneg (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
      (mul_nonneg hl.le (Finset.sum_nonneg fun _ _ => mul_self_nonneg _))
  have he := energy_line hn Z y lam θ v 1
  rw [one_smul, show θ + v = x by dsimp [v]; abel, hg] at he
  linarith

private theorem inv_scalarId {k : ℕ} {a : ℝ} (ha : 0 < a) :
    (a • (1 : Matrix (Fin k) (Fin k) ℝ))⁻¹ = a⁻¹ • 1 := by
  let := invertibleOfNonzero ha.ne'
  rw [Matrix.inv_smul _ _ (by simp), invOf_eq_inv, inv_one]

private theorem mme_iff (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) {u e : ℝ}
    (hu : 0 < u) (he : 0 < e) (θ : ℝ × (Fin p → ℝ)) :
    IsMMESolution (fun (_ : Fin n) (_ : Fin 1) => (1 : ℝ)) Z (u • 1) (e • 1) y
      (fun _ => θ.1) θ.2 ↔ ∀ c, grad Z y (e / u) θ (axis c) = 0 := by
  let X : Matrix (Fin n) (Fin 1) ℝ := fun _ _ => 1
  let b : Fin 1 → ℝ := fun _ => θ.1
  have hr : residual Z y θ = y - X *ᵥ b - Z *ᵥ θ.2 := by
    funext i
    simp [residual, linearScore, X, b, mulVec, dotProduct]
    ring
  have hx (r : Fin n → ℝ) : (∑ i, r i) = 0 ↔ Xᵀ *ᵥ r = 0 := by
    rw [funext_iff]
    change _ ↔ ∀ _ : Fin 1, ∑ i, 1 * r i = 0
    simp
  change IsMMESolution X Z (u • 1) (e • 1) y b θ.2 ↔ _
  rw [normal_iff, hx, hr]
  unfold IsMMESolution
  rw [inv_scalarId hu, inv_scalarId he]
  simp only [← mulVec_mulVec, add_mulVec, smul_mulVec, one_mulVec, mulVec_smul, mulVec_sub,
    funext_iff, Pi.smul_apply, Pi.sub_apply, Pi.zero_apply, Pi.add_apply, smul_eq_mul]
  constructor <;> rintro ⟨h₁, h₂⟩ <;> constructor <;> intro j
  · specialize h₁ j
    field_simp [he.ne'] at h₁
    linarith
  · specialize h₂ j
    field_simp [he.ne', hu.ne'] at h₂ ⊢
    linarith
  · specialize h₁ j
    field_simp [he.ne']
    linarith
  · specialize h₂ j
    field_simp [he.ne', hu.ne'] at h₂ ⊢
    linarith

private def coords (o : Equiv.Perm (Fin p)) : List (Option (Fin p)) :=
  (List.finRange p).map (fun j => some (o j)) ++ [none]

private theorem mem_coords (o : Equiv.Perm (Fin p)) (c : Option (Fin p)) : c ∈ coords o := by
  cases c with
  | none => simp [coords]
  | some j => simpa [coords] using o.surjective j

private noncomputable def pass (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (o : Equiv.Perm (Fin p)) (θ : ℝ × (Fin p → ℝ)) := (coords o).foldl (step Z y lam) θ

private theorem sweep_pack (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hl : 0 < lam) (o : Equiv.Perm (Fin p)) (θ : ℝ × (Fin p → ℝ)) :
    sweep Z lam o (pack Z y θ) = pack Z y (pass Z y lam o θ) := by
  have fold_pack (l : List (Fin p)) (x : ℝ × (Fin p → ℝ)) :
      l.foldl (fun s j => markerStep Z lam (o j) s) (pack Z y x) =
        pack Z y (l.foldl (fun t j => step Z y lam t (some (o j))) x) := by
    induction l generalizing x with
    | nil => rfl
    | cons j l ih => simp only [List.foldl_cons, markerStep_pack hn Z y hl, ih]
  simp [sweep, pass, coords, fold_pack, interceptStep_pack Z y lam, List.foldl_map]

private theorem fold_le (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hl : 0 < lam) (l : List (Option (Fin p))) (θ : ℝ × (Fin p → ℝ)) :
    objective Z y lam (l.foldl (step Z y lam) θ) ≤ objective Z y lam θ := by
  induction l generalizing θ with
  | nil => exact le_rfl
  | cons c l ih => exact (ih _).trans (descends hn Z y hl θ c)

private theorem fold_equal (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hl : 0 < lam) (l : List (Option (Fin p))) (θ : ℝ × (Fin p → ℝ))
    (h : objective Z y lam (l.foldl (step Z y lam) θ) = objective Z y lam θ) :
    ∀ c ∈ l, grad Z y lam θ (axis c) = 0 := by
  induction l generalizing θ with
  | nil => simp
  | cons c l ih =>
    have h₁ := fold_le hn Z y hl l (step Z y lam θ c)
    have h₂ := stationary_of_equal hn Z y hl θ c
      ((descends hn Z y hl θ c).antisymm (h ▸ h₁))
    rw [List.foldl_cons, h₂.2] at h
    simpa only [List.forall_mem_cons] using And.intro h₂.1 (ih θ h)

private theorem continuous_objective (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ) :
    Continuous (objective Z y lam) := by
  unfold objective elasticNetObjective elasticNetPenalty linearScore dotProduct
  fun_prop

private theorem continuous_pass (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (lam : ℝ)
    (o : Equiv.Perm (Fin p)) : Continuous (pass Z y lam o) := by
  have hs (c : Option (Fin p)) : Continuous (fun θ => step Z y lam θ c) := by
    unfold step grad residual linearScore dotProduct
    fun_prop
  unfold pass
  induction coords o with
  | nil => exact continuous_id
  | cons c l ih => exact ih.comp (hs c)

-- Bound one observed residual and all slopes. Together these also determine the intercept.
private theorem compact_sublevel (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hl : 0 < lam) (C : ℝ) : IsCompact {θ | objective Z y lam θ ≤ C} := by
  let i : Fin n := ⟨0, hn⟩
  let box := Icc (-Real.sqrt C) (Real.sqrt C) ×ˢ
    {b : Fin p → ℝ | ∀ j, b j ∈ Icc (-Real.sqrt (C / lam)) (Real.sqrt (C / lam))}
  let decode (w : ℝ × (Fin p → ℝ)) := (y i - w.1 - Z i ⬝ᵥ w.2, w.2)
  have hbox : IsCompact box := isCompact_Icc.prod (isCompact_pi_infinite fun _ => isCompact_Icc)
  have hd : Continuous decode := by unfold decode dotProduct; fun_prop
  apply (hbox.image hd).of_isClosed_subset
    (isClosed_le (continuous_objective Z y lam) continuous_const)
  intro θ hθ
  change objective Z y lam θ ≤ C at hθ
  rw [objective_eq hn] at hθ
  have hr := Finset.single_le_sum (fun k _ => sq_nonneg (residual Z y θ k)) (Finset.mem_univ i)
  have hb (j : Fin p) := Finset.single_le_sum (fun k _ => sq_nonneg (θ.2 k)) (Finset.mem_univ j)
  have hR : 0 ≤ ∑ k, residual Z y θ k ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB : 0 ≤ lam * ∑ k, θ.2 k ^ 2 := mul_nonneg hl.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨(residual Z y θ i, θ.2), ⟨abs_le.mp (Real.abs_le_sqrt (by linarith)), fun j => ?_⟩, ?_⟩
  · apply abs_le.mp (Real.abs_le_sqrt _)
    exact (le_div_iff₀ hl).mpr (by nlinarith [mul_le_mul_of_nonneg_left (hb j) hl.le])
  · exact Prod.ext (by dsimp [decode, residual, linearScore]; ring) rfl

-- The objective values have a limit. At any accumulation point one permutation occurs
-- frequently enough that its continuous sweep must preserve this limiting value.
private theorem trajectory_limit (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hl : 0 < lam) (θ : ℝ × (Fin p → ℝ))
    (hmin : IsMinOn (objective Z y lam) univ θ)
    (huniq : ∀ z, IsMinOn (objective Z y lam) univ z → z = θ)
    (orders : ℕ → Equiv.Perm (Fin p)) (x : ℕ → ℝ × (Fin p → ℝ))
    (hx : ∀ k, x (k + 1) = pass Z y lam (orders k) (x k)) :
    Antitone (fun k => objective Z y lam (x k)) ∧ Tendsto x atTop (𝓝 θ) := by
  let f := objective Z y lam
  have ha : Antitone (fun k => f (x k)) := antitone_nat_of_succ_le fun k => by
    rw [hx]; exact fold_le hn Z y hl _ _
  refine ⟨ha, tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  have hb : BddBelow (range fun k => f (x k)) :=
    ⟨f θ, by rintro _ ⟨k, rfl⟩; exact isMinOn_univ_iff.mp hmin _⟩
  have hlim := tendsto_atTop_ciInf ha hb
  obtain ⟨z, _, ms, hms, hz⟩ := (compact_sublevel hn Z y hl (f (x 0))).tendsto_subseq
    (x := fun k => x (ns k)) (fun k => ha (Nat.zero_le (ns k)))
  let t k := ns (ms k)
  have ht : Tendsto t atTop atTop := hns.comp hms.tendsto_atTop
  have hz' : Tendsto (fun k => x (t k)) atTop (𝓝 z) := hz
  have hf := continuous_objective Z y lam
  have hval := tendsto_nhds_unique (hf.continuousAt.tendsto.comp hz') (hlim.comp ht)
  obtain ⟨o, ho⟩ := Finite.exists_infinite_fiber (fun k => orders (t k))
  have hfreq : ∃ᶠ k in atTop, orders (t k) = o :=
    Nat.frequently_atTop_iff_infinite.mpr (Set.infinite_coe_iff.mp ho)
  have hval' := tendsto_nhds_unique_of_frequently_eq
    (((hf.comp (continuous_pass Z y lam o)).continuousAt.tendsto).comp hz')
    (hlim.comp ((tendsto_add_atTop_nat 1).comp ht))
    (hfreq.mono fun k hk => by change f (pass Z y lam o (x (t k))) = f (x (t k + 1)); rw [hx, hk])
  have he : f (pass Z y lam o z) = f z := hval'.trans hval.symm
  have hs := fold_equal hn Z y hl (coords o) z he
  have hzθ := huniq z ((isMin_iff_stationary hn Z y hl z).mpr fun c => hs c (mem_coords o c))
  exact ⟨ms, hzθ ▸ hz'⟩

private theorem absorption_intercept (hn : 0 < n) :
    absorption (fun (_ : Fin n) (_ : Fin 1) => (1 : ℝ)) = centering (Fin n) := by
  let X : Matrix (Fin n) (Fin 1) ℝ := fun _ _ => 1
  have hgram : Xᵀ * X = (n : ℝ) • 1 := by
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    rw [Matrix.mul_apply]
    change (∑ _ : Fin n, (1 : ℝ) * 1) = _
    simp [hij]
  change 1 - X * (Xᵀ * X)⁻¹ * Xᵀ = _
  rw [hgram, inv_scalarId (by exact_mod_cast hn)]
  have hXX : X * Xᵀ = Matrix.of (fun _ _ => (1 : ℝ)) := by
    ext i j
    rw [Matrix.mul_apply]
    change (∑ _ : Fin 1, (1 : ℝ) * 1) = 1
    simp
  simp [Matrix.mul_smul, Matrix.smul_mul, hXX, centering]

private theorem centered (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) :
    let X : Matrix (Fin n) (Fin 1) ℝ := fun _ _ => 1
    let m := (∑ i, y i) / (n : ℝ)
    let z := fun j => (∑ i, Z i j) / (n : ℝ)
    (Zᵀ *ᵥ (absorption X *ᵥ y) = Zᵀ *ᵥ (fun i => y i - m)) ∧
      (Zᵀ * absorption X * Z).trace = ∑ j, ∑ i, (Z i j - z j) ^ 2 := by
  dsimp only
  rw [absorption_intercept hn]
  constructor
  · congr 1
    rw [centering, sub_mulVec, one_mulVec, smul_mulVec]
    funext i
    simp [mulVec, dotProduct, div_eq_inv_mul]
  · apply Finset.sum_congr rfl
    intro j _
    change (Zᵀ * centering (Fin n) * Z) j j = _
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_centering_apply, Matrix.transpose_apply, Fintype.card_fin]
    let m := (∑ i, Z i j) / (n : ℝ)
    have hz : ∑ i, (Z i j - m) = 0 := by
      simp [Finset.sum_sub_distrib, m]
      field_simp [show (n : ℝ) ≠ 0 by exact_mod_cast hn.ne']
      ring
    calc ∑ i, (Z i j - m) * Z i j = ∑ i, ((Z i j - m) ^ 2 + (Z i j - m) * m) := by
          apply Finset.sum_congr rfl; intro i _; ring
      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, hz, zero_mul, add_zero]

-- Expand the residual quadratic so the block minimization is a normal equation.
private theorem block_minimum {K : ℕ} (W : Matrix (Fin n) (Fin K) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (T : Matrix (Fin K) (Fin K) ℝ)
    (hP : P.PosDef) (hT : T.PosDef) (c : Fin n → ℝ) (x : Fin K → ℝ)
    (hx : (Wᵀ * P * W + T) *ᵥ x = Wᵀ *ᵥ (P *ᵥ c)) :
    IsMinOn (fun t => (c - W *ᵥ t) ⬝ᵥ (P *ᵥ (c - W *ᵥ t)) + t ⬝ᵥ (T *ᵥ t)) univ x := by
  have hps := hP.posSemidef.conjTranspose_mul_mul_same W
  rw [conjTranspose_eq_transpose_of_trivial] at hps
  have hm := (MetaMathlibExt.Matrix.isMinOn_quadratic_sub_linear_iff
    (hps.add hT.posSemidef) (Wᵀ *ᵥ (P *ᵥ c)) x).mpr hx
  have he (t : Fin K → ℝ) : (c - W *ᵥ t) ⬝ᵥ (P *ᵥ (c - W *ᵥ t)) + t ⬝ᵥ (T *ᵥ t) =
      c ⬝ᵥ (P *ᵥ c) + (t ⬝ᵥ ((Wᵀ * P * W + T) *ᵥ t) - 2 * ((Wᵀ *ᵥ (P *ᵥ c)) ⬝ᵥ t)) := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, add_mulVec, dotProduct_add,
      ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_transpose_mulVec,
      dotProduct_comm (Wᵀ *ᵥ (P *ᵥ c)), dotProduct_transpose_mulVec,
      hP.isHermitian.isSymm.dotProduct_mulVec_comm (x := c) (y := W *ᵥ t),
      dotProduct_comm (P *ᵥ c) (W *ᵥ t), dotProduct_comm (P *ᵥ (W *ᵥ t)) (W *ᵥ t)]
    ring
  exact isMinOn_univ_iff.mpr fun t => by
    rw [he, he]
    exact add_le_add_right (isMinOn_univ_iff.mp hm t) _

private theorem block_spec {K : ℕ} (W : Matrix (Fin n) (Fin K) ℝ)
    (R : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin K) (Fin K) ℝ) (hR : R.PosDef) (hG : G.PosDef)
    (r : Fin n → ℝ) (b : Fin K → ℝ) :
    let x := blockMarkerStep W R G r b
    (Wᵀ * R⁻¹ * W + G⁻¹) *ᵥ x = (Wᵀ * R⁻¹) *ᵥ r + (Wᵀ * R⁻¹ * W) *ᵥ b ∧
    r - W *ᵥ (x - b) = r + W *ᵥ b - W *ᵥ x ∧
    IsMinOn (fun t => (r + W *ᵥ b - W *ᵥ t) ⬝ᵥ (R⁻¹ *ᵥ (r + W *ᵥ b - W *ᵥ t)) +
      t ⬝ᵥ (G⁻¹ *ᵥ t)) univ x := by
  dsimp only
  have hs := hR.inv.posSemidef.conjTranspose_mul_mul_same W
  rw [conjTranspose_eq_transpose_of_trivial] at hs
  have h := ((isUnit_iff_isUnit_det _).mp (PosDef.posSemidef_add hs hG.inv).isUnit)
  have hx : (Wᵀ * R⁻¹ * W + G⁻¹) *ᵥ blockMarkerStep W R G r b =
      (Wᵀ * R⁻¹) *ᵥ r + (Wᵀ * R⁻¹ * W) *ᵥ b := by
    rw [blockMarkerStep, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]
  refine ⟨hx, by rw [mulVec_sub]; abel, block_minimum W R⁻¹ G⁻¹ hR.inv hG.inv _ _ ?_⟩
  rw [hx, mulVec_add, mulVec_add]
  simp only [mulVec_mulVec, Matrix.mul_assoc]

private theorem packed (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (s : State n p)
    (h : s.residual = residual Z y (s.intercept, s.effects)) : ∃ θ, s = pack Z y θ := by
  obtain ⟨μ, b, r⟩ := s
  exact ⟨(μ, b), congrArg (State.mk μ b) h⟩

private theorem marker_min (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hl : 0 < lam) (θ : ℝ × (Fin p → ℝ)) (j : Fin p) :
    IsMinOn (fun b => objective Z y lam (θ.1, Function.update θ.2 j b)) univ
      ((step Z y lam θ (some j)).2 j) := by
  have h : (θ.1, Function.update θ.2 j ((step Z y lam θ (some j)).2 j)) =
      step Z y lam θ (some j) := by simp [step, marker_line]
  apply isMinOn_univ_iff.mpr
  intro b
  rw [h]
  simpa only [marker_line, show θ.2 j + (b - θ.2 j) = b by ring] using
    line_min hn Z y hl θ (some j) (b - θ.2 j)

private theorem intercept_min (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hl : 0 < lam) (θ : ℝ × (Fin p → ℝ)) :
    IsMinOn (fun μ => objective Z y lam (μ, θ.2)) univ (step Z y lam θ none).1 := by
  have h : ((step Z y lam θ none).1, θ.2) = step Z y lam θ none := by simp [step, intercept_line]
  apply isMinOn_univ_iff.mpr
  intro μ
  rw [h]
  simpa only [intercept_line, show θ.1 + (μ - θ.1) = μ by ring] using
    line_min hn Z y hl θ none (μ - θ.1)

private theorem iteration_spec (hn : 0 < n) (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ)
    {lam : ℝ} (hl : 0 < lam) (θ : ℝ × (Fin p → ℝ))
    (hmin : IsMinOn (objective Z y lam) univ θ)
    (huniq : ∀ z, IsMinOn (objective Z y lam) univ z → z = θ)
    (orders : ℕ → Equiv.Perm (Fin p)) (u : ℝ × (Fin p → ℝ)) :
    let states := iterates Z lam orders (pack Z y u)
    (∀ k, (states k).residual = residual Z y ((states k).intercept, (states k).effects)) ∧
    Antitone (fun k => objective Z y lam ((states k).intercept, (states k).effects)) ∧
    Tendsto (fun k => ((states k).intercept, (states k).effects)) atTop (𝓝 θ) := by
  let x : ℕ → ℝ × (Fin p → ℝ) := Nat.rec u (fun k v => pass Z y lam (orders k) v)
  have hstates (k : ℕ) : iterates Z lam orders (pack Z y u) k = pack Z y (x k) := by
    induction k with
    | zero => rfl
    | succ k ih => rw [iterates, ih, sweep_pack hn Z y hl]
  dsimp only
  simp only [hstates]
  exact ⟨fun _ => rfl, trajectory_limit hn Z y hl θ hmin huniq orders x (fun _ => rfl)⟩

/-- **Pseudo-expectation Gauss–Seidel solver for SNP-BLUP.**
For fixed positive marker and error variances, each residual-maintaining coordinate update
exactly minimizes the ridge objective in that coordinate. The objective is strictly convex;
complete sweeps in arbitrary permutations converge to its unique minimizer, characterized by
Henderson's equations with `G = σβ² I` and `R = σe² I`.

Between sweeps the pseudo-expectation variance estimates use absorbed fixed effects, with
the stated centered-data specialization when the only fixed effect is an intercept.
The multivariate refinement is the general mixed-model marker block, with one effect per
environment and positive definite error and marker-effect covariances. Its residual update
and exact coordinate minimum are specified for the resulting `K × K` system.

A nonempty sample is needed for intercept identifiability. The estimator clauses separately
require `n > 1`, invertible `Xᵀ X`, and a positive trace denominator. Convergence here keeps
the variance components fixed.

Source: A. Xavier, D. E. Runcie and D. Habier, "Megavariate methods capture complex
genotype-by-environment interactions", Genetics (2024), Efficient solvers, equations (31)–(41),
https://doi.org/10.1093/genetics/iyae179. -/
public theorem gaussSeidel_specification {n p : ℕ} (hn : 0 < n)
    (Z : Matrix (Fin n) (Fin p) ℝ) (y : Fin n → ℝ) (σβ2 σe2 : ℝ)
    (hσβ : 0 < σβ2) (hσe : 0 < σe2) :
    let lam := σe2 / σβ2
    (∀ θ, objective Z y lam θ =
      (∑ i, residual Z y θ i ^ 2) + lam * ∑ j, θ.2 j ^ 2) ∧
    StrictConvexOn ℝ univ (objective Z y lam) ∧
    (∀ (s : State n p) (j : Fin p),
      s.residual = residual Z y (s.intercept, s.effects) →
      let t := markerStep Z lam j s
      0 < (∑ i, Z i j ^ 2) + lam ∧
      IsMinOn (fun b => objective Z y lam (s.intercept, Function.update s.effects j b))
        univ (t.effects j) ∧
      t.residual = residual Z y (t.intercept, t.effects) ∧
      objective Z y lam (t.intercept, t.effects) ≤
        objective Z y lam (s.intercept, s.effects)) ∧
    (∀ s : State n p, s.residual = residual Z y (s.intercept, s.effects) →
      let t := interceptStep s
      IsMinOn (fun μ => objective Z y lam (μ, s.effects)) univ t.intercept ∧
      t.residual = residual Z y (t.intercept, t.effects) ∧
      objective Z y lam (t.intercept, t.effects) ≤
        objective Z y lam (s.intercept, s.effects)) ∧
    (∀ θ, IsMinOn (objective Z y lam) univ θ ↔
      IsMMESolution (fun (_ : Fin n) (_ : Fin 1) => (1 : ℝ)) Z
        (σβ2 • (1 : Matrix (Fin p) (Fin p) ℝ))
        (σe2 • (1 : Matrix (Fin n) (Fin n) ℝ)) y (fun _ => θ.1) θ.2) ∧
    (∃ θ, IsMinOn (objective Z y lam) univ θ ∧
      (∀ θ', IsMinOn (objective Z y lam) univ θ' → θ' = θ) ∧
      ∀ (orders : ℕ → Equiv.Perm (Fin p)) (s : State n p),
        s.residual = residual Z y (s.intercept, s.effects) →
        let states := iterates Z lam orders s
        (∀ k, (states k).residual =
          residual Z y ((states k).intercept, (states k).effects)) ∧
        Antitone (fun k => objective Z y lam ((states k).intercept, (states k).effects)) ∧
        Tendsto (fun k => ((states k).intercept, (states k).effects)) atTop (𝓝 θ)) ∧
    (∀ (q : ℕ) (X : Matrix (Fin n) (Fin q) ℝ),
      IsUnit (Xᵀ * X) → 1 < n → 0 < (Zᵀ * absorption X * Z).trace →
      ∀ (order : Equiv.Perm (Fin p)) (s : State n p),
        let t := sweep Z lam order s
        pseudoSweep X Z y σβ2 σe2 order s =
          (t, (((Zᵀ *ᵥ (absorption X *ᵥ y)) ⬝ᵥ t.effects) /
            (Zᵀ * absorption X * Z).trace, (y ⬝ᵥ t.residual) / (n - 1 : ℝ)))) ∧
    (let X : Matrix (Fin n) (Fin 1) ℝ := fun _ _ => 1
      let ybar := (∑ i, y i) / (n : ℝ)
      let zbar := fun j => (∑ i, Z i j) / (n : ℝ)
      (Zᵀ *ᵥ (absorption X *ᵥ y) = Zᵀ *ᵥ (fun i => y i - ybar)) ∧
      (Zᵀ * absorption X * Z).trace = ∑ j, ∑ i, (Z i j - zbar j) ^ 2) ∧
    (∀ (K : ℕ) (env : Fin n → Fin K) (j : Fin p)
        (R : Matrix (Fin n) (Fin n) ℝ) (G : Matrix (Fin K) (Fin K) ℝ),
      R.PosDef → G.PosDef → ∀ (r : Fin n → ℝ) (b : Fin K → ℝ),
        let W := environmentDesign Z env j
        let bnew := blockMarkerStep W R G r b
        let rnew := r - W *ᵥ (bnew - b)
        (Wᵀ * R⁻¹ * W + G⁻¹) *ᵥ bnew =
          (Wᵀ * R⁻¹) *ᵥ r + (Wᵀ * R⁻¹ * W) *ᵥ b ∧
        rnew = r + W *ᵥ b - W *ᵥ bnew ∧
        IsMinOn (fun t =>
          let rt := r + W *ᵥ b - W *ᵥ t
          rt ⬝ᵥ (R⁻¹ *ᵥ rt) + t ⬝ᵥ (G⁻¹ *ᵥ t)) univ bnew) := by
  let lam := σe2 / σβ2
  have hl : 0 < lam := div_pos hσe hσβ
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hscale : 0 < 2 * (n : ℝ) := by positivity
  have hpen := div_pos hl hn'
  have hα : (0 : ℝ) ∈ Ico (0 : ℝ) 1 := ⟨le_rfl, zero_lt_one⟩
  have hmin (θ : ℝ × (Fin p → ℝ)) : IsMinOn (objective Z y lam) univ θ ↔
      IsMinOn (elasticNetObjective Z y (lam / n) 0) univ θ := by
    simp only [isMinOn_univ_iff, objective, mul_le_mul_iff_right₀ hscale]
  obtain ⟨θ, hθ, huniq⟩ := existsUnique_isMinOn_elasticNetObjective hn Z y hpen hα
  have hu (z) (hz : IsMinOn (objective Z y lam) univ z) : z = θ := huniq z ((hmin z).mp hz)
  refine ⟨objective_eq hn Z y lam, ?_, ?_, ?_, ?_, ⟨θ, (hmin θ).mpr hθ, hu, ?_⟩,
    fun _ _ _ _ _ _ _ => rfl, centered hn Z y, ?_⟩
  · obtain ⟨hc, hs⟩ := strictConvexOn_elasticNetObjective hn Z y hpen hα
    refine ⟨hc, fun a ha b hb hab t u ht hupos htu => ?_⟩
    have h := mul_lt_mul_of_pos_left (hs ha hb hab ht hupos htu) hscale
    simpa only [objective, smul_eq_mul, mul_add, mul_left_comm (2 * (n : ℝ))] using h
  · intro s j hs
    obtain ⟨x, rfl⟩ := packed Z y s hs
    dsimp only
    rw [markerStep_pack hn Z y hl]
    exact ⟨curv_marker Z lam j ▸ curv_pos hn Z hl (some j), marker_min hn Z y hl x j,
      rfl, descends hn Z y hl x (some j)⟩
  · intro s hs
    obtain ⟨x, rfl⟩ := packed Z y s hs
    dsimp only
    rw [interceptStep_pack Z y lam]
    exact ⟨intercept_min hn Z y hl x, rfl, descends hn Z y hl x none⟩
  · exact fun x => (isMin_iff_stationary hn Z y hl x).trans (mme_iff Z y hσβ hσe x).symm
  · intro orders s hs
    obtain ⟨x, rfl⟩ := packed Z y s hs
    exact iteration_spec hn Z y hl θ ((hmin θ).mpr hθ) hu orders x
  · exact fun _ env j R G hR hG r b => block_spec (environmentDesign Z env j) R G hR hG r b

end WantedExt.Biology.PseudoExpectationGaussSeidelWanted
