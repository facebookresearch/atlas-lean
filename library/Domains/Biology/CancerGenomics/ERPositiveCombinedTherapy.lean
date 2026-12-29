/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
import MathlibExt.Analysis.ODE.ComparisonBounds
import MathlibExt.Analysis.ODE.ConstantInputRelaxation
import MathlibExt.Analysis.ODE.MaximalSolution
import MathlibExt.Analysis.ODE.TubeBootstrap
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Five-compartment model of ER-positive breast cancer under combined therapy

Akil and Idrissi Fatmi model an estrogen-receptor-positive breast tumor under a ketogenic diet,
endocrine therapy and immunotherapy by normal cells `N`, tumor cells `T`, immune cells `I`,
estrogen `E` and an immunotherapy agent `M` (`IsSolution`):

`N' = N (a₁ - b₁ N) - d₁ T N / (1 + ε T) - l₁ N E (1 - k)`,
`T' = T (a₂ d - b₂ T) - g₁ I T - m_d T + l₁ N E (1 - k)`,
`I' = s + r I T / (o + T) - g₂ I T - m I - l₃ I E / (g + E) · (1 - k) + p_M I M / (j_M + M)`,
`E' = p (1 - k) - θ E`,   `M' = v_M(t) - n_M M + χ M I / (ξ + I)`,

with non-negative parameters, `θ > 0` and `k ≤ 1` (`Params`), and a dosing schedule `v_M`. Write
`ℝ⁵₊ = [0, ∞)⁵` and `E* = p (1 - k) / θ`. Then (`wellPosed_and_estrogen_relaxation`):

* if the half-saturation constants `o`, `g`, `j_M` and `ξ` are positive and `v_M` is continuous
  and non-negative on `[0, ∞)`, every initial state in `ℝ⁵₊` has a solution on `[0, ∞)`;
* if `o`, `g`, `j_M` and `ξ` are positive and `v_M` is non-negative on `[0, ∞)`, any two
  solutions with the same initial state in `ℝ⁵₊` agree on `[0, ∞)`;
* for all parameters and every dosing schedule that is non-negative on `[0, ∞)`, `ℝ⁵₊` is
  positively invariant: a solution whose state lies in `ℝ⁵₊` at a time `t₀ ≥ 0` stays in it at
  every later time;
* for every dosing schedule, every solution satisfies `E(t) = E* + (E(0) - E*) e^{-θ t}` for
  `t ≥ 0`, so `E(t) → E*`, and the transformation flux at `E*` is
  `l₁ N E* (1 - k) = l₁ p (1 - k)² N / θ`.

The positivity of `o`, `g`, `j_M` and `ξ` is needed for existence for the system as written, with
Lean's `x / 0 = 0`. When one of them is `0`, a denominator vanishes on the boundary of `ℝ⁵₊`. For
each of the four, the tests give parameters with that constant `0` and the other three positive,
a continuous non-negative dosing schedule, and an initial state in `ℝ⁵₊` from which no solution
starts.

## Main definitions and results

* `Params`: the twenty-five parameters and their signs.
* `IsSolution`: solutions of the model on `[0, ∞)`.
* `wellPosed_and_estrogen_relaxation`: existence, uniqueness, positive invariance of `ℝ⁵₊`, and
  the relaxation of estrogen to `E*`.

## Implementation notes

States are packed as `![N, T, I, E, M] : Fin 5 → ℝ`. The field is `C¹` where its five denominators
are positive, which contains a neighbourhood of `ℝ⁵₊` when `o`, `g`, `j_M` and `ξ` are positive,
so it is Lipschitz on boxes there.

Invariance needs no such neighbourhood. Near a time where the state lies in `ℝ⁵₊`, every
coordinate stays above some `-δ`, where each ratio `y / (c + y)` of the field lies in `[-1, 1]`,
also for `c = 0`. So each coordinate `u` has `u' ≥ C u` wherever it is negative (`N` and `E` taken
before `T`, whose source `l₁ N E (1 - k)` they keep non-negative), and Mathlib's
`image_le_of_deriv_right_lt_deriv_boundary'` keeps it non-negative.

Existence comes from the maximal solution of
`MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact` for the field
evaluated at the positive part `y⁺` of the state. On its interval each coordinate has a
non-negative derivative wherever it is negative, so it stays non-negative, by the comparison used
for invariance, and the solution solves the model itself. The total `S = N + T + I + E + M` then
satisfies `S' ≤ (a₁ + a₂ d + r + p_M + χ) S + s + p (1 - k) + v_M`, as the transformation flux
cancels, which keeps the solution in a compact set over each bounded time interval, so it is
global.
Uniqueness is `MathlibExt.Analysis.ODE.TubeBootstrap.tube_bootstrap`, with the field Lipschitz on a
tube around the first solution, which stays in `ℝ⁵₊`. The estrogen equation is linear, and its
solution is `MathlibExt.Biology.Biophysics.CompartmentKinetics.amount`.

## References

* Hassnaa Akil and Nadia Idrissi Fatmi, "A mathematical model of Breast cancer (ER+) with excess
  estrogen: Mixed treatments using Ketogenic diet, endocrine therapy and Immunotherapy",
  arXiv:2205.11974 (2022): Section II (the model (1)), Section III.A (Theorems 1 and 2,
  Remark 1) and Section III.B (positive parameters, the equilibrium value of `E`).
-/

@[expose] public section

open Filter Set Topology Metric

namespace Domains.Biology.CancerGenomics.ERPositiveCombinedTherapy

/-- **Parameters of the five-compartment ER-positive breast cancer model.** The twenty-five
parameters of the model of normal cells, tumor cells, immune cells, estrogen and an immunotherapy
agent (`IsSolution`), all non-negative, with a positive estrogen clearance rate `θ` and an
endocrine-therapy efficacy `k ≤ 1`, so `k ∈ [0, 1]`. The half-saturation constants `o`, `g`,
`j_M` and `ξ` may be `0`.

Source: H. Akil and N. Idrissi Fatmi, arXiv:2205.11974: Section II introduces these parameters in
the model (1) and describes the terms they enter, Remark 1 takes them non-negative, and
Section III.B takes them positive. The reading of `k` as an efficacy and the bound `k ≤ 1` are not
stated in the cited source. -/
structure Params where
  /-- The logistic growth rate `a₁` of normal cells. -/
  a₁ : ℝ
  /-- The natural death coefficient `b₁` of normal cells. -/
  b₁ : ℝ
  /-- The rate `d₁` at which tumor cells damage normal cells. -/
  d₁ : ℝ
  /-- The saturation constant `ε` of that damage. -/
  ε : ℝ
  /-- The rate `l₁` at which estrogen transforms normal cells into tumor cells. -/
  l₁ : ℝ
  /-- The efficacy `k` of endocrine therapy. -/
  k : ℝ
  /-- The growth rate `a₂` of tumor cells per unit dose of the ketogenic diet. -/
  a₂ : ℝ
  /-- The ketogenic-diet dose `d`. -/
  d : ℝ
  /-- The crowding coefficient `b₂` of tumor cells. -/
  b₂ : ℝ
  /-- The rate `g₁` at which immune cells remove tumor cells. -/
  g₁ : ℝ
  /-- The death rate `m_d` of tumor cells by nutrient starvation. -/
  md : ℝ
  /-- The constant source rate `s` of immune cells. -/
  s : ℝ
  /-- The rate `r` of tumor-stimulated immune recruitment. -/
  r : ℝ
  /-- The half-saturation constant `o` of that recruitment. -/
  o : ℝ
  /-- The rate `g₂` at which tumor cells inactivate immune cells. -/
  g₂ : ℝ
  /-- The natural death rate `m` of immune cells. -/
  m : ℝ
  /-- The rate `l₃` at which estrogen suppresses immune cells. -/
  l₃ : ℝ
  /-- The half-saturation constant `g` of that suppression. -/
  g : ℝ
  /-- The rate `p_M` at which the agent activates immune cells. -/
  pM : ℝ
  /-- The half-saturation constant `j_M` of that activation. -/
  jM : ℝ
  /-- The estrogen source rate `p`. -/
  p : ℝ
  /-- The estrogen clearance rate `θ`. -/
  θ : ℝ
  /-- The turnover rate `n_M` of the agent. -/
  nM : ℝ
  /-- The rate `χ` at which activated immune cells produce the agent. -/
  χ : ℝ
  /-- The half-saturation constant `ξ` of that production. -/
  ξ : ℝ
  a₁_nonneg : 0 ≤ a₁
  b₁_nonneg : 0 ≤ b₁
  d₁_nonneg : 0 ≤ d₁
  ε_nonneg : 0 ≤ ε
  l₁_nonneg : 0 ≤ l₁
  k_nonneg : 0 ≤ k
  k_le_one : k ≤ 1
  a₂_nonneg : 0 ≤ a₂
  d_nonneg : 0 ≤ d
  b₂_nonneg : 0 ≤ b₂
  g₁_nonneg : 0 ≤ g₁
  md_nonneg : 0 ≤ md
  s_nonneg : 0 ≤ s
  r_nonneg : 0 ≤ r
  o_nonneg : 0 ≤ o
  g₂_nonneg : 0 ≤ g₂
  m_nonneg : 0 ≤ m
  l₃_nonneg : 0 ≤ l₃
  g_nonneg : 0 ≤ g
  pM_nonneg : 0 ≤ pM
  jM_nonneg : 0 ≤ jM
  p_nonneg : 0 ≤ p
  θ_pos : 0 < θ
  nM_nonneg : 0 ≤ nM
  χ_nonneg : 0 ≤ χ
  ξ_nonneg : 0 ≤ ξ

/-- **Solutions of the five-compartment ER-positive breast cancer model.**
`IsSolution P vM N T I E M` says that normal cells `N`, tumor cells `T`, immune cells `I`,
estrogen `E` and the immunotherapy agent `M`, as functions of the time `t`, solve the model with
parameters `P` and dosing schedule `vM` for `t ≥ 0`: at every `t ≥ 0`,

`N' = N (a₁ - b₁ N) - d₁ T N / (1 + ε T) - l₁ N E (1 - k)`,
`T' = T (a₂ d - b₂ T) - g₁ I T - m_d T + l₁ N E (1 - k)`,
`I' = s + r I T / (o + T) - g₂ I T - m I - l₃ I E / (g + E) · (1 - k) + p_M I M / (j_M + M)`,
`E' = p (1 - k) - θ E`,   `M' = vM(t) - n_M M + χ M I / (ξ + I)`,

the derivatives taken within `[0, ∞)`, so one-sided at `t = 0`. Values at times `t < 0` are not
constrained, `vM` is any real function, the initial values are not part of the predicate, and
the quotients are Lean's division, with `x / 0 = 0`.

Source: H. Akil and N. Idrissi Fatmi, arXiv:2205.11974, Section II, system (1). The one-sided
derivative at `t = 0`, the standard notion of a solution on `[0, ∞)`, and Lean's convention
`x / 0 = 0` are not stated in the source. -/
structure IsSolution (P : Params) (vM : ℝ → ℝ) (N T I E M : ℝ → ℝ) : Prop where
  deriv_normal : ∀ t, 0 ≤ t → HasDerivWithinAt N
    (N t * (P.a₁ - P.b₁ * N t) - P.d₁ * T t * N t / (1 + P.ε * T t) -
      P.l₁ * N t * E t * (1 - P.k)) (Ici 0) t
  deriv_tumor : ∀ t, 0 ≤ t → HasDerivWithinAt T
    (T t * (P.a₂ * P.d - P.b₂ * T t) - P.g₁ * I t * T t - P.md * T t +
      P.l₁ * N t * E t * (1 - P.k)) (Ici 0) t
  deriv_immune : ∀ t, 0 ≤ t → HasDerivWithinAt I
    (P.s + P.r * I t * T t / (P.o + T t) - P.g₂ * I t * T t - P.m * I t -
      P.l₃ * I t * E t / (P.g + E t) * (1 - P.k) + P.pM * I t * M t / (P.jM + M t)) (Ici 0) t
  deriv_estrogen : ∀ t, 0 ≤ t → HasDerivWithinAt E (P.p * (1 - P.k) - P.θ * E t) (Ici 0) t
  deriv_drug : ∀ t, 0 ≤ t → HasDerivWithinAt M
    (vM t - P.nM * M t + P.χ * M t * I t / (P.ξ + I t)) (Ici 0) t

variable (P : Params)

/-! ### The packed field -/

-- The right-hand side of the model on packed states `y = ![N, T, I, E, M]`, at dosing rate `u`.
private noncomputable def field (u : ℝ) (y : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![y 0 * (P.a₁ - P.b₁ * y 0) - P.d₁ * y 1 * y 0 / (1 + P.ε * y 1) -
      P.l₁ * y 0 * y 3 * (1 - P.k),
    y 1 * (P.a₂ * P.d - P.b₂ * y 1) - P.g₁ * y 2 * y 1 - P.md * y 1 +
      P.l₁ * y 0 * y 3 * (1 - P.k),
    P.s + P.r * y 2 * y 1 / (P.o + y 1) - P.g₂ * y 2 * y 1 - P.m * y 2 -
      P.l₃ * y 2 * y 3 / (P.g + y 3) * (1 - P.k) + P.pM * y 2 * y 4 / (P.jM + y 4),
    P.p * (1 - P.k) - P.θ * y 3,
    u - P.nM * y 4 + P.χ * y 4 * y 2 / (P.ξ + y 2)]

-- The packed curve of five compartments.
private def pack (N T I E M : ℝ → ℝ) (t : ℝ) : Fin 5 → ℝ := ![N t, T t, I t, E t, M t]

-- The states where the five denominators of the field are positive.
private def good : Set (Fin 5 → ℝ) :=
  {y | 0 < 1 + P.ε * y 1 ∧ 0 < P.o + y 1 ∧ 0 < P.ξ + y 2 ∧ 0 < P.g + y 3 ∧ 0 < P.jM + y 4}

-- The field depends on the dosing rate only through an additive constant.
private lemma field_sub_field (u u' : ℝ) (y z : Fin 5 → ℝ) :
    field P u y - field P u z = field P u' y - field P u' z := by
  ext i
  fin_cases i <;> simp [field]
  ring

-- The field is `C¹` where its denominators are positive.
private lemma contDiffOn_field (u : ℝ) : ContDiffOn ℝ 1 (field P u) (good P) := by
  have h₁ : ∀ y ∈ good P, 1 + P.ε * y 1 ≠ 0 := fun y hy => hy.1.ne'
  have h₂ : ∀ y ∈ good P, P.o + y 1 ≠ 0 := fun y hy => hy.2.1.ne'
  have h₃ : ∀ y ∈ good P, P.ξ + y 2 ≠ 0 := fun y hy => hy.2.2.1.ne'
  have h₄ : ∀ y ∈ good P, P.g + y 3 ≠ 0 := fun y hy => hy.2.2.2.1.ne'
  have h₅ : ∀ y ∈ good P, P.jM + y 4 ≠ 0 := fun y hy => hy.2.2.2.2.ne'
  refine contDiffOn_pi.2 fun i => ?_
  fin_cases i <;> simp only [field, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
  fun_prop (disch := assumption)

-- A box whose lower corner is `-δ`, for `δ` below the half-saturation constants and `ε δ < 1`,
-- lies where the field is `C¹`.
private lemma Icc_subset_good {δ : ℝ} (hεδ : P.ε * δ < 1) (hδo : δ < P.o) (hδg : δ < P.g)
    (hδj : δ < P.jM) (hδξ : δ < P.ξ) (hi : Fin 5 → ℝ) : Icc (fun _ => -δ) hi ⊆ good P := by
  intro y hy
  have h1 : -δ ≤ y 1 := hy.1 1
  have h2 : -δ ≤ y 2 := hy.1 2
  have h3 : -δ ≤ y 3 := hy.1 3
  have h4 : -δ ≤ y 4 := hy.1 4
  have hε : P.ε * (-δ) ≤ P.ε * y 1 := mul_le_mul_of_nonneg_left h1 P.ε_nonneg
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

-- The field is Lipschitz on each such box, with one constant for every dosing rate.
private lemma exists_lipschitzOnWith {lo hi : Fin 5 → ℝ} (h : Icc lo hi ⊆ good P) :
    ∃ K, ∀ u, LipschitzOnWith K (field P u) (Icc lo hi) := by
  obtain ⟨K, hK⟩ := ((contDiffOn_field P 0).mono h).exists_lipschitzOnWith one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  refine ⟨K, fun u => LipschitzOnWith.of_dist_le_mul fun y hy z hz => ?_⟩
  rw [dist_eq_norm, field_sub_field P u 0, ← dist_eq_norm]
  exact hK.dist_le_mul y hy z hz

/-! ### Packed solutions -/

-- A solution, packed, solves the packed system.
private lemma IsSolution.hasDerivWithinAt_pack {vM N T I E M : ℝ → ℝ}
    (h : IsSolution P vM N T I E M) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (pack N T I E M) (field P (vM t) (pack N T I E M t)) (Ici 0) t := by
  rw [hasDerivWithinAt_pi]
  intro i
  fin_cases i
  · simpa [pack, field] using h.deriv_normal t ht
  · simpa [pack, field] using h.deriv_tumor t ht
  · simpa [pack, field] using h.deriv_immune t ht
  · simpa [pack, field] using h.deriv_estrogen t ht
  · simpa [pack, field] using h.deriv_drug t ht

-- The coordinates of a solution of the packed system form a solution.
private lemma isSolution_of_hasDerivWithinAt {vM : ℝ → ℝ} {x : ℝ → Fin 5 → ℝ}
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (field P (vM t) (x t)) (Ici 0) t) :
    IsSolution P vM (fun t => x t 0) (fun t => x t 1) (fun t => x t 2) (fun t => x t 3)
      (fun t => x t 4) where
  deriv_normal t ht := by simpa [field] using hasDerivWithinAt_pi.1 (hx t ht) 0
  deriv_tumor t ht := by simpa [field] using hasDerivWithinAt_pi.1 (hx t ht) 1
  deriv_immune t ht := by simpa [field] using hasDerivWithinAt_pi.1 (hx t ht) 2
  deriv_estrogen t ht := by simpa [field] using hasDerivWithinAt_pi.1 (hx t ht) 3
  deriv_drug t ht := by simpa [field] using hasDerivWithinAt_pi.1 (hx t ht) 4

-- When `o`, `g`, `j_M` and `ξ` are positive, the non-negative orthant lies where the field is `C¹`.
private lemma Icc_zero_subset_good (ho : 0 < P.o) (hg : 0 < P.g) (hjM : 0 < P.jM) (hξ : 0 < P.ξ)
    (hi : Fin 5 → ℝ) : Icc 0 hi ⊆ good P := by
  intro y hy
  have h1 : 0 ≤ y 1 := hy.1 1
  have h2 : 0 ≤ y 2 := hy.1 2
  have h3 : 0 ≤ y 3 := hy.1 3
  have h4 : 0 ≤ y 4 := hy.1 4
  have hε : 0 ≤ P.ε * y 1 := mul_nonneg P.ε_nonneg h1
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-! ### Positive invariance -/

-- Non-negativity propagates along right derivatives: if `u` is continuous on `[a, b]`, `u(a) ≥ 0`
-- and `u' ≥ C u` wherever `u < 0` on `[a, b)`, for a constant `C`, then `u ≥ 0` on `[a, b]`. If
-- `u(t) < 0`, Mathlib's
-- `image_le_of_deriv_right_lt_deriv_boundary'` gives `-u(s) ≤ (-u(t) / 2) e^{(C + 1)(s - t)}` on
-- `[a, b]`, which fails at `s = t`.
private lemma nonneg_of_deriv_right_ge {u u' : ℝ → ℝ} {a b C : ℝ}
    (hc : ContinuousOn u (Icc a b)) (hd : ∀ t ∈ Ico a b, HasDerivWithinAt u (u' t) (Ici t) t)
    (ha : 0 ≤ u a) (hneg : ∀ t ∈ Ico a b, u t < 0 → C * u t ≤ u' t) :
    ∀ t ∈ Icc a b, 0 ≤ u t := by
  intro t ht
  by_contra hlt
  rw [not_le] at hlt
  have hc2 : 0 < -u t / 2 := by linarith
  have key := image_le_of_deriv_right_lt_deriv_boundary' (f := fun s => -u s)
    (f' := fun s => -u' s) (B := fun s => -u t / 2 * Real.exp ((C + 1) * (s - t)))
    (B' := fun s => -u t / 2 * (Real.exp ((C + 1) * (s - t)) * ((C + 1) * 1))) hc.neg
    (fun s hs => (hd s hs).neg) ?_ (by fun_prop) (fun s _ =>
      ((((hasDerivAt_id' s).sub_const t).const_mul (C + 1)).exp.const_mul _).hasDerivWithinAt)
    ?_ ht
  · simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at key
    linarith
  · have := mul_pos hc2 (Real.exp_pos ((C + 1) * (a - t)))
    linarith
  · intro s hs heq
    have hBs := mul_pos hc2 (Real.exp_pos ((C + 1) * (s - t)))
    have hus : u s < 0 := by linarith
    have h1 := hneg s hs hus
    have e1 : -u t / 2 * (Real.exp ((C + 1) * (s - t)) * ((C + 1) * 1)) =
        (C + 1) * (-u t / 2 * Real.exp ((C + 1) * (s - t))) := by ring
    rw [e1, ← heq]
    nlinarith

-- For `c ≥ 0` there is `δ > 0` with `y / (c + y) ∈ [-1, 1]` for every `y > -δ`; for `c = 0` the
-- ratio is `1`, or `0` at `y = 0`.
private lemma exists_div_add_mem_Icc {c : ℝ} (hc : 0 ≤ c) :
    ∃ δ > 0, ∀ y, -δ < y → -1 ≤ y / (c + y) ∧ y / (c + y) ≤ 1 := by
  rcases hc.eq_or_lt with rfl | hc
  · refine ⟨1, one_pos, fun y _ => ?_⟩
    rw [zero_add]
    rcases eq_or_ne y 0 with rfl | hy
    · norm_num
    · rw [div_self hy]
      norm_num
  · refine ⟨c / 2, half_pos hc, fun y hy => ?_⟩
    have h : 0 < c + y := by linarith
    constructor
    · rw [le_div_iff₀ h]
      linarith
    · rw [div_le_iff₀ h]
      linarith

-- `ℝ⁵₊` is positively invariant for all parameters and every dosing schedule that is non-negative
-- on `[0, ∞)`. The times of `[t₀, t]` where the state lies in `ℝ⁵₊` form a closed set that extends
-- to the right from each of its points before `t`: there every coordinate stays above some `-δ`,
-- so the ratios of the field lie in `[-1, 1]` and each coordinate `u` has `u' ≥ C u` where
-- `u < 0` (`nonneg_of_deriv_right_ge`), with `N` and `E` before `T`, whose source they keep
-- non-negative.
private lemma IsSolution.pack_nonneg {vM N T I E M : ℝ → ℝ} (h : IsSolution P vM N T I E M)
    (hv₀ : ∀ t, 0 ≤ t → 0 ≤ vM t) {t₀ : ℝ} (ht₀ : 0 ≤ t₀) (h0 : 0 ≤ pack N T I E M t₀) :
    ∀ t, t₀ ≤ t → 0 ≤ pack N T I E M t := by
  have hk : 0 ≤ 1 - P.k := sub_nonneg.2 P.k_le_one
  have hε := P.ε_nonneg
  obtain ⟨δo, hδo, ho⟩ := exists_div_add_mem_Icc P.o_nonneg
  obtain ⟨δg, hδg, hg⟩ := exists_div_add_mem_Icc P.g_nonneg
  obtain ⟨δj, hδj, hj⟩ := exists_div_add_mem_Icc P.jM_nonneg
  obtain ⟨δξ, hδξ, hξ⟩ := exists_div_add_mem_Icc P.ξ_nonneg
  have hden : 0 < 2 * (1 + P.ε) := by positivity
  obtain ⟨δ, hδ, hδε, hδo', hδg', hδj', hδξ'⟩ : ∃ δ > 0, δ * (2 * (1 + P.ε)) ≤ 1 ∧ δ ≤ δo ∧
      δ ≤ δg ∧ δ ≤ δj ∧ δ ≤ δξ := by
    refine ⟨min (min (min δo δg) (min δj δξ)) (1 / (2 * (1 + P.ε))),
      lt_min (lt_min (lt_min hδo hδg) (lt_min hδj hδξ)) (by positivity), ?_, ?_, ?_, ?_, ?_⟩
    · calc _ ≤ 1 / (2 * (1 + P.ε)) * (2 * (1 + P.ε)) :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hden.le
        _ = 1 := by field_simp
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
    · exact (min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hδ1 : δ ≤ 1 / 2 := by nlinarith
  have hpd := fun t (ht : 0 ≤ t) => h.hasDerivWithinAt_pack P ht
  intro t ht
  have hsub : Icc t₀ t ⊆ {s | 0 ≤ pack N T I E M s} := by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin ?_ h0 ?_
    · have hc : ContinuousOn (pack N T I E M) (Icc t₀ t) := fun s hs =>
        (hpd s (ht₀.trans hs.1)).continuousWithinAt.mono fun r hr => ht₀.trans hr.1
      rw [Set.inter_comm]
      exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
    rintro x ⟨hxs, hx, -⟩
    have hx0 : 0 ≤ x := ht₀.trans hx
    -- On some `[x, u]`, every coordinate stays above `-δ`.
    obtain ⟨u, hxu, hu⟩ : ∃ u, x < u ∧ Icc x u ⊆ {s | ∀ i, -δ < pack N T I E M s i} := by
      refine mem_nhdsGE_iff_exists_Icc_subset.1 (Filter.eventually_all.2 fun i => ?_)
      have hcont : ContinuousWithinAt (pack N T I E M) (Ici x) x :=
        (hpd x hx0).continuousWithinAt.mono (Ici_subset_Ici.2 hx0)
      have hxi : 0 ≤ pack N T I E M x i := hxs i
      have hlt : -δ < pack N T I E M x i := by linarith
      exact (((continuous_apply i).tendsto _).comp hcont).eventually_const_lt hlt
    have hsx : ∀ s ∈ Icc x u, 0 ≤ s := fun s hs => hx0.trans hs.1
    have cont : ∀ {f f' : ℝ → ℝ}, (∀ s, 0 ≤ s → HasDerivWithinAt f (f' s) (Ici 0) s) →
        ContinuousOn f (Icc x u) := fun hf s hs =>
      (hf s (hsx s hs)).continuousWithinAt.mono fun r hr => hsx r hr
    have der : ∀ {f f' : ℝ → ℝ}, (∀ s, 0 ≤ s → HasDerivWithinAt f (f' s) (Ici 0) s) →
        ∀ s ∈ Ico x u, HasDerivWithinAt f (f' s) (Ici s) s := fun hf s hs =>
      (hf s (hsx s (Ico_subset_Icc_self hs))).mono
        (Ici_subset_Ici.2 (hsx s (Ico_subset_Icc_self hs)))
    have bN : ∀ s ∈ Icc x u, -δ < N s := fun s hs => hu hs 0
    have bT : ∀ s ∈ Icc x u, -δ < T s := fun s hs => hu hs 1
    have bI : ∀ s ∈ Icc x u, -δ < I s := fun s hs => hu hs 2
    have bE : ∀ s ∈ Icc x u, -δ < E s := fun s hs => hu hs 3
    have bM : ∀ s ∈ Icc x u, -δ < M s := fun s hs => hu hs 4
    have hN : ∀ s ∈ Icc x u, 0 ≤ N s := by
      refine nonneg_of_deriv_right_ge (C := P.a₁ + P.b₁ + P.d₁ + P.l₁) (cont h.deriv_normal)
        (der h.deriv_normal) (hxs 0) fun s hs hneg => ?_
      have hs' := Ico_subset_Icc_self hs
      have h1 := bN s hs'
      have h2 := bT s hs'
      have h4 := bE s hs'
      have hpos : 0 < 1 + P.ε * T s := by
        nlinarith [mul_nonneg hε (by linarith : 0 ≤ T s + δ)]
      have hrat : -1 ≤ T s / (1 + P.ε * T s) := by
        rw [le_div_iff₀ hpos]
        nlinarith [mul_pos (by linarith : (0 : ℝ) < 1 + P.ε) (by linarith : 0 < T s + δ)]
      have hcoef : P.a₁ - P.b₁ * N s - P.d₁ * (T s / (1 + P.ε * T s)) -
          P.l₁ * E s * (1 - P.k) ≤ P.a₁ + P.b₁ + P.d₁ + P.l₁ := by
        nlinarith [mul_nonneg P.b₁_nonneg (by linarith : 0 ≤ N s + 1),
          mul_nonneg P.d₁_nonneg (by linarith : 0 ≤ T s / (1 + P.ε * T s) + 1),
          mul_nonneg P.l₁_nonneg (mul_nonneg (by linarith : 0 ≤ E s + 1) hk),
          mul_nonneg P.l₁_nonneg P.k_nonneg]
      have key := mul_le_mul_of_nonpos_right hcoef hneg.le
      have heq : N s * (P.a₁ - P.b₁ * N s) - P.d₁ * T s * N s / (1 + P.ε * T s) -
          P.l₁ * N s * E s * (1 - P.k) = (P.a₁ - P.b₁ * N s - P.d₁ * (T s / (1 + P.ε * T s)) -
            P.l₁ * E s * (1 - P.k)) * N s := by ring
      linarith
    have hE : ∀ s ∈ Icc x u, 0 ≤ E s := by
      refine nonneg_of_deriv_right_ge (C := 0) (cont h.deriv_estrogen)
        (der h.deriv_estrogen) (hxs 3) fun s _ hneg => ?_
      nlinarith [mul_pos P.θ_pos (neg_pos.2 hneg), mul_nonneg P.p_nonneg hk]
    have hT : ∀ s ∈ Icc x u, 0 ≤ T s := by
      refine nonneg_of_deriv_right_ge (C := P.a₂ * P.d + P.b₂ + P.g₁) (cont h.deriv_tumor)
        (der h.deriv_tumor) (hxs 1) fun s hs hneg => ?_
      have hs' := Ico_subset_Icc_self hs
      have hsrc : 0 ≤ P.l₁ * N s * E s * (1 - P.k) :=
        mul_nonneg (mul_nonneg (mul_nonneg P.l₁_nonneg (hN s hs')) (hE s hs')) hk
      have hcoef : P.a₂ * P.d - P.b₂ * T s - P.g₁ * I s - P.md ≤ P.a₂ * P.d + P.b₂ + P.g₁ := by
        nlinarith [mul_nonneg P.b₂_nonneg (by linarith [bT s hs'] : 0 ≤ T s + 1),
          mul_nonneg P.g₁_nonneg (by linarith [bI s hs'] : 0 ≤ I s + 1), P.md_nonneg]
      have key := mul_le_mul_of_nonpos_right hcoef hneg.le
      have heq : T s * (P.a₂ * P.d - P.b₂ * T s) - P.g₁ * I s * T s - P.md * T s +
          P.l₁ * N s * E s * (1 - P.k) = (P.a₂ * P.d - P.b₂ * T s - P.g₁ * I s - P.md) * T s +
            P.l₁ * N s * E s * (1 - P.k) := by ring
      linarith
    have hI : ∀ s ∈ Icc x u, 0 ≤ I s := by
      refine nonneg_of_deriv_right_ge (C := P.r + P.g₂ + P.l₃ + P.pM) (cont h.deriv_immune)
        (der h.deriv_immune) (hxs 2) fun s hs hneg => ?_
      have hs' := Ico_subset_Icc_self hs
      have rT := (ho (T s) (by linarith [bT s hs'])).2
      have rE := (hg (E s) (by linarith [bE s hs'])).1
      have rM := (hj (M s) (by linarith [bM s hs'])).2
      have hcoef : P.r * (T s / (P.o + T s)) - P.g₂ * T s - P.m -
          P.l₃ * (E s / (P.g + E s)) * (1 - P.k) + P.pM * (M s / (P.jM + M s)) ≤
            P.r + P.g₂ + P.l₃ + P.pM := by
        nlinarith [mul_nonneg P.r_nonneg (by linarith : 0 ≤ 1 - T s / (P.o + T s)),
          mul_nonneg P.g₂_nonneg (by linarith [bT s hs'] : 0 ≤ T s + 1), P.m_nonneg,
          mul_nonneg P.l₃_nonneg (mul_nonneg (by linarith : 0 ≤ E s / (P.g + E s) + 1) hk),
          mul_nonneg P.l₃_nonneg P.k_nonneg,
          mul_nonneg P.pM_nonneg (by linarith : 0 ≤ 1 - M s / (P.jM + M s))]
      have key := mul_le_mul_of_nonpos_right hcoef hneg.le
      have heq : P.s + P.r * I s * T s / (P.o + T s) - P.g₂ * I s * T s - P.m * I s -
          P.l₃ * I s * E s / (P.g + E s) * (1 - P.k) + P.pM * I s * M s / (P.jM + M s) =
            P.s + (P.r * (T s / (P.o + T s)) - P.g₂ * T s - P.m -
              P.l₃ * (E s / (P.g + E s)) * (1 - P.k) + P.pM * (M s / (P.jM + M s))) * I s := by
        ring
      linarith [P.s_nonneg]
    have hM : ∀ s ∈ Icc x u, 0 ≤ M s := by
      refine nonneg_of_deriv_right_ge (C := P.χ) (cont h.deriv_drug)
        (der h.deriv_drug) (hxs 4) fun s hs hneg => ?_
      have hs' := Ico_subset_Icc_self hs
      have rI := (hξ (I s) (by linarith [bI s hs'])).2
      have hcoef : -P.nM + P.χ * (I s / (P.ξ + I s)) ≤ P.χ := by
        nlinarith [mul_nonneg P.χ_nonneg (by linarith : 0 ≤ 1 - I s / (P.ξ + I s)), P.nM_nonneg]
      have key := mul_le_mul_of_nonpos_right hcoef hneg.le
      have heq : vM s - P.nM * M s + P.χ * M s * I s / (P.ξ + I s) =
          vM s + (-P.nM + P.χ * (I s / (P.ξ + I s))) * M s := by ring
      linarith [hv₀ s (hsx s hs')]
    refine mem_of_superset (Ioo_mem_nhdsGT hxu) fun s hs => ?_
    have hs' : s ∈ Icc x u := ⟨hs.1.le, hs.2.le⟩
    intro i
    fin_cases i
    · exact hN s hs'
    · exact hT s hs'
    · exact hI s hs'
    · exact hE s hs'
    · exact hM s hs'
  exact hsub ⟨ht, le_rfl⟩

/-! ### Global existence -/

-- The field at the positive part `y⁺` of the state, with the dosing schedule read at `max t 0`:
-- a field on `ℝ × (Fin 5 → ℝ)`. When `o`, `g`, `j_M` and `ξ` are positive, it is locally Lipschitz
-- in the state, uniformly in time near each point (`posField_lipschitz`), and it is continuous
-- when `vM` is also continuous on `[0, ∞)`.
private noncomputable def posField (vM : ℝ → ℝ) (q : ℝ × (Fin 5 → ℝ)) : Fin 5 → ℝ :=
  field P (vM (max q.1 0)) q.2⁺

-- With positive half-saturation constants and `vM` continuous on `[0, ∞)`, the positive-part field
-- is continuous.
private lemma continuous_posField (ho : 0 < P.o) (hg : 0 < P.g) (hjM : 0 < P.jM) (hξ : 0 < P.ξ)
    {vM : ℝ → ℝ} (hv : ContinuousOn vM (Ici 0)) : Continuous (posField P vM) := by
  have hw : Continuous fun q : ℝ × (Fin 5 → ℝ) => vM (max q.1 0) :=
    hv.comp_continuous (by fun_prop) fun q => le_max_right _ _
  have hε := P.ε_nonneg
  refine continuous_pi fun i => ?_
  fin_cases i <;> simp only [posField, field, Pi.posPart_apply,
    Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val]
  · fun_prop (disch := intro q; positivity)
  · fun_prop
  · fun_prop (disch := intro q; positivity)
  · fun_prop
  · exact (hw.sub (by fun_prop)).add (Continuous.div (by fun_prop) (by fun_prop)
      fun q => by positivity)

-- The positive part of a state in the unit ball around `c` lies in the box `[0, ‖c‖ + 1]⁵`.
private lemma posPart_mem_Icc {y c : Fin 5 → ℝ} (hy : y ∈ closedBall c 1) :
    y⁺ ∈ Icc 0 (fun _ => ‖c‖ + 1) := by
  refine ⟨posPart_nonneg y, fun i => ?_⟩
  rw [Pi.posPart_apply, posPart_def]
  refine sup_le ?_ (by positivity)
  rw [mem_closedBall_iff_norm] at hy
  calc y i ≤ ‖y i‖ := Real.le_norm_self _
    _ ≤ ‖y‖ := norm_le_pi_norm y i
    _ ≤ ‖c‖ + ‖y - c‖ := norm_le_norm_add_norm_sub' y c
    _ ≤ ‖c‖ + 1 := by linarith

-- When `o`, `g`, `j_M` and `ξ` are positive, the positive-part field satisfies the local Lipschitz
-- hypothesis of `ode_maximal_solution_exit_compact` on `U = univ`.
private lemma posField_lipschitz (ho : 0 < P.o) (hg : 0 < P.g) (hjM : 0 < P.jM) (hξ : 0 < P.ξ)
    (vM : ℝ → ℝ) (q : ℝ × (Fin 5 → ℝ)) :
    ∃ C : NNReal, ∃ s ∈ 𝓝 q, ∀ t : ℝ, ∀ x y : Fin 5 → ℝ, (t, x) ∈ s ∩ univ →
      (t, y) ∈ s ∩ univ → dist (posField P vM (t, x)) (posField P vM (t, y)) ≤ C * dist x y := by
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith P (Icc_zero_subset_good P ho hg hjM hξ
    (fun _ => ‖q.2‖ + 1))
  refine ⟨K, univ ×ˢ closedBall q.2 1, prod_mem_nhds univ_mem (closedBall_mem_nhds _ one_pos), ?_⟩
  rintro t x y ⟨⟨-, hx⟩, -⟩ ⟨⟨-, hy⟩, -⟩
  calc dist (posField P vM (t, x)) (posField P vM (t, y))
      ≤ K * dist x⁺ y⁺ :=
        (hK _).dist_le_mul _ (posPart_mem_Icc hx) _ (posPart_mem_Icc hy)
    _ ≤ K * dist x y := by
      gcongr
      simpa using lipschitzWith_posPart.dist_le_mul x y

-- When `vM ≥ 0` on `[0, ∞)`, the positive-part field does not decrease a coordinate where it is
-- negative.
private lemma posField_nonneg_of_neg {vM : ℝ → ℝ} (hv₀ : ∀ t, 0 ≤ t → 0 ≤ vM t)
    (q : ℝ × (Fin 5 → ℝ)) (i : Fin 5) (hi : q.2 i < 0) : 0 ≤ posField P vM q i := by
  have hm : (q.2 i)⁺ = 0 := posPart_eq_zero.2 hi.le
  have hk : 0 ≤ 1 - P.k := sub_nonneg.2 P.k_le_one
  fin_cases i <;> simp only [posField, field, Pi.posPart_apply, Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val] at hm ⊢ <;> rw [hm]
  · simp
  · simpa using mul_nonneg (mul_nonneg (mul_nonneg P.l₁_nonneg (posPart_nonneg _))
      (posPart_nonneg _)) hk
  · simpa using P.s_nonneg
  · simpa using mul_nonneg P.p_nonneg hk
  · simpa using hv₀ _ (le_max_right _ _)

-- Along non-negative states, the total `N + T + I + E + M` grows at most affinely: the
-- transformation flux cancels, and each saturating term is at most its linear bound.
private lemma sum_field_le (ho : 0 < P.o) (hg : 0 < P.g) (hjM : 0 < P.jM) (hξ : 0 < P.ξ)
    {u V L : ℝ} (hu : u ≤ V) (hL₁ : P.a₁ ≤ L) (hL₂ : P.a₂ * P.d ≤ L) (hL₃ : P.r + P.pM ≤ L)
    (hL₄ : P.χ ≤ L) (hL : 0 ≤ L) {y : Fin 5 → ℝ} (hy : 0 ≤ y) :
    ∑ i, field P u y i ≤ L * ∑ i, y i + (P.s + P.p * (1 - P.k) + V) := by
  have h0 : 0 ≤ y 0 := hy 0
  have h1 : 0 ≤ y 1 := hy 1
  have h2 : 0 ≤ y 2 := hy 2
  have h3 : 0 ≤ y 3 := hy 3
  have h4 : 0 ≤ y 4 := hy 4
  have hk : 0 ≤ 1 - P.k := sub_nonneg.2 P.k_le_one
  have hε : 0 ≤ P.ε * y 1 := mul_nonneg P.ε_nonneg h1
  have e1 : 0 ≤ P.d₁ * y 1 * y 0 / (1 + P.ε * y 1) :=
    div_nonneg (mul_nonneg (mul_nonneg P.d₁_nonneg h1) h0) (by linarith)
  have e2 : P.r * y 2 * y 1 / (P.o + y 1) ≤ P.r * y 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg P.r_nonneg h2) ho.le]
  have e3 : 0 ≤ P.l₃ * y 2 * y 3 / (P.g + y 3) * (1 - P.k) :=
    mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg P.l₃_nonneg h2) h3) (by linarith)) hk
  have e4 : P.pM * y 2 * y 4 / (P.jM + y 4) ≤ P.pM * y 2 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg P.pM_nonneg h2) hjM.le]
  have e5 : P.χ * y 4 * y 2 / (P.ξ + y 2) ≤ P.χ * y 4 := by
    rw [div_le_iff₀ (by linarith)]
    nlinarith [mul_nonneg (mul_nonneg P.χ_nonneg h4) hξ.le]
  have q1 : 0 ≤ P.b₁ * y 0 * y 0 := mul_nonneg (mul_nonneg P.b₁_nonneg h0) h0
  have q2 : 0 ≤ P.b₂ * y 1 * y 1 := mul_nonneg (mul_nonneg P.b₂_nonneg h1) h1
  have q3 : 0 ≤ P.g₁ * y 2 * y 1 := mul_nonneg (mul_nonneg P.g₁_nonneg h2) h1
  have q4 : 0 ≤ P.md * y 1 := mul_nonneg P.md_nonneg h1
  have q5 : 0 ≤ P.g₂ * y 2 * y 1 := mul_nonneg (mul_nonneg P.g₂_nonneg h2) h1
  have q6 : 0 ≤ P.m * y 2 := mul_nonneg P.m_nonneg h2
  have q7 : 0 ≤ P.θ * y 3 := mul_nonneg P.θ_pos.le h3
  have q8 : 0 ≤ P.nM * y 4 := mul_nonneg P.nM_nonneg h4
  have l0 : P.a₁ * y 0 ≤ L * y 0 := mul_le_mul_of_nonneg_right hL₁ h0
  have l1 : P.a₂ * P.d * y 1 ≤ L * y 1 := mul_le_mul_of_nonneg_right hL₂ h1
  have l2 : (P.r + P.pM) * y 2 ≤ L * y 2 := mul_le_mul_of_nonneg_right hL₃ h2
  have l3 : 0 ≤ L * y 3 := mul_nonneg hL h3
  have l4 : P.χ * y 4 ≤ L * y 4 := mul_le_mul_of_nonneg_right hL₄ h4
  simp only [Fin.sum_univ_five, field, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  linarith

-- When `o`, `g`, `j_M` and `ξ` are positive and `vM` is continuous and non-negative on `[0, ∞)`,
-- every initial state in `ℝ⁵₊` starts a non-negative solution of the packed system for all
-- `t ≥ 0`, with two-sided derivatives.
private lemma exists_nonneg_solution (ho : 0 < P.o) (hg : 0 < P.g) (hjM : 0 < P.jM)
    (hξ : 0 < P.ξ) {vM : ℝ → ℝ} (hv : ContinuousOn vM (Ici 0)) (hv₀ : ∀ t, 0 ≤ t → 0 ≤ vM t)
    {x₀ : Fin 5 → ℝ} (hx₀ : 0 ≤ x₀) :
    ∃ x : ℝ → Fin 5 → ℝ, x 0 = x₀ ∧ (∀ t, 0 ≤ t → 0 ≤ x t) ∧
      ∀ t, 0 ≤ t → HasDerivAt x (field P (vM t) (x t)) t := by
  obtain ⟨J, α, hα0, hJo, h0J, hJc, hαd, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact univ
      (posField P vM) 0 x₀ isOpen_univ trivial
      (continuous_posField P ho hg hjM hξ hv).continuousOn
      fun q _ => posField_lipschitz P ho hg hjM hξ vM q
  have hd : ∀ t ∈ J, HasDerivAt α (posField P vM (t, α t)) t := fun t ht => (hαd t ht).2
  have hnn : ∀ t ∈ J, 0 ≤ t → 0 ≤ α t := by
    intro t ht ht0 i
    have hsub : Icc 0 t ⊆ J := hJc 0 h0J t ht
    refine nonneg_of_deriv_right_ge (C := 0) (u := fun s => α s i)
      (u' := fun s => posField P vM (s, α s) i)
      (fun s hs => (hasDerivAt_pi.1 (hd s (hsub hs)) i).continuousAt.continuousWithinAt)
      (fun s hs => (hasDerivAt_pi.1 (hd s (hsub (Ico_subset_Icc_self hs))) i).hasDerivWithinAt)
      (by rw [hα0]; exact hx₀ i) (fun s _ hneg => ?_) t ⟨ht0, le_rfl⟩
    rw [zero_mul]
    exact posField_nonneg_of_neg P hv₀ (s, α s) i hneg
  have hfield : ∀ t ∈ J, 0 ≤ t → posField P vM (t, α t) = field P (vM t) (α t) := by
    intro t ht ht0
    simp only [posField, max_eq_left ht0, posPart_eq_self.2 (hnn t ht ht0)]
  have hglobal : Ici 0 ⊆ J := by
    intro T hT0
    by_contra hTJ
    obtain ⟨V, hV⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := T)).exists_bound_of_continuousOn
      (hv.mono Icc_subset_Ici_self)
    have hV0 : 0 ≤ V := (norm_nonneg _).trans (hV 0 ⟨le_rfl, hT0⟩)
    have hk : 0 ≤ 1 - P.k := sub_nonneg.2 P.k_le_one
    have had : 0 ≤ P.a₂ * P.d := mul_nonneg P.a₂_nonneg P.d_nonneg
    have hC0 : 0 ≤ P.s + P.p * (1 - P.k) + V := by
      have := mul_nonneg P.p_nonneg hk
      linarith [P.s_nonneg]
    have hS₀ : 0 ≤ ∑ i, x₀ i := Finset.sum_nonneg fun i _ => hx₀ i
    have hL0 : 0 ≤ P.a₁ + P.a₂ * P.d + P.r + P.pM + P.χ := by
      linarith [P.a₁_nonneg, P.r_nonneg, P.pM_nonneg, P.χ_nonneg]
    -- The total stays below `B t = (S₀ + C + 1) e^{(L + 1) t}`.
    have hsum : ∀ t ∈ J, 0 ≤ t → t ≤ T → ∑ i, α t i ≤ (∑ i, x₀ i +
        (P.s + P.p * (1 - P.k) + V) + 1) *
          Real.exp ((P.a₁ + P.a₂ * P.d + P.r + P.pM + P.χ + 1) * t) := by
      intro t ht ht0 htT
      have hsub : Icc 0 t ⊆ J := hJc 0 h0J t ht
      refine MathlibExt.Analysis.ODE.ComparisonBounds.le_of_lt_on_eq (T := t)
        (f := fun s => ∑ i, α s i) (f' := fun s => ∑ i, posField P vM (s, α s) i)
        (fun s hs => HasDerivAt.fun_sum fun i _ => hasDerivAt_pi.1 (hd s (hsub hs)) i)
        (fun s _ => (((hasDerivAt_id' s).const_mul _).exp.const_mul _)) ?_ ?_ t ⟨ht0, le_rfl⟩
      · simp only [hα0, mul_zero, Real.exp_zero, mul_one]
        linarith
      · intro s hs heq
        have hsJ : s ∈ J := hsub (Ico_subset_Icc_self hs)
        have hvs : vM s ≤ V :=
          (le_abs_self _).trans (by simpa using hV s ⟨hs.1, hs.2.le.trans htT⟩)
        have key := sum_field_le P ho hg hjM hξ hvs (L := P.a₁ + P.a₂ * P.d + P.r + P.pM + P.χ)
          (by linarith [P.r_nonneg, P.pM_nonneg, P.χ_nonneg])
          (by linarith [P.a₁_nonneg, P.r_nonneg, P.pM_nonneg, P.χ_nonneg])
          (by linarith [P.a₁_nonneg, P.χ_nonneg]) (by linarith [P.a₁_nonneg, P.r_nonneg,
            P.pM_nonneg]) hL0 (hnn s hsJ hs.1)
        rw [← hfield s hsJ hs.1] at key
        rw [heq] at key
        have hexp : 1 ≤ Real.exp ((P.a₁ + P.a₂ * P.d + P.r + P.pM + P.χ + 1) * s) :=
          Real.one_le_exp (mul_nonneg (by linarith) hs.1)
        have hB : ∑ i, x₀ i + (P.s + P.p * (1 - P.k) + V) + 1 ≤
            (∑ i, x₀ i + (P.s + P.p * (1 - P.k) + V) + 1) *
              Real.exp ((P.a₁ + P.a₂ * P.d + P.r + P.pM + P.χ + 1) * s) :=
          le_mul_of_one_le_right (by linarith) hexp
        linarith
    obtain ⟨⟨c, hcJ, hc⟩, -⟩ := hexit (Icc 0 T ×ˢ Icc 0 (fun _ => (∑ i, x₀ i +
        (P.s + P.p * (1 - P.k) + V) + 1) *
          Real.exp ((P.a₁ + P.a₂ * P.d + P.r + P.pM + P.χ + 1) * T)))
      (isCompact_Icc.prod isCompact_Icc) (subset_univ _)
    have htJ : max c 0 ∈ J := by rcases max_choice c 0 with h | h <;> rw [h] <;> assumption
    have ht0 : 0 ≤ max c 0 := le_max_right _ _
    have htT : max c 0 ≤ T := by
      by_contra h
      exact hTJ (hJc 0 h0J (max c 0) htJ ⟨hT0, (not_le.1 h).le⟩)
    refine hc (max c 0) htJ (le_max_left _ _) ⟨⟨ht0, htT⟩, hnn _ htJ ht0, fun i => ?_⟩
    calc α (max c 0) i ≤ ∑ j, α (max c 0) j :=
          Finset.single_le_sum (fun j _ => hnn _ htJ ht0 j) (Finset.mem_univ i)
      _ ≤ _ := hsum _ htJ ht0 htT
      _ ≤ _ := by
        dsimp only
        gcongr
  refine ⟨α, hα0, fun t ht => hnn t (hglobal ht) ht, fun t ht => ?_⟩
  rw [← hfield t (hglobal ht) ht]
  exact hd t (hglobal ht)

/-! ### Uniqueness -/

-- When `o`, `g`, `j_M` and `ξ` are positive, any solution of the packed system on `[0, ∞)` agrees
-- there with a non-negative one that has the same initial state: the field is Lipschitz on a tube
-- around the non-negative solution.
private lemma eq_of_nonneg (ho : 0 < P.o) (hg : 0 < P.g) (hjM : 0 < P.jM) (hξ : 0 < P.ξ)
    {vM : ℝ → ℝ} {x y : ℝ → Fin 5 → ℝ} (hx₀ : ∀ t, 0 ≤ t → 0 ≤ x t)
    (hx : ∀ t, 0 ≤ t → HasDerivWithinAt x (field P (vM t) (x t)) (Ici 0) t)
    (hy : ∀ t, 0 ≤ t → HasDerivWithinAt y (field P (vM t) (y t)) (Ici 0) t) (h0 : y 0 = x 0) :
    ∀ t, 0 ≤ t → y t = x t := by
  intro T hT
  have hxc : ContinuousOn x (Icc 0 T) := fun t ht =>
    (hx t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  have hyc : ContinuousOn y (Icc 0 T) := fun t ht =>
    (hy t ht.1).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn hxc
  -- The tube radius `δ`, below the half-saturation constants and with `ε δ < 1`.
  have hμ0 : 0 < min (min P.o P.ξ) (min P.g P.jM) := lt_min (lt_min ho hξ) (lt_min hg hjM)
  have hε := P.ε_nonneg
  have hden : 0 < 2 * (1 + P.ε) := by positivity
  set δ := min (min (min P.o P.ξ) (min P.g P.jM)) 1 / (2 * (1 + P.ε)) with hδ
  have hδ0 : 0 < δ := div_pos (lt_min hμ0 one_pos) hden
  have hδmul : δ * (2 * (1 + P.ε)) = min (min (min P.o P.ξ) (min P.g P.jM)) 1 :=
    div_mul_cancel₀ _ hden.ne'
  have hm1 := min_le_right (min (min P.o P.ξ) (min P.g P.jM)) 1
  have hmμ := min_le_left (min (min P.o P.ξ) (min P.g P.jM)) 1
  have hεδ0 : 0 ≤ P.ε * δ := mul_nonneg hε hδ0.le
  have hεδ : P.ε * δ < 1 := by nlinarith
  have hδμ : δ < min (min P.o P.ξ) (min P.g P.jM) := by nlinarith
  have hbox := Icc_subset_good P hεδ
    (hδμ.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
    (hδμ.trans_le ((min_le_right _ _).trans (min_le_left _ _)))
    (hδμ.trans_le ((min_le_right _ _).trans (min_le_right _ _)))
    (hδμ.trans_le ((min_le_left _ _).trans (min_le_right _ _))) (fun _ => R + δ)
  obtain ⟨K, hK⟩ := exists_lipschitzOnWith P hbox
  have hball : ∀ t ∈ Icc 0 T, closedBall (x t) δ ⊆ Icc (fun _ => -δ) (fun _ => R + δ) := by
    intro t ht z hz
    rw [mem_closedBall, dist_pi_le_iff hδ0.le] at hz
    refine ⟨fun i => ?_, fun i => ?_⟩
    · have h1 := hz i
      rw [Real.dist_eq, abs_le] at h1
      have := hx₀ t ht.1 i
      simp only [Pi.zero_apply] at this
      linarith
    · have h1 := hz i
      rw [Real.dist_eq, abs_le] at h1
      have : x t i ≤ R := (Real.le_norm_self _).trans ((norm_le_pi_norm (x t) i).trans (hR t ht))
      linarith
  have htube := MathlibExt.Analysis.ODE.TubeBootstrap.tube_bootstrap
    (v := fun t => field P (vM t)) (f := x) (g := y) (g' := fun t => field P (vM t) (y t))
    (K := K) (ε := 0) (δ := 0) (margin := δ) (T := T) le_rfl hδ0
    (by rw [gronwallBound_ε0_δ0]; exact hδ0)
    (fun t ht => (hK (vM t)).mono (hball t ht)) hxc
    (fun t ht => (hx t ht.1).mono (Ici_subset_Ici.2 ht.1)) hyc
    (fun t ht _ => ⟨(hy t ht.1).mono (Ici_subset_Ici.2 ht.1), by rw [dist_self]⟩)
    (by rw [h0, dist_self])
  have h := (htube T ⟨hT, le_rfl⟩).2
  rw [gronwallBound_ε0_δ0] at h
  exact (dist_le_zero.1 h).symm

/-! ### Estrogen -/

open MathlibExt.Biology.Biophysics.CompartmentKinetics in
-- On `[0, ∞)`, the estrogen of a solution is the solution `amount` of `E' = p (1 - k) - θ E`.
private lemma IsSolution.estrogen_eq_amount {vM N T I E M : ℝ → ℝ}
    (h : IsSolution P vM N T I E M) {t : ℝ} (ht : 0 ≤ t) :
    E t = amount P.θ (P.p * (1 - P.k)) (E 0) t := by
  have hlip : ∀ _ : ℝ, LipschitzWith ⟨P.θ, P.θ_pos.le⟩
      (fun e : ℝ => P.p * (1 - P.k) - P.θ * e) := fun _ =>
    LipschitzWith.of_dist_le_mul fun a b => by
      rw [Real.dist_eq, Real.dist_eq,
        show P.p * (1 - P.k) - P.θ * a - (P.p * (1 - P.k) - P.θ * b) = P.θ * (b - a) by ring,
        abs_mul, abs_of_pos P.θ_pos, abs_sub_comm]
      rfl
  exact ODE_solution_unique (v := fun _ e => P.p * (1 - P.k) - P.θ * e) hlip
    (fun s hs => (h.deriv_estrogen s hs.1).continuousWithinAt.mono Icc_subset_Ici_self)
    (fun s hs => (h.deriv_estrogen s hs.1).mono (Ici_subset_Ici.2 hs.1))
    (fun s _ => (hasDerivAt_amount _ _ _ s).continuousAt.continuousWithinAt)
    (fun s _ => (hasDerivAt_amount _ _ _ s).hasDerivWithinAt) (amount_zero _ _ _).symm
    ⟨ht, le_rfl⟩

/-! ### The main theorem -/

open MathlibExt.Biology.Biophysics.CompartmentKinetics in
/-- **Five-compartment ER-positive breast cancer model: well-posedness and estrogen relaxation.**
Let `P` be parameters of the model (`Params`), write `ℝ⁵₊ = [0, ∞)⁵` and `E* = p (1 - k) / θ`, and
take solutions in the sense of `IsSolution`.

1. If the half-saturation constants `o`, `g`, `j_M` and `ξ` are positive and the dosing schedule
   `vM` is continuous and non-negative on `[0, ∞)`, then for every initial state
   `(N₀, T₀, I₀, E₀, M₀)` in `ℝ⁵₊` there is a solution with
   `(N, T, I, E, M)(0) = (N₀, T₀, I₀, E₀, M₀)`.
2. If `o`, `g`, `j_M` and `ξ` are positive and `vM` is non-negative on `[0, ∞)`, then any two
   solutions with the same initial state in `ℝ⁵₊` agree at every `t ≥ 0`, with no sign or
   boundedness assumed of them at later times.
3. If `vM` is non-negative on `[0, ∞)`, then `ℝ⁵₊` is positively invariant: if the state of a
   solution lies in `ℝ⁵₊` at a time `t₀ ≥ 0`, it lies in `ℝ⁵₊` at every `t ≥ t₀`. Here `o`, `g`,
   `j_M` and `ξ` may be `0`, and `vM` need not be continuous.
4. For every `vM`, every solution has `E(t) = E* + (E(0) - E*) e^{-θ t}` for `t ≥ 0`, so
   `E(t) → E*` as `t → ∞`.
5. For every real `N`, the transformation flux at `E*` is
   `l₁ N E* (1 - k) = l₁ p (1 - k)² N / θ`.

Source: H. Akil and N. Idrissi Fatmi, arXiv:2205.11974, Section III.A: Theorem 1 (system (1) has a
unique solution in `ℝ⁵₊`) and Theorem 2 (`ℝ⁵₊` is positively invariant), for the non-negative
variables and parameters of Remark 1; Section III.B takes all parameters positive. The source
states no regularity hypothesis on `vM`; continuity, the standard hypothesis for classical
solutions, is added here. Items 4 and 5 are standard and not stated in the cited source, which
gives the equilibrium value `E* = (1 - k) p / θ` in Section III.B. -/
theorem wellPosed_and_estrogen_relaxation :
    (0 < P.o → 0 < P.g → 0 < P.jM → 0 < P.ξ → ∀ vM : ℝ → ℝ, ContinuousOn vM (Ici 0) →
      (∀ t, 0 ≤ t → 0 ≤ vM t) → ∀ N₀ T₀ I₀ E₀ M₀ : ℝ, 0 ≤ N₀ → 0 ≤ T₀ → 0 ≤ I₀ → 0 ≤ E₀ →
        0 ≤ M₀ → ∃ N T I E M : ℝ → ℝ, IsSolution P vM N T I E M ∧
          N 0 = N₀ ∧ T 0 = T₀ ∧ I 0 = I₀ ∧ E 0 = E₀ ∧ M 0 = M₀) ∧
    (0 < P.o → 0 < P.g → 0 < P.jM → 0 < P.ξ → ∀ vM : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ vM t) →
      ∀ N T I E M N' T' I' E' M' : ℝ → ℝ, IsSolution P vM N T I E M →
        IsSolution P vM N' T' I' E' M' → 0 ≤ N 0 → 0 ≤ T 0 → 0 ≤ I 0 → 0 ≤ E 0 → 0 ≤ M 0 →
        N' 0 = N 0 → T' 0 = T 0 → I' 0 = I 0 → E' 0 = E 0 → M' 0 = M 0 →
        ∀ t, 0 ≤ t → N' t = N t ∧ T' t = T t ∧ I' t = I t ∧ E' t = E t ∧ M' t = M t) ∧
    (∀ vM : ℝ → ℝ, (∀ t, 0 ≤ t → 0 ≤ vM t) → ∀ N T I E M : ℝ → ℝ,
      IsSolution P vM N T I E M → ∀ t₀, 0 ≤ t₀ →
        0 ≤ N t₀ → 0 ≤ T t₀ → 0 ≤ I t₀ → 0 ≤ E t₀ → 0 ≤ M t₀ →
        ∀ t, t₀ ≤ t → 0 ≤ N t ∧ 0 ≤ T t ∧ 0 ≤ I t ∧ 0 ≤ E t ∧ 0 ≤ M t) ∧
    (∀ vM N T I E M : ℝ → ℝ, IsSolution P vM N T I E M →
      (∀ t, 0 ≤ t → E t = P.p * (1 - P.k) / P.θ +
        (E 0 - P.p * (1 - P.k) / P.θ) * Real.exp (-P.θ * t)) ∧
      Tendsto E atTop (𝓝 (P.p * (1 - P.k) / P.θ))) ∧
    ∀ n : ℝ, P.l₁ * n * (P.p * (1 - P.k) / P.θ) * (1 - P.k) =
      P.l₁ * P.p * (1 - P.k) ^ 2 * n / P.θ := by
  refine ⟨fun ho hg hjM hξ vM hv hv₀ => ?_, fun ho hg hjM hξ vM hv₀ => ?_,
    fun vM hv₀ N T I E M h t₀ ht₀ hN hT hI hE hM t ht => ?_,
    fun vM N T I E M h => ⟨fun t ht => ?_, ?_⟩, fun n => by ring⟩
  · intro N₀ T₀ I₀ E₀ M₀ hN hT hI hE hM
    have h0 : (0 : Fin 5 → ℝ) ≤ ![N₀, T₀, I₀, E₀, M₀] := by
      intro i
      fin_cases i <;> simpa
    obtain ⟨x, hx0, -, hx⟩ := exists_nonneg_solution P ho hg hjM hξ hv hv₀ h0
    refine ⟨_, _, _, _, _,
      isSolution_of_hasDerivWithinAt P fun t ht => (hx t ht).hasDerivWithinAt, ?_⟩
    simp [hx0]
  · intro N T I E M N' T' I' E' M' h h' hN hT hI hE hM hN' hT' hI' hE' hM' t ht
    have h0 : 0 ≤ pack N T I E M 0 := by
      intro i
      fin_cases i <;> simpa [pack]
    have hpack : pack N' T' I' E' M' 0 = pack N T I E M 0 := by
      simp [pack, hN', hT', hI', hE', hM']
    have he := eq_of_nonneg P ho hg hjM hξ (fun s hs => h.pack_nonneg P hv₀ le_rfl h0 s hs)
      (fun s hs => h.hasDerivWithinAt_pack P hs) (fun s hs => h'.hasDerivWithinAt_pack P hs)
      hpack t ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [pack] using congrFun he 0
    · simpa [pack] using congrFun he 1
    · simpa [pack] using congrFun he 2
    · simpa [pack] using congrFun he 3
    · simpa [pack] using congrFun he 4
  · have h0 : 0 ≤ pack N T I E M t₀ := by
      intro i
      fin_cases i <;> simpa [pack]
    have hnn := h.pack_nonneg P hv₀ ht₀ h0 t ht
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simpa [pack] using hnn 0
    · simpa [pack] using hnn 1
    · simpa [pack] using hnn 2
    · simpa [pack] using hnn 3
    · simpa [pack] using hnn 4
  · rw [h.estrogen_eq_amount P ht, amount_eq_of_ne_zero P.θ_pos.ne']
  · refine Tendsto.congr' ?_ (tendsto_amount P.θ_pos (P.p * (1 - P.k)) (E 0))
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (h.estrogen_eq_amount P ht).symm

end Domains.Biology.CancerGenomics.ERPositiveCombinedTherapy
