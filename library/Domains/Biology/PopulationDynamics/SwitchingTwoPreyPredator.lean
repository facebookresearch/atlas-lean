/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Order.Compact
import MathlibExt.Analysis.ODE.MaximalSolution
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Well-posedness and dissipativity of a switching two-prey one-predator system

`Domains.Biology.PopulationDynamics.SwitchingTwoPreyPredator.Parameters` bundles the rates of a
model of two competing prey and one predator whose predation coefficients and conversion
efficiencies depend on an environmental state in `Fin 2`. `Parameters.growth` gives the per-capita
growth rates, `Parameters.field` the vector field in a fixed environment, and
`Parameters.IsSolution` the solutions on `[0, ∞)` along an environment path.

## Main results

* `Parameters.wellPosed_dissipative`: along every environment path that switches at times
  increasing to infinity, every nonnegative initial state starts a solution; two solutions along
  the same environment path with the same initial state agree; solutions stay nonnegative, and
  solutions with positive initial densities keep positive densities; and every nonnegative solution,
  along any environment path, eventually enters a fixed compact set and stays there.
-/

public section

namespace Domains.Biology.PopulationDynamics.SwitchingTwoPreyPredator

open Set Filter Topology

/-- **Rates of the switching two-prey one-predator model.** For prey densities $x_1, x_2$, a
predator density $x_3$ and an environmental state $j \in S = \{1, 2\}$, the rates are the common
intrinsic growth rate $r > 0$ of the prey, the death rate $d > 0$ of the predator, the competition
coefficients $b_1, b_2 > 0$ of each prey on the other, and the predation coefficients
$c_i(j) > 0$ and conversion efficiencies $e_i(j) > 0$ of prey $i$ in environment $j$, the only
rates that depend on the environment. Bundling these rates and their signs into one type, and
indexing the species $x_1, x_2, x_3$ by $0, 1, 2$ and the environments $1, 2$ by $0, 1$, is
introduced here.

Source: as defined on the repository page
[Persistence and extinction of a switching two-prey one-predator system](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/stochastic-and-random-environment-dynamics/stochastic-population-models/two-prey-one-predator-under-random-switching/persistence-and-extinction-of-a-switching-two-prey-one-predator-system.md),
which credits A. Hening, D. H. Nguyen, N. Nguyen and H. Watts, *Random Switching in an Ecosystem
with Two Prey and One Predator*, SIAM Journal on Mathematical Analysis 55 (2023), 347–366, with
locators from its [preprint version, arXiv:2111.12750 (2021) (Theorems 1–4, Lemmas 2.1–2.3,
Lemma 3.1, Proposition 3.1)][hening2021randomswitching] (not read; unverified). -/
structure Parameters where
  /-- The intrinsic growth rate of both prey. -/
  r : ℝ
  /-- The death rate of the predator. -/
  d : ℝ
  /-- The competition coefficients: `b 0` of the second prey on the first, `b 1` of the first
  prey on the second. -/
  b : Fin 2 → ℝ
  /-- The predation coefficient on prey `i` in environment `j`. -/
  c : Fin 2 → Fin 2 → ℝ
  /-- The conversion efficiency of prey `i` in environment `j`. -/
  e : Fin 2 → Fin 2 → ℝ
  /-- The intrinsic growth rate is positive. -/
  r_pos : 0 < r
  /-- The death rate is positive. -/
  d_pos : 0 < d
  /-- The competition coefficients are positive. -/
  b_pos : ∀ i, 0 < b i
  /-- The predation coefficients are positive. -/
  c_pos : ∀ i j, 0 < c i j
  /-- The conversion efficiencies are positive. -/
  e_pos : ∀ i j, 0 < e i j

namespace Parameters

variable (P : Parameters)

/-- **Per-capita growth rates of the switching two-prey one-predator model.** In environment $j$
the per-capita growth rates of the prey $x_1, x_2$ and of the predator $x_3$ are
$f_1 = r - x_1 - b_1 x_2 - c_1(j) x_3$, $f_2 = r - x_2 - b_2 x_1 - c_2(j) x_3$ and
$f_3 = e_1(j) x_1 + e_2(j) x_2 - d$.

Source: as defined on the repository page
[Persistence and extinction of a switching two-prey one-predator system](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/stochastic-and-random-environment-dynamics/stochastic-population-models/two-prey-one-predator-under-random-switching/persistence-and-extinction-of-a-switching-two-prey-one-predator-system.md),
which credits A. Hening, D. H. Nguyen, N. Nguyen and H. Watts, *Random Switching in an Ecosystem
with Two Prey and One Predator*, SIAM Journal on Mathematical Analysis 55 (2023), 347–366, with
locators from its [preprint version, arXiv:2111.12750 (2021) (Theorems 1–4, Lemmas 2.1–2.3,
Lemma 3.1, Proposition 3.1)][hening2021randomswitching] (not read; unverified). -/
def growth (j : Fin 2) (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![P.r - x 0 - P.b 0 * x 1 - P.c 0 j * x 2,
    P.r - x 1 - P.b 1 * x 0 - P.c 1 j * x 2,
    P.e 0 j * x 0 + P.e 1 j * x 1 - P.d]

/-- **Vector field of the switching two-prey one-predator model in a fixed environment.** In
environment $j$ the densities evolve by $\dot x_i = x_i f_i(x, j)$ for $i = 1, 2, 3$.

Source: as defined on the repository page
[Persistence and extinction of a switching two-prey one-predator system](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/stochastic-and-random-environment-dynamics/stochastic-population-models/two-prey-one-predator-under-random-switching/persistence-and-extinction-of-a-switching-two-prey-one-predator-system.md),
which credits A. Hening, D. H. Nguyen, N. Nguyen and H. Watts, *Random Switching in an Ecosystem
with Two Prey and One Predator*, SIAM Journal on Mathematical Analysis 55 (2023), 347–366, with
locators from its [preprint version, arXiv:2111.12750 (2021) (Theorems 1–4, Lemmas 2.1–2.3,
Lemma 3.1, Proposition 3.1)][hening2021randomswitching] (not read; unverified). -/
def field (j : Fin 2) (x : Fin 3 → ℝ) : Fin 3 → ℝ := fun i => x i * P.growth j x i

/-- **Solutions of the switching two-prey one-predator model along an environment path.** For an
environment path $\xi : [0, \infty) \to S$, a solution is a continuous curve $x$ on $[0, \infty)$
with $\dot x_i = x_i f_i(x, \xi(t))$ for $i = 1, 2, 3$, read with right derivatives at every
$t \ge 0$, where the environment may jump. Reading the system pathwise along an environment path,
with right derivatives, is introduced here.

Source: as defined on the repository page
[Persistence and extinction of a switching two-prey one-predator system](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/stochastic-and-random-environment-dynamics/stochastic-population-models/two-prey-one-predator-under-random-switching/persistence-and-extinction-of-a-switching-two-prey-one-predator-system.md),
which credits A. Hening, D. H. Nguyen, N. Nguyen and H. Watts, *Random Switching in an Ecosystem
with Two Prey and One Predator*, SIAM Journal on Mathematical Analysis 55 (2023), 347–366, with
locators from its [preprint version, arXiv:2111.12750 (2021) (Theorems 1–4, Lemmas 2.1–2.3,
Lemma 3.1, Proposition 3.1)][hening2021randomswitching] (not read; unverified). -/
def IsSolution (ξ : ℝ → Fin 2) (x : ℝ → Fin 3 → ℝ) : Prop :=
  ContinuousOn x (Ici 0) ∧ ∀ t, 0 ≤ t → HasDerivWithinAt x (P.field (ξ t) (x t)) (Ici t) t

-- The weights of the Lyapunov function `V = w₀ x₀ + w₁ x₁ + x₂`.
private noncomputable def weight (i : Fin 2) : ℝ := max (P.e i 0 / P.c i 0) (P.e i 1 / P.c i 1)

private noncomputable def lyap (x : Fin 3 → ℝ) : ℝ := P.weight 0 * x 0 + P.weight 1 * x 1 + x 2

private noncomputable def lyapRate : ℝ := min 1 P.d

private noncomputable def lyapBound : ℝ := (P.weight 0 + P.weight 1) * (P.r + 1) ^ 2 / 4

private theorem weight_pos (i : Fin 2) : 0 < P.weight i :=
  lt_max_of_lt_left (div_pos (P.e_pos i 0) (P.c_pos i 0))

private theorem e_le_weight_mul (i j : Fin 2) : P.e i j ≤ P.weight i * P.c i j := by
  have h : P.e i j / P.c i j ≤ P.weight i := by
    fin_cases j
    · exact le_max_left _ _
    · exact le_max_right _ _
  rwa [div_le_iff₀ (P.c_pos i j)] at h

private theorem lyapRate_pos : 0 < P.lyapRate := lt_min one_pos P.d_pos

-- The derivative of `V` along the field is at most `M - δ V` on the nonnegative orthant.
private theorem lyap_field_le (j : Fin 2) {x : Fin 3 → ℝ} (hx : ∀ i, 0 ≤ x i) :
    P.lyap (P.field j x) ≤ P.lyapBound - P.lyapRate * P.lyap x := by
  have h0 := hx 0
  have h1 := hx 1
  have h2 := hx 2
  have hw0 := P.weight_pos 0
  have hw1 := P.weight_pos 1
  have he0 := P.e_le_weight_mul 0 j
  have he1 := P.e_le_weight_mul 1 j
  have hb0 := P.b_pos 0
  have hb1 := P.b_pos 1
  have hδ1 : P.lyapRate ≤ 1 := min_le_left _ _
  have hδd : P.lyapRate ≤ P.d := min_le_right _ _
  have hδ0 := P.lyapRate_pos
  simp only [lyap, field, growth, lyapBound, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have q0 : x 0 * (P.r - x 0) ≤ (P.r + 1) ^ 2 / 4 - x 0 := by
    nlinarith [sq_nonneg (x 0 - (P.r + 1) / 2)]
  have q1 : x 1 * (P.r - x 1) ≤ (P.r + 1) ^ 2 / 4 - x 1 := by
    nlinarith [sq_nonneg (x 1 - (P.r + 1) / 2)]
  have c0 : 0 ≤ (P.weight 0 * P.c 0 j - P.e 0 j) * (x 0 * x 2) :=
    mul_nonneg (by linarith) (mul_nonneg h0 h2)
  have c1 : 0 ≤ (P.weight 1 * P.c 1 j - P.e 1 j) * (x 1 * x 2) :=
    mul_nonneg (by linarith) (mul_nonneg h1 h2)
  have c2 : 0 ≤ (P.weight 0 * P.b 0 + P.weight 1 * P.b 1) * (x 0 * x 1) :=
    mul_nonneg (by positivity) (mul_nonneg h0 h1)
  have d0 : P.lyapRate * (P.weight 0 * x 0) ≤ P.weight 0 * x 0 := by
    nlinarith [mul_nonneg hw0.le h0]
  have d1 : P.lyapRate * (P.weight 1 * x 1) ≤ P.weight 1 * x 1 := by
    nlinarith [mul_nonneg hw1.le h1]
  have d2 : P.lyapRate * x 2 ≤ P.d * x 2 := mul_le_mul_of_nonneg_right hδd h2
  nlinarith [mul_le_mul_of_nonneg_left q0 hw0.le, mul_le_mul_of_nonneg_left q1 hw1.le]

/-! ### Invariance of the faces and the interior -/

-- A coordinate with right derivative `u g`, `|g| ≤ C`, that starts positive stays positive. Main's
-- `pos_of_neg_mul_le_hasDerivWithinAt` (ScalarLinearPositivity) asks for derivatives within
-- `[0, ∞)`, which fail at the switching times; this version uses right derivatives.
private theorem pos_of_rightDeriv {u g : ℝ → ℝ} {a b C : ℝ} (hu : ContinuousOn u (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt u (u t * g t) (Ici t) t)
    (hg : ∀ t ∈ Ico a b, |g t| ≤ C) (ha : 0 < u a) : ∀ t ∈ Icc a b, 0 < u t := by
  set k := |C| + 1
  set κ := u a / 2 with hκdef
  have hk : 0 < k := by positivity
  have hκ : 0 < κ := by positivity
  have hB : ∀ t, HasDerivAt (fun t => -(κ * Real.exp (-k * (t - a))))
      (k * (κ * Real.exp (-k * (t - a)))) t := by
    intro t
    have h1 : HasDerivAt (fun t => -k * (t - a)) (-k) t := by
      simpa using ((hasDerivAt_id t).sub_const a).const_mul (-k)
    convert (h1.exp.const_mul κ).neg using 1
    ring
  have key := image_le_of_deriv_right_lt_deriv_boundary (f := fun t => -u t)
    (f' := fun t => -(u t * g t)) hu.neg (fun t ht => (hd t ht).neg)
    (by simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; linarith [hκdef]) hB
    (fun t ht heq => by
      have hut : u t = κ * Real.exp (-k * (t - a)) := by linarith
      have hpos : 0 < u t := by rw [hut]; positivity
      have h1 : -(u t * g t) ≤ u t * |C| := by
        have := neg_abs_le (g t)
        have h2 := (hg t ht).trans (le_abs_self C)
        nlinarith [abs_le.1 (show |g t| ≤ |C| from h2)]
      rw [← hut]
      nlinarith)
  intro t ht
  have h := key ht
  have : 0 < κ * Real.exp (-k * (t - a)) := by positivity
  linarith

private theorem contDiff_field (j : Fin 2) {n : WithTop ℕ∞} : ContDiff ℝ n (P.field j) := by
  refine contDiff_pi.2 fun i => ?_
  fin_cases i <;> simp only [field, growth, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons] <;> fun_prop

-- A bound on the per-capita growth rates over a compact set of states, in both environments.
private theorem exists_growth_bound {S : Set (Fin 3 → ℝ)} (hS : IsCompact S) :
    ∃ C, ∀ y ∈ S, ∀ j i, |P.growth j y i| ≤ C := by
  have hc : Continuous fun y : Fin 3 → ℝ => fun ji : Fin 2 × Fin 3 => P.growth ji.1 y ji.2 := by
    refine continuous_pi fun ji => ?_
    have := ((P.contDiff_field ji.1 (n := 0)).continuous)
    fin_cases ji <;> simp only [growth, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;> fun_prop
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun y hy j i => ?_⟩
  have h := (norm_le_pi_norm (fun ji : Fin 2 × Fin 3 => P.growth ji.1 y ji.2) (j, i)).trans
    (hC y hy)
  rwa [Real.norm_eq_abs] at h

-- Invariance of the faces and of the interior on a time interval.
private theorem invariant_on {ξ : ℝ → Fin 2} {x : ℝ → Fin 3 → ℝ} {a b : ℝ}
    (hx : ContinuousOn x (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt x (P.field (ξ t) (x t)) (Ici t) t) (i : Fin 3) :
    (x a i = 0 → ∀ t ∈ Icc a b, x t i = 0) ∧ (0 < x a i → ∀ t ∈ Icc a b, 0 < x t i) := by
  obtain ⟨C, hC⟩ := P.exists_growth_bound (isCompact_Icc.image_of_continuousOn hx)
  have hg : ∀ t ∈ Ico a b, |P.growth (ξ t) (x t) i| ≤ C :=
    fun t ht => hC _ ⟨t, Ico_subset_Icc_self ht, rfl⟩ _ _
  have hu : ContinuousOn (fun s => x s i) (Icc a b) := (continuous_apply i).comp_continuousOn hx
  have hdi : ∀ t ∈ Ico a b, HasDerivWithinAt (fun s => x s i)
      (x t i * P.growth (ξ t) (x t) i) (Ici t) t := fun t ht => hasDerivWithinAt_pi.1 (hd t ht) i
  refine ⟨fun h0 => eq_zero_of_abs_deriv_le_mul_abs_self_of_eq_zero_right (K := C) hu hdi h0
    fun t ht => ?_, pos_of_rightDeriv hu hdi hg⟩
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, mul_comm C]
  exact mul_le_mul_of_nonneg_left (hg t ht) (abs_nonneg _)

private theorem nonneg_on {ξ : ℝ → Fin 2} {x : ℝ → Fin 3 → ℝ} {a b : ℝ}
    (hx : ContinuousOn x (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt x (P.field (ξ t) (x t)) (Ici t) t)
    (h0 : ∀ i, 0 ≤ x a i) : ∀ t ∈ Icc a b, ∀ i, 0 ≤ x t i := by
  intro t ht i
  rcases (h0 i).eq_or_lt with h | h
  · exact ((P.invariant_on hx hd i).1 h.symm t ht).ge
  · exact ((P.invariant_on hx hd i).2 h t ht).le

/-! ### Dissipativity -/

-- The Lyapunov bound `V(x t) ≤ M/δ + (V(x a) - M/δ) e^{-δ (t - a)}` on a time interval.
private theorem lyap_le_on {ξ : ℝ → Fin 2} {x : ℝ → Fin 3 → ℝ} {a b : ℝ}
    (hx : ContinuousOn x (Icc a b))
    (hd : ∀ t ∈ Ico a b, HasDerivWithinAt x (P.field (ξ t) (x t)) (Ici t) t)
    (h0 : ∀ i, 0 ≤ x a i) : ∀ t ∈ Icc a b, P.lyap (x t) ≤ P.lyapBound / P.lyapRate +
      (P.lyap (x a) - P.lyapBound / P.lyapRate) * Real.exp (-P.lyapRate * (t - a)) := by
  set δ := P.lyapRate
  set M := P.lyapBound
  set A := P.lyap (x a) - M / δ
  have hδ : 0 < δ := P.lyapRate_pos
  have hnn := P.nonneg_on hx hd h0
  have hf : ContinuousOn (fun s => P.lyap (x s)) (Icc a b) := by
    have hc : Continuous P.lyap := by unfold lyap; fun_prop
    exact hc.comp_continuousOn hx
  have hf' : ∀ t ∈ Ico a b, HasDerivWithinAt (fun s => P.lyap (x s))
      (P.lyap (P.field (ξ t) (x t))) (Ici t) t := by
    intro t ht
    have h := hasDerivWithinAt_pi.1 (hd t ht)
    exact (((h 0).const_mul (P.weight 0)).add ((h 1).const_mul (P.weight 1))).add (h 2)
  intro t ht
  refine le_of_forall_pos_le_add fun η hη => ?_
  have hB : ∀ s, HasDerivAt (fun s => M / δ + A * Real.exp (-δ * (s - a)) + η)
      (-δ * (A * Real.exp (-δ * (s - a)))) s := by
    intro s
    have h1 : HasDerivAt (fun s => -δ * (s - a)) (-δ) s := by
      simpa using ((hasDerivAt_id s).sub_const a).const_mul (-δ)
    convert ((h1.exp.const_mul A).const_add (M / δ)).add_const η using 1
    ring
  have key := image_le_of_deriv_right_lt_deriv_boundary hf hf'
    (by simp only [sub_self, mul_zero, Real.exp_zero, mul_one]; linarith) hB
    (fun s hs heq => by
      have hle := P.lyap_field_le (ξ s) (hnn s (Ico_subset_Icc_self hs))
      have hM : M = δ * (M / δ) := by field_simp
      nlinarith [mul_pos hδ hη])
  have h := key ht
  linarith

-- The side of a box containing every nonnegative state with `V ≤ R`.
private noncomputable def boxRadius (R : ℝ) : ℝ := R * (1 / P.weight 0 + 1 / P.weight 1 + 1)

private theorem lyap_nonneg {y : Fin 3 → ℝ} (hy : ∀ i, 0 ≤ y i) : 0 ≤ P.lyap y :=
  add_nonneg (add_nonneg (mul_nonneg (P.weight_pos 0).le (hy 0))
    (mul_nonneg (P.weight_pos 1).le (hy 1))) (hy 2)

private theorem coord_le_boxRadius {y : Fin 3 → ℝ} (hy : ∀ i, 0 ≤ y i) {R : ℝ}
    (hR : P.lyap y ≤ R) : ∀ i, y i ≤ P.boxRadius R := by
  have hw0 := P.weight_pos 0
  have hw1 := P.weight_pos 1
  have h0 := hy 0
  have h1 := hy 1
  have h2 := hy 2
  have hR0 : 0 ≤ R := (P.lyap_nonneg hy).trans hR
  have hi0 : 0 < 1 / P.weight 0 := one_div_pos.2 hw0
  have hi1 : 0 < 1 / P.weight 1 := one_div_pos.2 hw1
  have hV : P.weight 0 * y 0 + P.weight 1 * y 1 + y 2 ≤ R := hR
  unfold boxRadius
  intro i
  fin_cases i
  · have h : P.weight 0 * y 0 ≤ R := by nlinarith [mul_nonneg hw1.le h1]
    have h' : y 0 ≤ R * (1 / P.weight 0) := by
      rw [mul_one_div, le_div_iff₀ hw0]; linarith
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith) hR0)
  · have h : P.weight 1 * y 1 ≤ R := by nlinarith [mul_nonneg hw0.le h0]
    have h' : y 1 ≤ R * (1 / P.weight 1) := by
      rw [mul_one_div, le_div_iff₀ hw1]; linarith
    exact h'.trans (mul_le_mul_of_nonneg_left (by linarith) hR0)
  · have h : y 2 ≤ R := by nlinarith [mul_nonneg hw0.le h0, mul_nonneg hw1.le h1]
    have h' : R ≤ R * (1 / P.weight 0 + 1 / P.weight 1 + 1) := by nlinarith
    exact h.trans h'

/-! ### Constant environments -/

private theorem field_locallyLipschitz (j : Fin 2) (p : ℝ × (Fin 3 → ℝ)) :
    ∃ C : NNReal, ∃ s ∈ 𝓝 p, ∀ t : ℝ, ∀ x y : Fin 3 → ℝ,
      (t, x) ∈ s ∩ univ → (t, y) ∈ s ∩ univ →
        dist (Function.uncurry (fun _ : ℝ => P.field j) (t, x))
          (Function.uncurry (fun _ : ℝ => P.field j) (t, y)) ≤ C * dist x y := by
  obtain ⟨C, t, ht, hC⟩ := (P.contDiff_field j (n := 1)).locallyLipschitz p.2
  exact ⟨C, univ ×ˢ t, prod_mem_nhds univ_mem ht,
    fun _ x y hx hy => hC.dist_le_mul x hx.1.2 y hy.1.2⟩

-- In a constant environment every nonnegative state starts a solution defined for all `t ≥ 0`:
-- the maximal solution stays nonnegative with `V` bounded, hence in a compact box, so it cannot
-- leave every compact set in finite time.
private theorem exists_flow (j : Fin 2) (y : Fin 3 → ℝ) (hy : ∀ i, 0 ≤ y i) :
    ∃ x : ℝ → Fin 3 → ℝ, x 0 = y ∧ ∀ t, 0 ≤ t → HasDerivAt x (P.field j (x t)) t := by
  obtain ⟨J, x, hx0, -, h0J, hJc, hxd, hexit⟩ :=
    MathlibExt.Analysis.ODE.MaximalSolutionWanted.ode_maximal_solution_exit_compact univ
      (Function.uncurry (fun _ : ℝ => P.field j)) 0 y isOpen_univ trivial
      ((P.contDiff_field j (n := 0)).continuous.comp continuous_snd).continuousOn
      fun p _ => P.field_locallyLipschitz j p
  have hd : ∀ t ∈ J, HasDerivAt x (P.field j (x t)) t := fun t ht => (hxd t ht).2
  set R := max (P.lyap y) (P.lyapBound / P.lyapRate)
  have hbd : ∀ T ∈ J, 0 ≤ T → (∀ i, 0 ≤ x T i) ∧ P.lyap (x T) ≤ R := by
    intro T hT hT0
    have hsub : Icc 0 T ⊆ J := hJc 0 h0J T hT
    have hc : ContinuousOn x (Icc 0 T) :=
      fun s hs => (hd s (hsub hs)).continuousAt.continuousWithinAt
    have hd' : ∀ s ∈ Ico 0 T, HasDerivWithinAt x (P.field ((fun _ => j) s) (x s)) (Ici s) s :=
      fun s hs => (hd s (hsub (Ico_subset_Icc_self hs))).hasDerivWithinAt
    have h0 : ∀ i, 0 ≤ x 0 i := by rw [hx0]; exact hy
    refine ⟨P.nonneg_on hc hd' h0 T ⟨hT0, le_rfl⟩, ?_⟩
    have hl := P.lyap_le_on hc hd' h0 T ⟨hT0, le_rfl⟩
    rw [hx0] at hl
    have he : Real.exp (-P.lyapRate * (T - 0)) ≤ 1 :=
      Real.exp_le_one_iff.2 (by nlinarith [P.lyapRate_pos])
    have he0 : 0 < Real.exp (-P.lyapRate * (T - 0)) := Real.exp_pos _
    rcases le_total (P.lyap y) (P.lyapBound / P.lyapRate) with h | h
    · nlinarith [le_max_right (P.lyap y) (P.lyapBound / P.lyapRate)]
    · nlinarith [le_max_left (P.lyap y) (P.lyapBound / P.lyapRate)]
  have hglobal : Ici 0 ⊆ J := by
    intro T hT0
    by_contra hTJ
    obtain ⟨⟨c, hcJ, hc⟩, -⟩ := hexit (Icc 0 T ×ˢ (univ.pi fun _ => Icc 0 (P.boxRadius R)))
      (isCompact_Icc.prod (isCompact_univ_pi fun _ => isCompact_Icc)) (subset_univ _)
    have htJ : max c 0 ∈ J := by rcases max_choice c 0 with h | h <;> rw [h] <;> assumption
    set t := max c 0
    have ht0 : 0 ≤ t := le_max_right _ _
    have htT : t ≤ T := by
      by_contra h
      exact hTJ (hJc 0 h0J t htJ ⟨hT0, (not_le.1 h).le⟩)
    obtain ⟨hnn, hV⟩ := hbd t htJ ht0
    exact hc t htJ (le_max_left _ _)
      ⟨⟨ht0, htT⟩, fun i _ => ⟨hnn i, P.coord_le_boxRadius hnn hV i⟩⟩
  exact ⟨x, hx0, fun t ht => hd t (hglobal ht)⟩

/-! ### Switching environments -/

-- Two solutions for the same environment path with the same initial state agree for `t ≥ 0`:
-- on `[0, t]` both lie in a closed ball, on which both fields are Lipschitz.
private theorem eq_of_isSolution {ξ : ℝ → Fin 2} {x y : ℝ → Fin 3 → ℝ}
    (hx : P.IsSolution ξ x) (hy : P.IsSolution ξ y) (h0 : x 0 = y 0) :
    ∀ t, 0 ≤ t → x t = y t := by
  intro t ht
  have hcx : ContinuousOn x (Icc 0 t) := hx.1.mono Icc_subset_Ici_self
  have hcy : ContinuousOn y (Icc 0 t) := hy.1.mono Icc_subset_Ici_self
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hcx
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hcy
  have hK : ∀ j, ∃ K, LipschitzOnWith K (P.field j) (Metric.closedBall 0 (max C₁ C₂)) :=
    fun j => ((P.contDiff_field j (n := 1)).contDiffOn).exists_lipschitzOnWith one_ne_zero
      (convex_closedBall _ _) (isCompact_closedBall _ _)
  obtain ⟨K₀, hK₀⟩ := hK 0
  obtain ⟨K₁, hK₁⟩ := hK 1
  have hv : ∀ j : Fin 2, LipschitzOnWith (max K₀ K₁) (P.field j)
      (Metric.closedBall 0 (max C₁ C₂)) := by
    intro j
    fin_cases j
    · exact hK₀.weaken (le_max_left _ _)
    · exact hK₁.weaken (le_max_right _ _)
  exact ODE_solution_unique_of_mem_Icc_right (v := fun s => P.field (ξ s))
    (s := fun _ => Metric.closedBall 0 (max C₁ C₂)) (fun s _ => hv (ξ s)) hcx
    (fun s hs => hx.2 s hs.1)
    (fun s hs => mem_closedBall_zero_iff.2
      ((hC₁ s (Ico_subset_Icc_self hs)).trans (le_max_left _ _)))
    hcy (fun s hs => hy.2 s hs.1)
    (fun s hs => mem_closedBall_zero_iff.2
      ((hC₂ s (Ico_subset_Icc_self hs)).trans (le_max_right _ _)))
    h0 ⟨ht, le_rfl⟩

-- The solution map of a constant environment (meaningful from nonnegative states).
private noncomputable def flow (j : Fin 2) (y : Fin 3 → ℝ) : ℝ → Fin 3 → ℝ :=
  if hy : ∀ i, 0 ≤ y i then Classical.choose (P.exists_flow j y hy) else fun _ => y

private theorem flow_zero (j : Fin 2) {y : Fin 3 → ℝ} (hy : ∀ i, 0 ≤ y i) :
    P.flow j y 0 = y := by
  unfold flow
  split_ifs
  exact (Classical.choose_spec (P.exists_flow j y hy)).1

private theorem hasDerivAt_flow (j : Fin 2) {y : Fin 3 → ℝ} (hy : ∀ i, 0 ≤ y i) {t : ℝ}
    (ht : 0 ≤ t) : HasDerivAt (P.flow j y) (P.field j (P.flow j y t)) t := by
  unfold flow
  split_ifs
  exact (Classical.choose_spec (P.exists_flow j y hy)).2 t ht

private theorem flow_nonneg (j : Fin 2) {y : Fin 3 → ℝ} (hy : ∀ i, 0 ≤ y i) {t : ℝ}
    (ht : 0 ≤ t) : ∀ i, 0 ≤ P.flow j y t i := by
  have hc : ContinuousOn (P.flow j y) (Icc 0 t) :=
    fun s hs => (P.hasDerivAt_flow j hy hs.1).continuousAt.continuousWithinAt
  have hd : ∀ s ∈ Ico 0 t, HasDerivWithinAt (P.flow j y)
      (P.field ((fun _ => j) s) (P.flow j y s)) (Ici s) s :=
    fun s hs => (P.hasDerivAt_flow j hy hs.1).hasDerivWithinAt
  exact P.nonneg_on hc hd (by rw [P.flow_zero j hy]; exact hy) t ⟨ht, le_rfl⟩

-- Gluing the constant-environment flows along the switching times gives a solution.
private theorem exists_isSolution {ξ : ℝ → Fin 2} {τ : ℕ → ℝ} (hτ : StrictMono τ)
    (hτ0 : τ 0 = 0) (hτt : Tendsto τ atTop atTop)
    (hξ : ∀ k, ∀ t ∈ Ico (τ k) (τ (k + 1)), ξ t = ξ (τ k)) {x₀ : Fin 3 → ℝ}
    (hx₀ : ∀ i, 0 ≤ x₀ i) : ∃ x : ℝ → Fin 3 → ℝ, P.IsSolution ξ x ∧ x 0 = x₀ := by
  classical
  -- the states at the switching times
  let st : ℕ → Fin 3 → ℝ := fun k => Nat.rec x₀
    (fun k y => P.flow (ξ (τ k)) y (τ (k + 1) - τ k)) k
  have hst0 : st 0 = x₀ := rfl
  have hstS : ∀ k, st (k + 1) = P.flow (ξ (τ k)) (st k) (τ (k + 1) - τ k) := fun k => rfl
  have hstn : ∀ k, ∀ i, 0 ≤ st k i := by
    intro k
    induction k with
    | zero => exact hx₀
    | succ k ih =>
      rw [hstS]
      exact P.flow_nonneg _ ih (sub_nonneg.2 (hτ (Nat.lt_succ_self k)).le)
  -- the piece on `[τ k, τ (k + 1)]`
  let g : ℕ → ℝ → Fin 3 → ℝ := fun k s => P.flow (ξ (τ k)) (st k) (s - τ k)
  have hg : ∀ k s, τ k ≤ s → HasDerivAt (g k) (P.field (ξ (τ k)) (g k s)) s := fun k s hs =>
    (P.hasDerivAt_flow (ξ (τ k)) (hstn k) (sub_nonneg.2 hs)).comp_sub_const s (τ k)
  -- the index of the switching interval containing `t`
  have hex : ∀ t : ℝ, ∃ k, t < τ (k + 1) := fun t => by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_atTop.1 hτt) (t + 1))
    exact ⟨N, by linarith [hN (N + 1) (Nat.le_succ N)]⟩
  let idx : ℝ → ℕ := fun t => Nat.find (hex t)
  have hidx : ∀ k, ∀ t ∈ Ico (τ k) (τ (k + 1)), idx t = k := by
    intro k t ht
    rw [Nat.find_eq_iff]
    refine ⟨ht.2, fun m hm => not_lt.2 ((hτ.monotone (Nat.succ_le_of_lt hm)).trans ht.1)⟩
  have hmem : ∀ t, 0 ≤ t → t ∈ Ico (τ (idx t)) (τ (idx t + 1)) := by
    intro t ht
    refine ⟨?_, Nat.find_spec (hex t)⟩
    rcases Nat.exists_eq_add_of_le (Nat.zero_le (idx t)) with ⟨m, hm⟩
    cases m with
    | zero => simp only [zero_add] at hm; rw [hm, hτ0]; exact ht
    | succ m =>
      have := Nat.find_min (hex t) (show m < idx t by omega)
      rw [not_lt] at this
      simp only [zero_add] at hm
      rw [hm]; exact this
  let x : ℝ → Fin 3 → ℝ := fun t => g (idx t) t
  have hxg : ∀ k, ∀ t ∈ Icc (τ k) (τ (k + 1)), x t = g k t := by
    intro k t ht
    rcases ht.2.lt_or_eq with h | h
    · change g (idx t) t = g k t
      rw [hidx k t ⟨ht.1, h⟩]
    · subst h
      change g (idx (τ (k + 1))) (τ (k + 1)) = g k (τ (k + 1))
      rw [hidx (k + 1) (τ (k + 1)) ⟨le_rfl, hτ (Nat.lt_succ_self _)⟩]
      change P.flow (ξ (τ (k + 1))) (st (k + 1)) (τ (k + 1) - τ (k + 1)) = g k (τ (k + 1))
      rw [sub_self, P.flow_zero _ (hstn (k + 1)), hstS]
  have hgc : ∀ k, ContinuousOn x (Icc (τ k) (τ (k + 1))) := fun k =>
    (ContinuousOn.congr (fun s hs => (hg k s hs.1).continuousAt.continuousWithinAt)
      (hxg k))
  refine ⟨x, ⟨fun t ht => ?_, fun t ht => ?_⟩, ?_⟩
  · -- continuity
    have hk := hmem t ht
    set k := idx t
    rcases hk.1.lt_or_eq with hlt | heq
    · exact ((hgc k t (Ico_subset_Icc_self hk)).continuousAt
        (Icc_mem_nhds hlt hk.2)).continuousWithinAt
    · rcases Nat.eq_zero_or_pos k with h0 | hpos
      · have ht0 : t = 0 := by rw [← heq, h0, hτ0]
        have hτ1 : 0 < τ 1 := by rw [← hτ0]; exact hτ (Nat.lt_succ_self 0)
        have hs : Icc (τ 0) (τ 1) ∈ 𝓝[Ici 0] t := by
          rw [hτ0]
          exact mem_nhdsWithin.2 ⟨Iio (τ 1), isOpen_Iio, by rw [ht0]; exact hτ1,
            fun s hs => ⟨hs.2, (Set.mem_Iio.1 hs.1).le⟩⟩
        have hc := hgc 0 t ⟨by rw [hτ0, ht0], by rw [ht0]; exact hτ1.le⟩
        exact hc.mono_of_mem_nhdsWithin hs
      · obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_lt hpos
        simp only [zero_add] at hm
        have htm : t = τ (m + 1) := by rw [← heq, hm]
        have h1 : ContinuousWithinAt x (Icc (τ m) (τ (m + 1))) t :=
          hgc m t ⟨(hτ.monotone (Nat.le_succ m)).trans htm.ge, htm.le⟩
        have h2 : ContinuousWithinAt x (Icc (τ (m + 1)) (τ (m + 1 + 1))) t :=
          hgc (m + 1) t ⟨htm.ge, by rw [htm]; exact (hτ (Nat.lt_succ_self _)).le⟩
        have hu := h1.union h2
        rw [Icc_union_Icc_eq_Icc (hτ (Nat.lt_succ_self m)).le
          (hτ (Nat.lt_succ_self _)).le] at hu
        exact (hu.continuousAt (Icc_mem_nhds (by rw [htm]; exact hτ (Nat.lt_succ_self m))
          (by rw [htm]; exact hτ (Nat.lt_succ_self _)))).continuousWithinAt
  · -- right derivatives
    have hk := hmem t ht
    set k := idx t
    have hev : x =ᶠ[𝓝[Ici t] t] g k := by
      filter_upwards [Ico_mem_nhdsGE hk.2] with s hs
      exact hxg k s ⟨hk.1.trans hs.1, hs.2.le⟩
    have hxt : x t = g k t := hxg k t (Ico_subset_Icc_self hk)
    rw [hxt, hξ k t hk]
    exact (hg k t hk.1).hasDerivWithinAt.congr_of_eventuallyEq hev hxt
  · change g (idx 0) 0 = x₀
    rw [hidx 0 0 (by rw [hτ0]; exact ⟨le_rfl, by rw [← hτ0]; exact hτ (Nat.lt_succ_self 0)⟩)]
    change P.flow (ξ (τ 0)) x₀ (0 - τ 0) = x₀
    rw [hτ0, sub_zero, P.flow_zero _ hx₀]

/-- **Well-posedness and dissipativity of the switching two-prey one-predator system.** For every
initial state there is a unique solution; there is a compact set that every nonnegative solution
eventually enters and never leaves, and interior initial conditions remain interior.

The following readings are introduced here. The system is read pathwise, along an environment
path $\xi$ with switching times $0 = \tau_0 < \tau_1 < \cdots$ tending to infinity and $\xi$
constant on each $[\tau_k, \tau_{k+1})$ (the paths of the environmental chain), and an initial
state is a nonnegative one. Uniqueness, invariance of the nonnegative orthant and of the interior,
and the compact set, which does not depend on the environment path or the initial state, are
stated for every environment path. Assumptions (i)–(iv) of the page are not used.

Source: as stated on the repository page
[Persistence and extinction of a switching two-prey one-predator system](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/structured-population-models-and-demography/matrix-population-models/stochastic-and-random-environment-dynamics/stochastic-population-models/two-prey-one-predator-under-random-switching/persistence-and-extinction-of-a-switching-two-prey-one-predator-system.md),
which credits A. Hening, D. H. Nguyen, N. Nguyen and H. Watts, *Random Switching in an Ecosystem
with Two Prey and One Predator*, SIAM Journal on Mathematical Analysis 55 (2023), 347–366, with
locators from its [preprint version, arXiv:2111.12750 (2021) (Theorems 1–4, Lemmas 2.1–2.3,
Lemma 3.1, Proposition 3.1)][hening2021randomswitching] (not read; unverified). -/
theorem wellPosed_dissipative :
    (∀ (ξ : ℝ → Fin 2) (τ : ℕ → ℝ), StrictMono τ → τ 0 = 0 → Tendsto τ atTop atTop →
      (∀ k, ∀ t ∈ Ico (τ k) (τ (k + 1)), ξ t = ξ (τ k)) →
      ∀ x₀ : Fin 3 → ℝ, (∀ i, 0 ≤ x₀ i) → ∃ x, P.IsSolution ξ x ∧ x 0 = x₀) ∧
    (∀ ξ x y, P.IsSolution ξ x → P.IsSolution ξ y → x 0 = y 0 → ∀ t, 0 ≤ t → x t = y t) ∧
    (∀ ξ x, P.IsSolution ξ x → (∀ i, 0 ≤ x 0 i) → ∀ t, 0 ≤ t → ∀ i, 0 ≤ x t i) ∧
    (∀ ξ x, P.IsSolution ξ x → (∀ i, 0 < x 0 i) → ∀ t, 0 ≤ t → ∀ i, 0 < x t i) ∧
    ∃ K : Set (Fin 3 → ℝ), IsCompact K ∧ ∀ ξ x, P.IsSolution ξ x → (∀ i, 0 ≤ x 0 i) →
      ∃ T, ∀ t, T ≤ t → x t ∈ K := by
  have hon : ∀ {ξ x}, P.IsSolution ξ x → ∀ t, 0 ≤ t → ContinuousOn x (Icc 0 t) ∧
      ∀ s ∈ Ico 0 t, HasDerivWithinAt x (P.field (ξ s) (x s)) (Ici s) s :=
    fun h t _ => ⟨h.1.mono Icc_subset_Ici_self, fun s hs => h.2 s hs.1⟩
  refine ⟨fun ξ τ hτ hτ0 hτt hξ x₀ hx₀ => P.exists_isSolution hτ hτ0 hτt hξ hx₀,
    fun ξ x y hx hy h0 => P.eq_of_isSolution hx hy h0,
    fun ξ x hx h0 t ht => P.nonneg_on (hon hx t ht).1 (hon hx t ht).2 h0 t ⟨ht, le_rfl⟩,
    fun ξ x hx h0 t ht i =>
      (P.invariant_on (hon hx t ht).1 (hon hx t ht).2 i).2 (h0 i) t ⟨ht, le_rfl⟩, ?_⟩
  refine ⟨univ.pi fun _ => Icc 0 (P.boxRadius (P.lyapBound / P.lyapRate + 1)),
    isCompact_univ_pi fun _ => isCompact_Icc, fun ξ x hx h0 => ?_⟩
  set A := P.lyap (x 0) - P.lyapBound / P.lyapRate
  have hδ := P.lyapRate_pos
  have hA1 : 0 < |A| + 1 := by positivity
  refine ⟨Real.log (|A| + 1) / P.lyapRate, fun t ht => ?_⟩
  have ht0 : 0 ≤ t := le_trans (div_nonneg (Real.log_nonneg (by linarith [abs_nonneg A])) hδ.le) ht
  obtain ⟨hc, hd⟩ := hon hx t ht0
  have hnn := P.nonneg_on hc hd h0 t ⟨ht0, le_rfl⟩
  have hl := P.lyap_le_on hc hd h0 t ⟨ht0, le_rfl⟩
  have hLt : Real.log (|A| + 1) ≤ t * P.lyapRate := (div_le_iff₀ hδ).1 ht
  have h2 : Real.exp (-P.lyapRate * (t - 0)) ≤ (|A| + 1)⁻¹ := by
    rw [← Real.exp_log hA1, ← Real.exp_neg]
    exact Real.exp_le_exp.2 (by nlinarith)
  have he : |A| * Real.exp (-P.lyapRate * (t - 0)) ≤ 1 := by
    calc |A| * Real.exp (-P.lyapRate * (t - 0)) ≤ |A| * (|A| + 1)⁻¹ :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg A)
      _ ≤ 1 := by rw [mul_inv_le_iff₀ hA1]; linarith
  have hAe : A * Real.exp (-P.lyapRate * (t - 0)) ≤ |A| * Real.exp (-P.lyapRate * (t - 0)) :=
    mul_le_mul_of_nonneg_right (le_abs_self A) (Real.exp_pos _).le
  have hV : P.lyap (x t) ≤ P.lyapBound / P.lyapRate + 1 := by linarith
  exact fun i _ => ⟨hnn i, P.coord_le_boxRadius hnn hV i⟩

end Parameters

end Domains.Biology.PopulationDynamics.SwitchingTwoPreyPredator
