/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.FiniteStateGraphonGame
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Tests for finite-state graphon games

Two states `0, 1` throughout.

* `M₁` has infection rate `a z + x` from `0` to `1`, recovery rate `3` from `1` to `0`, the
  non-symmetric weight `w(x, y) = y + 2x`, impact `K(a, e) = a e + 1`, running cost
  `f^x(t, e, z, a) = x a + z + t e` and terminal cost `g^x(e, z) = (e + 1) z + x`. It tests the
  rate matrix, the Hamiltonian, `Δ_e`, the minimized Hamiltonian, the feedback, the controlled
  rates, the aggregate on five integrands at the players `0` and `1` that separate the roles of
  `x`, `y`, `t`, `e`, `φ` and `p`, the cost from time `1`, and admissibility on `[1, 2]` and
  `[0, 2]`.
* `M₂` (control set `[1, 2]`, no jumps, cost `a²`) separates the two clauses of the minimizer.
* `M₃` (one jump `0 → 1` at rate `1`, `T = 2`) has a state distribution flow from time `1` that is
  no flow from time `0`.
* `M₄` (the same jump on `[0, 1]`, cost `a² + z (1 - e)`, terminal cost `e z`, aggregate
  `Z_t = t`) has the HJB solution `u(t) = (t + 2 - 3 e^{t - 1}, 1)`; three perturbations each
  break one clause.
* `M₅` (no jumps, cost `a`, control set `[0, 1]`) has the Nash equilibrium `φ ≡ 0`; the profile
  `φ ≡ 1`, a wrong initial distribution, the inadmissible `φ ≡ -1`, a non-flow and the profiles
  that deviate from `0` only at the player `1` or only at the player `0` each fail.
* `M₆` (no jumps, impact `2 + a`, cost `a² + z e`, terminal cost `z`) has the forward–backward
  solution `Z ≡ 2`, `u(t) = (2, 4 - 2t)`, `p ≡ (1/3, 2/3)`; five perturbations each break one
  clause, one of them an aggregate `2 + t` that agrees with `2` only at `t = 0`.
* `M₇` (all four rates `1`, so not a rate matrix) separates `Ĥ(Δ_e u)` from `Ĥ(u)` in the HJB
  equation.
-/

@[expose] public section

open MeasureTheory Set Matrix ProbabilityTheory
open Domains.Biology.Epidemiology.FiniteStateGraphonGame

namespace DomainsTest.Biology.Epidemiology.FiniteStateGraphonGame

/-- `∫₀¹ (c₀ + c₁ y + c₂ y²) dy = c₀ + c₁ / 2 + c₂ / 3`. -/
theorem integral_Icc_quadratic (c₀ c₁ c₂ : ℝ) :
    ∫ y in Icc (0 : ℝ) 1, (c₀ + c₁ * y + c₂ * y ^ 2) = c₀ + c₁ / 2 + c₂ / 3 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  have hd : ∀ y ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun y => c₀ * y + c₁ / 2 * y ^ 2 + c₂ / 3 * y ^ 3)
      (c₀ + c₁ * y + c₂ * y ^ 2) y := fun y _ => by
    have h := (((hasDerivAt_id y).const_mul c₀).add ((hasDerivAt_pow 2 y).const_mul (c₁ / 2))).add
      ((hasDerivAt_pow 3 y).const_mul (c₂ / 3))
    convert h using 1
    · funext y
      simp only [Pi.add_apply, id]
    · norm_num
      ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  ring

/-- The two-state model with infection rate `a z + x`, recovery rate `3`, weight `y + 2x`,
impact `a e + 1`, running cost `x a + z + t e` and terminal cost `(e + 1) z + x`. -/
def M₁ : Model (Fin 2) where
  T := 2
  A := Icc 0 1
  w x y := y + 2 * x
  q x e e' a z := ![![-(a * z + x), a * z + x], ![3, -3]] e e'
  K a e := a * ((e : ℕ) : ℝ) + 1
  f x t e z a := x * a + z + t * ((e : ℕ) : ℝ)
  g x e z := (((e : ℕ) : ℝ) + 1) * z + x
  p₀ _ := ![1, 0]

/-- The rate from `0` to `1` is `a z + x = 4`; the reverse rate is `3`. -/
example : M₁.rateMatrix 2 (1 / 2) 4 0 1 = 4 := by norm_num [Model.rateMatrix, M₁]

/-- `H(t = 1, e = 0, z = 4, h = (5, 7), a = 1/2) = (-4) 5 + 4 · 7 + (1 + 4) = 13` for player `2`. -/
example : M₁.hamiltonian 2 1 0 4 ![5, 7] (1 / 2) = 13 := by
  norm_num [Model.hamiltonian, Model.rateMatrix, M₁, mulVec, dotProduct, Fin.sum_univ_two]

/-- `H(t = 1, e = 1, z = 4, h = (5, 7), a = 1/2) = 3 · 5 - 3 · 7 + (1 + 4 + 1) = 0`. -/
example : M₁.hamiltonian 2 1 1 4 ![5, 7] (1 / 2) = 0 := by
  norm_num [Model.hamiltonian, Model.rateMatrix, M₁, mulVec, dotProduct, Fin.sum_univ_two]

/-- `(Δ₁ (5, 7))(0) = 5 - 7`. -/
example : diffOp (1 : Fin 2) ![5, 7] 0 = -2 := by norm_num [diffOp]

/-- The minimized Hamiltonian evaluates `H` at `â = (h₁ - h₀) / 10 = 1/5`: `-14 + 98/5 + 22/5`. -/
example : M₁.minHamiltonian (fun _ _ _ _ h => (h 1 - h 0) / 10) 2 1 0 4 ![5, 7] = 10 := by
  norm_num [Model.minHamiltonian, Model.hamiltonian, Model.rateMatrix, M₁, mulVec, dotProduct,
    Fin.sum_univ_two]

/-- The feedback reads `x`, `t`, `e`, `Z_t` and `u(t)`: `1 + 4 + 3 + 5 · 4 + 7 · 6 = 70`. -/
example : feedback (fun x t (e : Fin 2) z h => x + 2 * t + 3 * ((e : ℕ) : ℝ) + 5 * z + 7 * h 1) 1
    (fun t => t ^ 2) (fun t => ![t, 3 * t]) 2 1 = 70 := by
  norm_num [feedback]

/-- Row `0` of the controlled rates uses the control of state `0` and `Z_2 = 4`:
`1/2 · 4 + 2 = 4`. -/
example : M₁.controlledRates 2 (fun _ e => ((e : ℕ) : ℝ) + 1 / 2) (fun t => 2 * t) 2 0 1 = 4 := by
  norm_num [Model.controlledRates, M₁]

/-- With `φ = y`, `p = t` and `x = 0`, the integrand is `y ((0 + 1) 3 + (y + 1) 3)`, so
`Z⁰₃ = 3 + 1`. -/
example : M₁.aggregate (fun y _ _ => y) (fun _ t _ => t) 0 3 = 4 := by
  rw [Model.aggregate, setIntegral_congr_fun measurableSet_Icc
    (g := fun y => 0 + 6 * y + 3 * y ^ 2) (fun y _ => by simp [M₁, Fin.sum_univ_two]; ring),
    integral_Icc_quadratic]
  norm_num

/-- With `φ = 0` and `p = y`, the integrand is `y · 2y`, so `Z⁰₀ = 2/3`. -/
example : M₁.aggregate (fun _ _ _ => 0) (fun y _ _ => y) 0 0 = 2 / 3 := by
  rw [Model.aggregate, setIntegral_congr_fun measurableSet_Icc
    (g := fun y => 0 + 0 * y + 2 * y ^ 2) (fun y _ => by simp [M₁]; ring),
    integral_Icc_quadratic]
  norm_num

/-- With `φ = 0`, `p = y` and `x = 1`, the integrand is `(y + 2) · 2y`, so `Z¹₀ = 2/3 + 2`. -/
example : M₁.aggregate (fun _ _ _ => 0) (fun y _ _ => y) 1 0 = 8 / 3 := by
  rw [Model.aggregate, setIntegral_congr_fun measurableSet_Icc
    (g := fun y => 0 + 4 * y + 2 * y ^ 2) (fun y _ => by simp [M₁]; ring),
    integral_Icc_quadratic]
  norm_num

/-- With `φ = 1` and `p(e) = e`, the integrand is `y ((0 + 1) 0 + (1 + 1) 1)`, so `Z⁰₀ = 1`. -/
example : M₁.aggregate (fun _ _ _ => 1) (fun _ _ e => ((e : ℕ) : ℝ)) 0 0 = 1 := by
  rw [Model.aggregate, setIntegral_congr_fun measurableSet_Icc
    (g := fun y => 0 + 2 * y + 0 * y ^ 2) (fun y _ => by simp [M₁, Fin.sum_univ_two]; ring),
    integral_Icc_quadratic]
  norm_num

/-- With `φ = t` and `p = 1`, the integrand at `t = 2` is `y ((0 + 1) + (2 + 1))`, so
`Z⁰₂ = 2`. -/
example : M₁.aggregate (fun _ t _ => t) (fun _ _ _ => 1) 0 2 = 2 := by
  rw [Model.aggregate, setIntegral_congr_fun measurableSet_Icc
    (g := fun y => 0 + 4 * y + 0 * y ^ 2) (fun y _ => by simp [M₁, Fin.sum_univ_two]; ring),
    integral_Icc_quadratic]
  norm_num

/-- The cost from time `1` of `σ(t, e) = e` against `Z_t = 2t` with `p(t, e) = t` for player `3`:
`∫₁² (5t² + 3t) dt + 2 · 7 + 2 · 11 = 97/6 + 36`. -/
example : M₁.cost 3 (fun _ e => ((e : ℕ) : ℝ)) (fun t => 2 * t) 1 (fun t _ => t) = 313 / 6 := by
  have hd : ∀ t ∈ uIcc (1 : ℝ) 2, HasDerivAt (fun t => 5 / 3 * t ^ 3 + 3 / 2 * t ^ 2)
      (5 * t ^ 2 + 3 * t) t := fun t _ => by
    have h := ((hasDerivAt_pow 3 t).const_mul (5 / 3)).add ((hasDerivAt_pow 2 t).const_mul (3 / 2))
    convert h using 1
    simp
    ring
  have hi : ∫ t in (1 : ℝ)..2, ∑ e : Fin 2, t * M₁.f 3 t e (2 * t) ((e : ℕ) : ℝ) =
      ∫ t in (1 : ℝ)..2, (5 * t ^ 2 + 3 * t) :=
    intervalIntegral.integral_congr fun t _ => by simp [M₁, Fin.sum_univ_two]; ring
  have hT : M₁.T = 2 := rfl
  rw [Model.cost, hT, hi, intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp [M₁, Fin.sum_univ_two]
  norm_num

/-- `M₂`: control set `[1, 2]`, no jumps, running cost `a²`. -/
def M₂ : Model (Fin 2) where
  T := 1
  A := Icc 1 2
  w _ _ := 0
  q _ _ _ _ _ := 0
  K _ _ := 0
  f _ _ _ _ a := a ^ 2
  g _ _ _ := 0
  p₀ _ := ![1, 0]

/-- `â ≡ 1` minimizes `a²` over `[1, 2]`. -/
example : M₂.IsHamiltonianMinimizer fun _ _ _ _ _ => 1 := by
  intro x t e z h
  refine ⟨⟨le_rfl, by norm_num⟩, fun a ha => ?_⟩
  simp only [Model.hamiltonian, Model.rateMatrix, M₂, mulVec, dotProduct, Matrix.of_apply,
    zero_mul, Finset.sum_const_zero, zero_add]
  nlinarith [ha.1]

/-- `â ≡ 0` has the smallest value of `a²` but lies outside `[1, 2]`. -/
example : ¬ M₂.IsHamiltonianMinimizer fun _ _ _ _ _ => 0 := by
  intro h
  have := (h 0 0 0 0 0).1
  norm_num [M₂] at this

/-- `â ≡ 2` lies in `[1, 2]` but `2² > 1²`. -/
example : ¬ M₂.IsHamiltonianMinimizer fun _ _ _ _ _ => 2 := by
  intro h
  have := (h 0 0 0 0 0).2 1 ⟨le_rfl, by norm_num⟩
  norm_num [Model.hamiltonian, Model.rateMatrix, M₂, mulVec, dotProduct] at this

/-- A path that jumps at `t = 1` is not continuous on `[0, 2]`. -/
theorem not_continuousOn_step {s : Set ℝ} (hs : Icc (0 : ℝ) 2 ⊆ s) :
    ¬ ContinuousOn (fun t : ℝ => if t ≤ 1 then (0 : ℝ) else 1) s := by
  intro hc
  have h1 := Metric.continuousWithinAt_iff.1 ((hc 1 (hs ⟨zero_le_one, one_le_two⟩)).mono hs)
    (1 / 2) (by norm_num)
  obtain ⟨δ, hδ, hδ'⟩ := h1
  have hpos : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
  have hmem : 1 + min (δ / 2) 1 ∈ Icc (0 : ℝ) 2 :=
    ⟨by linarith, by linarith [min_le_right (δ / 2) 1]⟩
  have hd : dist (1 + min (δ / 2) 1) 1 < δ := by
    rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hpos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have := hδ' hmem hd
  have hn : ¬ (1 + min (δ / 2) 1 ≤ 1) := by linarith
  simp only [hn, ↓reduceIte, le_refl, Real.dist_eq] at this
  norm_num at this

/-- On `[1, 2]` the strategy `5` before `1/2` and `t / 2` afterwards is admissible. -/
example : M₁.IsAdmissible 1 (fun t _ => if t < 1 / 2 then 5 else t / 2) := by
  have hT : M₁.T = 2 := rfl
  refine ⟨fun t ht e => ?_, fun e => ?_⟩
  · rw [hT] at ht
    have h1 : ¬ t < 1 / 2 := by linarith [ht.1]
    simp only [h1, ↓reduceIte]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  · refine (continuousOn_id.div_const 2).congr fun t ht => ?_
    have h1 : ¬ t < 1 / 2 := by linarith [ht.1]
    simp only [h1, ↓reduceIte, id]

/-- The constant control `3` lies outside `A = [0, 1]`. -/
example : ¬ M₁.IsAdmissible 0 (fun _ _ => 3) := by
  intro h
  have := h.1 0 ⟨le_rfl, by norm_num [M₁]⟩ 0
  norm_num [M₁] at this

/-- The control that switches from `0` to `1` at `t = 1` is not continuous. -/
example : ¬ M₁.IsAdmissible 0 (fun t _ => if t ≤ 1 then 0 else 1) := by
  intro h
  exact not_continuousOn_step (s := Icc 0 M₁.T) (by simp [M₁]) (h.2 0)

/-- A control that leaves `A` only at the horizon `T = 2` is not admissible. -/
example : ¬ M₁.IsAdmissible 0 (fun t _ => if t = 2 then 5 else 0) := by
  intro h
  have := h.1 2 ⟨by norm_num, by norm_num [M₁]⟩ 0
  norm_num [M₁] at this

/-- `M₃`: one jump `0 → 1` at rate `x + a + z`, horizon `2`. -/
def M₃ : Model (Fin 2) where
  T := 2
  A := univ
  w _ _ := 0
  q x e e' a z := ![![-(x + a + z), x + a + z], ![0, 0]] e e'
  K _ _ := 0
  f _ _ _ _ _ := 0
  g _ _ _ := 0
  p₀ _ := ![1, 0]

/-- The law that stays at `0` until `t = 1` and then leaves at rate `1`. -/
noncomputable def lateFlow (t : ℝ) : Fin 2 → ℝ :=
  if t ≤ 1 then ![1, 0] else ![Real.exp (1 - t), 1 - Real.exp (1 - t)]

/-- For player `1`, control `t / 2` and aggregate `-t / 2` the rate is `1`, so `lateFlow` is a
state distribution flow from time `1`; it is constant on `[0, 1]`, so it is none from time `0`. -/
example : M₃.IsStateFlow 1 (fun t _ => t / 2) (fun t => -(t / 2)) 1 lateFlow := by
  set F : ℝ → Fin 2 → ℝ := fun t => ![Real.exp (1 - t), 1 - Real.exp (1 - t)] with hF
  have hEq : ∀ t, 1 ≤ t → lateFlow t = F t := fun t ht => by
    rcases eq_or_lt_of_le ht with h | h
    · subst h; simp [lateFlow, hF]
    · simp [lateFlow, hF, not_le.2 h]
  have hR : ∀ t, M₃.controlledRates 1 (fun t _ => t / 2) (fun t => -(t / 2)) t =
      !![-1, 1; 0, 0] := fun t => by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Model.controlledRates, M₃]
  refine ⟨ContinuousOn.congr (f := F) ((continuous_pi fun i => ?_).continuousOn)
    fun t ht => hEq t ht.1, fun t ht => ?_⟩
  · fin_cases i
    · exact Real.continuous_exp.comp (continuous_const.sub continuous_id)
    · exact continuous_const.sub (Real.continuous_exp.comp (continuous_const.sub continuous_id))
  · have hev : lateFlow =ᶠ[nhds t] F := by
      filter_upwards [Ioi_mem_nhds ht.1] with s hs
      exact hEq s (le_of_lt hs)
    rw [hR, hEq t ht.1.le]
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    rw [hasDerivAt_pi]
    intro i
    have he : HasDerivAt (fun s => Real.exp (1 - s)) (-Real.exp (1 - t)) t := by
      simpa using ((hasDerivAt_id t).const_sub 1).exp
    fin_cases i
    · simpa [hF, vecMul, dotProduct, Fin.sum_univ_two] using he
    · simpa [hF, vecMul, dotProduct, Fin.sum_univ_two] using he.const_sub 1

/-- `M₄`: the jump `0 → 1` at rate `1` on `[0, 1]`, running cost `a² + z (1 - e)`, terminal cost
`e z`. -/
def M₄ : Model (Fin 2) where
  T := 1
  A := Icc (-1) 1
  w _ _ := 0
  q _ e e' _ _ := ![![-1, 1], ![0, 0]] e e'
  K _ _ := 0
  f _ _ e z a := a ^ 2 + z * (1 - ((e : ℕ) : ℝ))
  g _ e z := ((e : ℕ) : ℝ) * z
  p₀ _ := ![1, 0]

/-- The solution formula `(t + 2 - 3 e^{t - 1}, 1)`. -/
noncomputable def hjbFormula (t : ℝ) : Fin 2 → ℝ := ![t + 2 - 3 * Real.exp (t - 1), 1]

/-- The value `hjbFormula` on `[0, 1]`, frozen at `(7, 7)` afterwards. -/
noncomputable def hjbValue (t : ℝ) : Fin 2 → ℝ := if t ≤ 1 then hjbFormula t else ![7, 7]

/-- The minimized Hamiltonian of `M₄` at `â ≡ 0` against `Z_t = t`, at `Δ_e h`. -/
theorem M₄_minHamiltonian (t : ℝ) (e : Fin 2) (h : Fin 2 → ℝ) :
    M₄.minHamiltonian (fun _ _ _ _ _ => 0) 0 t e t (diffOp e h) =
      ![h 1 - h 0 + t, 0] e := by
  fin_cases e <;>
    simp [Model.minHamiltonian, Model.hamiltonian, Model.rateMatrix, M₄, diffOp, mulVec,
      dotProduct, Fin.sum_univ_two]

/-- `(t + 2 - 3 e^{t - 1}, 1)` solves the HJB equation of `M₄` against `Z_t = t` on `(0, 1)` with
terminal value `(0, 1)`; it has no derivative at `1`. -/
example : M₄.IsHJBSolution (fun _ _ _ _ _ => 0) 0 (fun t => t) hjbValue := by
  have hEq : ∀ t, t ≤ 1 → hjbValue t = hjbFormula t := fun t ht => by simp [hjbValue, ht]
  refine ⟨ContinuousOn.congr (f := hjbFormula) ((continuous_pi fun i => ?_).continuousOn)
    fun t ht => hEq t ht.2, fun t ht => ?_, fun e => ?_⟩
  · fin_cases i
    · exact (continuous_id.add continuous_const).sub
        (continuous_const.mul (Real.continuous_exp.comp (continuous_id.sub continuous_const)))
    · exact continuous_const
  · have hev : hjbValue =ᶠ[nhds t] hjbFormula := by
      filter_upwards [Iio_mem_nhds ht.2] with s hs
      exact hEq s (le_of_lt hs)
    refine HasDerivAt.congr_of_eventuallyEq ?_ hev
    rw [hasDerivAt_pi]
    intro i
    have he : HasDerivAt (fun s => Real.exp (s - 1)) (Real.exp (t - 1)) t := by
      simpa using ((hasDerivAt_id t).sub_const 1).exp
    fin_cases i
    · change HasDerivAt (fun s => hjbFormula s 0)
        (-M₄.minHamiltonian (fun _ _ _ _ _ => 0) 0 t 0 t (diffOp 0 (hjbValue t))) t
      rw [M₄_minHamiltonian, hEq t ht.2.le]
      have h : HasDerivAt (fun s => s + 2 - 3 * Real.exp (s - 1)) (1 - 3 * Real.exp (t - 1)) t :=
        ((hasDerivAt_id t).add_const 2).sub (he.const_mul 3)
      convert h using 1
      · rfl
      · change -(hjbFormula t 1 - hjbFormula t 0 + t) = 1 - 3 * Real.exp (t - 1)
        simp only [hjbFormula, Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
    · change HasDerivAt (fun s => hjbFormula s 1)
        (-M₄.minHamiltonian (fun _ _ _ _ _ => 0) 0 t 1 t (diffOp 1 (hjbValue t))) t
      rw [M₄_minHamiltonian]
      simpa [hjbFormula] using hasDerivAt_const t (1 : ℝ)
  · fin_cases e
    · simp [hEq 1 le_rfl, hjbFormula, M₄]
      norm_num
    · simp [hEq 1 le_rfl, hjbFormula, M₄]

/-- `(t + 2 - 2 e^{t - 1}, 1)` solves the equation but misses the terminal value `0`. -/
example : ¬ M₄.IsHJBSolution (fun _ _ _ _ _ => 0) 0 (fun t => t)
    (fun t => ![t + 2 - 2 * Real.exp (t - 1), 1]) := by
  intro h
  have := h.2.2 0
  norm_num [M₄] at this

/-- The constant `(0, 1)` has the terminal value but not the derivative `-(1 - 0 + t)`. -/
example : ¬ M₄.IsHJBSolution (fun _ _ _ _ _ => 0) 0 (fun t => t) (fun _ => ![0, 1]) := by
  intro h
  have h1 := (h.2.1 (1 / 2) ⟨by norm_num, by norm_num [M₄]⟩).unique
    (hasDerivAt_const (1 / 2 : ℝ) (![0, 1] : Fin 2 → ℝ))
  have h2 := congrFun h1 0
  simp [M₄_minHamiltonian] at h2
  norm_num at h2

/-- Changing the value at `t = 0` to `(9, 9)` breaks continuity on `[0, 1]` only. -/
example : ¬ M₄.IsHJBSolution (fun _ _ _ _ _ => 0) 0 (fun t => t)
    (fun t => if t = 0 then ![9, 9] else hjbValue t) := by
  intro h
  have hc := (continuous_apply (1 : Fin 2)).continuousAt.comp_continuousWithinAt
    (h.1 0 ⟨le_rfl, by norm_num [M₄]⟩)
  rw [Metric.continuousWithinAt_iff] at hc
  obtain ⟨δ, hδ, hδ'⟩ := hc 1 one_pos
  have hpos : 0 < min (δ / 2) 1 := lt_min (half_pos hδ) one_pos
  have hmem : min (δ / 2) 1 ∈ Icc (0 : ℝ) M₄.T := ⟨hpos.le, by simp [M₄]⟩
  have hd : dist (min (δ / 2) 1) 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hpos]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ)
  have := hδ' hmem hd
  simp [hpos.ne', hjbValue, hjbFormula, Real.dist_eq] at this
  norm_num at this

/-- `M₅`: no jumps, control set `[0, 1]`, running cost `a`, initial law `(1/2, 1/2)`. -/
noncomputable def M₅ : Model (Fin 2) where
  T := 1
  A := Icc 0 1
  w _ _ := 1
  q _ _ _ _ _ := 0
  K _ _ := 0
  f _ _ _ _ a := a
  g _ _ _ := 0
  p₀ _ := ![1 / 2, 1 / 2]

theorem M₅_controlledRates (x : ℝ) (σ : ℝ → Fin 2 → ℝ) (Z : ℝ → ℝ) (t : ℝ) :
    M₅.controlledRates x σ Z t = 0 := by
  ext i j
  simp [Model.controlledRates, M₅]

/-- Without jumps, every constant law is a state distribution flow. -/
theorem M₅_isStateFlow_const (x : ℝ) (σ : ℝ → Fin 2 → ℝ) (Z : ℝ → ℝ) (v : Fin 2 → ℝ) :
    M₅.IsStateFlow x σ Z 0 (fun _ => v) :=
  ⟨continuousOn_const, fun t _ => by
    simpa [M₅_controlledRates] using hasDerivAt_const t v⟩

/-- The cost in `M₅` of the constant law `(1/2, 1/2)` under the constant control `c` is `c`. -/
theorem M₅_cost_const (x c : ℝ) (Z : ℝ → ℝ) :
    M₅.cost x (fun _ _ => c) Z 0 (fun _ => ![1 / 2, 1 / 2]) = c := by
  simp [Model.cost, M₅, Fin.sum_univ_two]
  ring

/-- The cost in `M₅` of a nonnegative law under a nonnegative control is nonnegative. -/
theorem M₅_cost_nonneg {x : ℝ} {σ : ℝ → Fin 2 → ℝ} {Z : ℝ → ℝ} {r : ℝ → Fin 2 → ℝ}
    (hσ : M₅.IsAdmissible 0 σ) (hr : M₅.IsStateFlow x σ Z 0 r) (hr0 : r 0 = M₅.p₀ x) :
    0 ≤ M₅.cost x σ Z 0 r := by
  have hpos : ∀ t ∈ Icc (0 : ℝ) M₅.T, ∀ e, 0 ≤ r t e :=
    hr.nonneg (M := 0) (fun t _ i j _ => by simp [M₅_controlledRates])
      (fun t _ i j => by simp [M₅_controlledRates])
      (fun e => by rw [hr0]; fin_cases e <;> norm_num [M₅])
  simp only [Model.cost]
  have hT : M₅.T = 1 := rfl
  have h1 : 0 ≤ ∫ t in (0 : ℝ)..M₅.T, ∑ e, r t e * M₅.f x t e (Z t) (σ t e) :=
    intervalIntegral.integral_nonneg (by norm_num [hT]) fun t ht =>
      Finset.sum_nonneg fun e _ => mul_nonneg (hpos t ht e) (hσ.1 t ht e).1
  have h2 : ∑ e, r M₅.T e * M₅.g x e (Z M₅.T) = 0 := by simp [M₅]
  linarith

/-- The control `0` (for the players of `[0, 1]`) with the constant law `(1/2, 1/2)` is a Nash
equilibrium of `M₅`: its cost `0` is the least possible. -/
example : M₅.IsNashEquilibrium (fun x _ _ => if x ≤ 1 then 0 else 5)
    (fun _ _ => ![1 / 2, 1 / 2]) := by
  intro x hx
  have hφ : (fun (_ : ℝ) (_ : Fin 2) => if x ≤ 1 then (0 : ℝ) else 5) = fun _ _ => 0 := by
    simp [hx.2]
  simp only [hφ]
  refine ⟨⟨fun t _ e => ⟨le_rfl, zero_le_one⟩, fun e => continuousOn_const⟩,
    M₅_isStateFlow_const _ _ _ _, rfl, fun σ r hσ hr hr0 => ?_⟩
  rw [M₅_cost_const]
  exact M₅_cost_nonneg hσ hr hr0

/-- The control `1` is beaten by the deviation `0`: cost `1 > 0`. -/
example : ¬ M₅.IsNashEquilibrium (fun _ _ _ => 1) (fun _ _ => ![1 / 2, 1 / 2]) := by
  intro h
  have := (h 0 ⟨le_rfl, zero_le_one⟩).2.2.2 (fun _ _ => 0) (fun _ => ![1 / 2, 1 / 2])
    ⟨fun t _ e => ⟨le_rfl, zero_le_one⟩, fun e => continuousOn_const⟩
    (M₅_isStateFlow_const _ _ _ _) rfl
  rw [M₅_cost_const, M₅_cost_const] at this
  norm_num at this

/-- The law `(1, 0)` does not start at the initial law `(1/2, 1/2)`. -/
example : ¬ M₅.IsNashEquilibrium (fun _ _ _ => 0) (fun _ _ => ![1, 0]) := by
  intro h
  have := congrFun (h 0 ⟨le_rfl, zero_le_one⟩).2.2.1 0
  norm_num [M₅] at this

/-- The control `-1` is cheaper than every admissible one but lies outside `A = [0, 1]`. -/
example : ¬ M₅.IsNashEquilibrium (fun _ _ _ => -1) (fun _ _ => ![1 / 2, 1 / 2]) := by
  intro h
  have := ((h 0 ⟨le_rfl, zero_le_one⟩).1.1 0 ⟨le_rfl, zero_le_one⟩ 0).1
  norm_num at this

/-- The law `(1/2 + t, 1/2)` starts at `(1/2, 1/2)` but is no flow: without jumps the law cannot
move. -/
example : ¬ M₅.IsNashEquilibrium (fun _ _ _ => 0) (fun _ t => ![1 / 2 + t, 1 / 2]) := by
  intro h
  have hf := (h 0 ⟨le_rfl, zero_le_one⟩).2.1.2 (1 / 2) ⟨by norm_num, by norm_num [M₅]⟩
  rw [M₅_controlledRates, vecMul_zero] at hf
  have hd : HasDerivAt (fun t : ℝ => ![1 / 2 + t, (1 / 2 : ℝ)]) ![1, 0] (1 / 2) := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact (hasDerivAt_id (1 / 2 : ℝ)).const_add (1 / 2)
    · exact hasDerivAt_const (1 / 2 : ℝ) (1 / 2 : ℝ)
  have := congrFun (hf.unique hd) 0
  norm_num at this

/-- The profile `0` below the player `1` and `1` at the player `1` fails only at `x = 1`. -/
example : ¬ M₅.IsNashEquilibrium (fun x _ _ => if x < 1 then 0 else 1)
    (fun _ _ => ![1 / 2, 1 / 2]) := by
  intro h
  have := (h 1 ⟨zero_le_one, le_rfl⟩).2.2.2 (fun _ _ => 0) (fun _ => ![1 / 2, 1 / 2])
    ⟨fun t _ e => ⟨le_rfl, zero_le_one⟩, fun e => continuousOn_const⟩
    (M₅_isStateFlow_const _ _ _ _) rfl
  rw [M₅_cost_const, M₅_cost_const] at this
  norm_num at this

/-- The profile `1` at the player `0` and `0` above it fails only at `x = 0`. -/
example : ¬ M₅.IsNashEquilibrium (fun x _ _ => if 0 < x then 0 else 1)
    (fun _ _ => ![1 / 2, 1 / 2]) := by
  intro h
  have := (h 0 ⟨le_rfl, zero_le_one⟩).2.2.2 (fun _ _ => 0) (fun _ => ![1 / 2, 1 / 2])
    ⟨fun t _ e => ⟨le_rfl, zero_le_one⟩, fun e => continuousOn_const⟩
    (M₅_isStateFlow_const _ _ _ _) rfl
  rw [M₅_cost_const, M₅_cost_const] at this
  norm_num at this

/-- `M₆`: no jumps, control set `[-1, 1]`, impact `2 + a`, running cost `a² + z e`, terminal
cost `z`, initial law `(1/3, 2/3)`. -/
noncomputable def M₆ : Model (Fin 2) where
  T := 1
  A := Icc (-1) 1
  w _ _ := 1
  q _ _ _ _ _ := 0
  K a _ := 2 + a
  f _ _ e z a := a ^ 2 + z * ((e : ℕ) : ℝ)
  g _ _ z := z
  p₀ _ := ![1 / 3, 2 / 3]

theorem M₆_controlledRates (x : ℝ) (σ : ℝ → Fin 2 → ℝ) (Z : ℝ → ℝ) (t : ℝ) :
    M₆.controlledRates x σ Z t = 0 := by
  ext i j
  simp [Model.controlledRates, M₆]

/-- The minimized Hamiltonian of `M₆` at `â ≡ 0` is `z e`. -/
theorem M₆_minHamiltonian (x t z : ℝ) (e : Fin 2) (h : Fin 2 → ℝ) :
    M₆.minHamiltonian (fun _ _ _ _ _ => 0) x t e z h = z * ((e : ℕ) : ℝ) := by
  simp [Model.minHamiltonian, Model.hamiltonian, Model.rateMatrix, M₆, mulVec, dotProduct]

/-- For a constant aggregate `c`, `(c, c + c (1 - t))` solves the HJB equation of `M₆`. -/
theorem M₆_isHJBSolution (x c : ℝ) :
    M₆.IsHJBSolution (fun _ _ _ _ _ => 0) x (fun _ => c) (fun t => ![c, c + c * (1 - t)]) := by
  refine ⟨(continuous_pi fun i => ?_).continuousOn, fun t _ => ?_, fun e => ?_⟩
  · fin_cases i
    · exact continuous_const
    · exact continuous_const.add (continuous_const.mul (continuous_const.sub continuous_id))
  · rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · simpa [M₆_minHamiltonian] using hasDerivAt_const t c
    · have h := ((hasDerivAt_id t).const_sub 1).const_mul c |>.const_add c
      simpa [M₆_minHamiltonian] using h
  · fin_cases e <;> simp [M₆]

/-- The aggregate of `M₆` for the feedback `0` and a law with total mass `1` is `2`. -/
theorem M₆_aggregate (u : ℝ → ℝ → Fin 2 → ℝ) (Z : ℝ → ℝ → ℝ) (p : ℝ → ℝ → Fin 2 → ℝ)
    (hp : ∀ y t, p y t 0 + p y t 1 = 1) (x t : ℝ) :
    M₆.aggregate (fun y => feedback (fun _ _ _ _ _ => 0) y (Z y) (u y)) p x t = 2 := by
  rw [Model.aggregate, setIntegral_congr_fun measurableSet_Icc (g := fun _ => (2 : ℝ))
    (fun y _ => by
      simp only [M₆, feedback, Fin.sum_univ_two, add_zero, one_mul]
      rw [← mul_add, hp]
      ring)]
  simp

/-- `Z ≡ 2`, `u(t) = (2, 4 - 2t)` and the constant law `(1/3, 2/3)` solve the forward–backward
system of `M₆` with `â ≡ 0`. -/
example : M₆.IsForwardBackwardSolution (fun _ _ _ _ _ => 0) (fun _ t => ![2, 2 + 2 * (1 - t)])
    (fun _ _ => ![1 / 3, 2 / 3]) (fun _ _ => 2) := by
  intro x _
  refine ⟨M₆_isHJBSolution x 2, ⟨continuousOn_const, fun t _ => ?_⟩, rfl, fun t _ => ?_⟩
  · simpa [Model.IsStateFlow, M₆_controlledRates] using
      hasDerivAt_const t (![1 / 3, 2 / 3] : Fin 2 → ℝ)
  · rw [M₆_aggregate _ _ _ (fun _ _ => by norm_num)]

/-- With `Z ≡ 3` and the matching HJB solution, the aggregate `2` contradicts `Z`. -/
example : ¬ M₆.IsForwardBackwardSolution (fun _ _ _ _ _ => 0) (fun _ t => ![3, 3 + 3 * (1 - t)])
    (fun _ _ => ![1 / 3, 2 / 3]) (fun _ _ => 3) := by
  intro h
  have := (h 0 ⟨le_rfl, zero_le_one⟩).2.2.2 0 ⟨le_rfl, by norm_num [M₆]⟩
  rw [M₆_aggregate _ _ _ (fun _ _ => by norm_num)] at this
  norm_num at this

/-- `Z_t = 2 + t` agrees with the aggregate `2` only at `t = 0`, though `u` solves the HJB
equation against it. -/
example : ¬ M₆.IsForwardBackwardSolution (fun _ _ _ _ _ => 0)
    (fun _ t => ![3, 3 + 2 * (1 - t) + (1 - t ^ 2) / 2]) (fun _ _ => ![1 / 3, 2 / 3])
    (fun _ t => 2 + t) := by
  intro h
  have := (h 0 ⟨le_rfl, zero_le_one⟩).2.2.2 1 ⟨zero_le_one, by norm_num [M₆]⟩
  rw [M₆_aggregate _ _ _ (fun _ _ => by norm_num)] at this
  norm_num at this

/-- `u ≡ (2, 2)` has the terminal value `2` but not the derivative `-2` in state `1`. -/
example : ¬ M₆.IsForwardBackwardSolution (fun _ _ _ _ _ => 0) (fun _ _ => ![2, 2])
    (fun _ _ => ![1 / 3, 2 / 3]) (fun _ _ => 2) := by
  intro h
  have h1 := ((h 0 ⟨le_rfl, zero_le_one⟩).1.2.1 (1 / 2) ⟨by norm_num, by norm_num [M₆]⟩).unique
    (hasDerivAt_const (1 / 2 : ℝ) (![2, 2] : Fin 2 → ℝ))
  have := congrFun h1 1
  simp [M₆_minHamiltonian] at this

/-- The law `(1/3 + t, 2/3 - t)` keeps mass `1`, so the aggregate is still `2`, but it moves
without jumps. -/
example : ¬ M₆.IsForwardBackwardSolution (fun _ _ _ _ _ => 0) (fun _ t => ![2, 2 + 2 * (1 - t)])
    (fun _ t => ![1 / 3 + t, 2 / 3 - t]) (fun _ _ => 2) := by
  intro h
  have hf := (h 0 ⟨le_rfl, zero_le_one⟩).2.1.2 (1 / 2) ⟨by norm_num, by norm_num [M₆]⟩
  rw [M₆_controlledRates, vecMul_zero] at hf
  have hd : HasDerivAt (fun t : ℝ => ![1 / 3 + t, 2 / 3 - t]) ![1, -1] (1 / 2) := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact (hasDerivAt_id (1 / 2 : ℝ)).const_add (1 / 3)
    · exact (hasDerivAt_id (1 / 2 : ℝ)).const_sub (2 / 3)
  have := congrFun (hf.unique hd) 0
  norm_num at this

/-- The constant law `(2/3, 1/3)` is a flow with aggregate `2` but does not start at
`(1/3, 2/3)`. -/
example : ¬ M₆.IsForwardBackwardSolution (fun _ _ _ _ _ => 0) (fun _ t => ![2, 2 + 2 * (1 - t)])
    (fun _ _ => ![2 / 3, 1 / 3]) (fun _ _ => 2) := by
  intro h
  have := congrFun (h 0 ⟨le_rfl, zero_le_one⟩).2.2.1 0
  norm_num [M₆] at this

/-- `M₇`: all four rates equal to `1`, so the rows do not sum to `0`; no costs before the horizon,
terminal cost `e`. -/
def M₇ : Model (Fin 2) where
  T := 1
  A := univ
  w _ _ := 0
  q _ _ _ _ _ := 1
  K _ _ := 0
  f _ _ _ _ _ := 0
  g _ e _ := ((e : ℕ) : ℝ)
  p₀ _ := ![1, 0]

/-- The HJB equation reads `Δ_e u`: `((e^{2(1 - t)} - 1)/2, (e^{2(1 - t)} + 1)/2)` solves
`u̇_e = -(u₀ + u₁)` with terminal value `(0, 1)`, but not `u̇₀ = -(u₁ - u₀) = -1`. -/
example : ¬ M₇.IsHJBSolution (fun _ _ _ _ _ => 0) 0 (fun _ => 0)
    (fun t => ![(Real.exp (2 * (1 - t)) - 1) / 2, (Real.exp (2 * (1 - t)) + 1) / 2]) := by
  intro h
  have he := (((hasDerivAt_id (1 / 2 : ℝ)).const_sub 1).const_mul 2).exp
  have hd : HasDerivAt
      (fun t : ℝ => ![(Real.exp (2 * (1 - t)) - 1) / 2, (Real.exp (2 * (1 - t)) + 1) / 2])
      ![Real.exp (2 * (1 - id (1 / 2 : ℝ))) * (2 * -1) / 2,
        Real.exp (2 * (1 - id (1 / 2 : ℝ))) * (2 * -1) / 2] (1 / 2) := by
    rw [hasDerivAt_pi]
    intro i
    fin_cases i
    · exact (he.sub_const 1).div_const 2
    · exact (he.add_const 1).div_const 2
  have h1 := (h.2.1 (1 / 2) ⟨by norm_num, by norm_num [M₇]⟩).unique hd
  have h2 := congrFun h1 0
  simp [Model.minHamiltonian, Model.hamiltonian, Model.rateMatrix, M₇, diffOp, mulVec,
    dotProduct, Fin.sum_univ_two] at h2
  norm_num at h2
  linarith [Real.add_one_lt_exp (one_ne_zero (α := ℝ))]

end DomainsTest.Biology.Epidemiology.FiniteStateGraphonGame
