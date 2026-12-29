/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Domains.Biology.Dynamics.PlanarStability
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.LinearAlgebra.Matrix.Notation
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence

/-!
# Interior equilibrium of sensitive–resistant Darwinian dynamics

Satouri, Rezaei and Staňková's eco-evolutionary model of a treated tumour: sensitive cells `x_S`,
resistant cells `x_R` and the resistance strategy `u_R ≥ 0` of the resistant cells evolve as

  `ẋ_S = x_S (r_max (1 - (α_SS x_S + α_SR x_R) / K) - d - m / k)`,
  `ẋ_R = x_R G(u_R, x)`,   `u̇_R = σ ∂_v G(v, x)|_{v = u_R}`,

with the fitness-generating function of a resistant cell with strategy `v`,

  `G(v, x) = r_max e^{-g v} (1 - (α_RS x_S + α_RR x_R) / K) - d - m / (k + b v)`.

Let `r_max, K, d, g, b, σ, α_ij > 0`, `k ≥ 1` and `m ≥ 0`. Where `ẋ_R = 0` with `x_R > 0`, as at
an equilibrium, and `u_R ≥ 0`, `G = 0` and the condition `∂_v G = 0` is equivalent to
`Ξ(u_R) = 0` for an explicit function `Ξ`, which has the sign of `u_R* - u` at every `u ≥ 0`,
where `u_R*` is the singular resistance level. An interior equilibrium has `u_R = u_R*` and
`c_S = r_max - d - m / k > 0`, whatever the sign of `D = α_SS α_RR - α_SR α_RS`; when `D ≠ 0`
it has explicit population sizes. If `D > 0`, it is locally stable in the source's sense: all
eigenvalues of its Jacobian have negative real part; it is then moreover locally exponentially,
so asymptotically, stable. If `D < 0`, it is a saddle.

## Main definitions and results

* `Model`: the parameters `r_max`, `K`, `d`, `g`, `b`, `k`, `m`, `σ` and `α_ij` of the model.
* `Model.fitness`: the fitness-generating function `G`.
* `Model.field`: the vector field of the system on states `(x_S, x_R, u_R)`.
* `Model.singularLevel`: the singular resistance level `u_R*`.
* `Model.interior_equilibrium_spec`: for `r_max, K, d, g, b, σ, α_ij > 0`, `k ≥ 1` and
  `m ≥ 0`, the equivalence of `∂_v G = 0` and `Ξ(u_R) = 0` where `ẋ_R = 0`, `x_R > 0` and
  `u_R ≥ 0`, Lemma 1 of the source on `[0, ∞)`, the criterion for `u_R* > 0`, the bound
  `k + b u_R* < 2 b / g`, the strategy `u_R*`, the positivity of `c_S` and, for `D ≠ 0`, the
  population sizes at an interior equilibrium, and there the source's equations (11)–(16), the
  eigenvalues of the Jacobian, and Theorem 1 with its proof: the negative third eigenvalue, a
  Hurwitz Jacobian (local stability in the source's sense) for `D > 0` and, from the proof, a
  positive eigenvalue (instability in the source's sense) for `D < 0`.
* `Model.interior_equilibrium_exponentially_stable`: for `D > 0`, every interior equilibrium is
  locally exponentially stable, with solutions from nearby states for all `t ≥ 0`.
* `Model.interior_equilibrium_saddle`: for `D < 0`, every interior equilibrium is a saddle.

## Conventions

* States are vectors `x : Fin 3 → ℝ` with `x 0 = x_S`, `x 1 = x_R` and `x 2 = u_R`, with the
  maximum norm. `α_ij` is the competition effect of type `j` on type `i`.
* `G` is written as a function of the strategy `v` of a focal resistant cell and of the
  population sizes: the source's `G(v, u, x, m)` does not depend on the strategies `u` of the
  population, and the dose `m` is a parameter of `Model`.
* `∂_v G` is `deriv` of `G` in `v`. All functions are defined for real arguments; the results are
  stated where the source's model lives, at `u_R ≥ 0` with `k ≥ 1` and `b > 0`, so that
  `k + b u_R > 0`.
* The source calls an equilibrium locally stable when all eigenvalues of the Jacobian there
  have negative real part, and unstable when at least one has positive real part, by
  Lyapunov's indirect method; `interior_equilibrium_spec` states these as a Hurwitz Jacobian
  and a positive eigenvalue. `interior_equilibrium_exponentially_stable` shows local asymptotic
  stability in the strong form of exponential stability: solutions starting close enough to
  the equilibrium exist for all `t ≥ 0`, and every such solution approaches the equilibrium
  exponentially fast.

## References

* M. Satouri, J. Rezaei and K. Staňková, "Stability of the Darwinian Dynamics: Effect of
  Intraspecific Competition and Human Intervention", *Dynamic Games and Applications* 15(4)
  (2025), 1467–1493, system (4) and Table 1, equations (5)–(18), Lemma 1 and Theorem 1.
  https://doi.org/10.1007/s13235-025-00629-3
-/

@[expose] public section

open Matrix Filter Real Topology

namespace Domains.Biology.CancerGenomics.DarwinianResistance

/-- **Parameters of sensitive–resistant Darwinian dynamics** (Satouri, Rezaei and Staňková 2025,
system (4) and Table 1). The maximal growth rate `r_max`, the carrying capacity `K`, the death
rate `d`, the cost `g` and the benefit `b` of resistance, the innate resistance `k`, the drug dose
`m`, the evolutionary speed `σ` and the competition coefficients `α_ij`, the effect of type `j` on
type `i`. The source takes `g, b, m, σ, α_ij ≥ 0`, `k ≥ 1` and `r_max, K, d ≥ 0`. -/
structure Model where
  /-- The maximal growth rate `r_max`. -/
  rmax : ℝ
  /-- The carrying capacity `K`. -/
  K : ℝ
  /-- The death rate `d`. -/
  d : ℝ
  /-- The cost of resistance `g`. -/
  g : ℝ
  /-- The benefit of resistance `b`. -/
  b : ℝ
  /-- The innate resistance `k`. -/
  k : ℝ
  /-- The drug dose `m`. -/
  m : ℝ
  /-- The evolutionary speed `σ`. -/
  σ : ℝ
  /-- The competition effect `α_SS` of sensitive cells on sensitive cells. -/
  αSS : ℝ
  /-- The competition effect `α_SR` of resistant cells on sensitive cells. -/
  αSR : ℝ
  /-- The competition effect `α_RS` of sensitive cells on resistant cells. -/
  αRS : ℝ
  /-- The competition effect `α_RR` of resistant cells on resistant cells. -/
  αRR : ℝ

namespace Model

variable (M : Model)

/-- **Fitness-generating function of resistant cells** (Satouri, Rezaei and Staňková 2025,
equation (3)). The per-capita growth rate of a resistant cell with resistance strategy `v` among
`x_S` sensitive and `x_R` resistant cells,

`G(v, x) = r_max e^{-g v} (1 - (α_RS x_S + α_RR x_R) / K) - d - m / (k + b v)`:

resistance lowers the growth rate through the cost `g` and the drug-induced death rate
`m / (k + b v)` through the benefit `b`. The formula is evaluated at all real parameters and
arguments; where `K = 0` or `k + b v = 0`, outside the model's range (`K > 0`, `k ≥ 1`, `b > 0`,
`v ≥ 0`), Lean's convention `x / 0 = 0` applies to the division. -/
noncomputable def fitness (v xS xR : ℝ) : ℝ :=
  M.rmax * exp (-(M.g * v)) * (1 - (M.αRS * xS + M.αRR * xR) / M.K) - M.d - M.m / (M.k + M.b * v)

/-- **Sensitive–resistant Darwinian dynamics** (Satouri, Rezaei and Staňková 2025, system (4)).
The vector field on states `x = (x_S, x_R, u_R)` (`x 0`, `x 1`, `x 2`) of the system

`ẋ_S = x_S (r_max (1 - (α_SS x_S + α_SR x_R) / K) - d - m / k)`,
`ẋ_R = x_R G(u_R, x)`,   `u̇_R = σ ∂_v G(v, x)|_{v = u_R}`,

where `G` is `fitness` and sensitive cells have the strategy `u_S = 0`. The field is evaluated
at all real parameters and states. Outside the model's range (`K > 0`, `k ≥ 1`, `b > 0`,
`u_R ≥ 0`), Lean's conventions apply: `x / 0 = 0` for the divisions by `K`, `k` and `k + b u_R`,
and `deriv` is `0` at a point where `G` is not differentiable in `v`, which can only be one with
`k + b u_R = 0`. -/
noncomputable def field (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * (M.rmax * (1 - (M.αSS * x 0 + M.αSR * x 1) / M.K) - M.d - M.m / M.k),
    x 1 * M.fitness (x 2) (x 0) (x 1),
    M.σ * deriv (fun v ↦ M.fitness v (x 0) (x 1)) (x 2)]

/-- **Singular resistance level** (Satouri, Rezaei and Staňková 2025, equation (10)). The
resistance strategy

`u_R*(m) = -k / b + (-m g + √(m² g² + 4 m g d b)) / (2 b d g)`.

For `g, d, b > 0`, `k ≥ 1` and `m ≥ 0`, `Ξ(u, m) = -g d - g m / (k + b u) + b m / (k + b u)²` has
the sign of `u_R*(m) - u` for every `u ≥ 0` (Lemma 1 of the source). The formula is evaluated at
all real parameters, with Lean's conventions `x / 0 = 0` and `√x = 0` for `x < 0`, which apply
only outside that range. -/
noncomputable def singularLevel : ℝ :=
  -(M.k / M.b) +
    (-(M.m * M.g) + √(M.m ^ 2 * M.g ^ 2 + 4 * M.m * M.g * M.d * M.b)) / (2 * M.b * M.d * M.g)

/-! ### Derivatives -/

/-- `∂_v G`, written out. -/
private noncomputable def fitnessDeriv (v xS xR : ℝ) : ℝ :=
  -(M.g * (M.rmax * exp (-(M.g * v)) * (1 - (M.αRS * xS + M.αRR * xR) / M.K))) +
    M.b * M.m / (M.k + M.b * v) ^ 2

private theorem hasDerivAt_loss {v : ℝ} (hv : M.k + M.b * v ≠ 0) :
    HasDerivAt (fun w ↦ M.m / (M.k + M.b * w)) (-(M.m * M.b) / (M.k + M.b * v) ^ 2) v := by
  convert (hasDerivAt_const v M.m).div (((hasDerivAt_id v).const_mul M.b).const_add M.k) hv using 1
  · rfl
  · simp only [id]
    ring

private theorem hasDerivAt_fitness {v : ℝ} (xS xR : ℝ) (hv : M.k + M.b * v ≠ 0) :
    HasDerivAt (fun w ↦ M.fitness w xS xR) (M.fitnessDeriv v xS xR) v := by
  have h₁ := ((((hasDerivAt_id v).const_mul M.g).neg).exp.const_mul M.rmax).mul_const
    (1 - (M.αRS * xS + M.αRR * xR) / M.K)
  convert (h₁.sub_const M.d).sub (M.hasDerivAt_loss hv) using 1
  · funext w
    simp [fitness]
  · simp only [fitnessDeriv, id, Pi.neg_apply]
    field_simp
    ring

/-- The field with `∂_v G` written out, equal to `field` where `k + b u_R ≠ 0`. -/
private noncomputable def fieldExplicit (x : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![x 0 * (M.rmax * (1 - (M.αSS * x 0 + M.αSR * x 1) / M.K) - M.d - M.m / M.k),
    x 1 * M.fitness (x 2) (x 0) (x 1),
    M.σ * M.fitnessDeriv (x 2) (x 0) (x 1)]

private theorem field_eventuallyEq {x : Fin 3 → ℝ} (hx : 0 < M.k + M.b * x 2) :
    M.field =ᶠ[𝓝 x] M.fieldExplicit := by
  have hopen : IsOpen {y : Fin 3 → ℝ | 0 < M.k + M.b * y 2} :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul (continuous_apply 2)))
  filter_upwards [hopen.mem_nhds hx] with y hy
  have h := (M.hasDerivAt_fitness (y 0) (y 1) (ne_of_gt hy)).deriv
  ext i
  fin_cases i <;> simp [field, fieldExplicit, h]

/-- The Jacobian matrix of `fieldExplicit` at `x`. -/
private noncomputable def jac (x : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![M.rmax * (1 - (M.αSS * x 0 + M.αSR * x 1) / M.K) - M.d - M.m / M.k -
        x 0 * (M.rmax * M.αSS / M.K), -(x 0 * (M.rmax * M.αSR / M.K)), 0;
    -(x 1 * (M.rmax * exp (-(M.g * x 2)) * M.αRS / M.K)),
      M.fitness (x 2) (x 0) (x 1) - x 1 * (M.rmax * exp (-(M.g * x 2)) * M.αRR / M.K),
      x 1 * M.fitnessDeriv (x 2) (x 0) (x 1);
    M.σ * (M.g * (M.rmax * exp (-(M.g * x 2)) * M.αRS / M.K)),
      M.σ * (M.g * (M.rmax * exp (-(M.g * x 2)) * M.αRR / M.K)),
      M.σ * (M.g ^ 2 * (M.rmax * exp (-(M.g * x 2)) * (1 - (M.αRS * x 0 + M.αRR * x 1) / M.K)) -
        2 * M.b ^ 2 * M.m / (M.k + M.b * x 2) ^ 3)]

private theorem hasFDerivAt_fieldExplicit {x : Fin 3 → ℝ} (hx : M.k + M.b * x 2 ≠ 0) :
    HasFDerivAt M.fieldExplicit (Matrix.toLin' (M.jac x)).toContinuousLinearMap x := by
  have hp := fun i : Fin 3 ↦ hasFDerivAt_apply (𝕜 := ℝ) i x
  have hE := (((hp 2).const_mul M.g).neg).exp
  have hA := ((((hp 0).const_mul M.αRS).add ((hp 1).const_mul M.αRR)).const_mul M.K⁻¹).const_sub 1
  have hB := ((((hp 0).const_mul M.αSS).add ((hp 1).const_mul M.αSR)).const_mul M.K⁻¹).const_sub 1
  -- `y ↦ m / (k + b y₂)` and `y ↦ b m / (k + b y₂)²`
  have hψ : HasDerivAt (fun v ↦ M.b * M.m / (M.k + M.b * v) ^ 2)
      (-(2 * M.b ^ 2 * M.m) / (M.k + M.b * x 2) ^ 3) (x 2) := by
    convert (hasDerivAt_const (x 2) (M.b * M.m)).div
      ((((hasDerivAt_id (x 2)).const_mul M.b).const_add M.k).pow 2) (pow_ne_zero 2 hx) using 1
    · rfl
    · simp only [id, Pi.pow_apply]
      field_simp
      ring
  have hφ' := (M.hasDerivAt_loss hx).comp_hasFDerivAt x (hp 2)
  have hψ' := hψ.comp_hasFDerivAt x (hp 2)
  set hpi : Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ := fun i ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) i).comp
      (Matrix.toLin' (M.jac x)).toContinuousLinearMap with hhpi
  have h₀ : HasFDerivAt (fun y ↦ M.fieldExplicit y 0) (hpi 0) x := by
    convert (hp 0).mul (((hB.const_mul M.rmax).sub_const M.d).sub_const (M.m / M.k)) using 1
    · funext y
      simp only [fieldExplicit, Matrix.cons_val_zero, Pi.mul_apply, Pi.add_apply]
      ring
    · ext v
      simp [hhpi, jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring
  have h₁ : HasFDerivAt (fun y ↦ M.fieldExplicit y 1) (hpi 1) x := by
    convert (hp 1).mul ((((hE.const_mul M.rmax).mul hA).sub_const M.d).sub hφ') using 1
    · funext y
      simp only [fieldExplicit, fitness, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.mul_apply,
        Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Function.comp_apply]
      ring
    · ext v
      simp [hhpi, jac, fitness, fitnessDeriv, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring
  have h₂ : HasFDerivAt (fun y ↦ M.fieldExplicit y 2) (hpi 2) x := by
    convert (((hE.const_mul M.rmax).mul hA).const_mul M.g |>.neg |>.add hψ').const_mul M.σ
      using 1
    · funext y
      simp only [fieldExplicit, fitnessDeriv, Matrix.cons_val_two, Matrix.tail_cons,
        Matrix.head_cons, Function.comp_apply, Pi.mul_apply, Pi.add_apply, Pi.neg_apply]
      ring
    · ext v
      simp [hhpi, jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_three]
      ring
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  exacts [h₀, h₁, h₂]

/-! ### The singular resistance level -/

/-- `Ξ(u) = -g d - g m / (k + b u) + b m / (k + b u)²`. -/
private noncomputable def xi (u : ℝ) : ℝ :=
  -(M.g * M.d) - M.g * M.m / (M.k + M.b * u) + M.b * M.m / (M.k + M.b * u) ^ 2

private theorem growth_eq_of_fitness_eq_zero {v xS xR : ℝ} (h : M.fitness v xS xR = 0) :
    M.rmax * exp (-(M.g * v)) * (1 - (M.αRS * xS + M.αRR * xR) / M.K) =
      M.d + M.m / (M.k + M.b * v) := by
  unfold fitness at h
  linarith

/-- Where `G = 0`, `∂_v G = Ξ`. -/
private theorem fitnessDeriv_eq_xi {v xS xR : ℝ} (h : M.fitness v xS xR = 0) :
    M.fitnessDeriv v xS xR = M.xi v := by
  rw [fitnessDeriv, M.growth_eq_of_fitness_eq_zero h, xi]
  ring

variable {M}

/-- `k + b u* = (-m g + s) / (2 d g)` with `s = √(m² g² + 4 m g d b)`. -/
private theorem k_add_b_mul_singularLevel (hb : 0 < M.b) :
    M.k + M.b * M.singularLevel =
      (-(M.m * M.g) + √(M.m ^ 2 * M.g ^ 2 + 4 * M.m * M.g * M.d * M.b)) / (2 * M.d * M.g) := by
  rw [singularLevel]
  field_simp
  ring

/-- `y* = k + b u*` solves `g d y² + g m y - b m = 0`. -/
private theorem singularLevel_root (hd : 0 < M.d) (hg : 0 < M.g) (hb : 0 < M.b) (hm : 0 ≤ M.m) :
    M.g * M.d * (M.k + M.b * M.singularLevel) ^ 2 + M.g * M.m * (M.k + M.b * M.singularLevel) -
      M.b * M.m = 0 := by
  rw [k_add_b_mul_singularLevel hb]
  have hs := Real.sq_sqrt (show 0 ≤ M.m ^ 2 * M.g ^ 2 + 4 * M.m * M.g * M.d * M.b by positivity)
  generalize √(M.m ^ 2 * M.g ^ 2 + 4 * M.m * M.g * M.d * M.b) = s at hs ⊢
  field_simp
  linear_combination hs

/-- `y* = k + b u* ≥ 0`. -/
private theorem k_add_b_mul_singularLevel_nonneg (hd : 0 < M.d) (hg : 0 < M.g) (hb : 0 < M.b)
    (hm : 0 ≤ M.m) : 0 ≤ M.k + M.b * M.singularLevel := by
  rw [k_add_b_mul_singularLevel hb]
  have h4 : 0 ≤ 4 * M.m * M.g * M.d * M.b := by positivity
  have : M.m * M.g ≤ √(M.m ^ 2 * M.g ^ 2 + 4 * M.m * M.g * M.d * M.b) :=
    (Real.le_sqrt (by positivity) (by positivity)).2 (by nlinarith)
  exact div_nonneg (by linarith) (by positivity)

/-- `y* = k + b u* < 2 b / g`. -/
private theorem k_add_b_mul_singularLevel_lt (hd : 0 < M.d) (hg : 0 < M.g) (hb : 0 < M.b)
    (hm : 0 ≤ M.m) : M.k + M.b * M.singularLevel < 2 * M.b / M.g := by
  rw [k_add_b_mul_singularLevel hb, div_lt_div_iff₀ (by positivity) hg]
  have h4 : 0 ≤ 4 * M.m * M.g * M.d * M.b := by positivity
  have hbd : 0 < M.b * M.d := mul_pos hb hd
  have : √(M.m ^ 2 * M.g ^ 2 + 4 * M.m * M.g * M.d * M.b) < 4 * M.b * M.d + M.m * M.g :=
    (Real.sqrt_lt' (by positivity)).2 (by nlinarith)
  nlinarith

private theorem xi_mul_sq_eq {u : ℝ} (hu : M.k + M.b * u ≠ 0) :
    M.xi u * (M.k + M.b * u) ^ 2 =
      -(M.g * M.d * (M.k + M.b * u) ^ 2) - M.g * M.m * (M.k + M.b * u) + M.b * M.m := by
  rw [xi]
  field_simp

/-- Lemma 1 of the source: `Ξ(u) (k + b u)² = -g b (u - u*) (d (2 k + b u + b u*) + m)`. -/
private theorem xi_mul_sq (hd : 0 < M.d) (hg : 0 < M.g) (hb : 0 < M.b) (hm : 0 ≤ M.m)
    {u : ℝ} (hu : M.k + M.b * u ≠ 0) :
    M.xi u * (M.k + M.b * u) ^ 2 = -(M.g * M.b * (u - M.singularLevel) *
      (M.d * (2 * M.k + M.b * u + M.b * M.singularLevel) + M.m)) := by
  rw [xi_mul_sq_eq hu]
  linear_combination (-1 : ℝ) * singularLevel_root hd hg hb hm

private theorem k_add_b_mul_pos (hb : 0 < M.b) (hk : 1 ≤ M.k) {u : ℝ} (hu : 0 ≤ u) :
    0 < M.k + M.b * u :=
  add_pos_of_pos_of_nonneg (zero_lt_one.trans_le hk) (mul_nonneg hb.le hu)

/-- The sign of `Ξ` on `[0, ∞)`. -/
private theorem xi_pos_neg (hd : 0 < M.d) (hg : 0 < M.g) (hb : 0 < M.b) (hk : 1 ≤ M.k)
    (hm : 0 ≤ M.m) {u : ℝ} (hu : 0 ≤ u) :
    (u < M.singularLevel → 0 < M.xi u) ∧ (M.singularLevel < u → M.xi u < 0) := by
  have hy := k_add_b_mul_pos hb hk hu
  have hid := xi_mul_sq hd hg hb hm hy.ne'
  let Q := M.d * (2 * M.k + M.b * u + M.b * M.singularLevel) + M.m
  have hQ : 0 < Q := by
    unfold Q
    have := k_add_b_mul_singularLevel_nonneg hd hg hb hm
    nlinarith
  have hscale : 0 < M.g * M.b * Q / (M.k + M.b * u) ^ 2 := by positivity
  have hxi : M.xi u = M.g * M.b * Q / (M.k + M.b * u) ^ 2 * (M.singularLevel - u) := by
    rw [(eq_div_iff (pow_ne_zero 2 hy.ne')).2 hid]
    unfold Q
    ring
  rw [hxi]
  exact ⟨fun h ↦ mul_pos hscale (sub_pos.mpr h),
    fun h ↦ mul_neg_of_pos_of_neg hscale (sub_neg.mpr h)⟩

/-- `u* > 0` exactly when `k² d g + k m g < m b`. -/
private theorem singularLevel_pos_iff (hd : 0 < M.d) (hg : 0 < M.g) (hb : 0 < M.b)
    (hk : 1 ≤ M.k) (hm : 0 ≤ M.m) :
    0 < M.singularLevel ↔ M.k ^ 2 * M.d * M.g + M.k * M.m * M.g < M.m * M.b := by
  have h₁ : 0 < M.singularLevel ↔ M.k < M.k + M.b * M.singularLevel := by
    constructor <;> intro h <;> nlinarith
  rw [h₁, k_add_b_mul_singularLevel hb, lt_div_iff₀ (by positivity), lt_neg_add_iff_add_lt,
    Real.lt_sqrt (by positivity)]
  have h4 : 0 < 4 * M.d * M.g := by positivity
  constructor
  · intro h
    nlinarith
  · intro h
    nlinarith

/-! ### Linearization -/

variable (M) in
private theorem contDiffAt_fieldExplicit {x : Fin 3 → ℝ} (hx : M.k + M.b * x 2 ≠ 0) :
    ContDiffAt ℝ 1 M.fieldExplicit x := by
  have hy : ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ ↦ M.k + M.b * y 2) x := by fun_prop
  have hinv : ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ ↦ (M.k + M.b * y 2)⁻¹) x := hy.inv hx
  have h₀ : ContDiffAt ℝ 1 (fun y ↦ M.fieldExplicit y 0) x := by
    simp only [fieldExplicit, Matrix.cons_val_zero]
    fun_prop
  have h₁ : ContDiffAt ℝ 1 (fun y ↦ M.fieldExplicit y 1) x := by
    simp only [fieldExplicit, fitness, div_eq_mul_inv, Matrix.cons_val_one, Matrix.cons_val_zero]
    fun_prop
  have h₂ : ContDiffAt ℝ 1 (fun y ↦ M.fieldExplicit y 2) x := by
    have : ContDiffAt ℝ 1 (fun y : Fin 3 → ℝ ↦ ((M.k + M.b * y 2) ^ 2)⁻¹) x := by
      simpa only [inv_pow] using hinv.pow 2
    simp only [fieldExplicit, fitnessDeriv, div_eq_mul_inv, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons]
    fun_prop
  refine contDiffAt_pi' fun i ↦ ?_
  fin_cases i
  exacts [h₀, h₁, h₂]

/-- The spectrum of a real `3 × 3` matrix whose last column vanishes above the diagonal. -/
private theorem mem_spectrum_iff_of_col_two {J : Matrix (Fin 3) (Fin 3) ℝ} (h₀ : J 0 2 = 0)
    (h₁ : J 1 2 = 0) (z : ℂ) :
    z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
      (z - (J 2 2 : ℂ)) * (z ^ 2 - ((J 0 0 : ℂ) + J 1 1) * z +
        ((J 0 0 : ℂ) * J 1 1 - J 0 1 * J 1 0)) = 0 := by
  have hdet : (algebraMap ℂ (Matrix (Fin 3) (Fin 3) ℂ) z - J.map (algebraMap ℝ ℂ)).det =
      (z - (J 2 2 : ℂ)) * (z ^ 2 - ((J 0 0 : ℂ) + J 1 1) * z +
        ((J 0 0 : ℂ) * J 1 1 - J 0 1 * J 1 0)) := by
    simp [Algebra.algebraMap_eq_smul_one, Matrix.det_fin_three, h₀, h₁]
    ring
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not, hdet]

/-! ### The interior equilibrium -/

/-- When the quadratic factor has negative constant term, its roots are real and straddle zero. -/
private theorem saddle_spectrum {J : Matrix (Fin 3) (Fin 3) ℝ} {T P μ₃ : ℝ} (hP : P < 0)
    (hroots : ∀ s : ℂ, s ^ 2 = ((T ^ 2 - 4 * P : ℝ) : ℂ) → ∀ z : ℂ,
      z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
        z = (-(T : ℂ) + s) / 2 ∨ z = (-(T : ℂ) - s) / 2 ∨ z = (μ₃ : ℂ)) :
    0 < T ^ 2 - 4 * P ∧
      (∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
        z = ↑((-T + √(T ^ 2 - 4 * P)) / 2) ∨ z = ↑((-T - √(T ^ 2 - 4 * P)) / 2) ∨
          z = (μ₃ : ℂ)) ∧
      (-T - √(T ^ 2 - 4 * P)) / 2 < 0 ∧ 0 < (-T + √(T ^ 2 - 4 * P)) / 2 := by
  have hΔ : 0 < T ^ 2 - 4 * P := by linarith [sq_nonneg T]
  have hsq : |T| < √(T ^ 2 - 4 * P) :=
    (Real.lt_sqrt (abs_nonneg T)).2 (by rw [sq_abs]; linarith)
  refine ⟨hΔ, fun z ↦ ?_, ?_, ?_⟩
  · push_cast
    exact hroots (√(T ^ 2 - 4 * P) : ℂ) (by rw [← Complex.ofReal_pow, Real.sq_sqrt hΔ.le]) z
  · linarith [neg_le_abs T]
  · linarith [le_abs_self T]

/-- **Interior equilibrium of sensitive–resistant Darwinian dynamics** (Satouri, Rezaei and
Staňková 2025, equations (8)–(18), Lemma 1 and Theorem 1). Let `r_max, K, d, g, b, σ > 0`,
`k ≥ 1`, `m ≥ 0` and `α_SS, α_SR, α_RS, α_RR > 0`, and write
`Ξ(u) = -g d - g m / (k + b u) + b m / (k + b u)²`, `u* = singularLevel`,
`c_S = r_max - d - m / k`, `c_R(u) = r_max e^{-g u} - d - m / (k + b u)`, `c_SS = r_max / K`,
`c_RR(u) = r_max e^{-g u} / K` and `D = α_SS α_RR - α_SR α_RS`. Then:

1. at every state `x = (x_S, x_R, u_R)` with `ẋ_R = 0`, `x_R > 0` and `u_R ≥ 0`, such as an
   equilibrium of `field` with `x_R > 0` and `u_R ≥ 0`, `G(u_R, x) = 0`, and the condition
   `∂_v G(u_R, x) = 0` holds if and only if `Ξ(u_R) = 0`;
2. (Lemma 1) for every `u ≥ 0`, `Ξ(u) (k + b u)² = -g b (u - u*) (d (2 k + b u + b u*) + m)`,
   so `Ξ(u) > 0` if `u < u*` and `Ξ(u) < 0` if `u > u*`;
3. `u* > 0` if and only if `k² d g + k m g < m b`;
4. `k + b u* < 2 b / g`;
5. every interior equilibrium `x`, an equilibrium with `x_S > 0`, `x_R > 0` and `u_R ≥ 0`, has
   `u_R = u*` and, whatever the sign of `D`, `c_S > 0`; if `D ≠ 0`, it has
   `x_R = (α_SS c_R(u*) / c_RR(u*) - α_RS c_S / c_SS) / D` and
   `x_S = (α_RR c_S / c_SS - α_SR c_R(u*) / c_RR(u*)) / D`;
6. (the Jacobian (7) and equations (11)–(16), with `μ₃ < 0` from the proof of Theorem 1) at such
   an `x`, let `T = c_RR(u*) α_RR x_R + c_SS α_SS x_S`, `P = c_SS c_RR(u*) x_S x_R D` and
   `μ₃ = σ b m (g (k + b u*) - 2 b) / (k + b u*)³`; the field has a Fréchet derivative at `x` given
   by a Jacobian matrix `J`, whose complex eigenvalues are exactly `(-T + s) / 2`, `(-T - s) / 2`
   and `μ₃` for either complex square root `s` of `T² - 4 P`, and `μ₃ < 0`;
7. if moreover `D > 0`, then `x` is locally stable: `J` is Hurwitz, all its eigenvalues having
   negative real part;
8. (proof of Theorem 1) if instead `D < 0`, then one of the eigenvalues of `J` is positive, so `x`
   is unstable in the source's sense.

The source calls an equilibrium locally stable when all eigenvalues of the Jacobian there have
negative real part, and unstable when at least one has positive real part (Section 3, by
Lyapunov's indirect method), which are items 7 and 8. For `D > 0` the
equilibrium is moreover locally exponentially stable, with solutions from nearby states for all
`t ≥ 0` (`interior_equilibrium_exponentially_stable`); for `D < 0` it is a saddle, with two real
eigenvalues of opposite signs and the negative `μ₃` (`interior_equilibrium_saddle`). -/
theorem interior_equilibrium_spec (hr : 0 < M.rmax) (hK : 0 < M.K) (hd : 0 < M.d)
    (hg : 0 < M.g) (hb : 0 < M.b) (hk : 1 ≤ M.k) (hm : 0 ≤ M.m) (hσ : 0 < M.σ)
    (hSS : 0 < M.αSS) (hSR : 0 < M.αSR) (hRS : 0 < M.αRS) (hRR : 0 < M.αRR) :
    let Ξ : ℝ → ℝ := fun u ↦
      -(M.g * M.d) - M.g * M.m / (M.k + M.b * u) + M.b * M.m / (M.k + M.b * u) ^ 2
    let uStar := M.singularLevel
    let cS := M.rmax - M.d - M.m / M.k
    let cR : ℝ → ℝ := fun u ↦ M.rmax * exp (-(M.g * u)) - M.d - M.m / (M.k + M.b * u)
    let cSS := M.rmax / M.K
    let cRR : ℝ → ℝ := fun u ↦ M.rmax * exp (-(M.g * u)) / M.K
    let D := M.αSS * M.αRR - M.αSR * M.αRS
    (∀ x : Fin 3 → ℝ, M.field x 1 = 0 → 0 < x 1 → 0 ≤ x 2 →
      M.fitness (x 2) (x 0) (x 1) = 0 ∧
        (deriv (fun v ↦ M.fitness v (x 0) (x 1)) (x 2) = 0 ↔ Ξ (x 2) = 0)) ∧
    (∀ u, 0 ≤ u → Ξ u * (M.k + M.b * u) ^ 2 =
        -(M.g * M.b * (u - uStar) * (M.d * (2 * M.k + M.b * u + M.b * uStar) + M.m)) ∧
      (u < uStar → 0 < Ξ u) ∧ (uStar < u → Ξ u < 0)) ∧
    (0 < uStar ↔ M.k ^ 2 * M.d * M.g + M.k * M.m * M.g < M.m * M.b) ∧
    M.k + M.b * uStar < 2 * M.b / M.g ∧
    ∀ x : Fin 3 → ℝ, M.field x = 0 → 0 < x 0 → 0 < x 1 → 0 ≤ x 2 →
      x 2 = uStar ∧ 0 < cS ∧
      (D ≠ 0 → x 1 = (M.αSS * cR uStar / cRR uStar - M.αRS * cS / cSS) / D ∧
        x 0 = (M.αRR * cS / cSS - M.αSR * cR uStar / cRR uStar) / D) ∧
      let T := cRR uStar * M.αRR * x 1 + cSS * M.αSS * x 0
      let P := cSS * cRR uStar * x 0 * x 1 * D
      let μ₃ : ℝ := M.σ * M.b * M.m * (M.g * (M.k + M.b * uStar) - 2 * M.b) /
        (M.k + M.b * uStar) ^ 3
      ∃ J : Matrix (Fin 3) (Fin 3) ℝ,
        HasFDerivAt M.field (Matrix.toLin' J).toContinuousLinearMap x ∧
        (∀ s : ℂ, s ^ 2 = ((T ^ 2 - 4 * P : ℝ) : ℂ) → ∀ z : ℂ,
          z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
            z = (-(T : ℂ) + s) / 2 ∨ z = (-(T : ℂ) - s) / 2 ∨ z = (μ₃ : ℂ)) ∧
        μ₃ < 0 ∧
        (0 < D → J.IsHurwitz) ∧
        (D < 0 → ∃ r : ℝ, 0 < r ∧ (r : ℂ) ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ))) := by
  intro Ξ uStar cS cR cSS cRR D
  -- Where `ẋ_R = 0`, `x_R > 0` and `u_R ≥ 0`: `G = 0` and `∂_v G = Ξ`.
  have hsing : ∀ x : Fin 3 → ℝ, M.field x 1 = 0 → 0 < x 1 → 0 ≤ x 2 →
      M.fitness (x 2) (x 0) (x 1) = 0 ∧
        deriv (fun v ↦ M.fitness v (x 0) (x 1)) (x 2) = M.xi (x 2) := by
    intro x hx h₁ h₂
    have hy := k_add_b_mul_pos hb hk h₂
    have e₁ : x 1 * M.fitness (x 2) (x 0) (x 1) = 0 := by
      simpa [field] using hx
    have hG : M.fitness (x 2) (x 0) (x 1) = 0 := (mul_eq_zero.1 e₁).resolve_left h₁.ne'
    refine ⟨hG, ?_⟩
    rw [(M.hasDerivAt_fitness (x 0) (x 1) hy.ne').deriv, M.fitnessDeriv_eq_xi hG]
  refine ⟨fun x hx h₁ h₂ ↦ ⟨(hsing x hx h₁ h₂).1, by rw [(hsing x hx h₁ h₂).2]; exact Iff.rfl⟩,
    fun u hu ↦ ⟨xi_mul_sq hd hg hb hm (k_add_b_mul_pos hb hk hu).ne',
    xi_pos_neg hd hg hb hk hm hu⟩,
    singularLevel_pos_iff hd hg hb hk hm, k_add_b_mul_singularLevel_lt hd hg hb hm,
    fun x hx h₀ h₁ h₂ ↦ ?_⟩
  -- An interior equilibrium.
  have hy := k_add_b_mul_pos hb hk h₂
  have e₀ : x 0 * (M.rmax * (1 - (M.αSS * x 0 + M.αSR * x 1) / M.K) - M.d - M.m / M.k) = 0 := by
    simpa [field] using congrFun hx 0
  have hbr : M.rmax * (1 - (M.αSS * x 0 + M.αSR * x 1) / M.K) - M.d - M.m / M.k = 0 :=
    (mul_eq_zero.1 e₀).resolve_left h₀.ne'
  obtain ⟨hG, hder⟩ := hsing x (congrFun hx 1) h₁ h₂
  have e₂ : M.σ * deriv (fun v ↦ M.fitness v (x 0) (x 1)) (x 2) = 0 := by
    simpa [field] using congrFun hx 2
  have hxi : M.xi (x 2) = 0 := by
    rw [← hder]
    exact (mul_eq_zero.1 e₂).resolve_left hσ.ne'
  have hu : x 2 = uStar := by
    rcases lt_trichotomy (x 2) M.singularLevel with h | h | h
    · exact absurd hxi ((xi_pos_neg hd hg hb hk hm h₂).1 h).ne'
    · exact h
    · exact absurd hxi ((xi_pos_neg hd hg hb hk hm h₂).2 h).ne
  have hm' : 0 < M.m := by
    rcases hm.lt_or_eq with h | h
    · exact h
    · rw [xi, ← h] at hxi
      simp only [mul_zero, zero_div, sub_zero, add_zero] at hxi
      linarith [mul_pos hg hd]
  have hxi' : -(M.g * M.d * (M.k + M.b * x 2) ^ 2) - M.g * M.m * (M.k + M.b * x 2) +
      M.b * M.m = 0 := by
    rw [← xi_mul_sq_eq hy.ne', hxi, zero_mul]
  have hcSS : 0 < cSS := div_pos hr hK
  have hcRR : 0 < cRR uStar := div_pos (mul_pos hr (exp_pos _)) hK
  have hcS : cS = cSS * (M.αSS * x 0 + M.αSR * x 1) := by
    simp only [cS, cSS]
    linear_combination hbr
  have hcR : cR uStar = cRR uStar * (M.αRS * x 0 + M.αRR * x 1) := by
    have := hG
    rw [hu] at this
    simp only [cR, cRR]
    simp only [fitness] at this
    linear_combination this
  have hp : cS / cSS = M.αSS * x 0 + M.αSR * x 1 := by
    rw [hcS]
    field_simp
  have hq : cR uStar / cRR uStar = M.αRS * x 0 + M.αRR * x 1 := by
    rw [hcR]
    field_simp
  refine ⟨hu, hcS ▸ mul_pos hcSS (add_pos (mul_pos hSS h₀) (mul_pos hSR h₁)),
    fun hD ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [mul_div_assoc, hq, mul_div_assoc, hp, eq_div_iff hD]
    simp only [D]
    ring
  · rw [mul_div_assoc, hp, mul_div_assoc, hq, eq_div_iff hD]
    simp only [D]
    ring
  intro T P μ₃
  -- The Jacobian and its spectrum.
  have hFA := (M.hasFDerivAt_fieldExplicit hy.ne').congr_of_eventuallyEq (M.field_eventuallyEq hy)
  have j02 : M.jac x 0 2 = 0 := rfl
  have j12 : M.jac x 1 2 = 0 := by
    change x 1 * M.fitnessDeriv (x 2) (x 0) (x 1) = 0
    rw [M.fitnessDeriv_eq_xi hG, hxi, mul_zero]
  have j00 : M.jac x 0 0 = -(cSS * M.αSS * x 0) := by
    change M.rmax * (1 - (M.αSS * x 0 + M.αSR * x 1) / M.K) - M.d - M.m / M.k -
      x 0 * (M.rmax * M.αSS / M.K) = _
    rw [hbr]
    simp only [cSS]
    ring
  have j01 : M.jac x 0 1 = -(cSS * M.αSR * x 0) := by
    change -(x 0 * (M.rmax * M.αSR / M.K)) = _
    simp only [cSS]
    ring
  have j10 : M.jac x 1 0 = -(cRR uStar * M.αRS * x 1) := by
    change -(x 1 * (M.rmax * exp (-(M.g * x 2)) * M.αRS / M.K)) = _
    rw [hu]
    simp only [cRR]
    ring
  have j11 : M.jac x 1 1 = -(cRR uStar * M.αRR * x 1) := by
    change M.fitness (x 2) (x 0) (x 1) - x 1 * (M.rmax * exp (-(M.g * x 2)) * M.αRR / M.K) = _
    rw [hG, hu]
    simp only [cRR]
    ring
  have j22 : M.jac x 2 2 = μ₃ := by
    change M.σ * (M.g ^ 2 * (M.rmax * exp (-(M.g * x 2)) *
      (1 - (M.αRS * x 0 + M.αRR * x 1) / M.K)) - 2 * M.b ^ 2 * M.m / (M.k + M.b * x 2) ^ 3) = _
    rw [M.growth_eq_of_fitness_eq_zero hG]
    simp only [μ₃, ← hu]
    field_simp
    linear_combination (-(M.g * (M.k + M.b * x 2))) * hxi'
  have hspec : ∀ z : ℂ, z ∈ spectrum ℂ ((M.jac x).map (algebraMap ℝ ℂ)) ↔
      (z - (μ₃ : ℂ)) * (z ^ 2 + (T : ℂ) * z + (P : ℂ)) = 0 := by
    intro z
    rw [mem_spectrum_iff_of_col_two j02 j12, j00, j01, j10, j11, j22]
    have : (z - (μ₃ : ℂ)) * (z ^ 2 - ((↑(-(cSS * M.αSS * x 0)) : ℂ) +
        ↑(-(cRR uStar * M.αRR * x 1))) * z + ((↑(-(cSS * M.αSS * x 0)) : ℂ) *
        ↑(-(cRR uStar * M.αRR * x 1)) - ↑(-(cSS * M.αSR * x 0)) * ↑(-(cRR uStar * M.αRS * x 1)))) =
        (z - (μ₃ : ℂ)) * (z ^ 2 + (T : ℂ) * z + (P : ℂ)) := by
      simp only [T, P, D]
      push_cast
      ring
    rw [this]
  -- Positivity of the trace term and the sign of the determinant term.
  have hT : 0 < T := add_pos (mul_pos (mul_pos hcRR hRR) h₁) (mul_pos (mul_pos hcSS hSS) h₀)
  have hP₀ : 0 < cSS * cRR uStar * x 0 * x 1 := by positivity
  -- The third eigenvalue.
  have hyStar : 0 < M.k + M.b * uStar := hu ▸ hy
  have hμ₃ : μ₃ < 0 := by
    have hlt : M.g * (M.k + M.b * uStar) - 2 * M.b < 0 := by
      have := (lt_div_iff₀ hg).1 (k_add_b_mul_singularLevel_lt hd hg hb hm)
      linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos (mul_pos hσ hb) hm') hlt)
      (pow_pos hyStar 3)
  -- The eigenvalues `(-T ± s) / 2` and `μ₃`, for either square root `s` of `T² - 4 P`.
  have hroots : ∀ s : ℂ, s ^ 2 = ((T ^ 2 - 4 * P : ℝ) : ℂ) → ∀ z : ℂ,
      z ∈ spectrum ℂ ((M.jac x).map (algebraMap ℝ ℂ)) ↔
        z = (-(T : ℂ) + s) / 2 ∨ z = (-(T : ℂ) - s) / 2 ∨ z = (μ₃ : ℂ) := by
    intro s hs z
    have hfac : z ^ 2 + (T : ℂ) * z + (P : ℂ) =
        (z - (-(T : ℂ) + s) / 2) * (z - (-(T : ℂ) - s) / 2) := by
      push_cast at hs
      linear_combination (1 / 4 : ℂ) * hs
    rw [hspec, hfac, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero]
    tauto
  refine ⟨M.jac x, hFA, hroots, hμ₃, fun hD ↦ ?_, fun hD ↦ ?_⟩
  · -- `D > 0`: the Jacobian is Hurwitz.
    have hP : 0 < P := mul_pos hP₀ hD
    intro μ hμ
    rcases mul_eq_zero.1 ((hspec μ).1 hμ) with h | h
    · rw [sub_eq_zero.1 h, Complex.ofReal_re]
      exact hμ₃
    · refine MathlibExt.Biology.Dynamics.PlanarStability.IsCharRoot.re_neg (τ := -T) (Δ := P)
        ?_ (by linarith) hP
      rw [MathlibExt.Biology.Dynamics.PlanarStability.IsCharRoot]
      push_cast
      linear_combination h
  · -- `D < 0`: two real eigenvalues of opposite signs.
    have hP : P < 0 := mul_neg_of_pos_of_neg hP₀ hD
    obtain ⟨-, hsp, -, hpos⟩ := saddle_spectrum hP hroots
    exact ⟨_, hpos, (hsp _).2 (Or.inl rfl)⟩

/-- **The interior equilibrium of sensitive–resistant Darwinian dynamics is a saddle when
`D < 0`.** Let `r_max, K, d, g, b, σ > 0`, `k ≥ 1`, `m ≥ 0` and `α_SS, α_SR, α_RS, α_RR > 0`, with
`D = α_SS α_RR - α_SR α_RS < 0`, and let `x` be an interior equilibrium of `field`, one with
`x_S > 0`, `x_R > 0` and `u_R ≥ 0`. With `u* = singularLevel`, `c_SS = r_max / K`,
`c_RR(u) = r_max e^{-g u} / K`, `T = c_RR(u*) α_RR x_R + c_SS α_SS x_S`,
`P = c_SS c_RR(u*) x_S x_R D` and `μ₃ = σ b m (g (k + b u*) - 2 b) / (k + b u*)³`, the field has a
Fréchet derivative at `x` given by a Jacobian matrix `J` with `T² - 4 P > 0`, whose eigenvalues
are the real numbers `(-T - √(T² - 4 P)) / 2 < 0`, `(-T + √(T² - 4 P)) / 2 > 0` and `μ₃ < 0`.

Derived here, beyond the source: M. Satouri, J. Rezaei and K. Staňková, "Stability of the
Darwinian Dynamics: Effect of Intraspecific Competition and Human Intervention", Dynamic Games
and Applications 15(4) (2025), 1467–1493, state in their proof of Theorem 1 that for `D < 0` one
of the eigenvalues (11) becomes positive (item 8 of `interior_equilibrium_spec`), and that the
third eigenvalue is always negative; that the eigenvalues (11) are then real, the other one
negative, is derived here. -/
theorem interior_equilibrium_saddle (hr : 0 < M.rmax) (hK : 0 < M.K) (hd : 0 < M.d)
    (hg : 0 < M.g) (hb : 0 < M.b) (hk : 1 ≤ M.k) (hm : 0 ≤ M.m) (hσ : 0 < M.σ)
    (hSS : 0 < M.αSS) (hSR : 0 < M.αSR) (hRS : 0 < M.αRS) (hRR : 0 < M.αRR)
    (hD : M.αSS * M.αRR - M.αSR * M.αRS < 0) (x : Fin 3 → ℝ) (hx : M.field x = 0)
    (h₀ : 0 < x 0) (h₁ : 0 < x 1) (h₂ : 0 ≤ x 2) :
    let T := M.rmax * exp (-(M.g * M.singularLevel)) / M.K * M.αRR * x 1 +
      M.rmax / M.K * M.αSS * x 0
    let P := M.rmax / M.K * (M.rmax * exp (-(M.g * M.singularLevel)) / M.K) * x 0 * x 1 *
      (M.αSS * M.αRR - M.αSR * M.αRS)
    let μ₃ : ℝ := M.σ * M.b * M.m * (M.g * (M.k + M.b * M.singularLevel) - 2 * M.b) /
      (M.k + M.b * M.singularLevel) ^ 3
    ∃ J : Matrix (Fin 3) (Fin 3) ℝ,
      HasFDerivAt M.field (Matrix.toLin' J).toContinuousLinearMap x ∧ 0 < T ^ 2 - 4 * P ∧
      (∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
        z = ↑((-T + √(T ^ 2 - 4 * P)) / 2) ∨ z = ↑((-T - √(T ^ 2 - 4 * P)) / 2) ∨
          z = (μ₃ : ℂ)) ∧
      (-T - √(T ^ 2 - 4 * P)) / 2 < 0 ∧ 0 < (-T + √(T ^ 2 - 4 * P)) / 2 ∧ μ₃ < 0 := by
  intro T P μ₃
  obtain ⟨-, -, -, -, h₅⟩ :=
    M.interior_equilibrium_spec hr hK hd hg hb hk hm hσ hSS hSR hRS hRR
  obtain ⟨-, -, -, J, hJ, hroots, hμ₃, -, -⟩ := h₅ x hx h₀ h₁ h₂
  have hP : P < 0 := mul_neg_of_pos_of_neg (by positivity) hD
  obtain ⟨hΔ, hsp, hneg, hpos⟩ := saddle_spectrum hP hroots
  exact ⟨J, hJ, hΔ, hsp, hneg, hpos, hμ₃⟩

/-- **Local exponential stability of the interior equilibrium of sensitive–resistant Darwinian
dynamics.** Let `r_max, K, d, g, b, σ > 0`, `k ≥ 1`, `m ≥ 0` and `α_SS, α_SR, α_RS, α_RR > 0`,
with `D = α_SS α_RR - α_SR α_RS > 0`. Every interior equilibrium `x` of `field`, an equilibrium
with `x_S > 0`, `x_R > 0` and `u_R ≥ 0`, is locally exponentially, so asymptotically, stable in
the maximum norm: there are `δ, C, α > 0` such that from every state `y₀` with `‖y₀ - x‖ < δ` a
solution of `ẏ = field y` exists for all `t ≥ 0`, and every such solution satisfies
`‖y(t) - x‖ ≤ C e^{-α t} ‖y₀ - x‖` for all `t ≥ 0`.

Derived here, not stated in the source: M. Satouri, J. Rezaei and K. Staňková, "Stability of the
Darwinian Dynamics: Effect of Intraspecific Competition and Human Intervention", Dynamic Games
and Applications 15(4) (2025), 1467–1493, Theorem 1, state that the interior equilibrium is
locally stable if `D > 0`, in their sense that all eigenvalues of its Jacobian have negative real
part (item 7 of `interior_equilibrium_spec`); the exponential bound and the existence of the
solutions come here from that Hurwitz Jacobian by Lyapunov's indirect method. -/
theorem interior_equilibrium_exponentially_stable (hr : 0 < M.rmax) (hK : 0 < M.K)
    (hd : 0 < M.d) (hg : 0 < M.g) (hb : 0 < M.b) (hk : 1 ≤ M.k) (hm : 0 ≤ M.m) (hσ : 0 < M.σ)
    (hSS : 0 < M.αSS) (hSR : 0 < M.αSR) (hRS : 0 < M.αRS) (hRR : 0 < M.αRR)
    (hD : 0 < M.αSS * M.αRR - M.αSR * M.αRS) (x : Fin 3 → ℝ) (hx : M.field x = 0)
    (h₀ : 0 < x 0) (h₁ : 0 < x 1) (h₂ : 0 ≤ x 2) :
    ∃ δ C α : ℝ, 0 < δ ∧ 0 < C ∧ 0 < α ∧ ∀ y₀ : Fin 3 → ℝ, ‖y₀ - x‖ < δ →
      (∃ y : ℝ → Fin 3 → ℝ, y 0 = y₀ ∧ ∀ t, 0 ≤ t → HasDerivAt y (M.field (y t)) t) ∧
      ∀ y : ℝ → Fin 3 → ℝ, y 0 = y₀ → (∀ t, 0 ≤ t → HasDerivAt y (M.field (y t)) t) →
        ∀ t, 0 ≤ t → ‖y t - x‖ ≤ C * exp (-(α * t)) * ‖y₀ - x‖ := by
  obtain ⟨-, -, -, -, hint⟩ :=
    M.interior_equilibrium_spec hr hK hd hg hb hk hm hσ hSS hSR hRS hRR
  obtain ⟨-, -, -, J, hJ, -, -, hH, -⟩ := hint x hx h₀ h₁ h₂
  have hy := k_add_b_mul_pos hb hk h₂
  have hC1 := (M.contDiffAt_fieldExplicit hy.ne').congr_of_eventuallyEq (M.field_eventuallyEq hy)
  obtain ⟨δ, C, α, hδ, hC, hα, hsol⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt
      hx hJ (hH hD) hC1
  refine ⟨δ, C, α, hδ, hC, hα, fun y₀ hy₀ ↦ ?_⟩
  obtain ⟨hex, hdecay⟩ := hsol y₀ hy₀
  exact ⟨hex, fun y hy0 hy ↦ hdecay y hy hy0⟩

end Model

end Domains.Biology.CancerGenomics.DarwinianResistance
