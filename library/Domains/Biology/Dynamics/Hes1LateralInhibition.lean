/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Algebra.Spectrum.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Domains.Biology.Dynamics.PlanarStability
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.IntermediateValue

/-!
# The Hes1 lateral-inhibition model: homogeneous state and two-cell instability

The reduced Hes1 model gives each cell a Hes1-type variable $x$ and a Delta-type signal $y$ and
lets it receive the mean signal $u$ of its neighbours: $\dot x = u\,f(x) - x$ and
$\dot y = v\,(g(x) - y)$, with $f(x) = 1/(a + x^k)$ and $g(x) = 1/(1 + b x^h)$ (`hes1F`,
`hes1G`, `cellField`). Two cells that each receive the other's signal form a system on
$\mathbb{R}^4$ (`twoCellField`). The reduced model comes from a five-variable model of the
concentrations of Dll1 ($D$), Notch ($N$), Hes1 mRNA ($M$), Hes1 protein ($P$) and Ngn2 ($n$)
(`fullCellField`).

## Main results

* `existsUnique_homogeneous_stationary`: for $a, b > 0$ exactly one $x_0 \ge 0$ satisfies
  $g(x_0) f(x_0) = x_0$, and $0 < x_0 < 1$. For $v > 0$ a homogeneous state $(x, y)$ of the
  reduced model is stationary iff $y = g(x)$ and $x$ solves this equation.
* `twoCell_unstable_iff`: for $a, b, v > 0$, at a homogeneous stationary state
  $(x_0, y_0, x_0, y_0)$ with $x_0 \ge 0$, the Jacobian matrix of the two-cell system has an
  eigenvalue with positive real part iff $f(x_0) g'(x_0) - f'(x_0) g(x_0) < -1$.
* `fullCellField_homogeneous_stationary`: for positive parameters the homogeneous five-variable
  model has exactly one nonnegative stationary state, and there the rescaled Hes1 mRNA level
  $x = M/M_0$ solves $g(x) f(x) = x$ for the values of $a$ and $b$ that the reduction assigns.

## Implementation notes

* The exponents $k$ and $h$ are natural numbers, $0$ included.
* Importing modules see the formulas of the five definitions through `hes1F_apply`, `hes1G_apply`,
  `cellField_apply`, `twoCellField_apply` and `fullCellField_apply`.
* The proof of `twoCell_unstable_iff` uses the in-phase and anti-phase blocks of the Jacobian and
  the planar trace–determinant criterion
  (`MathlibExt.Biology.Dynamics.PlanarStability.isLinearlyUnstable_iff`).
* The source's proof of its instability criterion linearizes the scalar two-cell system in which
  also $\dot y = 0$ (proof of Proposition 3.2, (3.3)–(3.5), p. 12) (not read; unverified); here the
  four-variable system is linearized.
* `fullCellField_homogeneous_stationary` relates the five-variable model to the scalar fixed-point
  equation through the scaling $x = M/M_0$ and the constants of the source's Appendix B
  (pp. 29–30) (not read; unverified).

## References

* [G. Menz and S. Engblom, *Modelling Population-Level Hes1 Dynamics: Insights from a
  Multi-Framework Approach*][menz2025hes1v2] (not read; unverified)
-/

public noncomputable section

open Set Filter

namespace Domains.Biology.Dynamics.Hes1LateralInhibition

/-! ### The reduced model -/

/-- **Response factor of the reduced Hes1 model.** For real $a$, a natural number $k$ and real
$x$, $f(x) = 1/(a + x^k)$, with $1/0$ read as $0$. In the reduced model a cell with Hes1-type
variable $x$ that receives the signal $u$ has $\dot x = u\,f(x) - x$.

Source: introduced here, for the function $f$ of [G. Menz and S. Engblom, *Modelling
Population-Level Hes1 Dynamics: Insights from a Multi-Framework Approach*
(§2.2, (2.3), p. 6) (not read; unverified)][menz2025hes1v2], which is defined there for $a > 0$
(§3.1, p. 12) (not read; unverified) and a Hill coefficient $k \in \mathbb{N}_+$
(§2.2, p. 5) (not read; unverified). -/
def hes1F (a : ℝ) (k : ℕ) (x : ℝ) : ℝ := 1 / (a + x ^ k)

-- The formula of `hes1F`, for modules that import this one.
theorem hes1F_apply (a : ℝ) (k : ℕ) (x : ℝ) : hes1F a k x = 1 / (a + x ^ k) := by
  unfold hes1F
  rfl

/-- **Repression factor of the reduced Hes1 model.** For real $b$, a natural number $h$ and
real $x$, $g(x) = 1/(1 + b x^h)$, with $1/0$ read as $0$. In the reduced model a cell with
Hes1-type variable $x$ and Delta-type signal $y$ has $\dot y = v\,(g(x) - y)$ for a rate $v$.

Source: introduced here, for the function $g$ of [G. Menz and S. Engblom, *Modelling
Population-Level Hes1 Dynamics: Insights from a Multi-Framework Approach*
(§2.2, (2.3), p. 6) (not read; unverified)][menz2025hes1v2], which is defined there for $b > 0$
(§3.1, p. 12) (not read; unverified) and a Hill coefficient $h \in \mathbb{N}_+$
(§2.2, p. 5) (not read; unverified). -/
def hes1G (b : ℝ) (h : ℕ) (x : ℝ) : ℝ := 1 / (1 + b * x ^ h)

-- The formula of `hes1G`, for modules that import this one.
theorem hes1G_apply (b : ℝ) (h : ℕ) (x : ℝ) : hes1G b h x = 1 / (1 + b * x ^ h) := by
  unfold hes1G
  rfl

/-- **Reduced Hes1 model of one cell.** For real $a, b, v$ and natural numbers $k, h$, a cell
with Hes1-type variable $x$ and Delta-type signal $y$ that receives the mean signal $u$ of its
neighbours has the velocity $(u\,f(x) - x,\ v\,(g(x) - y))$, that is, $\dot x = u\,f(x) - x$ and
$\dot y = v\,(g(x) - y)$, where $f(x) = 1/(a + x^k)$ and $g(x) = 1/(1 + b x^h)$, each with
$1/0$ read as $0$.

Source: introduced here, for the reduced system of type 1 of [G. Menz and S. Engblom, *Modelling
Population-Level Hes1 Dynamics: Insights from a Multi-Framework Approach*
(§2.2, (2.3), p. 6) (not read; unverified)][menz2025hes1v2], which is stated there for $a, b > 0$
(§3.1, p. 12) (not read; unverified), a positive rate $v$ (Table 2.2, p. 8) (not read; unverified)
and Hill coefficients $k, h \in \mathbb{N}_+$ (§2.2, p. 5) (not read; unverified). -/
def cellField (a b v : ℝ) (k h : ℕ) (u x y : ℝ) : ℝ × ℝ :=
  (u * hes1F a k x - x, v * (hes1G b h x - y))

-- The components of `cellField`, for modules that import this one.
theorem cellField_apply (a b v : ℝ) (k h : ℕ) (u x y : ℝ) :
    cellField a b v k h u x y = (u * hes1F a k x - x, v * (hes1G b h x - y)) := by
  unfold cellField
  rfl

/-- **Two coupled cells of the reduced Hes1 model.** For real $a, b, v$ and natural numbers
$k, h$, the vector field on states $s = (x_1, y_1, x_2, y_2) \in \mathbb{R}^4$ of two cells with
Hes1-type variables $x_1, x_2$ and Delta-type signals $y_1, y_2$, in which each cell's incoming
signal is the other cell's signal:
$\dot x_1 = y_2\,f(x_1) - x_1$, $\dot y_1 = v\,(g(x_1) - y_1)$, $\dot x_2 = y_1\,f(x_2) - x_2$
and $\dot y_2 = v\,(g(x_2) - y_2)$, where $f(x) = 1/(a + x^k)$ and $g(x) = 1/(1 + b x^h)$, each
with $1/0$ read as $0$. This is the arrangement of two cells on a ring, where both neighbours of
a cell are the other cell.

Source: introduced here, for the reduced system of [G. Menz and S. Engblom, *Modelling
Population-Level Hes1 Dynamics: Insights from a Multi-Framework Approach*
(§2.2, (2.3), p. 6) (not read; unverified)][menz2025hes1v2] on a ring of two cells, the setting of
Proposition 3.2 (§3.1, p. 12) (not read; unverified), which is stated there for $a, b > 0$
(§3.1, p. 12) (not read; unverified), a positive rate $v$ (Table 2.2, p. 8) (not read; unverified)
and Hill coefficients $k, h \in \mathbb{N}_+$ (§2.2, p. 5) (not read; unverified). -/
def twoCellField (a b v : ℝ) (k h : ℕ) (s : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(cellField a b v k h (s 3) (s 0) (s 1)).1, (cellField a b v k h (s 3) (s 0) (s 1)).2,
    (cellField a b v k h (s 1) (s 2) (s 3)).1, (cellField a b v k h (s 1) (s 2) (s 3)).2]

-- The components of `twoCellField`, for modules that import this one.
theorem twoCellField_apply (a b v : ℝ) (k h : ℕ) (s : Fin 4 → ℝ) :
    twoCellField a b v k h s = ![s 3 * hes1F a k (s 0) - s 0, v * (hes1G b h (s 0) - s 1),
      s 1 * hes1F a k (s 2) - s 2, v * (hes1G b h (s 2) - s 3)] := by
  unfold twoCellField cellField
  rfl

/-! ### Elementary properties of `f` and `g` -/

section Elementary

variable {a b : ℝ} {k h : ℕ} {x : ℝ}

private theorem hes1F_pos (ha : 0 < a) (hx : 0 ≤ x) : 0 < hes1F a k x :=
  one_div_pos.2 (add_pos_of_pos_of_nonneg ha (pow_nonneg hx k))

private theorem hes1G_pos (hb : 0 < b) (hx : 0 ≤ x) : 0 < hes1G b h x :=
  one_div_pos.2 (add_pos_of_pos_of_nonneg one_pos (mul_nonneg hb.le (pow_nonneg hx h)))

theorem hasDerivAt_hes1F (ha : 0 < a) (hx : 0 ≤ x) :
    HasDerivAt (hes1F a k) (-(k * x ^ (k - 1)) / (a + x ^ k) ^ 2) x := by
  have hne : a + x ^ k ≠ 0 := by positivity
  have hfun : hes1F a k = (fun x => a + x ^ k)⁻¹ := by
    funext y
    simp [hes1F, one_div]
  rw [hfun]
  exact ((hasDerivAt_pow k x).const_add a).inv hne

theorem hasDerivAt_hes1G (hb : 0 < b) (hx : 0 ≤ x) :
    HasDerivAt (hes1G b h) (-(b * (h * x ^ (h - 1))) / (1 + b * x ^ h) ^ 2) x := by
  have hne : 1 + b * x ^ h ≠ 0 := by positivity
  have hfun : hes1G b h = (fun x => 1 + b * x ^ h)⁻¹ := by
    funext y
    simp [hes1G, one_div]
  rw [hfun]
  exact (((hasDerivAt_pow h x).const_mul b).const_add 1).inv hne

theorem deriv_hes1F_nonpos (ha : 0 < a) (hx : 0 ≤ x) : deriv (hes1F a k) x ≤ 0 := by
  rw [(hasDerivAt_hes1F ha hx).deriv, neg_div]
  exact neg_nonpos.2 (by positivity)

theorem deriv_hes1G_nonpos (hb : 0 < b) (hx : 0 ≤ x) : deriv (hes1G b h) x ≤ 0 := by
  rw [(hasDerivAt_hes1G hb hx).deriv, neg_div]
  exact neg_nonpos.2 (by positivity)

private theorem hes1F_antitoneOn (ha : 0 < a) : AntitoneOn (hes1F a k) (Ici 0) := by
  intro x hx y hy hxy
  unfold hes1F
  have hx' : (0 : ℝ) ≤ x := hx
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

private theorem hes1G_antitoneOn (hb : 0 < b) : AntitoneOn (hes1G b h) (Ici 0) := by
  intro x hx y hy hxy
  unfold hes1G
  have hx' : (0 : ℝ) ≤ x := hx
  exact one_div_le_one_div_of_le (by positivity) (by gcongr)

private theorem continuousOn_hes1G_mul_hes1F (ha : 0 < a) (hb : 0 < b) :
    ContinuousOn (fun x => hes1G b h x * hes1F a k x) (Ici 0) := by
  refine ContinuousOn.mul ?_ ?_
  · refine continuousOn_const.div (by fun_prop) fun x hx => ?_
    have hx' : (0 : ℝ) ≤ x := hx
    positivity
  · refine continuousOn_const.div (by fun_prop) fun x hx => ?_
    have hx' : (0 : ℝ) ≤ x := hx
    positivity

end Elementary

/-! ### The scalar fixed-point equation -/

/-- **Unique solution of the scalar fixed-point equation of the Hes1 model.** Let $a, b > 0$, let
$k, h$ be natural numbers, and let $f(x) = 1/(a + x^k)$ and $g(x) = 1/(1 + b x^h)$. In the reduced
Hes1 model a cell with Hes1-type variable $x$ and Delta-type signal $y$ that receives the mean
signal $u$ of its neighbours evolves by $\dot x = u\,f(x) - x$ and $\dot y = v\,(g(x) - y)$ for a
rate $v$. In a homogeneous state all cells are at the same $(x, y)$ and each receives $u = y$; for
$v > 0$ such a state is stationary iff $y = g(x)$ and $g(x) f(x) = x$. The scalar fixed-point
equation $g(x) f(x) = x$ has exactly one solution $x_0 \ge 0$, and $0 < x_0 < 1$.

Source: [G. Menz and S. Engblom, *Modelling Population-Level Hes1 Dynamics: Insights from a
Multi-Framework Approach* (§3.1, (3.1) and the first claim of Proposition 3.1,
p. 12) (not read; unverified)][menz2025hes1v2], which states it there for Hill coefficients
$k, h \in \mathbb{N}_+$ (§2.2, p. 5) (not read; unverified). -/
theorem existsUnique_homogeneous_stationary {a b : ℝ} {k h : ℕ} (ha : 0 < a) (hb : 0 < b) :
    ∃ x₀ ∈ Ioo (0 : ℝ) 1, hes1G b h x₀ * hes1F a k x₀ = x₀ ∧
      ∀ x, 0 ≤ x → hes1G b h x * hes1F a k x = x → x = x₀ := by
  set φ : ℝ → ℝ := fun x => hes1G b h x * hes1F a k x
  have hanti : AntitoneOn φ (Ici 0) := by
    intro x hx y hy hxy
    exact mul_le_mul (hes1G_antitoneOn hb hx hy hxy) (hes1F_antitoneOn ha hx hy hxy)
      (hes1F_pos ha hy).le (hes1G_pos hb hx).le
  -- `x - φ x` changes sign on `[0, 1]`.
  have hcont : ContinuousOn (fun x => x - φ x) (Icc 0 1) :=
    (continuousOn_id.sub (continuousOn_hes1G_mul_hes1F ha hb)).mono Icc_subset_Ici_self
  have h0 : 0 - φ 0 < 0 := by
    have := mul_pos (hes1G_pos (h := h) hb le_rfl) (hes1F_pos (k := k) ha le_rfl)
    simp only [φ]
    linarith
  have h1 : 0 < 1 - φ 1 := by
    simp only [φ, hes1G, hes1F, one_pow, mul_one]
    rw [div_mul_div_comm, one_mul, sub_pos, div_lt_one (by positivity)]
    nlinarith
  obtain ⟨x₀, hx₀, hx₀φ⟩ := intermediate_value_Ioo zero_le_one hcont ⟨h0, h1⟩
  have hfix : φ x₀ = x₀ := by linarith [hx₀φ]
  refine ⟨x₀, hx₀, hfix, fun x hx hxφ => ?_⟩
  rcases lt_trichotomy x x₀ with hlt | heq | hgt
  · have := hanti hx (le_of_lt hx₀.1 : (0 : ℝ) ≤ x₀) hlt.le
    simp only [φ] at this hfix
    linarith
  · exact heq
  · have := hanti (le_of_lt hx₀.1 : (0 : ℝ) ≤ x₀) hx hgt.le
    simp only [φ] at this hfix
    linarith

/-! ### The two-cell linearization -/

-- The homogeneous stationary states of the two-cell system: for `v ≠ 0`, the state
-- `(x, y, x, y)` is a zero of the two-cell field iff `y = g x` and `y * f x = x`.
theorem twoCellField_eq_zero_iff {a b v : ℝ} {k h : ℕ} (hv : v ≠ 0) {x y : ℝ} :
    twoCellField a b v k h ![x, y, x, y] = 0 ↔ y = hes1G b h x ∧ y * hes1F a k x = x := by
  constructor
  · intro H
    have h0 := congrFun H 0
    have h1 := congrFun H 1
    simp only [twoCellField, cellField, Matrix.cons_val, Pi.zero_apply] at h0 h1
    refine ⟨?_, by linarith⟩
    rcases mul_eq_zero.1 h1 with h1 | h1
    · exact absurd h1 hv
    · linarith
  · rintro ⟨hy, hfix⟩
    funext i
    fin_cases i <;> simp [twoCellField, cellField, hfix, ← hy]

-- The Jacobian matrix of the two-cell field at a state `s`.
private def jac (a b v : ℝ) (k h : ℕ) (s : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![s 3 * deriv (hes1F a k) (s 0) - 1, 0, 0, hes1F a k (s 0);
    v * deriv (hes1G b h) (s 0), -v, 0, 0;
    0, hes1F a k (s 2), s 1 * deriv (hes1F a k) (s 2) - 1, 0;
    0, 0, v * deriv (hes1G b h) (s 2), -v]

private theorem hasFDerivAt_twoCellField {a b v : ℝ} {k h : ℕ} (ha : 0 < a) (hb : 0 < b)
    {s : Fin 4 → ℝ} (h0 : 0 ≤ s 0) (h2 : 0 ≤ s 2) :
    HasFDerivAt (twoCellField a b v k h)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jac a b v k h s))) s := by
  have hπ : ∀ i : Fin 4, HasFDerivAt (fun y : Fin 4 → ℝ => y i)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) i) s :=
    fun i => hasFDerivAt_apply i s
  have hF0 := (hasDerivAt_hes1F (k := k) ha h0).comp_hasFDerivAt s (hπ 0)
  have hF2 := (hasDerivAt_hes1F (k := k) ha h2).comp_hasFDerivAt s (hπ 2)
  have hG0 := (hasDerivAt_hes1G (h := h) hb h0).comp_hasFDerivAt s (hπ 0)
  have hG2 := (hasDerivAt_hes1G (h := h) hb h2).comp_hasFDerivAt s (hπ 2)
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine ((((hπ 3).fun_mul hF0).fun_sub (hπ 0)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [twoCellField, cellField]
    · ext w
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four,
        (hasDerivAt_hes1F (k := k) ha h0).deriv]
      ring
  · refine (((hG0.fun_sub (hπ 1)).const_mul v).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [twoCellField, cellField]
    · ext w
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four,
        (hasDerivAt_hes1G (h := h) hb h0).deriv]
      ring
  · refine ((((hπ 1).fun_mul hF2).fun_sub (hπ 2)).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [twoCellField, cellField]
    · ext w
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four,
        (hasDerivAt_hes1F (k := k) ha h2).deriv]
      ring
  · refine (((hG2.fun_sub (hπ 3)).const_mul v).congr_of_eventuallyEq
      (Eventually.of_forall fun y => ?_)).congr_fderiv ?_
    · simp [twoCellField, cellField]
    · ext w
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four,
        (hasDerivAt_hes1G (h := h) hb h2).deriv]
      ring

-- The characteristic determinant of a matrix of the shape of `jac` at a homogeneous state.
private theorem det_charMatrix (μ c F G v : ℂ) :
    (!![μ - c, 0, 0, -F; -(v * G), μ + v, 0, 0; 0, -F, μ - c, 0; 0, 0, -(v * G), μ + v] :
      Matrix (Fin 4) (Fin 4) ℂ).det =
      ((μ - c) * (μ + v) - F * (v * G)) * ((μ - c) * (μ + v) + F * (v * G)) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_succ, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

open MathlibExt.Biology.Dynamics.PlanarStability in
/-- **Linear instability criterion for two coupled Hes1 cells.** Let $a, b, v > 0$, let $k, h$
be natural numbers, and let $f(x) = 1/(a + x^k)$ and $g(x) = 1/(1 + b x^h)$, with derivatives
$f'$ and $g'$. Two cells, each with a Hes1-type variable $x_i$ and a Delta-type signal $y_i$ and
each receiving the other cell's signal, evolve by $\dot x_1 = y_2 f(x_1) - x_1$,
$\dot y_1 = v (g(x_1) - y_1)$, $\dot x_2 = y_1 f(x_2) - x_2$ and $\dot y_2 = v (g(x_2) - y_2)$.
Let $(x_0, y_0, x_0, y_0)$ with $x_0 \ge 0$ be a homogeneous stationary state: both cells are in
the same state, and the vector field vanishes there. Call the state linearly unstable when the
Jacobian matrix $J$ of the vector field at the state has a complex eigenvalue with positive real
part. Then the state is linearly unstable iff $f(x_0)\,g'(x_0) - f'(x_0)\,g(x_0) < -1$. In
particular it is not linearly unstable when equality holds.

Source: [G. Menz and S. Engblom, *Modelling Population-Level Hes1 Dynamics: Insights from a
Multi-Framework Approach* (§3.1, Proposition 3.2 and (3.2),
p. 12) (not read; unverified)][menz2025hes1v2], which states it there for $a, b > 0$
(§3.1, p. 12) (not read; unverified) and Hill coefficients $k, h \in \mathbb{N}_+$
(§2.2, p. 5) (not read; unverified), reading instability from the linearization about the
homogeneous state (proof of Proposition 3.2, (3.4) and (3.5), p. 12) (not read; unverified). -/
theorem twoCell_unstable_iff {a b v : ℝ} {k h : ℕ} (ha : 0 < a) (hb : 0 < b) (hv : 0 < v)
    {x₀ y₀ : ℝ} (hx₀ : 0 ≤ x₀) (hstat : twoCellField a b v k h ![x₀, y₀, x₀, y₀] = 0) :
    (∃ μ ∈ spectrum ℂ ((LinearMap.toMatrix' (fderiv ℝ (twoCellField a b v k h)
        ![x₀, y₀, x₀, y₀] : (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ)).map (algebraMap ℝ ℂ)), 0 < μ.re) ↔
      hes1F a k x₀ * deriv (hes1G b h) x₀ - deriv (hes1F a k) x₀ * hes1G b h x₀ < -1 := by
  obtain ⟨hy, hfix⟩ := (twoCellField_eq_zero_iff hv.ne').1 hstat
  set F := hes1F a k x₀
  set F' := deriv (hes1F a k) x₀
  set G' := deriv (hes1G b h) x₀
  have hFpos : 0 < F := hes1F_pos ha hx₀
  have hF'nonpos : F' ≤ 0 := deriv_hes1F_nonpos ha hx₀
  have hG'nonpos : G' ≤ 0 := deriv_hes1G_nonpos hb hx₀
  have hy₀ : 0 < y₀ := hy ▸ hes1G_pos hb hx₀
  -- The Jacobian matrix.
  have hJ : LinearMap.toMatrix' (fderiv ℝ (twoCellField a b v k h) ![x₀, y₀, x₀, y₀] :
      (Fin 4 → ℝ) →ₗ[ℝ] Fin 4 → ℝ) = jac a b v k h ![x₀, y₀, x₀, y₀] := by
    rw [(hasFDerivAt_twoCellField ha hb (by simpa using hx₀) (by simpa using hx₀)).fderiv,
      LinearMap.coe_toContinuousLinearMap, LinearMap.toMatrix'_toLin']
  rw [hJ]
  -- Trace and determinants of the in-phase and anti-phase blocks.
  set τ := (y₀ * F' - 1) - v
  set Δin := v * (1 - y₀ * F' - F * G')
  set Δanti := v * (1 - y₀ * F' + F * G')
  have hspec : ∀ μ : ℂ, μ ∈ spectrum ℂ ((jac a b v k h ![x₀, y₀, x₀, y₀]).map (algebraMap ℝ ℂ)) ↔
      IsCharRoot τ Δin μ ∨ IsCharRoot τ Δanti μ := by
    intro μ
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not]
    have hM : algebraMap ℂ (Matrix (Fin 4) (Fin 4) ℂ) μ -
        (jac a b v k h ![x₀, y₀, x₀, y₀]).map (algebraMap ℝ ℂ) =
        !![μ - ((y₀ * F' - 1 : ℝ) : ℂ), 0, 0, -(F : ℂ); -((v : ℂ) * G'), μ + v, 0, 0;
          0, -(F : ℂ), μ - ((y₀ * F' - 1 : ℝ) : ℂ), 0; 0, 0, -((v : ℂ) * G'), μ + v] := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [jac, Algebra.algebraMap_eq_smul_one, F, F', G', sub_eq_add_neg, add_comm]
    rw [hM, det_charMatrix, mul_eq_zero, IsCharRoot, IsCharRoot]
    constructor
    · rintro (h | h)
      · left
        rw [← h]
        push_cast [τ, Δin]
        ring
      · right
        rw [← h]
        push_cast [τ, Δanti]
        ring
    · rintro (h | h)
      · left
        rw [← h]
        push_cast [τ, Δin]
        ring
      · right
        rw [← h]
        push_cast [τ, Δanti]
        ring
  have hτneg : τ < 0 := by
    have : y₀ * F' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy₀.le hF'nonpos
    simp only [τ]
    linarith
  have hΔinpos : 0 < Δin := by
    have h1 : y₀ * F' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy₀.le hF'nonpos
    have h2 : F * G' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hFpos.le hG'nonpos
    simp only [Δin]
    exact mul_pos hv (by linarith)
  calc (∃ μ ∈ spectrum ℂ ((jac a b v k h ![x₀, y₀, x₀, y₀]).map (algebraMap ℝ ℂ)), 0 < μ.re)
      ↔ IsLinearlyUnstable τ Δin ∨ IsLinearlyUnstable τ Δanti := by
        simp only [hspec, IsLinearlyUnstable]
        constructor
        · rintro ⟨μ, hμ | hμ, hre⟩
          · exact Or.inl ⟨μ, hμ, hre⟩
          · exact Or.inr ⟨μ, hμ, hre⟩
        · rintro (⟨μ, hμ, hre⟩ | ⟨μ, hμ, hre⟩)
          · exact ⟨μ, Or.inl hμ, hre⟩
          · exact ⟨μ, Or.inr hμ, hre⟩
    _ ↔ Δanti < 0 := by
        rw [isLinearlyUnstable_iff, isLinearlyUnstable_iff]
        constructor
        · rintro ((h | h) | (h | h))
          · linarith
          · linarith
          · linarith
          · exact h
        · intro h
          exact Or.inr (Or.inr h)
    _ ↔ F * G' - F' * hes1G b h x₀ < -1 := by
        rw [← hy]
        simp only [Δanti]
        constructor
        · intro h
          have := (mul_neg_iff.1 h).resolve_right (fun h' => absurd h'.1 (not_lt.2 hv.le))
          linarith [this.2]
        · intro h
          exact mul_neg_of_pos_of_neg hv (by linarith)

/-! ### The five-variable model -/

/-- **Five-variable Hes1 model of one cell.** Index by $0, \dots, 4$ the concentrations of Dll1
($D$), Notch ($N$), Hes1 mRNA ($M$), Hes1 protein ($P$) and Ngn2 ($n$). For real production rates
$\alpha = (\alpha_D, \alpha_N, \alpha_M, \alpha_P, \alpha_n)$, degradation rates
$\mu = (\mu_D, \mu_N, \mu_M, \mu_P, \mu_n)$, constants $K_M, K_n$ and natural numbers $k, h$, a
cell with concentrations $s = (D, N, M, P, n)$ that receives the mean Dll1 signal $u$ of its
neighbours has the velocity with components $\alpha_D n - \mu_D D$, $\alpha_N u - \mu_N N$,
$\alpha_M N/(1 + (P/K_M)^k) - \mu_M M$, $\alpha_P M - \mu_P P$ and
$\alpha_n/(1 + (P/K_n)^h) - \mu_n n$, with division by zero read as $0$.

Source: introduced here, for the five-variable model of [G. Menz and S. Engblom, *Modelling
Population-Level Hes1 Dynamics: Insights from a Multi-Framework Approach*
(§2.2, (2.2), p. 5) (not read; unverified)][menz2025hes1v2], which is stated there for positive
rates and constants (Table 2.1, p. 6) (not read; unverified) and Hill coefficients
$k, h \in \mathbb{N}_+$ (§2.2, p. 5) (not read; unverified). -/
def fullCellField (α μ : Fin 5 → ℝ) (KM Kn : ℝ) (k h : ℕ) (u : ℝ) (s : Fin 5 → ℝ) :
    Fin 5 → ℝ :=
  ![α 0 * s 4 - μ 0 * s 0, α 1 * u - μ 1 * s 1, α 2 * s 1 / (1 + (s 3 / KM) ^ k) - μ 2 * s 2,
    α 3 * s 2 - μ 3 * s 3, α 4 / (1 + (s 3 / Kn) ^ h) - μ 4 * s 4]

-- The components of `fullCellField`, for modules that import this one.
theorem fullCellField_apply (α μ : Fin 5 → ℝ) (KM Kn : ℝ) (k h : ℕ) (u : ℝ) (s : Fin 5 → ℝ) :
    fullCellField α μ KM Kn k h u s =
      ![α 0 * s 4 - μ 0 * s 0, α 1 * u - μ 1 * s 1, α 2 * s 1 / (1 + (s 3 / KM) ^ k) - μ 2 * s 2,
        α 3 * s 2 - μ 3 * s 3, α 4 / (1 + (s 3 / Kn) ^ h) - μ 4 * s 4] := by
  unfold fullCellField
  rfl

section Full

variable {α μ : Fin 5 → ℝ} {KM Kn M₀ : ℝ} {k h : ℕ}

-- A stationary state of the homogeneous five-variable model, written through `x = M / M₀`.
private theorem full_stationary_iff (hα : ∀ i, 0 < α i) (hμ : ∀ i, 0 < μ i) (hKM : 0 < KM)
    (hKn : 0 < Kn) (hM₀ : 0 < M₀)
    (hscale : M₀ ^ (k + 1) =
      α 1 * α 2 / μ 1 * (α 0 * α 4 / μ 4 / μ 0) / (μ 2 * (α 3 / (μ 3 * KM)) ^ k))
    {x : ℝ} (hx : 0 ≤ x) (s : Fin 5 → ℝ) (hs2 : s 2 = M₀ * x) :
    fullCellField α μ KM Kn k h (s 0) s = 0 ↔
      hes1G ((α 3 / (μ 3 * Kn)) ^ h * M₀ ^ h) h x *
          hes1F (1 / ((α 3 / (μ 3 * KM)) ^ k * M₀ ^ k)) k x = x ∧
        s 3 = α 3 * (M₀ * x) / μ 3 ∧
        s 4 = α 4 / (μ 4 * (1 + (α 3 / (μ 3 * Kn)) ^ h * M₀ ^ h * x ^ h)) ∧
        s 0 = α 0 * s 4 / μ 0 ∧ s 1 = α 1 * s 0 / μ 1 := by
  have h0 := hα 0
  have h1 := hα 1
  have h2 := hα 2
  have h3 := hα 3
  have h4 := hα 4
  have m0 := hμ 0
  have m1 := hμ 1
  have m2 := hμ 2
  have m3 := hμ 3
  have m4 := hμ 4
  set c₂ := (α 3 / (μ 3 * KM)) ^ k with hc₂
  set c₄ := (α 3 / (μ 3 * Kn)) ^ h with hc₄
  have hc₂pos : 0 < c₂ := by positivity
  have hc₄pos : 0 < c₄ := by positivity
  set Q₁ := 1 + c₂ * M₀ ^ k * x ^ k with hQ₁
  set Q₂ := 1 + c₄ * M₀ ^ h * x ^ h with hQ₂
  have hQ₁pos : 0 < Q₁ := by positivity
  have hQ₂pos : 0 < Q₂ := by positivity
  set C := α 1 * α 2 / μ 1 * (α 0 * α 4 / μ 4 / μ 0) with hC
  -- The Hill terms at `P = α_P M₀ x / μ_P`.
  have hPM : (α 3 * (M₀ * x) / μ 3 / KM) ^ k = c₂ * M₀ ^ k * x ^ k := by
    rw [hc₂, ← mul_pow, ← mul_pow]
    congr 1
    field_simp
  have hPn : (α 3 * (M₀ * x) / μ 3 / Kn) ^ h = c₄ * M₀ ^ h * x ^ h := by
    rw [hc₄, ← mul_pow, ← mul_pow]
    congr 1
    field_simp
  -- The scaling, with denominators cleared.
  have hscale' : μ 2 * M₀ * (c₂ * M₀ ^ k) = C := by
    have h' : M₀ ^ k * M₀ = C / (μ 2 * c₂) := (pow_succ M₀ k).symm.trans hscale
    rw [eq_div_iff (by positivity)] at h'
    linear_combination h'
  -- The reduced fixed-point equation, with denominators cleared.
  have hfix : hes1G (c₄ * M₀ ^ h) h x * hes1F (1 / (c₂ * M₀ ^ k)) k x = x ↔
      c₂ * M₀ ^ k = x * (Q₂ * Q₁) := by
    have hf : hes1F (1 / (c₂ * M₀ ^ k)) k x = c₂ * M₀ ^ k / Q₁ := by
      rw [hes1F, hQ₁]
      field_simp
    have hg : hes1G (c₄ * M₀ ^ h) h x = 1 / Q₂ := by
      rw [hes1G, hQ₂]
    rw [hf, hg, div_mul_div_comm, one_mul, div_eq_iff (by positivity)]
  rw [hfix]
  constructor
  · intro H
    have e0 := congrFun H 0
    have e1 := congrFun H 1
    have e2 := congrFun H 2
    have e3 := congrFun H 3
    have e4 := congrFun H 4
    simp only [fullCellField, Matrix.cons_val, Pi.zero_apply] at e0 e1 e2 e3 e4
    have hs3 : s 3 = α 3 * (M₀ * x) / μ 3 := by
      rw [eq_div_iff m3.ne', ← hs2]
      linear_combination -e3
    rw [hs3, hPn, sub_eq_zero, div_eq_iff hQ₂pos.ne'] at e4
    rw [hs3, hPM, sub_eq_zero, div_eq_iff hQ₁pos.ne'] at e2
    have hs4 : s 4 = α 4 / (μ 4 * Q₂) := by
      rw [eq_div_iff (by positivity)]
      linear_combination -e4
    have hs0 : s 0 = α 0 * s 4 / μ 0 := by
      rw [eq_div_iff m0.ne']
      linear_combination -e0
    have hs1 : s 1 = α 1 * s 0 / μ 1 := by
      rw [eq_div_iff m1.ne']
      linear_combination -e1
    refine ⟨?_, hs3, hs4, hs0, hs1⟩
    -- Eliminate `s 0`, `s 1` and `s 4` from the `M` equation.
    have hC' : α 2 * s 1 * Q₂ = C := by
      rw [hs1, hs0, hs4, hC]
      field_simp
    apply mul_left_cancel₀ (show μ 2 * M₀ ≠ 0 by positivity)
    rw [hscale']
    rw [hs2] at e2
    linear_combination -hC' + Q₂ * e2
  · rintro ⟨H, hs3, hs4, hs0, hs1⟩
    have hC' : α 2 * s 1 * Q₂ = C := by
      rw [hs1, hs0, hs4, hC]
      field_simp
    funext i
    fin_cases i
    · change α 0 * s 4 - μ 0 * s 0 = 0
      rw [hs0]
      field_simp
      ring
    · change α 1 * s 0 - μ 1 * s 1 = 0
      rw [hs1]
      field_simp
      ring
    · change α 2 * s 1 / (1 + (s 3 / KM) ^ k) - μ 2 * s 2 = 0
      rw [hs3, hPM, sub_eq_zero, div_eq_iff hQ₁pos.ne', hs2]
      apply mul_left_cancel₀ hQ₂pos.ne'
      have hH : μ 2 * M₀ * (c₂ * M₀ ^ k) = μ 2 * M₀ * (x * (Q₂ * Q₁)) := by rw [H]
      rw [hscale'] at hH
      linear_combination hC' + hH
    · change α 3 * s 2 - μ 3 * s 3 = 0
      rw [hs3, hs2]
      field_simp
      ring
    · change α 4 / (1 + (s 3 / Kn) ^ h) - μ 4 * s 4 = 0
      rw [hs3, hPn, hs4]
      field_simp
      ring

end Full

/-- **Homogeneous stationary state of the five-variable Hes1 model.** Index by $0, \dots, 4$ the
concentrations of Dll1 ($D$), Notch ($N$), Hes1 mRNA ($M$), Hes1 protein ($P$) and Ngn2 ($n$),
let the production rates $\alpha = (\alpha_D, \alpha_N, \alpha_M, \alpha_P, \alpha_n)$, the
degradation rates $\mu = (\mu_D, \mu_N, \mu_M, \mu_P, \mu_n)$ and the constants $K_M, K_n$ be
positive, and let $k, h$ be natural numbers. In the homogeneous version of the five-variable
model all cells are in the same state and the Dll1 signal a cell receives is its own $D$:
$\dot D = \alpha_D n - \mu_D D$, $\dot N = \alpha_N D - \mu_N N$,
$\dot M = \alpha_M N/(1 + (P/K_M)^k) - \mu_M M$, $\dot P = \alpha_P M - \mu_P P$ and
$\dot n = \alpha_n/(1 + (P/K_n)^h) - \mu_n n$. Put $c_1 = \alpha_N \alpha_M/\mu_N$,
$c_2 = (\alpha_P/(\mu_P K_M))^k$, $c_3 = \alpha_D \alpha_n/\mu_n$,
$c_4 = (\alpha_P/(\mu_P K_n))^h$ and $D_0 = c_3/\mu_D$, let $M_0 > 0$ satisfy
$M_0^{k+1} = c_1 D_0/(\mu_M c_2)$, and put $a = 1/(c_2 M_0^k)$ and $b = c_4 M_0^h$. Then the
homogeneous five-variable model has exactly one stationary state $(D, N, M, P, n)$ with
nonnegative entries, and $x = M/M_0$ satisfies $g(x) f(x) = x$ there, where
$f(x) = 1/(a + x^k)$ and $g(x) = 1/(1 + b x^h)$.

Source: [G. Menz and S. Engblom, *Modelling Population-Level Hes1 Dynamics: Insights from a
Multi-Framework Approach* (§3.1, second claim of Proposition 3.1,
p. 12) (not read; unverified)][menz2025hes1v2], which states it there for Hill coefficients
$k, h \in \mathbb{N}_+$ (§2.2, p. 5) (not read; unverified); the scaling $x = M/M_0$ and the
constants $c_1, \dots, c_4$, $D_0$, $M_0$, $a$ and $b$ are those of the reduction in its Appendix B
(pp. 29–30) (not read; unverified). -/
theorem fullCellField_homogeneous_stationary {α μ : Fin 5 → ℝ} {KM Kn M₀ : ℝ} {k h : ℕ}
    (hα : ∀ i, 0 < α i) (hμ : ∀ i, 0 < μ i) (hKM : 0 < KM) (hKn : 0 < Kn) (hM₀ : 0 < M₀)
    (hscale : M₀ ^ (k + 1) =
      α 1 * α 2 / μ 1 * (α 0 * α 4 / μ 4 / μ 0) / (μ 2 * (α 3 / (μ 3 * KM)) ^ k)) :
    ∃ s : Fin 5 → ℝ, ((∀ i, 0 ≤ s i) ∧ fullCellField α μ KM Kn k h (s 0) s = 0) ∧
      hes1G ((α 3 / (μ 3 * Kn)) ^ h * M₀ ^ h) h (s 2 / M₀) *
          hes1F (1 / ((α 3 / (μ 3 * KM)) ^ k * M₀ ^ k)) k (s 2 / M₀) = s 2 / M₀ ∧
      ∀ t : Fin 5 → ℝ, (∀ i, 0 ≤ t i) → fullCellField α μ KM Kn k h (t 0) t = 0 → t = s := by
  have h0 := hα 0
  have h1 := hα 1
  have h3 := hα 3
  have h4 := hα 4
  have m0 := hμ 0
  have m1 := hμ 1
  have m3 := hμ 3
  have m4 := hμ 4
  have hM₀ne : M₀ ≠ 0 := hM₀.ne'
  have hApos : 0 < 1 / ((α 3 / (μ 3 * KM)) ^ k * M₀ ^ k) := by positivity
  have hBpos : 0 < (α 3 / (μ 3 * Kn)) ^ h * M₀ ^ h := by positivity
  obtain ⟨x₀, hx₀, hfix₀, huniq⟩ :=
    existsUnique_homogeneous_stationary (k := k) (h := h) hApos hBpos
  have hx₀' : 0 ≤ x₀ := hx₀.1.le
  have hQpos : 0 < μ 4 * (1 + (α 3 / (μ 3 * Kn)) ^ h * M₀ ^ h * x₀ ^ h) := by positivity
  -- The stationary state built from `x₀`.
  let s4 : ℝ := α 4 / (μ 4 * (1 + (α 3 / (μ 3 * Kn)) ^ h * M₀ ^ h * x₀ ^ h))
  let s0 : ℝ := α 0 * s4 / μ 0
  let s : Fin 5 → ℝ := ![s0, α 1 * s0 / μ 1, M₀ * x₀, α 3 * (M₀ * x₀) / μ 3, s4]
  have hs4 : 0 < s4 := div_pos h4 hQpos
  have hs0 : 0 < s0 := div_pos (mul_pos h0 hs4) m0
  have hstat : fullCellField α μ KM Kn k h (s 0) s = 0 :=
    (full_stationary_iff hα hμ hKM hKn hM₀ hscale hx₀' s rfl).2 ⟨hfix₀, rfl, rfl, rfl, rfl⟩
  have hx₀eq : s 2 / M₀ = x₀ := by
    change M₀ * x₀ / M₀ = x₀
    field_simp
  refine ⟨s, ⟨fun i => ?_, hstat⟩, by rw [hx₀eq]; exact hfix₀, fun t ht htstat => ?_⟩
  · fin_cases i
    · exact hs0.le
    · exact (div_pos (mul_pos h1 hs0) m1).le
    · exact (mul_pos hM₀ hx₀.1).le
    · exact (div_pos (mul_pos h3 (mul_pos hM₀ hx₀.1)) m3).le
    · exact hs4.le
  · -- Any nonnegative stationary state has `M / M₀ = x₀`, hence equals `s`.
    have hxt : 0 ≤ t 2 / M₀ := div_nonneg (ht 2) hM₀.le
    obtain ⟨Ht, ht3, ht4, ht0, ht1⟩ :=
      (full_stationary_iff hα hμ hKM hKn hM₀ hscale hxt t (by field_simp)).1 htstat
    have hxt₀ : t 2 / M₀ = x₀ := huniq _ hxt Ht
    have ht2 : t 2 = M₀ * x₀ := by
      rw [← hxt₀]
      field_simp
    rw [hxt₀] at ht3 ht4
    funext i
    fin_cases i
    · change t 0 = s0
      rw [ht0, ht4]
    · change t 1 = α 1 * s0 / μ 1
      rw [ht1, ht0, ht4]
    · exact ht2
    · exact ht3
    · exact ht4

end Domains.Biology.Dynamics.Hes1LateralInhibition
