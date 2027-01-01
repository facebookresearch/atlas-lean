/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.FDeriv.Pi
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Algebra.Module.FiniteDimension
import MathlibExt.Algebra.Polynomial.RouthHurwitzCubic

/-!
# The protumour-free equilibrium of the reduced tumour–immune ODE

`Domains.Biology.CancerGenomics.ReducedTumourImmune.Params.field` is the vector field of the
space-homogeneous reduction of a size-structured tumour–immune model, in the coordinates tumour
cell number, tumour mass, effector cells, protumour cells and cytokines, and
`ProtumourFreeParams.protumourFree` is its protumour-free point. For positive parameters,
`protumourFree_stability` states that the healthy state is linearly unstable, that the
protumour-free point is an equilibrium exactly when its tumour mass is at most the critical mass of
cytokine production, and that when its tumour mass is below that mass its Jacobian has the given
characteristic polynomial and all eigenvalues in the open left half-plane; the last part uses the
Routh–Hurwitz criterion for cubics, `MetaMathlibExt.routhHurwitzCubic_iff`.
-/

public section

namespace Domains.Biology.CancerGenomics.ReducedTumourImmune

/-- **Parameters of the reduced tumour–immune ODE.** In the space-homogeneous reduction of a
size-structured tumour–immune model, the parameters are the constant division rate $a$ of tumour
cells, the rate $\delta$ at which effector cells kill tumour cells, the constant growth rate $V$ of
tumour mass, the factor $b_1$ by which protumour cells boost tumour growth, the constant source $S$
of effector cells, the decay rate $\gamma$ of effector cells, the rate $k_r$ at which cytokines turn
effector cells into protumour cells, the rate $k_c$ at which protumour cells inhibit effector cells,
the decay rate $\gamma_r$ of protumour cells, the decay rate $\tau$ of cytokines, the production
rate $\bar\psi$ of cytokines and the critical tumour mass $m$ above which cytokines are produced.

Source: as defined on the repository page
[Stability of the protumour-free equilibrium in the reduced tumour-immune ODE](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/growth-fragmentation-tumour-immune-equilibrium/stability-of-the-protumour-free-equilibrium-in-the-reduced-tumour-immune-ode.md),
which credits [K. Atsou, F. Anjuère, V. M. Braud and T. Goudon, *A size and space structured model
of tumor growth describes a key role for protumor immune cells in breaking equilibrium states in
tumorigenesis* (Eqs. (11), (13), (16), equilibrium (NP) and the discussion of stability of
equilibrium points)][atsou2021size] (not read; unverified). -/
structure Params where
  /-- The constant division rate of tumour cells. -/
  a : ℝ
  /-- The rate at which effector cells kill tumour cells. -/
  δ : ℝ
  /-- The constant growth rate of tumour mass. -/
  V : ℝ
  /-- The factor by which protumour cells boost tumour growth. -/
  b₁ : ℝ
  /-- The constant source of effector cells. -/
  S : ℝ
  /-- The decay rate of effector cells. -/
  γ : ℝ
  /-- The rate at which cytokines turn effector cells into protumour cells. -/
  kr : ℝ
  /-- The rate at which protumour cells inhibit effector cells. -/
  kc : ℝ
  /-- The decay rate of protumour cells. -/
  γr : ℝ
  /-- The decay rate of cytokines. -/
  τ : ℝ
  /-- The production rate of cytokines above the critical mass. -/
  ψbar : ℝ
  /-- The critical tumour mass above which cytokines are produced. -/
  m : ℝ

/-- **Parameters with a positive kill rate, growth rate and source.** Parameters $a$, $\delta$, $V$,
$b_1$, $S$, $\gamma$, $k_r$, $k_c$, $\gamma_r$, $\tau$, $\bar\psi$ and $m$ of the reduced
tumour–immune ODE, namely the division rate $a$ of tumour cells, the kill rate $\delta$, the growth
rate $V$ of tumour mass, the protumour boost $b_1$, the source $S$ and decay rate $\gamma$ of
effector cells, the conversion rate $k_r$, the inhibition rate $k_c$, the decay rates $\gamma_r$
of protumour cells and $\tau$ of cytokines, the production rate $\bar\psi$ of cytokines and the
critical mass $m$, whose kill rate $\delta$, growth rate $V$ and source $S$ are positive. These
are the parameters for which the protumour-free point is defined.

This class of parameters is introduced here.

Source: as defined on the repository page
[Stability of the protumour-free equilibrium in the reduced tumour-immune ODE](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/growth-fragmentation-tumour-immune-equilibrium/stability-of-the-protumour-free-equilibrium-in-the-reduced-tumour-immune-ode.md),
which credits [K. Atsou, F. Anjuère, V. M. Braud and T. Goudon, *A size and space structured model
of tumor growth describes a key role for protumor immune cells in breaking equilibrium states in
tumorigenesis* (Eqs. (11), (13), (16), equilibrium (NP) and the discussion of stability of
equilibrium points)][atsou2021size] (not read; unverified). -/
structure ProtumourFreeParams extends Params where
  /-- The kill rate is positive. -/
  δ_pos : 0 < δ
  /-- The growth rate of tumour mass is positive. -/
  V_pos : 0 < V
  /-- The source of effector cells is positive. -/
  S_pos : 0 < S

/-- **Positive parameters of the reduced tumour–immune ODE.** Parameters $a$, $\delta$, $V$, $b_1$,
$S$, $\gamma$, $k_r$, $k_c$, $\gamma_r$, $\tau$, $\bar\psi$ and $m$ of the reduced tumour–immune
ODE, namely the division rate $a$ of tumour cells, the kill rate $\delta$, the growth rate $V$ of
tumour mass, the protumour boost $b_1$, the source $S$ and decay rate $\gamma$ of effector cells,
the conversion rate $k_r$, the inhibition rate $k_c$, the decay rates $\gamma_r$ of protumour cells
and $\tau$ of cytokines, the production rate $\bar\psi$ of cytokines and the critical mass $m$, all
of which are positive.

Source: as defined on the repository page
[Stability of the protumour-free equilibrium in the reduced tumour-immune ODE](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/growth-fragmentation-tumour-immune-equilibrium/stability-of-the-protumour-free-equilibrium-in-the-reduced-tumour-immune-ode.md),
which credits [K. Atsou, F. Anjuère, V. M. Braud and T. Goudon, *A size and space structured model
of tumor growth describes a key role for protumor immune cells in breaking equilibrium states in
tumorigenesis* (Eqs. (11), (13), (16), equilibrium (NP) and the discussion of stability of
equilibrium points)][atsou2021size] (not read; unverified). -/
structure PositiveParams extends ProtumourFreeParams where
  /-- The division rate is positive. -/
  a_pos : 0 < a
  /-- The protumour boost is positive. -/
  b₁_pos : 0 < b₁
  /-- The decay rate of effector cells is positive. -/
  γ_pos : 0 < γ
  /-- The conversion rate is positive. -/
  kr_pos : 0 < kr
  /-- The inhibition rate is positive. -/
  kc_pos : 0 < kc
  /-- The decay rate of protumour cells is positive. -/
  γr_pos : 0 < γr
  /-- The decay rate of cytokines is positive. -/
  τ_pos : 0 < τ
  /-- The production rate of cytokines is positive. -/
  ψbar_pos : 0 < ψbar
  /-- The critical mass is positive. -/
  m_pos : 0 < m

/-- **The reduced tumour–immune ODE.** For parameters $a$, $\delta$, $V$, $b_1$, $S$, $\gamma$,
$k_r$, $k_c$, $\gamma_r$, $\tau$, $\bar\psi$ and $m$ of the reduced tumour–immune ODE, the vector
field at the state $(\mu_0, \mu_1, c, c_r, I)$ of tumour cell number $\mu_0$, tumour mass $\mu_1$,
effector cells $c$, protumour cells $c_r$ and cytokines $I$ has the components

$$
\begin{aligned}
\mu_0' &= \mu_0 (a - \delta c), \qquad \mu_1' = V (1 + b_1 c_r) \mu_0 - \delta \mu_1 c,\\
c' &= \mu_1 S - \gamma c - k_r c I - k_c c\, c_r, \qquad
c_r' = k_r c I - \gamma_r c_r, \qquad I' = \psi(\mu_1) - \tau I,
\end{aligned}
$$

where $\psi(\mu_1) = \bar\psi\, (\mu_1 - m)_+$ and $(y)_+ = \max(y, 0)$. The definition does not
require the parameters to be positive.

Conventions: a state is a vector of $\mathbb{R}^5$ with coordinates $0, 1, 2, 3, 4$ for
$\mu_0, \mu_1, c, c_r, I$.

Source: as defined on the repository page
[Stability of the protumour-free equilibrium in the reduced tumour-immune ODE](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/growth-fragmentation-tumour-immune-equilibrium/stability-of-the-protumour-free-equilibrium-in-the-reduced-tumour-immune-ode.md),
which credits [K. Atsou, F. Anjuère, V. M. Braud and T. Goudon, *A size and space structured model
of tumor growth describes a key role for protumor immune cells in breaking equilibrium states in
tumorigenesis* (Eqs. (11), (13), (16), equilibrium (NP) and the discussion of stability of
equilibrium points)][atsou2021size] (not read; unverified). -/
noncomputable def Params.field (p : Params) (x : Fin 5 → ℝ) : Fin 5 → ℝ :=
  ![x 0 * (p.a - p.δ * x 2),
    p.V * (1 + p.b₁ * x 3) * x 0 - p.δ * x 1 * x 2,
    x 1 * p.S - p.γ * x 2 - p.kr * x 2 * x 4 - p.kc * x 2 * x 3,
    p.kr * x 2 * x 4 - p.γr * x 3,
    p.ψbar * max (x 1 - p.m) 0 - p.τ * x 4]

/-- **The protumour-free point of the reduced tumour–immune ODE.** For parameters of the reduced
tumour–immune ODE with division rate $a$ of tumour cells, decay rate $\gamma$ of effector cells, and
positive kill rate $\delta$, growth rate $V$ of tumour mass and source $S$ of effector cells, the
protumour-free point is the state

$$
(\mu_0, \mu_1, c, c_r, I)^{NP} = \Bigl(\frac{\gamma a^2}{\delta V S},\ \frac{\gamma a}{\delta S},\
\frac{a}{\delta},\ 0,\ 0\Bigr)
$$

of tumour cell number $\mu_0$, tumour mass $\mu_1$, effector cells $c$, protumour cells $c_r$ and
cytokines $I$. The definition does not require $a$, $\gamma$ or the other parameters to be
positive.

Source: as defined on the repository page
[Stability of the protumour-free equilibrium in the reduced tumour-immune ODE](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/growth-fragmentation-tumour-immune-equilibrium/stability-of-the-protumour-free-equilibrium-in-the-reduced-tumour-immune-ode.md),
which credits [K. Atsou, F. Anjuère, V. M. Braud and T. Goudon, *A size and space structured model
of tumor growth describes a key role for protumor immune cells in breaking equilibrium states in
tumorigenesis* (Eqs. (11), (13), (16), equilibrium (NP) and the discussion of stability of
equilibrium points)][atsou2021size] (not read; unverified). -/
noncomputable def ProtumourFreeParams.protumourFree (p : ProtumourFreeParams) : Fin 5 → ℝ :=
  ![p.γ * p.a ^ 2 / (p.δ * p.V * p.S), p.γ * p.a / (p.δ * p.S), p.a / p.δ, 0, 0]

theorem Params.field_apply (p : Params) (x : Fin 5 → ℝ) :
    p.field x = ![x 0 * (p.a - p.δ * x 2),
      p.V * (1 + p.b₁ * x 3) * x 0 - p.δ * x 1 * x 2,
      x 1 * p.S - p.γ * x 2 - p.kr * x 2 * x 4 - p.kc * x 2 * x 3,
      p.kr * x 2 * x 4 - p.γr * x 3,
      p.ψbar * max (x 1 - p.m) 0 - p.τ * x 4] := by
  rw [Params.field]

theorem ProtumourFreeParams.protumourFree_eq (p : ProtumourFreeParams) :
    p.protumourFree =
      ![p.γ * p.a ^ 2 / (p.δ * p.V * p.S), p.γ * p.a / (p.δ * p.S), p.a / p.δ, 0, 0] := by
  rw [ProtumourFreeParams.protumourFree]

/-- The Jacobian matrix of the field at a state below the critical mass, where cytokine production
vanishes near the state. -/
private noncomputable def jac (p : Params) (x : Fin 5 → ℝ) : Matrix (Fin 5) (Fin 5) ℝ :=
  !![p.a - p.δ * x 2, 0, -(p.δ * x 0), 0, 0;
    p.V * (1 + p.b₁ * x 3), -(p.δ * x 2), -(p.δ * x 1), p.V * p.b₁ * x 0, 0;
    0, p.S, -p.γ - p.kr * x 4 - p.kc * x 3, -(p.kc * x 2), -(p.kr * x 2);
    0, 0, p.kr * x 4, -p.γr, p.kr * x 2;
    0, 0, 0, 0, -p.τ]

private theorem hasFDerivAt_field (p : Params) {x : Fin 5 → ℝ} (hx : x 1 < p.m) :
    HasFDerivAt p.field (LinearMap.toContinuousLinearMap (Matrix.toLin' (jac p x))) x := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 5) x
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 5) x
  have h2 := hasFDerivAt_apply (𝕜 := ℝ) (2 : Fin 5) x
  have h3 := hasFDerivAt_apply (𝕜 := ℝ) (3 : Fin 5) x
  have h4 := hasFDerivAt_apply (𝕜 := ℝ) (4 : Fin 5) x
  apply hasFDerivAt_pi'.2
  intro i
  fin_cases i
  · change HasFDerivAt (fun y => y 0 * (p.a - p.δ * y 2)) _ x
    convert h0.mul ((hasFDerivAt_const p.a x).sub (h2.const_mul p.δ)) using 1
    ext v
    simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_five]
    ring
  · change HasFDerivAt (fun y => p.V * (1 + p.b₁ * y 3) * y 0 - p.δ * y 1 * y 2) _ x
    convert (((hasFDerivAt_const (1 : ℝ) x).add (h3.const_mul p.b₁)).const_mul p.V |>.mul h0).sub
      ((h1.const_mul p.δ).mul h2) using 1
    ext v
    simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_five]
    ring
  · change HasFDerivAt
      (fun y => y 1 * p.S - p.γ * y 2 - p.kr * y 2 * y 4 - p.kc * y 2 * y 3) _ x
    convert (((h1.mul_const p.S).sub (h2.const_mul p.γ)).sub ((h2.const_mul p.kr).mul h4)).sub
      ((h2.const_mul p.kc).mul h3) using 1
    ext v
    simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_five]
    ring
  · change HasFDerivAt (fun y => p.kr * y 2 * y 4 - p.γr * y 3) _ x
    convert ((h2.const_mul p.kr).mul h4).sub (h3.const_mul p.γr) using 1
    ext v
    simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_five]
    ring
  · change HasFDerivAt (fun y => p.ψbar * max (y 1 - p.m) 0 - p.τ * y 4) _ x
    have hψ : HasFDerivAt (fun y : Fin 5 → ℝ => p.ψbar * max (y 1 - p.m) 0)
        (0 : (Fin 5 → ℝ) →L[ℝ] ℝ) x := by
      refine (hasFDerivAt_const (𝕜 := ℝ) (0 : ℝ) x).congr_of_eventuallyEq ?_
      have hopen : IsOpen {y : Fin 5 → ℝ | y 1 < p.m} :=
        isOpen_lt (continuous_apply 1) continuous_const
      filter_upwards [hopen.mem_nhds hx] with y hy
      simp [max_eq_right (by linarith [show y 1 < p.m from hy] : y 1 - p.m ≤ 0)]
    convert hψ.sub (h4.const_mul p.τ) using 1
    ext v
    simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_five]

private theorem fderiv_field (p : Params) {x : Fin 5 → ℝ} (hx : x 1 < p.m) :
    LinearMap.toMatrix' (fderiv ℝ p.field x : (Fin 5 → ℝ) →ₗ[ℝ] Fin 5 → ℝ) = jac p x := by
  rw [(hasFDerivAt_field p hx).fderiv, LinearMap.coe_toContinuousLinearMap,
    LinearMap.toMatrix'_toLin']

/-- The determinant of `t • 1 - M` for a matrix `M` that is block upper triangular with a `3 × 3`
block, a zero `2 × 3` block and an upper triangular `2 × 2` block. -/
private theorem det_blockTriangular {R : Type*} [CommRing R]
    (t m00 m01 m02 m03 m04 m10 m11 m12 m13 m14 m20 m21 m22 m23 m24 m33 m34 m44 : R) :
    (!![t - m00, -m01, -m02, -m03, -m04;
      -m10, t - m11, -m12, -m13, -m14;
      -m20, -m21, t - m22, -m23, -m24;
      0, 0, 0, t - m33, -m34;
      0, 0, 0, 0, t - m44] : Matrix (Fin 5) (Fin 5) R).det =
      (t - m33) * (t - m44) *
        (!![t - m00, -m01, -m02; -m10, t - m11, -m12; -m20, -m21, t - m22] :
          Matrix (Fin 3) (Fin 3) R).det := by
  have hre : Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm
      (!![t - m00, -m01, -m02, -m03, -m04;
        -m10, t - m11, -m12, -m13, -m14;
        -m20, -m21, t - m22, -m23, -m24;
        0, 0, 0, t - m33, -m34;
        0, 0, 0, 0, t - m44] : Matrix (Fin 5) (Fin 5) R) =
      Matrix.fromBlocks
        (!![t - m00, -m01, -m02; -m10, t - m11, -m12; -m20, -m21, t - m22])
        (!![-m03, -m04; -m13, -m14; -m23, -m24]) 0 (!![t - m33, -m34; 0, t - m44]) := by
    ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl
  rw [← Matrix.det_reindex_self (finSumFinEquiv (m := 3) (n := 2)).symm, hre,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two_of]
  ring

/-- The healthy state is an equilibrium below the critical mass. -/
private theorem field_zero (p : Params) (hm : 0 < p.m) : p.field 0 = 0 := by
  funext i
  fin_cases i <;> simp [Params.field_apply, hm.le]

/-- The division rate is an eigenvalue of the Jacobian at the healthy state. -/
private theorem a_mem_spectrum_jac_zero (p : Params) : p.a ∈ spectrum ℝ (jac p 0) := by
  rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_eq_zero_of_row_eq_zero 0]
  · exact not_isUnit_zero
  · intro j
    fin_cases j <;> simp [jac, Matrix.algebraMap_matrix_apply]

/-- The field at the protumour-free point vanishes except for its cytokine component. -/
private theorem field_protumourFree (q : PositiveParams) :
    q.field q.protumourFree = ![0, 0, 0, 0, q.ψbar * max (q.protumourFree 1 - q.m) 0] := by
  have hδ := q.δ_pos.ne'
  have hV := q.V_pos.ne'
  have hS := q.S_pos.ne'
  funext i
  fin_cases i
  · change q.γ * q.a ^ 2 / (q.δ * q.V * q.S) * (q.a - q.δ * (q.a / q.δ)) = 0
    rw [mul_div_cancel₀ q.a hδ, sub_self, mul_zero]
  · change q.V * (1 + q.b₁ * 0) * (q.γ * q.a ^ 2 / (q.δ * q.V * q.S)) -
      q.δ * (q.γ * q.a / (q.δ * q.S)) * (q.a / q.δ) = 0
    field_simp
    ring
  · change q.γ * q.a / (q.δ * q.S) * q.S - q.γ * (q.a / q.δ) - q.kr * (q.a / q.δ) * 0 -
      q.kc * (q.a / q.δ) * 0 = 0
    field_simp
    ring
  · change q.kr * (q.a / q.δ) * 0 - q.γr * 0 = 0
    ring
  · change q.ψbar * max (q.protumourFree 1 - q.m) 0 - q.τ * 0 = _
    simp

/-- The Jacobian at the protumour-free point, with its entries simplified. -/
private theorem jac_protumourFree (q : PositiveParams) :
    jac q.toParams q.protumourFree =
      !![0, 0, -(q.γ * q.a ^ 2 / (q.V * q.S)), 0, 0;
        q.V, -q.a, -(q.γ * q.a / q.S), q.V * q.b₁ * (q.γ * q.a ^ 2 / (q.δ * q.V * q.S)), 0;
        0, q.S, -q.γ, -(q.kc * (q.a / q.δ)), -(q.kr * (q.a / q.δ));
        0, 0, 0, -q.γr, q.kr * (q.a / q.δ);
        0, 0, 0, 0, -q.τ] := by
  have hδ := q.δ_pos.ne'
  have hV := q.V_pos.ne'
  have hS := q.S_pos.ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [jac, ProtumourFreeParams.protumourFree_eq, Fin.zero_eta, Fin.mk_one, Fin.isValue,
      Fin.reduceFinMk, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one] <;>
    first | (field_simp; ring) | field_simp

/-- The characteristic determinant of the Jacobian at the protumour-free point, over any
commutative `ℝ`-algebra. -/
private theorem det_smul_one_sub_jac_protumourFree {R : Type*} [CommRing R] [Algebra ℝ R]
    (q : PositiveParams) (t : R) :
    (t • (1 : Matrix (Fin 5) (Fin 5) R) -
        (jac q.toParams q.protumourFree).map (algebraMap ℝ R)).det =
      (t + algebraMap ℝ R q.γr) * (t + algebraMap ℝ R q.τ) *
        (t ^ 3 + algebraMap ℝ R (q.γ + q.a) * t ^ 2 + algebraMap ℝ R (2 * q.a * q.γ) * t +
          algebraMap ℝ R (q.γ * q.a ^ 2)) := by
  have hV := q.V_pos.ne'
  have hS := q.S_pos.ne'
  set f := algebraMap ℝ R
  have hQS : f (q.γ * q.a / q.S) * f q.S = f q.γ * f q.a := by
    rw [← map_mul, ← map_mul]
    congr 1
    field_simp
  have hPVS : f (q.γ * q.a ^ 2 / (q.V * q.S)) * f q.V * f q.S = f q.γ * f q.a ^ 2 := by
    rw [← map_mul, ← map_mul, ← map_pow, ← map_mul]
    congr 1
    field_simp
  have hM : t • (1 : Matrix (Fin 5) (Fin 5) R) -
      (jac q.toParams q.protumourFree).map f =
      !![t - 0, -0, -f (-(q.γ * q.a ^ 2 / (q.V * q.S))), -0, -0;
        -f q.V, t - f (-q.a), -f (-(q.γ * q.a / q.S)),
          -f (q.V * q.b₁ * (q.γ * q.a ^ 2 / (q.δ * q.V * q.S))), -0;
        -0, -f q.S, t - f (-q.γ), -f (-(q.kc * (q.a / q.δ))), -f (-(q.kr * (q.a / q.δ)));
        0, 0, 0, t - f (-q.γr), -f (q.kr * (q.a / q.δ));
        0, 0, 0, 0, t - f (-q.τ)] := by
    rw [jac_protumourFree]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [hM, det_blockTriangular, Matrix.det_fin_three]
  simp [map_neg, map_add, map_mul, map_pow, map_ofNat]
  linear_combination (t + f q.γr) * (t + f q.τ) * (t * hQS + hPVS)

/-- **Stability of the protumour-free equilibrium in the reduced tumour–immune ODE.** Consider
the reduced tumour–immune ODE with positive parameters: the division rate $a$ of tumour cells,
the kill rate $\delta$, the growth rate $V$ of tumour mass, the protumour boost $b_1$, the source
$S$ and decay rate $\gamma$ of effector cells, the conversion rate $k_r$, the inhibition rate
$k_c$, the decay rates $\gamma_r$ of protumour cells and $\tau$ of cytokines, the cytokine
production rate $\bar\psi$ and the critical mass $m$. Its state $(\mu_0, \mu_1, c, c_r, I)$
consists of tumour cell number, tumour mass, effector cells, protumour cells and cytokines, and its
vector field $F$ is

$$
\begin{aligned}
\mu_0' &= \mu_0 (a - \delta c), \qquad \mu_1' = V (1 + b_1 c_r) \mu_0 - \delta \mu_1 c,\\
c' &= \mu_1 S - \gamma c - k_r c I - k_c c\, c_r, \qquad
c_r' = k_r c I - \gamma_r c_r, \qquad I' = \psi(\mu_1) - \tau I,
\end{aligned}
$$

with $\psi(\mu_1) = \bar\psi\, (\mu_1 - m)_+$. Then:

1. The healthy state $(0, 0, 0, 0, 0)$ is an equilibrium, $F$ is differentiable there, and $a > 0$
   is an eigenvalue of its Jacobian, so it is linearly unstable.
2. The protumour-free point
   $(\mu_0, \mu_1, c, c_r, I)^{NP} = (\gamma a^2 / (\delta V S), \gamma a / (\delta S),
   a / \delta, 0, 0)$ is an equilibrium exactly when $\mu_1^{NP} \le m$, and
   $\mu_1^{NP} \le m$ holds exactly when $a / \delta \le m S / \gamma$.
3. If $\mu_1^{NP} < m$, then $F$ is differentiable at the protumour-free point, its Jacobian $J$
   there satisfies $\det (J - \lambda I_5) = p(\lambda)$ for every real $\lambda$, where $I_5$ is
   the identity matrix and $p$ is the polynomial below, and every complex eigenvalue of $J$ has
   negative real part.

    $$
    p(\lambda) = -(\gamma_r + \lambda)(\tau + \lambda)
    \bigl(\lambda^3 + (\gamma + a) \lambda^2 + 2 a \gamma \lambda + \gamma a^2\bigr).
    $$

Conventions: the Jacobian at a state is the matrix of the derivative of $F$ there, in the
coordinates $\mu_0, \mu_1, c, c_r, I$; linear stability means that every complex eigenvalue of
the Jacobian has negative real part.

Source: as stated on the repository page
[Stability of the protumour-free equilibrium in the reduced tumour-immune ODE](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/population-dynamics/evolutionary-games-graphs-and-within-host-models/growth-fragmentation-tumour-immune-equilibrium/stability-of-the-protumour-free-equilibrium-in-the-reduced-tumour-immune-ode.md),
which credits [K. Atsou, F. Anjuère, V. M. Braud and T. Goudon, *A size and space structured model
of tumor growth describes a key role for protumor immune cells in breaking equilibrium states in
tumorigenesis* (Eqs. (11), (13), (16), equilibrium (NP) and the discussion of stability of
equilibrium points)][atsou2021size] (not read; unverified). -/
theorem protumourFree_stability (q : PositiveParams) :
    (q.field 0 = 0 ∧ DifferentiableAt ℝ q.field 0 ∧ 0 < q.a ∧
      q.a ∈ spectrum ℝ (LinearMap.toMatrix' (fderiv ℝ q.field 0 : (Fin 5 → ℝ) →ₗ[ℝ] Fin 5 → ℝ))) ∧
    (q.field q.protumourFree = 0 ↔ q.protumourFree 1 ≤ q.m) ∧
    (q.protumourFree 1 ≤ q.m ↔ q.a / q.δ ≤ q.m * q.S / q.γ) ∧
    (q.protumourFree 1 < q.m →
      DifferentiableAt ℝ q.field q.protumourFree ∧
      (∀ t : ℝ, (LinearMap.toMatrix'
          (fderiv ℝ q.field q.protumourFree : (Fin 5 → ℝ) →ₗ[ℝ] Fin 5 → ℝ) -
            t • (1 : Matrix (Fin 5) (Fin 5) ℝ)).det =
          -((q.γr + t) * (q.τ + t) *
            (t ^ 3 + (q.γ + q.a) * t ^ 2 + 2 * q.a * q.γ * t + q.γ * q.a ^ 2))) ∧
      (LinearMap.toMatrix'
          (fderiv ℝ q.field q.protumourFree : (Fin 5 → ℝ) →ₗ[ℝ] Fin 5 → ℝ)).IsHurwitz) := by
  have ha := q.a_pos
  have hδ := q.δ_pos
  have hS := q.S_pos
  have hγ := q.γ_pos
  have hm := q.m_pos
  have h0 : (0 : Fin 5 → ℝ) 1 < q.m := by simpa using hm
  refine ⟨⟨field_zero q.toParams hm, (hasFDerivAt_field q.toParams h0).differentiableAt, ha, ?_⟩,
    ?_, ?_, fun hNP => ⟨(hasFDerivAt_field q.toParams hNP).differentiableAt, fun t => ?_, ?_⟩⟩
  · rw [fderiv_field q.toParams h0]
    exact a_mem_spectrum_jac_zero q.toParams
  · rw [field_protumourFree]
    constructor
    · intro h
      have h4 := congrFun h 4
      simp only [Matrix.cons_val, Pi.zero_apply] at h4
      have hmax : max (q.protumourFree 1 - q.m) 0 = 0 :=
        (mul_eq_zero.mp h4).resolve_left q.ψbar_pos.ne'
      linarith [le_max_left (q.protumourFree 1 - q.m) 0]
    · intro h
      have hmax : max (q.protumourFree 1 - q.m) 0 = 0 := max_eq_right (by linarith)
      funext i
      fin_cases i <;> simp [hmax]
  · have h1 : q.protumourFree 1 = q.γ * q.a / (q.δ * q.S) := by
      rw [ProtumourFreeParams.protumourFree_eq]
      rfl
    rw [h1, div_le_iff₀ (by positivity), div_le_div_iff₀ hδ hγ]
    constructor <;> intro h <;> linarith
  · rw [fderiv_field q.toParams hNP]
    have hdet := det_smul_one_sub_jac_protumourFree (R := ℝ) q t
    have hid : (jac q.toParams q.protumourFree).map (algebraMap ℝ ℝ) =
        jac q.toParams q.protumourFree := by
      ext i j
      rfl
    rw [hid] at hdet
    simp only [Algebra.algebraMap_self_apply] at hdet
    have hneg : jac q.toParams q.protumourFree - t • (1 : Matrix (Fin 5) (Fin 5) ℝ) =
        -(t • (1 : Matrix (Fin 5) (Fin 5) ℝ) - jac q.toParams q.protumourFree) := by
      abel
    rw [hneg, Matrix.det_neg, hdet, Fintype.card_fin]
    ring
  · rw [fderiv_field q.toParams hNP]
    intro μ hμ
    rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, Matrix.isUnit_iff_isUnit_det,
      isUnit_iff_ne_zero, not_not, det_smul_one_sub_jac_protumourFree] at hμ
    simp only [Complex.coe_algebraMap] at hμ
    rcases mul_eq_zero.mp hμ with h | h
    · rcases mul_eq_zero.mp h with h | h
      · have : μ = -(q.γr : ℂ) := by linear_combination h
        rw [this]
        simpa using q.γr_pos
      · have : μ = -(q.τ : ℂ) := by linear_combination h
        rw [this]
        simpa using q.τ_pos
    · refine (MetaMathlibExt.routhHurwitzCubic_iff (q.γ * q.a ^ 2) (2 * q.a * q.γ) (q.γ + q.a)).2
        ⟨by positivity, by positivity,
          by nlinarith [mul_pos (mul_pos ha hγ) hγ, mul_pos (mul_pos ha ha) hγ]⟩ μ ?_
      linear_combination h

end Domains.Biology.CancerGenomics.ReducedTumourImmune
