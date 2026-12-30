/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.LinearizedInstability
public import MathlibExt.Analysis.ODE.LinearizedStability
public import MathlibExt.Analysis.ODE.LocalExponentialStability
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Domains.Biology.Dynamics.PlanarStability
public import Domains.Biology.Neuroscience.OjaRuleTendstoOja

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Crosstalk-induced bifurcation in the two-input Oja rule

* `eigenvalues_eigenlines`: for an update quality $q \in (1/2, 1]$, $v > 0$, $c < 0$, $|c| < v$,
  $|\delta| < v$ and $\det\mathbf C > 0$, the matrix $\mathbf{EC}$ has two positive real
  eigenvalues $\mu_1 \ge \mu_2$, equal exactly when $\delta = 0$ and $q = q^* = v/(v - c)$, with
  explicit eigenlines for $q \ne q^*$, and the vector field is tangent to every eigenline.
* `equilibria_stability`: under the same conditions, when the eigenvalues are distinct, the
  equilibria of the averaged Oja rule with crosstalk are the origin, an unstable node, a pair of
  locally exponentially stable nodes for $\mu_1$ and a pair of unstable saddles for $\mu_2$.
* `unbiased_bifurcation`: for $q \in (1/2, 1]$, $v > 0$, $c < 0$, $|c| < v$ and unbiased inputs
  ($\delta = 0$), the attracting pair lies on $w_2 = -w_1$ for $q > q^*$ and on $w_2 = w_1$ for
  $q < q^*$, the two pairs exchanging stability at $q = q^*$, where the equilibria form an
  ellipse.

The page's global claims, that the phase plane has no cycles and that the two attractors have
open half-planes as basins, are not formalized here.
-/

public section

namespace Domains.Biology.Neuroscience.OjaCrosstalk

open Matrix
open MathlibExt.Biology.Dynamics.PlanarStability (linearType LinearType)

/-- **Input covariance matrix.** For a variance $v$, an input bias $\delta$ and an input
correlation $c$, the matrix $\mathbf C$ with rows $(v + \delta, c)$ and $(c, v)$. It does not
require $v > 0$, $c < 0$, $|c| < v$, $|\delta| < v$ or $\det\mathbf C > 0$.

Source: as defined on the repository page [Crosstalk-induced bifurcation in the two-input Oja
rule](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/mathematical-neuroscience/part-01/learning-connectivity-and-behaviour/hebbian-learning-with-crosstalk/crosstalk-induced-bifurcation-in-the-two-input-oja-rule.md),
which credits [Anca Radulescu, Paul Adams, *Hebbian crosstalk and input segregation* (Section
1.3, Lemmas 2.1 and 2.2, Section 2.1, Proposition 2.5 and Corollary 2.6)][radulescu2013hebbian]
(not read; unverified). -/
def covariance (v δ c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![v + δ, c; c, v]

/-- **Crosstalk matrix.** For an update quality $q$, the error matrix $\mathbf E$ with rows
$(q, 1 - q)$ and $(1 - q, q)$. It does not require $1/2 < q \le 1$.

Source: as defined on the repository page [Crosstalk-induced bifurcation in the two-input Oja
rule](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/mathematical-neuroscience/part-01/learning-connectivity-and-behaviour/hebbian-learning-with-crosstalk/crosstalk-induced-bifurcation-in-the-two-input-oja-rule.md),
which credits [Anca Radulescu, Paul Adams, *Hebbian crosstalk and input segregation* (Section
1.3, Lemmas 2.1 and 2.2, Section 2.1, Proposition 2.5 and Corollary 2.6)][radulescu2013hebbian]
(not read; unverified). -/
def crosstalk (q : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![q, 1 - q; 1 - q, q]

/-- **The averaged Oja rule with crosstalk.** For a $2 \times 2$ error matrix $\mathbf E$ and a
$2 \times 2$ input covariance matrix $\mathbf C$, the vector field sending the weights
$\mathbf w = (w_1, w_2)$ to
$\mathbf{EC}\,\mathbf w - (\mathbf w^T\mathbf C\,\mathbf w)\,\mathbf w$; indexing the weights
from $0$ is introduced here. It does not require $\mathbf C$ to be symmetric or positive
definite, or $\mathbf E$ to be a crosstalk matrix.

Source: as defined on the repository page [Crosstalk-induced bifurcation in the two-input Oja
rule](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/mathematical-neuroscience/part-01/learning-connectivity-and-behaviour/hebbian-learning-with-crosstalk/crosstalk-induced-bifurcation-in-the-two-input-oja-rule.md),
which credits [Anca Radulescu, Paul Adams, *Hebbian crosstalk and input segregation* (Section
1.3, Lemmas 2.1 and 2.2, Section 2.1, Proposition 2.5 and Corollary 2.6)][radulescu2013hebbian]
(not read; unverified). -/
def field (E C : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) : Fin 2 → ℝ :=
  (E * C) *ᵥ w - (w ⬝ᵥ C *ᵥ w) • w

/-- **The discriminant.** For a variance $v$, an input bias $\delta$, an input correlation $c$
and an update quality $q$, the number $\Delta = [2qc + (1-q)(2v+\delta)]^2 + (2q-1)\delta^2$. It
does not require any condition on $v$, $\delta$, $c$ or $q$.

Source: as defined on the repository page [Crosstalk-induced bifurcation in the two-input Oja
rule](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/mathematical-neuroscience/part-01/learning-connectivity-and-behaviour/hebbian-learning-with-crosstalk/crosstalk-induced-bifurcation-in-the-two-input-oja-rule.md),
which credits [Anca Radulescu, Paul Adams, *Hebbian crosstalk and input segregation* (Section
1.3, Lemmas 2.1 and 2.2, Section 2.1, Proposition 2.5 and Corollary 2.6)][radulescu2013hebbian]
(not read; unverified). -/
def discriminant (v δ c q : ℝ) : ℝ :=
  (2 * q * c + (1 - q) * (2 * v + δ)) ^ 2 + (2 * q - 1) * δ ^ 2

theorem covariance_eq (v δ c : ℝ) : covariance v δ c = !![v + δ, c; c, v] := by
  rw [covariance]

theorem crosstalk_eq (q : ℝ) : crosstalk q = !![q, 1 - q; 1 - q, q] := by
  rw [crosstalk]

theorem field_apply (E C : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) :
    field E C w = (E * C) *ᵥ w - (w ⬝ᵥ C *ᵥ w) • w := by
  rw [field]

theorem discriminant_eq (v δ c q : ℝ) :
    discriminant v δ c q = (2 * q * c + (1 - q) * (2 * v + δ)) ^ 2 + (2 * q - 1) * δ ^ 2 := by
  rw [discriminant]

theorem field_crosstalk_one (C : Matrix (Fin 2) (Fin 2) ℝ) :
    field (crosstalk 1) C = WantedExt.Biology.Neuroscience.OjaRuleWanted.ojaField C := by
  have h : crosstalk 1 = 1 := by
    rw [crosstalk]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  funext w
  rw [field_apply, h, Matrix.one_mul, WantedExt.Biology.Neuroscience.OjaRuleWanted.ojaField]

/-- **Crosstalk parameters.** The setting of the page, used by the theorems below: an update
quality $q \in (1/2, 1]$, a variance $v > 0$, an input bias $\delta$ and an input correlation
$c < 0$ with $|c| < v$, $|\delta| < v$ and $\det\mathbf C = v(v+\delta) - c^2 > 0$.

Source: as defined on the repository page [Crosstalk-induced bifurcation in the two-input Oja
rule](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/mathematical-neuroscience/part-01/learning-connectivity-and-behaviour/hebbian-learning-with-crosstalk/crosstalk-induced-bifurcation-in-the-two-input-oja-rule.md),
which credits [Anca Radulescu, Paul Adams, *Hebbian crosstalk and input segregation* (Section
1.3, Lemmas 2.1 and 2.2, Section 2.1, Proposition 2.5 and Corollary 2.6)][radulescu2013hebbian]
(not read; unverified). -/
structure Params where
  /-- The variance $v$. -/
  v : ℝ
  /-- The input bias $\delta$. -/
  δ : ℝ
  /-- The input correlation $c$. -/
  c : ℝ
  /-- The update quality $q$. -/
  q : ℝ
  /-- The update quality exceeds one half. -/
  half_lt_q : 1 / 2 < q
  /-- The update quality is at most one. -/
  q_le_one : q ≤ 1
  /-- The variance is positive. -/
  v_pos : 0 < v
  /-- The input correlation is negative. -/
  c_neg : c < 0
  /-- The correlation is smaller than the variance. -/
  abs_c_lt : |c| < v
  /-- The bias is smaller than the variance. -/
  abs_δ_lt : |δ| < v
  /-- The covariance matrix has positive determinant. -/
  det_pos : 0 < v * (v + δ) - c ^ 2

-- Shorthands for the proofs: the trace of `EC` and the square root of the discriminant.
local notation "τ[" P "]" =>
  2 * (1 - Params.q P) * Params.c P + Params.q P * (2 * Params.v P + Params.δ P)
local notation "ρ[" P "]" =>
  Real.sqrt (discriminant (Params.v P) (Params.δ P) (Params.c P) (Params.q P))
local notation "𝐀[" P "]" =>
  crosstalk (Params.q P) * covariance (Params.v P) (Params.δ P) (Params.c P)
local notation "𝐂[" P "]" => covariance (Params.v P) (Params.δ P) (Params.c P)
local notation "𝐅[" P "]" =>
  field (crosstalk (Params.q P)) (covariance (Params.v P) (Params.δ P) (Params.c P))

section Proofs

private theorem ec_eq (v δ c q : ℝ) : crosstalk q * covariance v δ c =
    !![q * (v + δ) + (1 - q) * c, q * c + (1 - q) * v;
      (1 - q) * (v + δ) + q * c, (1 - q) * c + q * v] := by
  rw [crosstalk, covariance]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem quad_eq (v δ c : ℝ) (w : Fin 2 → ℝ) :
    w ⬝ᵥ covariance v δ c *ᵥ w = (v + δ) * w 0 ^ 2 + 2 * c * w 0 * w 1 + v * w 1 ^ 2 := by
  simp [covariance, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  ring

private theorem field_eq (v δ c q : ℝ) (w : Fin 2 → ℝ) :
    field (crosstalk q) (covariance v δ c) w =
      ![(q * (v + δ) + (1 - q) * c) * w 0 + (q * c + (1 - q) * v) * w 1 -
          ((v + δ) * w 0 ^ 2 + 2 * c * w 0 * w 1 + v * w 1 ^ 2) * w 0,
        ((1 - q) * (v + δ) + q * c) * w 0 + ((1 - q) * c + q * v) * w 1 -
          ((v + δ) * w 0 ^ 2 + 2 * c * w 0 * w 1 + v * w 1 ^ 2) * w 1] := by
  rw [field, ec_eq, quad_eq]
  ext i
  fin_cases i <;> simp [dotProduct, Fin.sum_univ_two]

-- The Jacobian matrix of the field at `w`.
private noncomputable def jac (v δ c q : ℝ) (w : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![q * (v + δ) + (1 - q) * c - ((v + δ) * w 0 ^ 2 + 2 * c * w 0 * w 1 + v * w 1 ^ 2) -
      w 0 * (2 * (v + δ) * w 0 + 2 * c * w 1),
    q * c + (1 - q) * v - w 0 * (2 * c * w 0 + 2 * v * w 1);
    (1 - q) * (v + δ) + q * c - w 1 * (2 * (v + δ) * w 0 + 2 * c * w 1),
    (1 - q) * c + q * v - ((v + δ) * w 0 ^ 2 + 2 * c * w 0 * w 1 + v * w 1 ^ 2) -
      w 1 * (2 * c * w 0 + 2 * v * w 1)]

private theorem hasFDerivAt_field (v δ c q : ℝ) (w : Fin 2 → ℝ) :
    HasFDerivAt (field (crosstalk q) (covariance v δ c))
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (jac v δ c q w))) w := by
  have h0 := hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 2) w
  have h1 := hasFDerivAt_apply (𝕜 := ℝ) (1 : Fin 2) w
  have hQ := (((h0.pow 2).const_mul (v + δ)).add ((h0.const_mul (2 * c)).mul h1)).add
    ((h1.pow 2).const_mul v)
  rw [hasFDerivAt_pi']
  intro i
  fin_cases i
  · refine (((h0.const_mul (q * (v + δ) + (1 - q) * c)).add
      (h1.const_mul (q * c + (1 - q) * v))).sub (hQ.mul h0)).congr_fderiv ?_
      |>.congr_of_eventuallyEq ?_
    · ext u
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
      ring
    · exact Filter.Eventually.of_forall fun y => by simp [field_eq]
  · refine (((h0.const_mul ((1 - q) * (v + δ) + q * c)).add
      (h1.const_mul ((1 - q) * c + q * v))).sub (hQ.mul h1)).congr_fderiv ?_
      |>.congr_of_eventuallyEq ?_
    · ext u
      simp [jac, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_two]
      ring
    · exact Filter.Eventually.of_forall fun y => by simp [field_eq]

private theorem contDiff_field (v δ c q : ℝ) :
    ContDiff ℝ 1 (field (crosstalk q) (covariance v δ c)) := by
  rw [contDiff_pi]
  refine Fin.cases ?_ (Fin.cases ?_ fun i => i.elim0) <;>
    simp only [field_eq, Matrix.cons_val_zero, Matrix.cons_val_succ] <;> fun_prop

-- The Jacobian applied to the point itself.
private theorem jac_mulVec_self (v δ c q : ℝ) (w : Fin 2 → ℝ) :
    jac v δ c q w *ᵥ w = (crosstalk q * covariance v δ c) *ᵥ w -
      (3 * (w ⬝ᵥ covariance v δ c *ᵥ w)) • w := by
  rw [ec_eq, quad_eq]
  ext i
  fin_cases i <;> simp [jac, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private theorem jac_trace (v δ c q : ℝ) (w : Fin 2 → ℝ) :
    (jac v δ c q w).trace =
      (crosstalk q * covariance v δ c).trace - 4 * (w ⬝ᵥ covariance v δ c *ᵥ w) := by
  rw [ec_eq, quad_eq]
  simp [jac, Matrix.trace_fin_two]
  ring

private theorem jac_zero (v δ c q : ℝ) : jac v δ c q 0 = crosstalk q * covariance v δ c := by
  rw [ec_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jac]

-- The eigenvalues of a `2 × 2` matrix with trace `a + b` and determinant `a * b`.
private theorem mem_spectrum_iff {M : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ} (htr : M.trace = a + b)
    (hdet : M.det = a * b) (z : ℂ) :
    z ∈ spectrum ℂ (M.map (algebraMap ℝ ℂ)) ↔ z = a ∨ z = b := by
  rw [MathlibExt.Biology.Dynamics.PlanarStability.mem_spectrum_iff_isCharRoot,
    MathlibExt.Biology.Dynamics.PlanarStability.IsCharRoot, htr, hdet]
  constructor
  · intro h
    have h' : (z - a) * (z - b) = 0 := by
      push_cast at h
      linear_combination h
    rcases mul_eq_zero.1 h' with h'' | h''
    · exact Or.inl (sub_eq_zero.1 h'')
    · exact Or.inr (sub_eq_zero.1 h'')
  · rintro (rfl | rfl) <;> push_cast <;> ring

-- The determinant of a `2 × 2` matrix with a known eigenvector.
private theorem det_of_eigen {M : Matrix (Fin 2) (Fin 2) ℝ} {u : Fin 2 → ℝ} {l : ℝ} (hu : u ≠ 0)
    (h : M *ᵥ u = l • u) : M.det = l * (M.trace - l) := by
  have h0 : (M - l • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨u, hu, ?_⟩
    rw [Matrix.sub_mulVec, h, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  rw [Matrix.det_fin_two] at h0 ⊢
  rw [Matrix.trace_fin_two]
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
    Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, sub_zero, mul_one] at h0
  linear_combination h0

-- Two vectors orthogonal to the same nonzero vector of the plane are proportional.
private theorem eq_smul_of_dotProduct {g w u : Fin 2 → ℝ} (hg : g ≠ 0) (hu : u ≠ 0)
    (hw : g ⬝ᵥ w = 0) (hgu : g ⬝ᵥ u = 0) : ∃ t : ℝ, w = t • u := by
  simp only [dotProduct, Fin.sum_univ_two] at hw hgu
  have hpar : w 0 * u 1 - w 1 * u 0 = 0 := by
    have hg' : g 0 ≠ 0 ∨ g 1 ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hg (funext fun i => by fin_cases i <;> simp [hc.1, hc.2])
    rcases hg' with h | h
    · exact (mul_left_cancel₀ h (by linear_combination u 1 * hw - w 1 * hgu))
    · exact (mul_left_cancel₀ h (by linear_combination -(u 0) * hw + w 0 * hgu))
  by_cases h0 : u 0 = 0
  · have h1 : u 1 ≠ 0 := fun h1 => hu (funext fun i => by fin_cases i <;> simp [h0, h1])
    have hw0 : w 0 = 0 := by
      rw [h0, mul_zero, sub_zero] at hpar
      exact (mul_eq_zero.1 hpar).resolve_right h1
    refine ⟨w 1 / u 1, funext fun i => ?_⟩
    fin_cases i
    · simp [h0, hw0]
    · simp [h1]
  · have hw1 : w 1 = w 0 / u 0 * u 1 := by
      field_simp
      linear_combination -hpar
    refine ⟨w 0 / u 0, funext fun i => ?_⟩
    fin_cases i
    · simp [h0]
    · simpa using hw1

variable (P : Params)

private theorem quad_pos {w : Fin 2 → ℝ} (hw : w ≠ 0) : 0 < w ⬝ᵥ covariance P.v P.δ P.c *ᵥ w := by
  rw [quad_eq]
  have hv := P.v_pos
  have hd := P.det_pos
  have key : P.v * ((P.v + P.δ) * w 0 ^ 2 + 2 * P.c * w 0 * w 1 + P.v * w 1 ^ 2) =
      (P.v * w 1 + P.c * w 0) ^ 2 + (P.v * (P.v + P.δ) - P.c ^ 2) * w 0 ^ 2 := by ring
  by_cases h0 : w 0 = 0
  · have h1 : w 1 ≠ 0 := fun h1 => hw (funext fun i => by fin_cases i <;> simp [h0, h1])
    rw [h0]
    have := pow_pos (sq_pos_of_ne_zero h1) 1
    nlinarith [sq_pos_of_ne_zero h1]
  · have : 0 < P.v * ((P.v + P.δ) * w 0 ^ 2 + 2 * P.c * w 0 * w 1 + P.v * w 1 ^ 2) := by
      rw [key]
      have := sq_pos_of_ne_zero h0
      positivity
    exact pos_of_mul_pos_right this hv.le

private theorem disc_nonneg : 0 ≤ discriminant P.v P.δ P.c P.q := by
  rw [discriminant]
  have := P.half_lt_q
  have : 0 ≤ 2 * P.q - 1 := by linarith
  positivity

private theorem trace_ec : (crosstalk P.q * covariance P.v P.δ P.c).trace = τ[P] := by
  rw [ec_eq, Matrix.trace_fin_two]
  simp
  ring

private theorem det_ec : (crosstalk P.q * covariance P.v P.δ P.c).det =
    (2 * P.q - 1) * (P.v * (P.v + P.δ) - P.c ^ 2) := by
  rw [ec_eq, Matrix.det_fin_two]
  simp
  ring

private theorem trace_pos : 0 < τ[P] := by
  have hv := P.v_pos
  have hd := P.det_pos
  have hc := P.c_neg
  have hq := P.half_lt_q
  have hq1 := P.q_le_one
  have hvd : 0 < P.v + P.δ := by nlinarith [sq_nonneg P.c]
  have hsum : -2 * P.c < (P.v + P.δ) + P.v := by
    have h1 : (-2 * P.c) ^ 2 < ((P.v + P.δ) + P.v) ^ 2 := by nlinarith [sq_nonneg P.δ]
    exact abs_lt_of_sq_lt_sq' h1 (by linarith) |>.2
  nlinarith

-- The two roots of the characteristic polynomial of `EC`.
private theorem trace_eq_sum :
    (crosstalk P.q * covariance P.v P.δ P.c).trace = (τ[P] + ρ[P]) / 2 + (τ[P] - ρ[P]) / 2 := by
  rw [trace_ec]
  ring

private theorem det_eq_prod :
    (crosstalk P.q * covariance P.v P.δ P.c).det = (τ[P] + ρ[P]) / 2 * ((τ[P] - ρ[P]) / 2) := by
  have hs := Real.sq_sqrt (disc_nonneg P)
  rw [det_ec]
  have : (τ[P] + ρ[P]) / 2 * ((τ[P] - ρ[P]) / 2) = (τ[P] ^ 2 - ρ[P] ^ 2) / 4 := by ring
  rw [this, hs, discriminant]
  ring

private theorem smaller_pos : 0 < (τ[P] - ρ[P]) / 2 := by
  have htr := trace_pos P
  have hlt : ρ[P] < τ[P] := by
    rw [Real.sqrt_lt' htr]
    have hdet : 0 < (2 * P.q - 1) * (P.v * (P.v + P.δ) - P.c ^ 2) :=
      mul_pos (by linarith [P.half_lt_q]) P.det_pos
    have := det_ec P
    rw [discriminant]
    nlinarith
  linarith

-- A real number is a root of the characteristic polynomial iff it is one of the two roots.
private theorem det_sub_eq_zero_iff (μ : ℝ) :
    ((crosstalk P.q * covariance P.v P.δ P.c) - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 ↔
      μ = (τ[P] + ρ[P]) / 2 ∨ μ = (τ[P] - ρ[P]) / 2 := by
  have key : ((crosstalk P.q * covariance P.v P.δ P.c) - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det =
      (μ - (τ[P] + ρ[P]) / 2) * (μ - (τ[P] - ρ[P]) / 2) := by
    have h1 := trace_eq_sum P
    have h2 := det_eq_prod P
    rw [Matrix.trace_fin_two] at h1
    rw [Matrix.det_fin_two] at h2 ⊢
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul,
      Matrix.one_apply_ne (show (0 : Fin 2) ≠ 1 by decide),
      Matrix.one_apply_ne (show (1 : Fin 2) ≠ 0 by decide), mul_zero, sub_zero, mul_one]
    linear_combination h2 - μ * h1
  rw [key, mul_eq_zero, sub_eq_zero, sub_eq_zero]

-- An equilibrium on an eigenline of `EC` and its linearization.
private theorem linearization {s : Fin 2 → ℝ} {μ μ' : ℝ} (hs : s ≠ 0)
    (hA : (crosstalk P.q * covariance P.v P.δ P.c) *ᵥ s = μ • s)
    (hQ : s ⬝ᵥ covariance P.v P.δ P.c *ᵥ s = μ)
    (htr : (crosstalk P.q * covariance P.v P.δ P.c).trace = μ + μ') :
    field (crosstalk P.q) (covariance P.v P.δ P.c) s = 0 ∧
      HasFDerivAt (field (crosstalk P.q) (covariance P.v P.δ P.c))
        (LinearMap.toContinuousLinearMap (Matrix.toLin' (jac P.v P.δ P.c P.q s))) s ∧
      (∀ z : ℂ, z ∈ spectrum ℂ ((jac P.v P.δ P.c P.q s).map (algebraMap ℝ ℂ)) ↔
        z = (-2 * μ : ℝ) ∨ z = (μ' - μ : ℝ)) ∧
      (jac P.v P.δ P.c P.q s).trace = -2 * μ + (μ' - μ) ∧
      (jac P.v P.δ P.c P.q s).det = -2 * μ * (μ' - μ) := by
  have hJs : jac P.v P.δ P.c P.q s *ᵥ s = (-2 * μ) • s := by
    rw [jac_mulVec_self, hA, hQ, ← sub_smul]
    ring_nf
  have htrJ : (jac P.v P.δ P.c P.q s).trace = -2 * μ + (μ' - μ) := by
    rw [jac_trace, htr, hQ]
    ring
  have hdetJ : (jac P.v P.δ P.c P.q s).det = -2 * μ * (μ' - μ) := by
    rw [det_of_eigen hs hJs, htrJ]
    ring
  exact ⟨by rw [field_apply, hA, hQ, sub_self], hasFDerivAt_field _ _ _ _ s,
    mem_spectrum_iff htrJ hdetJ, htrJ, hdetJ⟩

-- The linear type of a planar linearization with real eigenvalues `a` and `b`.
private theorem linearType_of_trace_det {J : Matrix (Fin 2) (Fin 2) ℝ} {a b : ℝ}
    (htr : J.trace = a + b) (hdet : J.det = a * b) :
    (a < 0 → b < 0 → linearType J.trace J.det = .stableNode) ∧
    (a * b < 0 → linearType J.trace J.det = .saddle) ∧
    (0 < a → 0 < b → linearType J.trace J.det = .unstableNode) ∧
    (a * b = 0 → linearType J.trace J.det = .degenerate) := by
  rw [htr, hdet]
  refine ⟨fun ha hb => ?_, fun h => ?_, fun ha hb => ?_, fun h => ?_⟩
  · rw [MathlibExt.Biology.Dynamics.PlanarStability.linearType_eq_stableNode_iff]
    exact ⟨mul_pos_of_neg_of_neg ha hb, by linarith, by nlinarith [sq_nonneg (a - b)]⟩
  · rw [MathlibExt.Biology.Dynamics.PlanarStability.linearType_eq_saddle_iff]
    exact h
  · rw [MathlibExt.Biology.Dynamics.PlanarStability.linearType_eq_unstableNode_iff]
    exact ⟨mul_pos ha hb, by linarith, by nlinarith [sq_nonneg (a - b)]⟩
  · rw [MathlibExt.Biology.Dynamics.PlanarStability.linearType_eq_degenerate_iff]
    exact h

private theorem quad_neg (C : Matrix (Fin 2) (Fin 2) ℝ) (w : Fin 2 → ℝ) :
    -w ⬝ᵥ C *ᵥ -w = w ⬝ᵥ C *ᵥ w := by
  rw [Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct, neg_neg]

-- On a line where `EC - μ` does not vanish, the normalized eigenvectors are `±u`.
private theorem eq_or_eq_neg {μ : ℝ}
    (hM : crosstalk P.q * covariance P.v P.δ P.c - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0)
    (hμ : 0 < μ) {w u : Fin 2 → ℝ} (hu : u ≠ 0)
    (hAu : (crosstalk P.q * covariance P.v P.δ P.c) *ᵥ u = μ • u)
    (hQu : u ⬝ᵥ covariance P.v P.δ P.c *ᵥ u = μ)
    (hAw : (crosstalk P.q * covariance P.v P.δ P.c) *ᵥ w = μ • w)
    (hQw : w ⬝ᵥ covariance P.v P.δ P.c *ᵥ w = μ) : w = u ∨ w = -u := by
  set M := crosstalk P.q * covariance P.v P.δ P.c - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ)
  have hker : ∀ x, (crosstalk P.q * covariance P.v P.δ P.c) *ᵥ x = μ • x → M *ᵥ x = 0 :=
    fun x hx => by rw [Matrix.sub_mulVec, hx, Matrix.smul_mulVec, Matrix.one_mulVec, sub_self]
  obtain ⟨i, j, hij⟩ : ∃ i j, M i j ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hM (Matrix.ext hc)
  have hg : M i ≠ 0 := fun h => hij (by rw [h]; rfl)
  obtain ⟨t, rfl⟩ := eq_smul_of_dotProduct hg hu (congrFun (hker w hAw) i)
    (congrFun (hker u hAu) i)
  rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, hQu, smul_eq_mul,
    smul_eq_mul] at hQw
  have ht : (t - 1) * (t + 1) = 0 := by nlinarith
  rcases mul_eq_zero.1 ht with h | h
  · left
    rw [show t = 1 by linarith, one_smul]
  · right
    rw [show t = -1 by linarith, neg_one_smul]

-- The eigenvector with slope `(-qδ + σ√Δ)/(2β)`, for `σ = ±1` and `β ≠ 0`.
private theorem slope_eigen {σ : ℝ} (hσ2 : σ ^ 2 = 1)
    (hβ0 : P.q * P.c + (1 - P.q) * P.v ≠ 0) :
    (crosstalk P.q * covariance P.v P.δ P.c) *ᵥ
        ![1, (-(P.q * P.δ) + σ * ρ[P]) / (2 * (P.q * P.c + (1 - P.q) * P.v))] =
      ((τ[P] + σ * ρ[P]) / 2) •
        ![1, (-(P.q * P.δ) + σ * ρ[P]) / (2 * (P.q * P.c + (1 - P.q) * P.v))] := by
  have hsq' : ρ[P] ^ 2 = P.q ^ 2 * P.δ ^ 2 +
      4 * (P.q * P.c + (1 - P.q) * P.v) * ((1 - P.q) * (P.v + P.δ) + P.q * P.c) := by
    rw [Real.sq_sqrt (disc_nonneg P), discriminant]
    ring
  rw [ec_eq]
  generalize ρ[P] = r at hsq' ⊢
  generalize P.q * P.c + (1 - P.q) * P.v = b at hsq' hβ0 ⊢
  have h2b : 2 * b ≠ 0 := mul_ne_zero two_ne_zero hβ0
  have hz2 : (-(P.q * P.δ) + σ * r) / (2 * b) * (2 * b) = -(P.q * P.δ) + σ * r :=
    div_mul_cancel₀ _ h2b
  generalize (-(P.q * P.δ) + σ * r) / (2 * b) = z at hz2 ⊢
  ext i
  fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination hz2 / 2
  · simp only [Matrix.mulVec, dotProduct, Fin.mk_one, Fin.isValue, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_fin_one, Matrix.cons_val_one, Fin.sum_univ_two,
      Matrix.cons_val_zero, mul_one, Nat.succ_eq_add_one, Nat.reduceAdd, Pi.smul_apply,
      smul_eq_mul]
    apply mul_right_cancel₀ h2b
    linear_combination ((1 - P.q) * P.c + P.q * P.v -
        (2 * (1 - P.q) * P.c + P.q * (2 * P.v + P.δ) + σ * r) / 2) * hz2 +
      (-σ ^ 2 / 2) * hsq' +
      (-(2 * b * ((1 - P.q) * (P.v + P.δ) + P.q * P.c) + P.q ^ 2 * P.δ ^ 2 / 2)) * hσ2

end Proofs

/-- **The eigenvalues and eigenlines of $\mathbf{EC}$.** For an update quality $q \in (1/2, 1]$,
a variance $v > 0$, an input bias $\delta$ and an input correlation $c < 0$ with $|c| < v$,
$|\delta| < v$ and $\det\mathbf C = v(v+\delta) - c^2 > 0$, let $\mathbf C$, with rows
$(v + \delta, c)$ and $(c, v)$, be the input covariance matrix, $\mathbf E$, with rows $(q, 1 - q)$
and $(1 - q, q)$, the crosstalk matrix, $\Delta = [2qc + (1-q)(2v+\delta)]^2 + (2q-1)\delta^2$,
$\beta = qc + (1-q)v$ and $q^* = v/(v - c)$.

1. $\Delta \ge 0$, and the complex eigenvalues of $\mathbf{EC}$ are exactly the real numbers
   $\mu_{1,2} = \tfrac12(2(1-q)c + q(2v + \delta) \pm \sqrt\Delta)$, with $0 < \mu_2 \le \mu_1$.
2. $\mu_1 = \mu_2$ exactly when $\delta = 0$ and $q = q^*$, and $q^* \in (1/2, 1)$.
3. For $q \ne q^*$, $\beta \ne 0$ and $(1, z_{1,2})$ with
   $z_{1,2} = (-q\delta \pm \sqrt\Delta)/(2\beta)$ is an eigenvector of $\mathbf{EC}$ for
   $\mu_{1,2}$. The slope formula needs $\beta \ne 0$, and $\beta = 0$ exactly when $q = q^*$;
   this restriction is introduced here.
4. The eigenlines are invariant under the averaged Oja rule
   $\dot{\mathbf w} = \mathbf{EC}\,\mathbf w - (\mathbf w^T\mathbf C\,\mathbf w)\,\mathbf w$: if
   $\mathbf{EC}\,\mathbf u = \mu\mathbf u$, its vector field at $t\mathbf u$ is
   $(t\mu - t^3\,\mathbf u^T\mathbf C\,\mathbf u)\,\mathbf u$, tangent to the line. Reading
   invariance as this tangency is introduced here.

Source: derived here from the repository page [Crosstalk-induced bifurcation in the two-input
Oja rule](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/mathematical-neuroscience/part-01/learning-connectivity-and-behaviour/hebbian-learning-with-crosstalk/crosstalk-induced-bifurcation-in-the-two-input-oja-rule.md),
which credits [Anca Radulescu, Paul Adams, *Hebbian crosstalk and input segregation* (Section
1.3, Lemmas 2.1 and 2.2, Section 2.1, Proposition 2.5 and Corollary 2.6)][radulescu2013hebbian]
(not read; unverified). -/
theorem eigenvalues_eigenlines (P : Params) :
    0 ≤ discriminant P.v P.δ P.c P.q ∧
    ∃ μ₁ μ₂ : ℝ,
      μ₁ = (2 * (1 - P.q) * P.c + P.q * (2 * P.v + P.δ) +
        Real.sqrt (discriminant P.v P.δ P.c P.q)) / 2 ∧
      μ₂ = (2 * (1 - P.q) * P.c + P.q * (2 * P.v + P.δ) -
        Real.sqrt (discriminant P.v P.δ P.c P.q)) / 2 ∧
      (∀ z : ℂ, z ∈ spectrum ℂ ((crosstalk P.q * covariance P.v P.δ P.c).map (algebraMap ℝ ℂ)) ↔
        z = μ₁ ∨ z = μ₂) ∧
      0 < μ₂ ∧ μ₂ ≤ μ₁ ∧ (μ₁ = μ₂ ↔ P.δ = 0 ∧ P.q = P.v / (P.v - P.c)) ∧
      1 / 2 < P.v / (P.v - P.c) ∧ P.v / (P.v - P.c) < 1 ∧
      (P.q ≠ P.v / (P.v - P.c) → P.q * P.c + (1 - P.q) * P.v ≠ 0 ∧
        ∃ z₁ z₂ : ℝ,
          z₁ = (-(P.q * P.δ) + Real.sqrt (discriminant P.v P.δ P.c P.q)) /
            (2 * (P.q * P.c + (1 - P.q) * P.v)) ∧
          z₂ = (-(P.q * P.δ) - Real.sqrt (discriminant P.v P.δ P.c P.q)) /
            (2 * (P.q * P.c + (1 - P.q) * P.v)) ∧
          (crosstalk P.q * covariance P.v P.δ P.c) *ᵥ ![1, z₁] = μ₁ • ![1, z₁] ∧
          (crosstalk P.q * covariance P.v P.δ P.c) *ᵥ ![1, z₂] = μ₂ • ![1, z₂]) ∧
      ∀ (u : Fin 2 → ℝ) (μ t : ℝ), (crosstalk P.q * covariance P.v P.δ P.c) *ᵥ u = μ • u →
        field (crosstalk P.q) (covariance P.v P.δ P.c) (t • u) =
          (t * μ - t ^ 3 * (u ⬝ᵥ covariance P.v P.δ P.c *ᵥ u)) • u := by
  have hD := disc_nonneg P
  have hv := P.v_pos
  have hc := P.c_neg
  have hcv : -P.c < P.v := by have := P.abs_c_lt; rw [abs_lt] at this; linarith
  have hvc : 0 < P.v - P.c := by linarith
  -- β = 0 exactly at q*
  have hβ : P.q * P.c + (1 - P.q) * P.v = 0 ↔ P.q = P.v / (P.v - P.c) := by
    rw [eq_div_iff hvc.ne']
    constructor <;> intro h <;> linarith
  refine ⟨hD, (τ[P] + ρ[P]) / 2, (τ[P] - ρ[P]) / 2, rfl, rfl,
    fun z => mem_spectrum_iff (trace_eq_sum P) (det_eq_prod P) z, smaller_pos P,
    by linarith [Real.sqrt_nonneg (discriminant P.v P.δ P.c P.q)], ?_, ?_, ?_, ?_, ?_⟩
  · -- the eigenvalues coincide exactly when Δ = 0
    rw [show (τ[P] + ρ[P]) / 2 = (τ[P] - ρ[P]) / 2 ↔ ρ[P] = 0 by
      constructor <;> intro h <;> linarith, Real.sqrt_eq_zero hD, discriminant]
    have hq : 0 < 2 * P.q - 1 := by linarith [P.half_lt_q]
    constructor
    · intro h
      have h1 : (2 * P.q - 1) * P.δ ^ 2 = 0 := by
        nlinarith [sq_nonneg (2 * P.q * P.c + (1 - P.q) * (2 * P.v + P.δ)), sq_nonneg P.δ]
      have hδ : P.δ = 0 := by
        rcases mul_eq_zero.1 h1 with h2 | h2
        · linarith
        · exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 h2
      refine ⟨hδ, hβ.1 ?_⟩
      rw [hδ] at h
      nlinarith [sq_nonneg (P.q * P.c + (1 - P.q) * P.v)]
    · rintro ⟨hδ, hq'⟩
      rw [hδ]
      have := hβ.2 hq'
      nlinarith
  · rw [lt_div_iff₀ hvc]
    linarith
  · rw [div_lt_one hvc]
    linarith
  · -- eigenline slopes
    intro hq
    have hβ0 : P.q * P.c + (1 - P.q) * P.v ≠ 0 := fun h => hq (hβ.1 h)
    have e1 := slope_eigen P (σ := 1) (by norm_num) hβ0
    have e2 := slope_eigen P (σ := -1) (by norm_num) hβ0
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg] at e1 e2
    exact ⟨hβ0, _, _, rfl, rfl, e1, e2⟩
  · -- the vector field along an eigenline
    intro u μ t hu
    rw [field_apply, Matrix.mulVec_smul, hu, Matrix.mulVec_smul, dotProduct_smul,
      smul_dotProduct]
    ext i
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Equilibria and their stability for distinct eigenvalues.** For an update quality
$q \in (1/2, 1]$, a variance $v > 0$, an input bias $\delta$ and an input correlation $c < 0$ with
$|c| < v$, $|\delta| < v$ and $\det\mathbf C = v(v+\delta) - c^2 > 0$, let $\mathbf C$, with rows
$(v + \delta, c)$ and $(c, v)$, be the input covariance matrix, $\mathbf E$, with rows $(q, 1 - q)$
and $(1 - q, q)$, the crosstalk matrix, $\Delta = [2qc + (1-q)(2v+\delta)]^2 + (2q-1)\delta^2$ and
$\mu_{1,2} = \tfrac12(2(1-q)c + q(2v + \delta) \pm \sqrt\Delta)$ the eigenvalues of $\mathbf{EC}$,
and suppose they are distinct ($\delta \ne 0$ or $q \ne v/(v - c)$), so $0 < \mu_2 < \mu_1$. For
the averaged Oja rule
$\dot{\mathbf w} = \mathbf{EC}\,\mathbf w - (\mathbf w^T\mathbf C\,\mathbf w)\,\mathbf w$:

1. there are eigenvectors $\mathbf w_1$, $\mathbf w_2$ of $\mathbf{EC}$ for $\mu_1$, $\mu_2$,
   normalised by $\mathbf w_i^T\mathbf C\,\mathbf w_i = \mu_i$, and the equilibria are exactly
   $0$, $\pm\mathbf w_1$ and $\pm\mathbf w_2$;
2. the origin repels: its Jacobian $\mathbf{EC}$ has the eigenvalues $\mu_1, \mu_2 > 0$, so in the
   trace–determinant classification of planar linearizations it is an unstable node;
3. $\pm\mathbf w_1$ are hyperbolic attracting nodes: the Jacobian has the real eigenvalues
   $-2\mu_1$ and $\mu_2 - \mu_1$, both negative, so it is a stable node, and the point is locally
   exponentially stable;
4. $\pm\mathbf w_2$ are saddles: the Jacobian has the real eigenvalues
   $-2\mu_2 < 0 < \mu_1 - \mu_2$, so it is a saddle;
5. the origin and $\pm\mathbf w_2$ are unstable: for some $\varepsilon > 0$, arbitrarily close to
   the point there are initial states from which a solution reaches distance at least
   $\varepsilon$ from it in finite time.

Reading instability as escaping solution segments, as in Lyapunov's indirect method on main, is
introduced here.

Source: derived here from the repository page [Crosstalk-induced bifurcation in the two-input
Oja rule](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/mathematical-neuroscience/part-01/learning-connectivity-and-behaviour/hebbian-learning-with-crosstalk/crosstalk-induced-bifurcation-in-the-two-input-oja-rule.md),
which credits [Anca Radulescu, Paul Adams, *Hebbian crosstalk and input segregation* (Section
1.3, Lemmas 2.1 and 2.2, Section 2.1, Proposition 2.5 and Corollary 2.6)][radulescu2013hebbian]
(not read; unverified). -/
theorem equilibria_stability (P : Params) (h : ¬ (P.δ = 0 ∧ P.q = P.v / (P.v - P.c))) :
    ∃ μ₁ μ₂ : ℝ,
      μ₁ = (2 * (1 - P.q) * P.c + P.q * (2 * P.v + P.δ) +
        Real.sqrt (discriminant P.v P.δ P.c P.q)) / 2 ∧
      μ₂ = (2 * (1 - P.q) * P.c + P.q * (2 * P.v + P.δ) -
        Real.sqrt (discriminant P.v P.δ P.c P.q)) / 2 ∧ 0 < μ₂ ∧ μ₂ < μ₁ ∧
    ∃ w₁ w₂ : Fin 2 → ℝ,
      (crosstalk P.q * covariance P.v P.δ P.c) *ᵥ w₁ = μ₁ • w₁ ∧
      w₁ ⬝ᵥ covariance P.v P.δ P.c *ᵥ w₁ = μ₁ ∧
      (crosstalk P.q * covariance P.v P.δ P.c) *ᵥ w₂ = μ₂ • w₂ ∧
      w₂ ⬝ᵥ covariance P.v P.δ P.c *ᵥ w₂ = μ₂ ∧
      (∀ w, field (crosstalk P.q) (covariance P.v P.δ P.c) w = 0 ↔
        w = 0 ∨ w = w₁ ∨ w = -w₁ ∨ w = w₂ ∨ w = -w₂) ∧
      (∃ J : Matrix (Fin 2) (Fin 2) ℝ,
        HasFDerivAt (field (crosstalk P.q) (covariance P.v P.δ P.c))
          (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) 0 ∧
        (∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔ z = μ₁ ∨ z = μ₂) ∧
        linearType J.trace J.det = .unstableNode) ∧
      (∀ s ∈ ({w₁, -w₁} : Set (Fin 2 → ℝ)), (∃ J : Matrix (Fin 2) (Fin 2) ℝ,
          HasFDerivAt (field (crosstalk P.q) (covariance P.v P.δ P.c))
            (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) s ∧
          (∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
            z = (-2 * μ₁ : ℝ) ∨ z = (μ₂ - μ₁ : ℝ)) ∧
          linearType J.trace J.det = .stableNode) ∧
        MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable
          (field (crosstalk P.q) (covariance P.v P.δ P.c)) s) ∧
      (∀ s ∈ ({w₂, -w₂} : Set (Fin 2 → ℝ)), ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
          HasFDerivAt (field (crosstalk P.q) (covariance P.v P.δ P.c))
            (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) s ∧
          (∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
            z = (-2 * μ₂ : ℝ) ∨ z = (μ₁ - μ₂ : ℝ)) ∧
          linearType J.trace J.det = .saddle) ∧
      ∀ s ∈ ({0, w₂, -w₂} : Set (Fin 2 → ℝ)), ∃ ε > 0, ∀ r > 0, ∃ x₀ : Fin 2 → ℝ,
        ‖x₀ - s‖ < r ∧ ∃ T : ℝ, 0 ≤ T ∧ ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧
          (∀ t ∈ Set.Icc 0 T,
            HasDerivAt x (field (crosstalk P.q) (covariance P.v P.δ P.c) (x t)) t) ∧
          ε ≤ ‖x T - s‖ := by
  have hsplit : (τ[P] + ρ[P]) / 2 = (τ[P] - ρ[P]) / 2 ↔ P.δ = 0 ∧ P.q = P.v / (P.v - P.c) := by
    obtain ⟨-, μ₁, μ₂, rfl, rfl, -, -, -, h', -⟩ := eigenvalues_eigenlines P
    exact h'
  have hroot := det_sub_eq_zero_iff P
  have htr := trace_eq_sum P
  have hdet := det_eq_prod P
  have h2 := smaller_pos P
  set μ₁ := (τ[P] + ρ[P]) / 2 with hμ₁
  set μ₂ := (τ[P] - ρ[P]) / 2 with hμ₂
  have hne : μ₁ ≠ μ₂ := fun he => h (hsplit.1 he)
  have hlt : μ₂ < μ₁ := lt_of_le_of_ne (by
    rw [hμ₁, hμ₂]
    linarith [Real.sqrt_nonneg (discriminant P.v P.δ P.c P.q)]) (Ne.symm hne)
  -- the normalized eigenvectors
  have heig : ∀ μ, (μ = μ₁ ∨ μ = μ₂) → 0 < μ → ∃ w : Fin 2 → ℝ, w ≠ 0 ∧
      𝐀[P] *ᵥ w = μ • w ∧ w ⬝ᵥ 𝐂[P] *ᵥ w = μ := by
    intro μ hμ hpos
    obtain ⟨u, hu, hMu⟩ := Matrix.exists_mulVec_eq_zero_iff.2 ((hroot μ).2 hμ)
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMu
    have hQu := quad_pos P hu
    have hk := div_pos hpos hQu
    refine ⟨Real.sqrt (μ / (u ⬝ᵥ 𝐂[P] *ᵥ u)) • u, smul_ne_zero (Real.sqrt_pos.2 hk).ne' hu,
      by rw [Matrix.mulVec_smul, hMu, smul_comm], ?_⟩
    rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul,
      ← mul_assoc, Real.mul_self_sqrt hk.le, div_mul_cancel₀ _ hQu.ne']
  obtain ⟨w₁, hw₁, hA₁, hQ₁⟩ := heig μ₁ (Or.inl rfl) (h2.trans hlt)
  obtain ⟨w₂, hw₂, hA₂, hQ₂⟩ := heig μ₂ (Or.inr rfl) h2
  -- `EC - μᵢ` does not vanish
  have hM : ∀ μ, (μ = μ₁ ∨ μ = μ₂) →
      𝐀[P] - μ • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≠ 0 := by
    intro μ hμ hM0
    have hA' := sub_eq_zero.1 hM0
    rw [hA', Matrix.trace_fin_two] at htr
    rw [hA', Matrix.det_fin_two] at hdet
    simp at htr hdet
    rcases hμ with rfl | rfl <;> nlinarith
  have hneg : ∀ {w : Fin 2 → ℝ} {μ : ℝ}, 𝐀[P] *ᵥ w = μ • w → 𝐀[P] *ᵥ (-w) = μ • (-w) :=
    fun hw => by rw [Matrix.mulVec_neg, hw, smul_neg]
  have hQneg : ∀ {w : Fin 2 → ℝ} {μ : ℝ}, w ⬝ᵥ 𝐂[P] *ᵥ w = μ → -w ⬝ᵥ 𝐂[P] *ᵥ -w = μ :=
    fun hw => by rw [quad_neg, hw]
  have L₁ := linearization P hw₁ hA₁ hQ₁ htr
  have L₁' := linearization P (neg_ne_zero.2 hw₁) (hneg hA₁) (hQneg hQ₁) htr
  have L₂ := linearization P hw₂ hA₂ hQ₂ (by rw [htr, add_comm])
  have L₂' := linearization P (neg_ne_zero.2 hw₂) (hneg hA₂) (hQneg hQ₂) (by rw [htr, add_comm])
  have hC1 := contDiff_field P.v P.δ P.c P.q
  have hD0 := hasFDerivAt_field P.v P.δ P.c P.q 0
  rw [jac_zero] at hD0
  have hspec0 := mem_spectrum_iff htr hdet
  have hf0 : 𝐅[P] 0 = 0 := by rw [field_apply]; simp
  refine ⟨μ₁, μ₂, rfl, rfl, h2, hlt, w₁, w₂, hA₁, hQ₁, hA₂, hQ₂, fun w => ⟨fun hw => ?_, ?_⟩,
    ⟨_, hD0, hspec0, (linearType_of_trace_det htr hdet).2.2.1 (h2.trans hlt) h2⟩, ?_, ?_, ?_⟩
  · -- every equilibrium is one of the five
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    rw [field_apply, sub_eq_zero] at hw
    have hQw := quad_pos P hw0
    have hμw : (𝐀[P] - (w ⬝ᵥ 𝐂[P] *ᵥ w) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det = 0 := by
      rw [← Matrix.exists_mulVec_eq_zero_iff]
      exact ⟨w, hw0, by rw [Matrix.sub_mulVec, hw, Matrix.smul_mulVec, Matrix.one_mulVec,
        sub_self]⟩
    rcases (hroot _).1 hμw with he | he
    · rcases eq_or_eq_neg P (hM _ (Or.inl rfl)) (h2.trans hlt) hw₁ hA₁ hQ₁ (he ▸ hw) he with
        h' | h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
    · rcases eq_or_eq_neg P (hM _ (Or.inr rfl)) h2 hw₂ hA₂ hQ₂ (he ▸ hw) he with h' | h'
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  · rintro (rfl | rfl | rfl | rfl | rfl)
    · exact hf0
    · exact L₁.1
    · exact L₁'.1
    · exact L₂.1
    · exact L₂'.1
  · -- the attracting nodes
    have key : ∀ {s : Fin 2 → ℝ}, 𝐅[P] s = 0 →
        HasFDerivAt (𝐅[P]) (LinearMap.toContinuousLinearMap
          (Matrix.toLin' (jac P.v P.δ P.c P.q s))) s →
        (∀ z : ℂ, z ∈ spectrum ℂ ((jac P.v P.δ P.c P.q s).map (algebraMap ℝ ℂ)) ↔
          z = (-2 * μ₁ : ℝ) ∨ z = (μ₂ - μ₁ : ℝ)) →
        (jac P.v P.δ P.c P.q s).trace = -2 * μ₁ + (μ₂ - μ₁) →
        (jac P.v P.δ P.c P.q s).det = -2 * μ₁ * (μ₂ - μ₁) →
        (∃ J : Matrix (Fin 2) (Fin 2) ℝ,
          HasFDerivAt (𝐅[P]) (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) s ∧
          (∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
            z = (-2 * μ₁ : ℝ) ∨ z = (μ₂ - μ₁ : ℝ)) ∧
          linearType J.trace J.det = .stableNode) ∧
        MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable (𝐅[P]) s := by
      intro s hf hD hsp htrJ hdetJ
      refine ⟨⟨_, hD, hsp, (linearType_of_trace_det htrJ hdetJ).1 (by linarith) (by linarith)⟩,
        MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt hf hD
          fun z hz => ?_⟩
      rcases (hsp z).1 hz with rfl | rfl <;> simp only [Complex.ofReal_re] <;> linarith
    rintro s (rfl | rfl)
    · exact key L₁.1 L₁.2.1 L₁.2.2.1 L₁.2.2.2.1 L₁.2.2.2.2
    · exact key L₁'.1 L₁'.2.1 L₁'.2.2.1 L₁'.2.2.2.1 L₁'.2.2.2.2
  · rintro s (rfl | rfl)
    · exact ⟨_, L₂.2.1, L₂.2.2.1, (linearType_of_trace_det L₂.2.2.2.1 L₂.2.2.2.2).2.1
        (mul_neg_of_neg_of_pos (by linarith) (by linarith))⟩
    · exact ⟨_, L₂'.2.1, L₂'.2.2.1, (linearType_of_trace_det L₂'.2.2.2.1 L₂'.2.2.2.2).2.1
        (mul_neg_of_neg_of_pos (by linarith) (by linarith))⟩
  · -- instability of the origin and of the saddles
    rintro s (rfl | rfl | rfl)
    · exact MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt hf0 hC1
        hD0 ⟨μ₁, (hspec0 _).2 (Or.inl rfl), by simp only [Complex.ofReal_re]; linarith⟩
    · exact MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt L₂.1 hC1
        L₂.2.1 ⟨_, (L₂.2.2.1 _).2 (Or.inr rfl), by simp only [Complex.ofReal_re]; linarith⟩
    · exact MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt L₂'.1
        hC1 L₂'.2.1 ⟨_, (L₂'.2.2.1 _).2 (Or.inr rfl), by simp only [Complex.ofReal_re]; linarith⟩

/-- **The crosstalk-induced bifurcation for unbiased inputs.** For an update quality
$q \in (1/2, 1]$, a variance $v > 0$, unbiased inputs ($\delta = 0$) and an input correlation
$c < 0$ with $|c| < v$, let $\mathbf C$, with rows $(v, c)$ and $(c, v)$, be the input covariance
matrix, $\mathbf E$, with rows $(q, 1 - q)$ and $(1 - q, q)$, the crosstalk matrix and
$q^* = v/(v - c)$, and consider the averaged Oja rule
$\dot{\mathbf w} = \mathbf{EC}\,\mathbf w - (\mathbf w^T\mathbf C\,\mathbf w)\,\mathbf w$.
Let $\mathbf s = \sqrt{2q - 1}\,(1, -1)/\sqrt 2$, on the line $w_2 = -w_1$ with Euclidean norm
$\sqrt{2q - 1}$, and $\mathbf u = (1, 1)/\sqrt 2$, on the line $w_2 = w_1$ with Euclidean norm $1$.

1. $\mathbf s$ and $\mathbf u$ are eigenvectors of $\mathbf{EC}$ for $(2q-1)(v-c)$ and $v + c$,
   and $\pm\mathbf s$, $\pm\mathbf u$ are equilibria. At $\pm\mathbf s$ the Jacobian has the
   eigenvalues $-2(2q-1)(v-c)$ and $v + c - (2q-1)(v-c)$; at $\pm\mathbf u$, $-2(v+c)$ and
   $(2q-1)(v-c) - (v+c)$.
2. Little crosstalk, $q > q^*$: $(2q-1)(v-c) > v + c$, the segregated pair $\pm\mathbf s$ is
   locally exponentially stable and its Jacobian is a stable node in the trace–determinant
   classification of planar linearizations, and the pair $\pm\mathbf u$ is unstable with a saddle
   Jacobian.
3. Strong crosstalk, $q < q^*$: $(2q-1)(v-c) < v + c$, the unsegregated pair $\pm\mathbf u$ is
   locally exponentially stable with a stable-node Jacobian, and the pair $\pm\mathbf s$ is
   unstable with a saddle Jacobian.
4. At $q = q^*$: $\mathbf{EC} = (v + c)I$; every line through the origin is invariant, the vector
   field at $t\mathbf w$ being $(t(v+c) - t^3\,\mathbf w^T\mathbf C\,\mathbf w)\,\mathbf w$; the
   equilibria are the origin and the ellipse $\mathbf w^T\mathbf C\,\mathbf w = v + c$, which
   meets the line through $\mathbf w \ne 0$ at the two points $t\mathbf w$ with
   $t^2 = (v + c)/\mathbf w^T\mathbf C\,\mathbf w$; at each point of the ellipse the Jacobian has
   the eigenvalues $-2(v + c) < 0$ and $0$, so it is degenerate in that classification.

Reading "segregated" as lying on $w_2 = -w_1$, "half-stable" through the Jacobian eigenvalues
$-2(v+c)$ and $0$, and instability as escaping solution segments, as in Lyapunov's indirect method
on main, is introduced here.

Source: derived here from the repository page [Crosstalk-induced bifurcation in the two-input
Oja rule](https://github.com/facebookresearch/atlas-lean/blob/c9d567d5bb8fe078e5c2518fac2f20294e517544/graph/roadmap/Biology/mathematical-neuroscience/part-01/learning-connectivity-and-behaviour/hebbian-learning-with-crosstalk/crosstalk-induced-bifurcation-in-the-two-input-oja-rule.md),
which credits [Anca Radulescu, Paul Adams, *Hebbian crosstalk and input segregation* (Section
1.3, Lemmas 2.1 and 2.2, Section 2.1, Proposition 2.5 and Corollary 2.6)][radulescu2013hebbian]
(not read; unverified). -/
theorem unbiased_bifurcation (P : Params) (hδ : P.δ = 0) :
    ∃ s u : Fin 2 → ℝ,
      s = ![Real.sqrt (2 * P.q - 1) / Real.sqrt 2, -(Real.sqrt (2 * P.q - 1) / Real.sqrt 2)] ∧
      u = ![1 / Real.sqrt 2, 1 / Real.sqrt 2] ∧
      s 0 ^ 2 + s 1 ^ 2 = 2 * P.q - 1 ∧ u 0 ^ 2 + u 1 ^ 2 = 1 ∧
      (crosstalk P.q * covariance P.v P.δ P.c) *ᵥ s = ((2 * P.q - 1) * (P.v - P.c)) • s ∧
      (crosstalk P.q * covariance P.v P.δ P.c) *ᵥ u = (P.v + P.c) • u ∧
      (∀ w ∈ ({s, -s, u, -u} : Set (Fin 2 → ℝ)),
        field (crosstalk P.q) (covariance P.v P.δ P.c) w = 0) ∧
      (∀ w ∈ ({s, -s} : Set (Fin 2 → ℝ)), ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
        HasFDerivAt (field (crosstalk P.q) (covariance P.v P.δ P.c))
          (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) w ∧
        ∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
          z = (-2 * ((2 * P.q - 1) * (P.v - P.c)) : ℝ) ∨
          z = (P.v + P.c - (2 * P.q - 1) * (P.v - P.c) : ℝ)) ∧
      (∀ w ∈ ({u, -u} : Set (Fin 2 → ℝ)), ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
        HasFDerivAt (field (crosstalk P.q) (covariance P.v P.δ P.c))
          (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) w ∧
        ∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
          z = (-2 * (P.v + P.c) : ℝ) ∨ z = ((2 * P.q - 1) * (P.v - P.c) - (P.v + P.c) : ℝ)) ∧
      (P.v / (P.v - P.c) < P.q → P.v + P.c < (2 * P.q - 1) * (P.v - P.c) ∧
        (∀ w ∈ ({s, -s} : Set (Fin 2 → ℝ)),
          MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable
            (field (crosstalk P.q) (covariance P.v P.δ P.c)) w ∧
          ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
            HasFDerivAt (field (crosstalk P.q) (covariance P.v P.δ P.c))
              (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) w ∧
            linearType J.trace J.det = .stableNode) ∧
        ∀ w ∈ ({u, -u} : Set (Fin 2 → ℝ)), (∃ ε > 0, ∀ r > 0, ∃ x₀ : Fin 2 → ℝ,
          ‖x₀ - w‖ < r ∧ ∃ T : ℝ, 0 ≤ T ∧ ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧
            (∀ t ∈ Set.Icc 0 T,
              HasDerivAt x (field (crosstalk P.q) (covariance P.v P.δ P.c) (x t)) t) ∧
            ε ≤ ‖x T - w‖) ∧
          ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
            HasFDerivAt (field (crosstalk P.q) (covariance P.v P.δ P.c))
              (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) w ∧
            linearType J.trace J.det = .saddle) ∧
      (P.q < P.v / (P.v - P.c) → (2 * P.q - 1) * (P.v - P.c) < P.v + P.c ∧
        (∀ w ∈ ({u, -u} : Set (Fin 2 → ℝ)),
          MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable
            (field (crosstalk P.q) (covariance P.v P.δ P.c)) w ∧
          ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
            HasFDerivAt (field (crosstalk P.q) (covariance P.v P.δ P.c))
              (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) w ∧
            linearType J.trace J.det = .stableNode) ∧
        ∀ w ∈ ({s, -s} : Set (Fin 2 → ℝ)), (∃ ε > 0, ∀ r > 0, ∃ x₀ : Fin 2 → ℝ,
          ‖x₀ - w‖ < r ∧ ∃ T : ℝ, 0 ≤ T ∧ ∃ x : ℝ → Fin 2 → ℝ, x 0 = x₀ ∧
            (∀ t ∈ Set.Icc 0 T,
              HasDerivAt x (field (crosstalk P.q) (covariance P.v P.δ P.c) (x t)) t) ∧
            ε ≤ ‖x T - w‖) ∧
          ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
            HasFDerivAt (field (crosstalk P.q) (covariance P.v P.δ P.c))
              (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) w ∧
            linearType J.trace J.det = .saddle) ∧
      (P.q = P.v / (P.v - P.c) →
        (crosstalk P.q * covariance P.v P.δ P.c) = (P.v + P.c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ∧
        (∀ (w : Fin 2 → ℝ) (t : ℝ), field (crosstalk P.q) (covariance P.v P.δ P.c) (t • w) =
          (t * (P.v + P.c) - t ^ 3 * (w ⬝ᵥ covariance P.v P.δ P.c *ᵥ w)) • w) ∧
        (∀ w, field (crosstalk P.q) (covariance P.v P.δ P.c) w = 0 ↔
          w = 0 ∨ w ⬝ᵥ covariance P.v P.δ P.c *ᵥ w = P.v + P.c) ∧
        (∀ w : Fin 2 → ℝ, w ≠ 0 → ∀ t : ℝ, t ≠ 0 →
          (field (crosstalk P.q) (covariance P.v P.δ P.c) (t • w) = 0 ↔
            t ^ 2 = (P.v + P.c) / (w ⬝ᵥ covariance P.v P.δ P.c *ᵥ w))) ∧
        ∀ w, w ⬝ᵥ covariance P.v P.δ P.c *ᵥ w = P.v + P.c → ∃ J : Matrix (Fin 2) (Fin 2) ℝ,
          HasFDerivAt (field (crosstalk P.q) (covariance P.v P.δ P.c))
            (LinearMap.toContinuousLinearMap (Matrix.toLin' J)) w ∧
          (∀ z : ℂ, z ∈ spectrum ℂ (J.map (algebraMap ℝ ℂ)) ↔
            z = (-2 * (P.v + P.c) : ℝ) ∨ z = 0) ∧
          linearType J.trace J.det = .degenerate) := by
  have hq := P.half_lt_q
  have hv := P.v_pos
  have hc := P.c_neg
  have hcv : -P.c < P.v := by have := P.abs_c_lt; rw [abs_lt] at this; linarith
  have hvc : 0 < P.v - P.c := by linarith
  have hvpc : 0 < P.v + P.c := by linarith
  have h2q : 0 < 2 * P.q - 1 := by linarith
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsqq : Real.sqrt (2 * P.q - 1) ^ 2 = 2 * P.q - 1 := Real.sq_sqrt h2q.le
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have ha : 0 < Real.sqrt (2 * P.q - 1) / Real.sqrt 2 := div_pos (Real.sqrt_pos.2 h2q) hs2
  have hb : 0 < 1 / Real.sqrt 2 := div_pos one_pos hs2
  have ha2 : (Real.sqrt (2 * P.q - 1) / Real.sqrt 2) ^ 2 = (2 * P.q - 1) / 2 := by
    rw [div_pow, hsqq, hsq2]
  have hb2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hsq2]
  generalize Real.sqrt (2 * P.q - 1) / Real.sqrt 2 = a at ha ha2 ⊢
  generalize 1 / Real.sqrt 2 = b at hb hb2 ⊢
  have hEC : 𝐀[P] = !![P.q * P.v + (1 - P.q) * P.c, P.q * P.c + (1 - P.q) * P.v;
      (1 - P.q) * P.v + P.q * P.c, (1 - P.q) * P.c + P.q * P.v] := by
    rw [ec_eq, hδ, add_zero]
  have hQ : ∀ w : Fin 2 → ℝ,
      w ⬝ᵥ 𝐂[P] *ᵥ w = P.v * w 0 ^ 2 + 2 * P.c * w 0 * w 1 + P.v * w 1 ^ 2 := by
    intro w
    rw [quad_eq, hδ, add_zero]
  have htr : 𝐀[P].trace = (2 * P.q - 1) * (P.v - P.c) + (P.v + P.c) := by
    rw [hEC, Matrix.trace_fin_two]
    simp
    ring
  have htr' : 𝐀[P].trace = (P.v + P.c) + (2 * P.q - 1) * (P.v - P.c) := by rw [htr]; ring
  refine ⟨![a, -a], ![b, b], rfl, rfl, ?_⟩
  set s : Fin 2 → ℝ := ![a, -a] with hs
  set u : Fin 2 → ℝ := ![b, b] with hu
  have hs0 : s ≠ 0 := fun h => ha.ne' (by simpa [hs] using congrFun h 0)
  have hu0 : u ≠ 0 := fun h => hb.ne' (by simpa [hu] using congrFun h 0)
  have hAs : 𝐀[P] *ᵥ s = ((2 * P.q - 1) * (P.v - P.c)) • s := by
    rw [hEC, hs]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hAu : 𝐀[P] *ᵥ u = (P.v + P.c) • u := by
    rw [hEC, hu]
    ext i
    fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  have hQs : s ⬝ᵥ 𝐂[P] *ᵥ s = (2 * P.q - 1) * (P.v - P.c) := by
    rw [hQ, hs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (2 * (P.v - P.c)) * ha2
  have hQu : u ⬝ᵥ 𝐂[P] *ᵥ u = P.v + P.c := by
    rw [hQ, hu]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (2 * (P.v + P.c)) * hb2
  have hneg : ∀ {w : Fin 2 → ℝ} {μ : ℝ}, 𝐀[P] *ᵥ w = μ • w → 𝐀[P] *ᵥ (-w) = μ • (-w) :=
    fun hw => by rw [Matrix.mulVec_neg, hw, smul_neg]
  have hQneg : ∀ {w : Fin 2 → ℝ} {μ : ℝ}, w ⬝ᵥ 𝐂[P] *ᵥ w = μ → -w ⬝ᵥ 𝐂[P] *ᵥ -w = μ :=
    fun hw => by rw [quad_neg, hw]
  have Ls := linearization P hs0 hAs hQs htr
  have Ls' := linearization P (neg_ne_zero.2 hs0) (hneg hAs) (hQneg hQs) htr
  have Lu := linearization P hu0 hAu hQu htr'
  have Lu' := linearization P (neg_ne_zero.2 hu0) (hneg hAu) (hQneg hQu) htr'
  have hC1 := contDiff_field P.v P.δ P.c P.q
  have hμ : 0 < (2 * P.q - 1) * (P.v - P.c) := mul_pos h2q hvc
  refine ⟨?_, ?_, hAs, hAu, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hs]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 2 * ha2
  · rw [hu]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination 2 * hb2
  · rintro w (rfl | rfl | rfl | rfl)
    · exact Ls.1
    · exact Ls'.1
    · exact Lu.1
    · exact Lu'.1
  · rintro w (rfl | rfl)
    · exact ⟨_, Ls.2.1, Ls.2.2.1⟩
    · exact ⟨_, Ls'.2.1, Ls'.2.2.1⟩
  · rintro w (rfl | rfl)
    · exact ⟨_, Lu.2.1, Lu.2.2.1⟩
    · exact ⟨_, Lu'.2.1, Lu'.2.2.1⟩
  · -- little crosstalk
    intro hgt
    rw [div_lt_iff₀ hvc] at hgt
    have hlt : P.v + P.c < (2 * P.q - 1) * (P.v - P.c) := by nlinarith
    refine ⟨hlt, ?_, ?_⟩
    · rintro w (rfl | rfl)
      · refine ⟨MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt
          Ls.1 Ls.2.1 fun z hz => ?_, _, Ls.2.1,
          (linearType_of_trace_det Ls.2.2.2.1 Ls.2.2.2.2).1 (by linarith) (by linarith)⟩
        rcases (Ls.2.2.1 z).1 hz with rfl | rfl <;> simp only [Complex.ofReal_re] <;> linarith
      · refine ⟨MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt
          Ls'.1 Ls'.2.1 fun z hz => ?_, _, Ls'.2.1,
          (linearType_of_trace_det Ls'.2.2.2.1 Ls'.2.2.2.2).1 (by linarith) (by linarith)⟩
        rcases (Ls'.2.2.1 z).1 hz with rfl | rfl <;> simp only [Complex.ofReal_re] <;> linarith
    · rintro w (rfl | rfl)
      · exact ⟨MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt Lu.1
          hC1 Lu.2.1 ⟨_, (Lu.2.2.1 _).2 (Or.inr rfl), by simp only [Complex.ofReal_re]; linarith⟩,
          _, Lu.2.1, (linearType_of_trace_det Lu.2.2.2.1 Lu.2.2.2.2).2.1
            (mul_neg_of_neg_of_pos (by linarith) (by linarith))⟩
      · exact ⟨MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt Lu'.1
          hC1 Lu'.2.1 ⟨_, (Lu'.2.2.1 _).2 (Or.inr rfl), by simp only [Complex.ofReal_re]; linarith⟩,
          _, Lu'.2.1, (linearType_of_trace_det Lu'.2.2.2.1 Lu'.2.2.2.2).2.1
            (mul_neg_of_neg_of_pos (by linarith) (by linarith))⟩
  · -- strong crosstalk
    intro hlt'
    rw [lt_div_iff₀ hvc] at hlt'
    have hlt : (2 * P.q - 1) * (P.v - P.c) < P.v + P.c := by nlinarith
    refine ⟨hlt, ?_, ?_⟩
    · rintro w (rfl | rfl)
      · refine ⟨MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt
          Lu.1 Lu.2.1 fun z hz => ?_, _, Lu.2.1,
          (linearType_of_trace_det Lu.2.2.2.1 Lu.2.2.2.2).1 (by linarith) (by linarith)⟩
        rcases (Lu.2.2.1 z).1 hz with rfl | rfl <;> simp only [Complex.ofReal_re] <;> linarith
      · refine ⟨MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt
          Lu'.1 Lu'.2.1 fun z hz => ?_, _, Lu'.2.1,
          (linearType_of_trace_det Lu'.2.2.2.1 Lu'.2.2.2.2).1 (by linarith) (by linarith)⟩
        rcases (Lu'.2.2.1 z).1 hz with rfl | rfl <;> simp only [Complex.ofReal_re] <;> linarith
    · rintro w (rfl | rfl)
      · exact ⟨MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt Ls.1
          hC1 Ls.2.1 ⟨_, (Ls.2.2.1 _).2 (Or.inr rfl), by simp only [Complex.ofReal_re]; linarith⟩,
          _, Ls.2.1, (linearType_of_trace_det Ls.2.2.2.1 Ls.2.2.2.2).2.1
            (mul_neg_of_neg_of_pos (by linarith) (by linarith))⟩
      · exact ⟨MathlibExt.Analysis.ODE.LinearizedInstability.exists_unstable_of_hasFDerivAt Ls'.1
          hC1 Ls'.2.1 ⟨_, (Ls'.2.2.1 _).2 (Or.inr rfl), by simp only [Complex.ofReal_re]; linarith⟩,
          _, Ls'.2.1, (linearType_of_trace_det Ls'.2.2.2.1 Ls'.2.2.2.2).2.1
            (mul_neg_of_neg_of_pos (by linarith) (by linarith))⟩
  · -- the critical quality
    intro heq
    have hqq : P.q * (P.v - P.c) = P.v := by rw [heq]; field_simp
    have e1 : P.q * P.v + (1 - P.q) * P.c = P.v + P.c := by linear_combination hqq
    have e2 : P.q * P.c + (1 - P.q) * P.v = 0 := by linear_combination (-1 : ℝ) * hqq
    have e3 : (1 - P.q) * P.v + P.q * P.c = 0 := by linear_combination (-1 : ℝ) * hqq
    have e4 : (1 - P.q) * P.c + P.q * P.v = P.v + P.c := by linear_combination hqq
    have hA1 : 𝐀[P] = (P.v + P.c) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      rw [hEC, e1, e2, e3, e4]
      ext i j
      fin_cases i <;> fin_cases j <;> simp
    have hF : ∀ w : Fin 2 → ℝ, 𝐅[P] w = ((P.v + P.c) - w ⬝ᵥ 𝐂[P] *ᵥ w) • w := by
      intro w
      rw [field_apply, hA1, Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul]
    have hline : ∀ (w : Fin 2 → ℝ) (t : ℝ),
        𝐅[P] (t • w) = (t * (P.v + P.c) - t ^ 3 * (w ⬝ᵥ 𝐂[P] *ᵥ w)) • w := by
      intro w t
      rw [hF, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct]
      ext i
      simp only [Pi.smul_apply, smul_eq_mul]
      ring
    have htr2 : 𝐀[P].trace = (P.v + P.c) + (P.v + P.c) := by
      rw [hA1, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
      push_cast
      ring
    refine ⟨hA1, hline, fun w => ?_, fun w hw t ht => ?_, fun w hw => ?_⟩
    · rw [hF, smul_eq_zero, sub_eq_zero]
      constructor
      · rintro (h | h)
        · exact Or.inr h.symm
        · exact Or.inl h
      · rintro (h | h)
        · exact Or.inr h
        · exact Or.inl h.symm
    · have hQw := quad_pos P hw
      rw [hline, smul_eq_zero, or_iff_left hw, eq_div_iff hQw.ne']
      constructor
      · intro h
        have h' : t * ((P.v + P.c) - t ^ 2 * (w ⬝ᵥ 𝐂[P] *ᵥ w)) = 0 := by linear_combination h
        rcases mul_eq_zero.1 h' with h'' | h''
        · exact absurd h'' ht
        · linarith
      · intro h
        linear_combination (-t) * h
    · have hw0 : w ≠ 0 := by
        rintro rfl
        simp at hw
        linarith
      have hAw : 𝐀[P] *ᵥ w = (P.v + P.c) • w := by
        rw [hA1, Matrix.smul_mulVec, Matrix.one_mulVec]
      have L := linearization P hw0 hAw hw htr2
      refine ⟨_, L.2.1, fun z => ?_, (linearType_of_trace_det L.2.2.2.1 L.2.2.2.2).2.2.2 (by ring)⟩
      rw [L.2.2.1 z, sub_self, Complex.ofReal_zero]

end Domains.Biology.Neuroscience.OjaCrosstalk
