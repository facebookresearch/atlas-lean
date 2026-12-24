/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.Calculus.Jacobian
public import MathlibExt.Analysis.ODE.PolyhedralInvariant
public import MathlibExt.LinearAlgebra.Matrix.MMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
import Domains.Biology.Dynamics.PlanarStability
import Domains.Biology.Epidemiology.NextGenerationMatrix
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Topology.Order.IntermediateValue

/-!
# Forest–grass–fire mean-field model: the grassland steady state and forest invasion

The nonspatial mean-field limit of a spatial stochastic forest-fire model tracks the cover
fractions $F, G, B, A$ of forest, grass, burning and ash on the plane $F + G + B + A = 1$. On
the face $F = 0$, with $A = 1 - G - B$, it reduces to a planar grassland subsystem. This file
defines the system, its reduction to the coordinates $(F, G, B)$ and the grassland subsystem.
For positive $\gamma, q, \beta_G$ and a continuously differentiable grass flammability
$\Phi_G$ that is nondecreasing on $[0, 1]$ and positive on $(0, 1]$, with no condition on the
other rates or on the forest flammability $\Phi_F$, it proves that the grassland triangle is
forward invariant, that the grassland subsystem has exactly one steady state there (a
grass–burning–ash state with all three covers positive and $\bar G < q / \beta_G$), that this
state is linearly stable within $F = 0$, and that it is linearly stable in the full system,
written in the coordinates $(F, G, B)$, exactly when the forest invasion inequality holds.

## Main definitions

* `Params`: the rates $\varphi_G, \varphi_A, \beta_F, \beta_G, \mu, q, \gamma$ and the
  flammabilities $\Phi_G, \Phi_F$.
* `Params.field`: the four-variable vector field; `Params.reducedField`: its form in the
  coordinates $(F, G, B)$ with $A = 1 - F - G - B$; `Params.grassField`: the grassland subsystem.

The grassland triangle $G, B \ge 0$, $G + B \le 1$ is the solid simplex
`MathlibExt.Analysis.ODE.solidSimplex (Fin 2)`.

## Main results

* `grassland_steadyState_and_forest_invasion`: for $\gamma, q, \beta_G > 0$ and $\Phi_G$
  continuously differentiable, nondecreasing on $[0, 1]$ and positive on $(0, 1]$, forward
  invariance of the grassland triangle, the unique steady state there, its linear stability
  within $F = 0$ and the forest invasion criterion.

## Implementation notes

Linear stability means that the Jacobian matrix (`MetaMathlibExt.jacobianMatrix`, the matrix of
first partial derivatives) is Hurwitz (`Matrix.IsHurwitz`): each of its complex eigenvalues has
negative real part. The proofs use `MathlibExt.Analysis.ODE.mapsTo_polyhedron`,
`MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos` and
`MathlibExt.Biology.Epidemiology.NextGenerationMatrix.isHurwitz_fromBlocks_zero₁₂_iff`.

## References

* [K. Shen, S. Levin and D. D. Patterson, *Spatial modeling of forest-savanna bistability:
  Impacts of fire dynamics and timescale separation* (§2.2, eq. (3); §3.1, eq. (4),
  Propositions 1–3, Theorem 1; Appendix A) (not read; unverified)][shen2025forestsavanna].
-/

@[expose] public section

namespace Domains.Biology.Ecology.ForestGrassFireMeanField

open Set Matrix MetaMathlibExt MathlibExt.Analysis.ODE

/-- **Parameters of the forest–grass–fire mean-field model.** Seven real rates: the forest
seeding rates $\varphi_G$ into grass and $\varphi_A$ into ash, the fire-spread rates $\beta_F$
into forest and $\beta_G$ into grass, the non-fire forest mortality rate $\mu$ (forest reverting
to grass), the fire quenching rate $q$ and the ash-to-grass recovery rate $\gamma$; and two real
functions of grass cover, the flammabilities $\Phi_G$ of grass and $\Phi_F$ of forest
(spontaneous ignition rates). No sign or regularity condition is imposed here.

Source: introduced here, for the parameters of [K. Shen, S. Levin and D. D. Patterson,
*Spatial modeling of forest-savanna bistability: Impacts of fire dynamics and timescale
separation* (§2.1, Table 1, p. 5; §2.2, eq. (3), p. 10)
(not read; unverified)][shen2025forestsavanna]; there the seven rates are positive
(§2.1, p. 6; Table 2, p. 8) (not read; unverified), and $\Phi_G, \Phi_F$ are smooth sigmoidal maps
from $\mathbb{R}^+$ to $\mathbb{R}^+$ (§2.1, pp. 5–6) (not read; unverified). -/
structure Params where
  /-- Forest seeding rate into grass. -/
  φG : ℝ
  /-- Forest seeding rate into ash. -/
  φA : ℝ
  /-- Fire-spread rate into forest. -/
  βF : ℝ
  /-- Fire-spread rate into grass. -/
  βG : ℝ
  /-- Non-fire forest mortality rate. -/
  μ : ℝ
  /-- Fire quenching rate. -/
  q : ℝ
  /-- Ash-to-grass recovery rate. -/
  γ : ℝ
  /-- Grass flammability, a function of grass cover. -/
  ΦG : ℝ → ℝ
  /-- Forest flammability, a function of grass cover. -/
  ΦF : ℝ → ℝ

namespace Params

variable (P : Params)

/-- **The forest–grass–fire mean-field vector field.** For arbitrary real rates $\varphi_G,
\varphi_A, \beta_F, \beta_G, \mu, q, \gamma$ and arbitrary real functions $\Phi_G, \Phi_F$
(the flammabilities, functions of grass cover), the map sending the cover fractions
$(F, G, B, A) \in \mathbb{R}^4$ of forest, grass, burning and ash to
$(\dot F, \dot G, \dot B, \dot A)$, where

$$\begin{aligned}
\dot F &= (\varphi_G G + \varphi_A A) F - \beta_F B F - \Phi_F(G) F - \mu F,\\
\dot G &= \gamma A + \mu F - \varphi_G F G - \Phi_G(G) G - \beta_G B G,\\
\dot B &= \Phi_G(G) G + \Phi_F(G) F + (\beta_G G + \beta_F F) B - q B,\\
\dot A &= q B - \gamma A - \varphi_A F A.
\end{aligned}$$

Source: introduced here, for the vector field of [K. Shen, S. Levin and D. D. Patterson,
*Spatial modeling of forest-savanna bistability: Impacts of fire dynamics and timescale
separation* (§2.2, eq. (3), p. 10) (not read; unverified)][shen2025forestsavanna], where it is
written for positive rates (§2.1, p. 6; Table 2, p. 8) (not read; unverified) and for smooth
sigmoidal flammabilities $\Phi_G, \Phi_F$ from $\mathbb{R}^+$ to $\mathbb{R}^+$ (§2.1, pp. 5–6)
(not read; unverified). -/
def field (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![(P.φG * x 1 + P.φA * x 3) * x 0 - P.βF * x 2 * x 0 - P.ΦF (x 1) * x 0 - P.μ * x 0,
    P.γ * x 3 + P.μ * x 0 - P.φG * x 0 * x 1 - P.ΦG (x 1) * x 1 - P.βG * x 2 * x 1,
    P.ΦG (x 1) * x 1 + P.ΦF (x 1) * x 0 + (P.βG * x 1 + P.βF * x 0) * x 2 - P.q * x 2,
    P.q * x 2 - P.γ * x 3 - P.φA * x 0 * x 3]

/-- **The forest–grass–fire vector field on the plane $F + G + B + A = 1$.** For arbitrary real
rates $\varphi_G, \varphi_A, \beta_F, \beta_G, \mu, q, \gamma$ and arbitrary real functions
$\Phi_G, \Phi_F$ (the flammabilities), the map sending $(F, G, B) \in \mathbb{R}^3$ to the first
three components $(\dot F, \dot G, \dot B)$ of the forest–grass–fire mean-field vector field at
$(F, G, B, 1 - F - G - B)$:

$$\begin{aligned}
\dot F &= (\varphi_G G + \varphi_A (1 - F - G - B)) F - \beta_F B F - \Phi_F(G) F
  - \mu F,\\
\dot G &= \gamma (1 - F - G - B) + \mu F - \varphi_G F G - \Phi_G(G) G - \beta_G B G,\\
\dot B &= \Phi_G(G) G + \Phi_F(G) F + (\beta_G G + \beta_F F) B - q B.
\end{aligned}$$

Source: introduced here, for the reduced vector field of [K. Shen, S. Levin and
D. D. Patterson, *Spatial modeling of forest-savanna bistability: Impacts of fire dynamics and
timescale separation* (§2.2, eq. (3), p. 10; proof of Proposition 3, p. 12)
(not read; unverified)][shen2025forestsavanna], where it is written for positive rates
(§2.1, p. 6; Table 2, p. 8) (not read; unverified) and for smooth sigmoidal flammabilities
$\Phi_G, \Phi_F$ from $\mathbb{R}^+$ to $\mathbb{R}^+$ (§2.1, pp. 5–6) (not read; unverified). -/
def reducedField (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  fun i => P.field ![y 0, y 1, y 2, 1 - y 0 - y 1 - y 2] i.castSucc

/-- **The grassland subsystem of the forest–grass–fire model.** For arbitrary real rates
$\beta_G, q, \gamma$ and an arbitrary real function $\Phi_G$ (the grass flammability), the map
sending $(G, B) \in \mathbb{R}^2$ to $(\dot G, \dot B)$, where

$$\dot G = \gamma (1 - G - B) - \Phi_G(G) G - \beta_G B G, \qquad
\dot B = \Phi_G(G) G + \beta_G G B - q B;$$

these are the grass and burning components of the forest–grass–fire mean-field system with no
forest, $F = 0$, and ash $A = 1 - G - B$.

Source: introduced here, for the grassland subsystem of [K. Shen, S. Levin and
D. D. Patterson, *Spatial modeling of forest-savanna bistability: Impacts of fire dynamics and
timescale separation* (§3.1, eq. (4), p. 11) (not read; unverified)][shen2025forestsavanna], where
it is written for positive rates $\beta_G, q, \gamma$ (§2.1, p. 6; Table 2, p. 8)
(not read; unverified) and for a smooth sigmoidal grass flammability $\Phi_G$ from $\mathbb{R}^+$
to $\mathbb{R}^+$ (§2.1, pp. 5–6) (not read; unverified). -/
def grassField (z : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![P.γ * (1 - z 0 - z 1) - P.ΦG (z 0) * z 0 - P.βG * z 1 * z 0,
    P.ΦG (z 0) * z 0 + P.βG * z 0 * z 1 - P.q * z 1]

end Params

variable {P : Params}

/-! ### Forward invariance of the grassland triangle -/

/-- The grassland triangle is the polyhedron of the three inequalities `-G ≤ 0`, `-B ≤ 0` and
`G + B ≤ 1`. -/
private lemma solidSimplex_fin_two_eq_polyhedron :
    solidSimplex (Fin 2) = polyhedron
      ![-(ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ),
        -(ContinuousLinearMap.proj 1 : (Fin 2 → ℝ) →L[ℝ] ℝ),
        (ContinuousLinearMap.proj 0 : (Fin 2 → ℝ) →L[ℝ] ℝ) + ContinuousLinearMap.proj 1]
      ![0, 0, 1] := by
  ext x
  simp only [solidSimplex, polyhedron, Set.mem_ofPred_eq, Fin.sum_univ_two, Fin.forall_fin_succ,
    Fin.isValue]
  simp [and_assoc]

private lemma contDiff_grassField (hΦ : ContDiff ℝ 1 P.ΦG) : ContDiff ℝ 1 P.grassField := by
  have h0 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => z 0) := contDiff_pi.mp contDiff_id 0
  have h1 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => z 1) := contDiff_pi.mp contDiff_id 1
  have hΦ0 : ContDiff ℝ 1 (fun z : Fin 2 → ℝ => P.ΦG (z 0)) := hΦ.comp h0
  refine contDiff_pi.2 fun i => ?_
  fin_cases i
  · exact ((contDiff_const.mul ((contDiff_const.sub h0).sub h1)).sub (hΦ0.mul h0)).sub
      ((contDiff_const.mul h1).mul h0)
  · exact ((hΦ0.mul h0).add ((contDiff_const.mul h0).mul h1)).sub (contDiff_const.mul h1)

/-! ### Jacobian matrices -/

private lemma jacobianMatrix_eq_of_hasDerivAt {m n : ℕ} {f : (Fin m → ℝ) → Fin n → ℝ}
    {x : Fin m → ℝ} {M : Matrix (Fin n) (Fin m) ℝ}
    (h : ∀ i j, HasDerivAt (fun t : ℝ => f (x + t • Pi.single j 1) i) (M i j) 0) :
    jacobianMatrix f x = M := by
  ext i j
  rw [jacobianMatrix_apply]
  exact (h i j).deriv

/-- The Jacobian matrix of the grassland field at `z`, when `Φ_G` has derivative `d` at `z 0`. -/
private lemma jacobianMatrix_grassField {z : Fin 2 → ℝ} {d : ℝ} (hd : HasDerivAt P.ΦG d (z 0)) :
    jacobianMatrix P.grassField z =
      !![-P.γ - (d * z 0 + P.ΦG (z 0)) - P.βG * z 1, -P.γ - P.βG * z 0;
        d * z 0 + P.ΦG (z 0) + P.βG * z 1, P.βG * z 0 - P.q] := by
  have hd' : HasDerivAt (fun t => P.ΦG (z 0 + t)) d 0 :=
    HasDerivAt.comp_const_add (z 0) 0 (by rwa [add_zero])
  have hl : HasDerivAt (fun t : ℝ => z 0 + t) 1 0 := (hasDerivAt_id 0).const_add (z 0)
  have hl' : HasDerivAt (fun t : ℝ => z 1 + t) 1 0 := (hasDerivAt_id 0).const_add (z 1)
  apply jacobianMatrix_eq_of_hasDerivAt
  intro i j
  fin_cases i <;> fin_cases j
  · have h : HasDerivAt (fun t => P.γ * (1 - (z 0 + t) - z 1) - P.ΦG (z 0 + t) * (z 0 + t) -
        P.βG * z 1 * (z 0 + t)) (P.γ * (0 - 1 - 0) - (d * (z 0 + 0) + P.ΦG (z 0 + 0) * 1) -
        P.βG * z 1 * 1) 0 :=
      ((((hasDerivAt_const _ _).sub hl).sub (hasDerivAt_const _ _)).const_mul _).sub
        (hd'.mul hl) |>.sub (hl.const_mul _)
    convert h using 1
    · funext t; simp [Params.grassField]
    · simp
  · have h : HasDerivAt (fun t => P.γ * (1 - z 0 - (z 1 + t)) - P.ΦG (z 0) * z 0 -
        P.βG * (z 1 + t) * z 0) (P.γ * (0 - 0 - 1) - 0 - P.βG * 1 * z 0) 0 :=
      ((((hasDerivAt_const _ _).sub (hasDerivAt_const _ _)).sub hl').const_mul _).sub
        (hasDerivAt_const _ _) |>.sub ((hl'.const_mul _).mul_const _)
    convert h using 1
    · funext t; simp [Params.grassField]
    · simp
  · have h : HasDerivAt (fun t => P.ΦG (z 0 + t) * (z 0 + t) + P.βG * (z 0 + t) * z 1 -
        P.q * z 1) ((d * (z 0 + 0) + P.ΦG (z 0 + 0) * 1) + P.βG * 1 * z 1 - 0) 0 :=
      ((hd'.mul hl).add ((hl.const_mul _).mul_const _)).sub (hasDerivAt_const _ _)
    convert h using 1
    · funext t; simp [Params.grassField]
    · simp
  · have h : HasDerivAt (fun t => P.ΦG (z 0) * z 0 + P.βG * z 0 * (z 1 + t) - P.q * (z 1 + t))
        (0 + P.βG * z 0 * 1 - P.q * 1) 0 :=
      ((hasDerivAt_const _ _).add (hl'.const_mul _)).sub (hl'.const_mul _)
    convert h using 1
    · funext t; simp [Params.grassField]
    · simp

/-! ### The grassland steady state -/

/-- The steady-state function `G ↦ Φ_G(G) G (γ + q) - γ (1 - G) (q - β_G G)` of grass cover, for
an arbitrary grass flammability `Φ_G`. -/
private def stK (P : Params) (G : ℝ) : ℝ :=
  P.ΦG G * G * (P.γ + P.q) - P.γ * (1 - G) * (P.q - P.βG * G)

-- Steady states of the grassland field in the triangle are the zeros of `stK` on
-- `[0, min 1 (q / β_G)]`; there `stK` is continuous and strictly increasing, negative at `0` and
-- positive at the right end, so it has exactly one zero.
private lemma stK_strictMonoOn (hγ : 0 < P.γ) (hq : 0 < P.q) (hβG : 0 < P.βG)
    (hmono : MonotoneOn P.ΦG (Icc 0 1)) (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < P.ΦG x) :
    StrictMonoOn (stK P) (Icc 0 (min 1 (P.q / P.βG))) := by
  intro x hx y hy hxy
  have hy1 : y ≤ 1 := hy.2.trans (min_le_left _ _)
  have hyq : P.βG * y ≤ P.q := by
    have := hy.2.trans (min_le_right _ _)
    rwa [le_div_iff₀ hβG, mul_comm] at this
  have hx0 : 0 ≤ x := hx.1
  have hy0 : 0 < y := hx0.trans_lt hxy
  have hΦy : 0 < P.ΦG y := hpos y ⟨hy0, hy1⟩
  have hΦxy : P.ΦG x ≤ P.ΦG y := hmono ⟨hx0, hxy.le.trans hy1⟩ ⟨hy0.le, hy1⟩ hxy.le
  have h1 : P.ΦG x * x ≤ P.ΦG y * x := mul_le_mul_of_nonneg_right hΦxy hx0
  have h2 : P.ΦG y * x < P.ΦG y * y := mul_lt_mul_of_pos_left hxy hΦy
  have h3 : (1 - y) * (P.q - P.βG * y) ≤ (1 - x) * (P.q - P.βG * x) :=
    mul_le_mul (by linarith) (by nlinarith) (by linarith) (by linarith)
  unfold stK
  nlinarith [mul_lt_mul_of_pos_right (h1.trans_lt h2) (add_pos hγ hq),
    mul_le_mul_of_nonneg_left h3 hγ.le]

private lemma exists_stK_eq_zero (hγ : 0 < P.γ) (hq : 0 < P.q) (hβG : 0 < P.βG)
    (hΦ : Continuous P.ΦG) (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < P.ΦG x) :
    ∃ c ∈ Ioo 0 (min 1 (P.q / P.βG)), stK P c = 0 := by
  set m := min 1 (P.q / P.βG) with hm_def
  have hm : 0 < m := lt_min one_pos (div_pos hq hβG)
  have hm1 : m ≤ 1 := min_le_left _ _
  have hcont : ContinuousOn (stK P) (Icc 0 m) := by
    unfold stK
    fun_prop
  have h0 : stK P 0 < 0 := by
    simp only [stK]
    nlinarith [mul_pos hγ hq]
  have hzero : (1 - m) * (P.q - P.βG * m) = 0 := by
    rcases le_total 1 (P.q / P.βG) with h | h
    · rw [show m = 1 from min_eq_left h]; ring
    · rw [show m = P.q / P.βG from min_eq_right h]
      field_simp
      ring
  have hmpos : 0 < stK P m := by
    have hΦm := hpos m ⟨hm, hm1⟩
    have : stK P m = P.ΦG m * m * (P.γ + P.q) := by
      simp only [stK]
      linear_combination -P.γ * hzero
    rw [this]
    exact mul_pos (mul_pos hΦm hm) (add_pos hγ hq)
  obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc hm.le hcont ⟨h0.le, hmpos.le⟩
  refine ⟨c, ⟨lt_of_le_of_ne hc.1 ?_, lt_of_le_of_ne hc.2 ?_⟩, hc0⟩
  · rintro rfl; linarith
  · rintro rfl; linarith

/-! ### Linear stability -/

private lemma isHurwitz_iff_re_neg_of_fin_one (c : ℝ) :
    (c • (1 : Matrix (Fin 1) (Fin 1) ℝ)).IsHurwitz ↔ c < 0 := by
  refine ⟨fun h => ?_, isHurwitz_smul_one⟩
  have := h (c : ℂ) (by rw [spectrum_smul_one]; exact Set.mem_singleton _)
  simpa using this

private lemma isHurwitz_submatrix_equiv {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (M : Matrix ι ι ℝ) (e : κ ≃ ι) :
    (M.submatrix e e).IsHurwitz ↔ M.IsHurwitz := by
  have h : spectrum ℂ ((M.submatrix e e).map (algebraMap ℝ ℂ)) =
      spectrum ℂ (M.map (algebraMap ℝ ℂ)) := by
    rw [← Matrix.submatrix_map]
    exact AlgEquiv.spectrum_eq (Matrix.reindexAlgEquiv ℂ ℂ e.symm) _
  simp only [Matrix.IsHurwitz, h]

/-- A real `3 × 3` matrix whose first row vanishes off the diagonal is Hurwitz exactly when its
first diagonal entry is negative and its lower-right `2 × 2` block is Hurwitz. -/
private lemma isHurwitz_iff_of_row_zero (M : Matrix (Fin 3) (Fin 3) ℝ) (h01 : M 0 1 = 0)
    (h02 : M 0 2 = 0) :
    M.IsHurwitz ↔ M 0 0 < 0 ∧ (M.submatrix Fin.succ Fin.succ).IsHurwitz := by
  set N := M.submatrix (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3)
    (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin 3)
  have h12 : N.toBlocks₁₂ = 0 := by
    ext i j
    fin_cases i; fin_cases j
    · exact h01
    · exact h02
  have h11 : N.toBlocks₁₁ = M 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
    rfl
  have h22 : N.toBlocks₂₂ = M.submatrix Fin.succ Fin.succ := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [← isHurwitz_submatrix_equiv M (finSumFinEquiv : Fin 1 ⊕ Fin 2 ≃ Fin (1 + 2))]
  change N.IsHurwitz ↔ _
  rw [← N.fromBlocks_toBlocks, h12,
    MathlibExt.Biology.Epidemiology.NextGenerationMatrix.isHurwitz_fromBlocks_zero₁₂_iff, h11,
    h22, isHurwitz_iff_re_neg_of_fin_one]

/-! ### The main theorem -/

/-- **Grassland steady state and forest invasion criterion.** Let
$\varphi_G, \varphi_A, \beta_F, \mu \in \mathbb{R}$ and let $\Phi_F : \mathbb{R} \to \mathbb{R}$
be any function; let $\gamma, q, \beta_G > 0$; and let $\Phi_G : \mathbb{R} \to \mathbb{R}$ be
continuously differentiable, nondecreasing on $[0, 1]$ and positive on $(0, 1]$. The cover
fractions $F, G, B, A$ of forest, grass, burning and ash follow the forest–grass–fire mean-field
system

$$\begin{aligned}
\dot F &= (\varphi_G G + \varphi_A A) F - \beta_F B F - \Phi_F(G) F - \mu F,\\
\dot G &= \gamma A + \mu F - \varphi_G F G - \Phi_G(G) G - \beta_G B G,\\
\dot B &= \Phi_G(G) G + \Phi_F(G) F + (\beta_G G + \beta_F F) B - q B,\\
\dot A &= q B - \gamma A - \varphi_A F A
\end{aligned}$$

on the plane $F + G + B + A = 1$, written in the coordinates $(F, G, B)$, with
$A = 1 - F - G - B$ in the first three equations. With no forest, $F = 0$, these become the
grassland subsystem

$$\dot G = \gamma (1 - G - B) - \Phi_G(G) G - \beta_G B G, \qquad
\dot B = \Phi_G(G) G + \beta_G G B - q B.$$

Let $T$ be the triangle of points $(G, B)$ with $G \ge 0$, $B \ge 0$ and $G + B \le 1$, and for
$G \ne 0$ let

$$R(G) = (1 - G) \frac{\gamma q}{\gamma + q} \left(\frac{1}{G} - \frac{\beta_G}{q}\right).$$

Then:

1. *Forward invariance.* For every $t_1 \in \mathbb{R}$, every solution
   $t \mapsto (G(t), B(t))$ of the grassland subsystem on $[0, t_1]$ (with one-sided derivatives
   at the end points) that starts in $T$ stays in $T$ on $[0, t_1]$.
2. *A unique grass–burning–ash steady state.* Exactly one point $(\bar G, \bar B)$ of $T$ is a
   steady state of the grassland subsystem. It has $\bar G > 0$, $\bar B > 0$,
   $\bar A = 1 - \bar G - \bar B > 0$ and $\bar G < q / \beta_G$, and it solves the
   steady-state equation $\Phi_G(\bar G) = R(\bar G)$.
3. *Stability within $F = 0$.* The Jacobian matrix of the grassland subsystem at
   $(\bar G, \bar B)$ is Hurwitz: each of its complex eigenvalues has negative real part.
4. *Forest invasion criterion.* The steady state is stable to invasion by forest, that is, the
   Jacobian matrix of the system in the coordinates $(F, G, B)$ at $(0, \bar G, \bar B)$ is
   Hurwitz, if and only if
   $\beta_F \bar B + \Phi_F(\bar G) + \mu > \varphi_G \bar G + \varphi_A \bar A$.

Jacobian matrices are matrices of first-order partial derivatives, all of which exist at the
points used.

Source: [K. Shen, S. Levin and D. D. Patterson, *Spatial modeling of forest-savanna bistability:
Impacts of fire dynamics and timescale separation* (§2.2, eq. (3), p. 10; §3.1, eq. (4),
Propositions 1 and 2, p. 11; §3.1.1, Theorem 1 and Proposition 3, pp. 11–12; Appendix A,
pp. 24–25) (not read; unverified)][shen2025forestsavanna], where the rates are positive
(§2.1, p. 6; Table 2, p. 8) (not read; unverified) and $\Phi_G, \Phi_F$ are smooth sigmoidal maps
from $\mathbb{R}^+$ to $\mathbb{R}^+$ approximating increasing step functions (§2.1, pp. 5–6)
(not read; unverified), and where the proof of Proposition 2 uses that $\Phi_G$ is positive on
$(0, 1]$ (Appendix A, p. 24) (not read; unverified); derived here: the statement for
a continuously differentiable $\Phi_G$ that is only nondecreasing on $[0, 1]$ and positive on
$(0, 1]$, for arbitrary real $\varphi_G, \varphi_A, \beta_F, \mu$ and an arbitrary function
$\Phi_F$, and the uniqueness among all steady states in $T$. -/
theorem grassland_steadyState_and_forest_invasion (P : Params) (hγ : 0 < P.γ) (hq : 0 < P.q)
    (hβG : 0 < P.βG) (hΦ : ContDiff ℝ 1 P.ΦG) (hmono : MonotoneOn P.ΦG (Icc 0 1))
    (hpos : ∀ x ∈ Ioc (0 : ℝ) 1, 0 < P.ΦG x) :
    (∀ t₁ : ℝ, ∀ z : ℝ → Fin 2 → ℝ,
      (∀ t ∈ Icc 0 t₁, HasDerivWithinAt z (P.grassField (z t)) (Icc 0 t₁) t) →
      z 0 ∈ solidSimplex (Fin 2) → ∀ t ∈ Icc 0 t₁, z t ∈ solidSimplex (Fin 2)) ∧
    ∃ s : Fin 2 → ℝ, (∀ z ∈ solidSimplex (Fin 2), P.grassField z = 0 ↔ z = s) ∧
      0 < s 0 ∧ 0 < s 1 ∧ s 0 + s 1 < 1 ∧ s 0 < P.q / P.βG ∧
      P.ΦG (s 0) = (1 - s 0) * (P.γ * P.q / (P.γ + P.q)) * (1 / s 0 - P.βG / P.q) ∧
      (jacobianMatrix P.grassField s).IsHurwitz ∧
      ((jacobianMatrix P.reducedField ![0, s 0, s 1]).IsHurwitz ↔
        P.φG * s 0 + P.φA * (1 - s 0 - s 1) < P.βF * s 1 + P.ΦF (s 0) + P.μ) := by
  refine ⟨fun t₁ z hz hz0 t ht => ?_, ?_⟩
  -- Forward invariance: the triangle is a polyhedron (`solidSimplex_fin_two_eq_polyhedron`), and
  -- the grassland field is `C¹`, hence locally Lipschitz, and points into it on each face, so
  -- `mapsTo_polyhedron` applies.
  · rw [solidSimplex_fin_two_eq_polyhedron] at hz0 ⊢
    refine mapsTo_polyhedron (contDiff_grassField hΦ).locallyLipschitz (fun x hx k hk => ?_) hz
      hz0 ht
    have hx0 : 0 ≤ x 0 := by simpa using hx 0
    have hx1 : 0 ≤ x 1 := by simpa using hx 1
    have hx2 : x 0 + x 1 ≤ 1 := by simpa using hx 2
    have hv0 : P.grassField x 0 = P.γ * (1 - x 0 - x 1) - P.ΦG (x 0) * x 0 - P.βG * x 1 * x 0 :=
      rfl
    have hv1 : P.grassField x 1 = P.ΦG (x 0) * x 0 + P.βG * x 0 * x 1 - P.q * x 1 := rfl
    fin_cases k
    · -- the face `G = 0`
      have e : x 0 = 0 := by simpa using hk
      simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero, neg_apply,
        ContinuousLinearMap.proj_apply, neg_nonpos, hv0, e]
      nlinarith
    · -- the face `B = 0`
      have e : x 1 = 0 := by simpa using hk
      simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        neg_apply, ContinuousLinearMap.proj_apply, neg_nonpos, hv1, e]
      rcases hx0.eq_or_lt with h | h
      · rw [← h]; simp
      · have := hpos (x 0) ⟨h, by linarith⟩
        nlinarith
    · -- the face `G + B = 1`
      have e : x 0 + x 1 = 1 := by simpa using hk
      simp only [Fin.reduceFinMk, Fin.isValue, Matrix.cons_val, add_apply,
        ContinuousLinearMap.proj_apply, hv0, hv1]
      nlinarith
  -- The steady state: the zero `c` of `stK` and `b = γ (1 - c) / (γ + q)`.
  obtain ⟨c, hc, hc0⟩ := exists_stK_eq_zero hγ hq hβG hΦ.continuous hpos
  have hc1 : c < 1 := hc.2.trans_le (min_le_left _ _)
  have hcq : c < P.q / P.βG := hc.2.trans_le (min_le_right _ _)
  have hcq' : P.βG * c < P.q := by rwa [lt_div_iff₀ hβG, mul_comm] at hcq
  have hγq : 0 < P.γ + P.q := add_pos hγ hq
  set b := P.γ * (1 - c) / (P.γ + P.q) with hb
  have hb0 : 0 < b := div_pos (mul_pos hγ (by linarith)) hγq
  have hbq : b * (P.γ + P.q) = P.γ * (1 - c) := by rw [hb]; field_simp
  have hΦc : P.ΦG c * c = b * (P.q - P.βG * c) := by
    have h : P.ΦG c * c * (P.γ + P.q) = b * (P.q - P.βG * c) * (P.γ + P.q) := by
      simp only [stK] at hc0
      linear_combination hc0 - (P.q - P.βG * c) * hbq
    exact mul_right_cancel₀ hγq.ne' h
  set s : Fin 2 → ℝ := ![c, b] with hs
  have hsteady : P.grassField s = 0 := by
    ext i
    fin_cases i
    · simp only [Params.grassField, s, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.zero_eta, Fin.isValue, Pi.zero_apply]
      linear_combination -hbq - hΦc
    · simp only [Params.grassField, s, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.mk_one, Fin.isValue, Pi.zero_apply]
      linear_combination hΦc
  have hd : HasDerivAt P.ΦG (deriv P.ΦG c) c := (hΦ.differentiable one_ne_zero c).hasDerivAt
  have hd0 : 0 ≤ deriv P.ΦG c := by
    have h := hmono.derivWithin_nonneg (x := c)
    rwa [derivWithin_of_mem_nhds (Icc_mem_nhds hc.1 hc1)] at h
  have hJ2 := jacobianMatrix_grassField (P := P) (z := s) hd
  have hΦpos : 0 < P.ΦG c := hpos c ⟨hc.1, hc1.le⟩
  -- The `2 × 2` Jacobian at the steady state has negative trace and positive determinant
  -- `γ (q - β_G Ḡ) + a (γ + q)` with `a = Φ_G'(Ḡ) Ḡ + Φ_G(Ḡ) + β_G B̄ > 0`, so it is Hurwitz.
  have hJ2H : (jacobianMatrix P.grassField s).IsHurwitz := by
    rw [hJ2, MathlibExt.Biology.Dynamics.PlanarStability.isHurwitz_iff_trace_neg_and_det_pos,
      Matrix.trace_fin_two_of, Matrix.det_fin_two_of]
    have ha : 0 < deriv P.ΦG c * c + P.ΦG c + P.βG * b := by
      have := mul_nonneg hd0 hc.1.le
      have := mul_pos hβG hb0
      linarith
    simp only [s, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor
    · nlinarith
    · nlinarith [mul_pos hγ (sub_pos.2 hcq'), mul_pos ha hγq]
  refine ⟨s, fun z hz => ⟨fun hzero => ?_, fun h => h ▸ hsteady⟩, hc.1, hb0, ?_, hcq, ?_,
    hJ2H, ?_⟩
  · obtain ⟨hnn, hsum⟩ := hz
    have hz0 : 0 ≤ z 0 := hnn 0
    have hz1 : 0 ≤ z 1 := hnn 1
    have hz2 : z 0 + z 1 ≤ 1 := by simpa [Fin.sum_univ_two] using hsum
    have E0 : P.γ * (1 - z 0 - z 1) - P.ΦG (z 0) * z 0 - P.βG * z 1 * z 0 = 0 :=
      congrFun hzero 0
    have E1 : P.ΦG (z 0) * z 0 + P.βG * z 0 * z 1 - P.q * z 1 = 0 := congrFun hzero 1
    have S : z 1 * (P.γ + P.q) = P.γ * (1 - z 0) := by linear_combination -(E0 + E1)
    have hK : stK P (z 0) = 0 := by
      simp only [stK]
      linear_combination (P.γ + P.q) * E1 + (P.q - P.βG * z 0) * S
    have hz0q : z 0 ≤ P.q / P.βG := by
      by_contra hcon
      push Not at hcon
      have hβz : P.q < P.βG * z 0 := by rwa [div_lt_iff₀ hβG, mul_comm] at hcon
      have hzpos : 0 < z 0 := (div_pos hq hβG).trans hcon
      have hΦz := hpos (z 0) ⟨hzpos, by linarith⟩
      nlinarith [mul_pos hΦz hzpos, mul_nonneg hz1 (sub_nonneg.2 hβz.le)]
    have hzc : z 0 = c :=
      (stK_strictMonoOn hγ hq hβG hmono hpos).injOn ⟨hz0, le_min (by linarith) hz0q⟩
        ⟨hc.1.le, hc.2.le⟩ (hK.trans hc0.symm)
    have hz1b : z 1 = b := by
      rw [hb, eq_div_iff hγq.ne', ← hzc]
      linear_combination S
    ext i
    fin_cases i
    · simpa [s] using hzc
    · simpa [s] using hz1b
  · change c + b < 1
    have h : (1 - c - b) * (P.γ + P.q) = (1 - c) * P.q := by linear_combination -hbq
    nlinarith [mul_pos (sub_pos.2 hc1) hq]
  · change P.ΦG c = (1 - c) * (P.γ * P.q / (P.γ + P.q)) * (1 / c - P.βG / P.q)
    have hc0' : c ≠ 0 := hc.1.ne'
    have hq0 : P.q ≠ 0 := hq.ne'
    have hγq0 : P.γ + P.q ≠ 0 := hγq.ne'
    have h : (1 - c) * (P.γ * P.q / (P.γ + P.q)) * (1 / c - P.βG / P.q) =
        b * (P.q - P.βG * c) / c := by
      rw [hb]
      field_simp
    rw [h, ← hΦc, mul_div_cancel_right₀ _ hc0']
  -- The `3 × 3` Jacobian at `(0, Ḡ, B̄)` has first row `(λ_F, 0, 0)`, with `λ_F` the forest rate
  -- `φ_G Ḡ + φ_A Ā - β_F B̄ - Φ_F(Ḡ) - μ`, and the grassland Jacobian as its lower-right block, so
  -- it is Hurwitz exactly when `λ_F < 0`.
  · have hrow0 : jacobianMatrix P.reducedField ![0, s 0, s 1] 0 0 =
        P.φG * c + P.φA * (1 - c - b) - P.βF * b - P.ΦF c - P.μ := by
      rw [jacobianMatrix_apply]
      have hfun : (fun t : ℝ => P.reducedField (![0, s 0, s 1] + t • Pi.single 0 1) 0) =
          fun t => (P.φG * c + P.φA * (1 - c - b) - P.βF * b - P.ΦF c - P.μ) * t -
            P.φA * (t * t) := by
        funext t
        simp [Params.reducedField, Params.field, s]
        ring
      rw [hfun]
      have h : HasDerivAt (fun t : ℝ =>
          (P.φG * c + P.φA * (1 - c - b) - P.βF * b - P.ΦF c - P.μ) * t - P.φA * (t * t))
          ((P.φG * c + P.φA * (1 - c - b) - P.βF * b - P.ΦF c - P.μ) * 1 -
            P.φA * (1 * 0 + 0 * 1)) 0 :=
        ((hasDerivAt_id' 0).const_mul _).sub
          (((hasDerivAt_id' 0).mul (hasDerivAt_id' 0)).const_mul P.φA)
      rw [h.deriv]
      ring
    have hrow1 : jacobianMatrix P.reducedField ![0, s 0, s 1] 0 1 = 0 := by
      rw [jacobianMatrix_apply]
      have hfun : (fun t : ℝ => P.reducedField (![0, s 0, s 1] + t • Pi.single 1 1) 0) =
          fun _ => 0 := by
        funext t
        simp [Params.reducedField, Params.field]
      rw [hfun, deriv_const]
    have hrow2 : jacobianMatrix P.reducedField ![0, s 0, s 1] 0 2 = 0 := by
      rw [jacobianMatrix_apply]
      have hfun : (fun t : ℝ => P.reducedField (![0, s 0, s 1] + t • Pi.single 2 1) 0) =
          fun _ => 0 := by
        funext t
        simp [Params.reducedField, Params.field]
      rw [hfun, deriv_const]
    have hblock : (jacobianMatrix P.reducedField ![0, s 0, s 1]).submatrix Fin.succ Fin.succ =
        jacobianMatrix P.grassField s := by
      ext i j
      simp only [Matrix.submatrix_apply]
      rw [jacobianMatrix_apply, jacobianMatrix_apply]
      congr 1
      funext t
      fin_cases i <;> fin_cases j <;>
        simp [Params.reducedField, Params.field, Params.grassField, s]
    rw [isHurwitz_iff_of_row_zero _ hrow1 hrow2, hblock, hrow0]
    simp only [hJ2H, and_true, s, Matrix.cons_val_zero, Matrix.cons_val_one]
    constructor <;> intro h <;> linarith

end Domains.Biology.Ecology.ForestGrassFireMeanField
