/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationDynamics.StageStructuredWolbachia
public import MathlibExt.Analysis.ODE.LocalExponentialStability
import MathlibExt.Analysis.ODE.LinearizedStabilityExistence
import MathlibExt.LinearAlgebra.Matrix.MetzlerGershgorin
import MathlibExt.LinearAlgebra.Matrix.TriangularHurwitz
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Invasion threshold and bistability in a stage-structured Wolbachia model

For the stage-structured Wolbachia model of
`Domains.Biology.PopulationDynamics.StageStructuredWolbachia.field`, this file linearizes the
vector field at its two boundary equilibria and proves
`Domains.Biology.PopulationDynamics.StageStructuredWolbachia.invasion_threshold_and_bistability`:

* the infection-free equilibrium is nonnegative and nonzero exactly when `G0u > 1`, and the
  complete-infection equilibrium exactly when `G0w > 1`; when the maternal transmission fraction
  is `1` the latter is an equilibrium, and when it is less than `1` the only equilibrium with no
  uninfected mosquitoes is the zero state;
* when `G0u > 1`, the Jacobian matrix at the infection-free equilibrium has the block form
  `[[F - V, 0], [C, D]]` with `F = newInfections`, `V = transitions`, and `R₀ = R0 F V` equals
  `G0w / G0u`;
* if `G0u > 1` and `R₀ < 1`, the infection-free equilibrium is locally exponentially stable;
* if the maternal transmission fraction is `1` and `G0w > 1`, the complete-infection equilibrium
  is locally exponentially stable;
* if the maternal transmission fraction is `1` and `R₀ < 1 < G0w`, then `G0u > G0w` and both
  boundary equilibria are locally exponentially stable.

Stability is `MathlibExt.Analysis.ODE.IsLocallyExponentiallyStable`, which is relative to forward
solutions (`MathlibExt.Analysis.ODE.IsForwardSolution`), so each stability statement also gives a
radius within which every initial state starts a forward solution.
-/

public section

namespace Domains.Biology.PopulationDynamics.StageStructuredWolbachia

open Matrix
open MathlibExt.Analysis.ODE (IsForwardSolution IsLocallyExponentiallyStable)
open MathlibExt.Biology.Epidemiology.NextGenerationMatrix (R0 isHurwitz_sub_iff_R0_lt_one
  isHurwitz_fromBlocks_zero₁₂_iff globalSolution_decay_of_R0_lt_one)

variable (p : Parameters)

/-! ### The Jacobian matrix -/

-- The four blocks of the Jacobian matrix of the field at a state with `M_u + M_w ≠ 0`: infected
-- rows and columns, infected rows and uninfected columns, uninfected rows and infected columns,
-- and uninfected rows and columns.
private noncomputable def jacA (x : Fin 4 ⊕ Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(p.δ + p.μew), 0, p.vw * p.φw, 0;
    p.δ * (1 - (x (.inl 1) + x (.inr 1)) / p.Kl), -(p.δ * x (.inl 0) / p.Kl) - (p.ψ + p.μl), 0, 0;
    0, p.bf * p.ψ, -p.μfw, 0;
    0, p.bm * p.ψ, 0, -p.μmw]

private noncomputable def jacB (x : Fin 4 ⊕ Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 0; 0, -(p.δ * x (.inl 0) / p.Kl), 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

private noncomputable def jacC (x : Fin 4 ⊕ Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, p.φw * (1 - p.vw),
      -(p.φu * x (.inr 2) * x (.inr 3) / (x (.inr 3) + x (.inl 3)) ^ 2);
    0, -(p.δ * x (.inr 0) / p.Kl), 0, 0; 0, 0, 0, 0; 0, 0, 0, 0]

private noncomputable def jacD (x : Fin 4 ⊕ Fin 4 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-(p.δ + p.μeu), 0, p.φu * (x (.inr 3) / (x (.inr 3) + x (.inl 3))),
      p.φu * x (.inr 2) * x (.inl 3) / (x (.inr 3) + x (.inl 3)) ^ 2;
    p.δ * (1 - (x (.inl 1) + x (.inr 1)) / p.Kl), -(p.δ * x (.inr 0) / p.Kl) - (p.ψ + p.μl), 0, 0;
    0, p.bf * p.ψ, -p.μfu, 0;
    0, p.bm * p.ψ, 0, -p.μmu]

private theorem hasFDerivAt_field {x : Fin 4 ⊕ Fin 4 → ℝ} (hS : x (.inr 3) + x (.inl 3) ≠ 0) :
    HasFDerivAt (field p) (LinearMap.toContinuousLinearMap
      (toLin' (fromBlocks (jacA p x) (jacB p x) (jacC p x) (jacD p x)))) x := by
  have wE := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl 0 : Fin 4 ⊕ Fin 4) x
  have wL := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl 1 : Fin 4 ⊕ Fin 4) x
  have wF := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl 2 : Fin 4 ⊕ Fin 4) x
  have wM := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inl 3 : Fin 4 ⊕ Fin 4) x
  have uE := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr 0 : Fin 4 ⊕ Fin 4) x
  have uL := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr 1 : Fin 4 ⊕ Fin 4) x
  have uF := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr 2 : Fin 4 ⊕ Fin 4) x
  have uM := hasFDerivAt_apply (𝕜 := ℝ) (Sum.inr 3 : Fin 4 ⊕ Fin 4) x
  have hK := p.Kl_pos.ne'
  -- the crowding factor `1 - (L_w + L_u) / K_l`
  have hcrowd := HasFDerivAt.const_sub
    (HasFDerivAt.mul_const (HasFDerivAt.add wL uL) p.Kl⁻¹) (1 : ℝ)
  -- the mating probability `M_u / (M_u + M_w)`
  have hmate := HasFDerivAt.mul uM
    ((hasDerivAt_inv hS).comp_hasFDerivAt x (HasFDerivAt.add uM wM))
  rw [hasFDerivAt_pi']
  rintro (i | i) <;> fin_cases i
  · have hd := HasFDerivAt.sub (HasFDerivAt.const_mul wF (p.vw * p.φw))
      (HasFDerivAt.const_mul wE (p.δ + p.μew))
    convert hd using 1
    · funext y; simp [field_inl]
    · ext v
      simp [jacA, jacB, fromBlocks_mulVec, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      ring
  · have hd := HasFDerivAt.sub (HasFDerivAt.mul (HasFDerivAt.const_mul hcrowd p.δ) wE)
      (HasFDerivAt.const_mul wL (p.ψ + p.μl))
    convert hd using 1
    · funext y; simp [field_inl, div_eq_mul_inv]
    · ext v
      simp [jacA, jacB, fromBlocks_mulVec, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      field_simp
      ring
  · have hd := HasFDerivAt.sub (HasFDerivAt.const_mul wL (p.bf * p.ψ))
      (HasFDerivAt.const_mul wF p.μfw)
    convert hd using 1
    · funext y; simp [field_inl]
    · ext v
      simp [jacA, jacB, fromBlocks_mulVec, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      ring
  · have hd := HasFDerivAt.sub (HasFDerivAt.const_mul wL (p.bm * p.ψ))
      (HasFDerivAt.const_mul wM p.μmw)
    convert hd using 1
    · funext y; simp [field_inl]
    · ext v
      simp [jacA, jacB, fromBlocks_mulVec, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      ring
  · have hd := HasFDerivAt.sub (HasFDerivAt.add
      (HasFDerivAt.mul (HasFDerivAt.const_mul hmate p.φu) uF)
      (HasFDerivAt.const_mul wF (p.φw * (1 - p.vw)))) (HasFDerivAt.const_mul uE (p.δ + p.μeu))
    convert hd using 1
    · funext y; simp [field_inr, div_eq_mul_inv]
    · ext v
      simp [jacC, jacD, fromBlocks_mulVec, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      field_simp
      ring
  · have hd := HasFDerivAt.sub (HasFDerivAt.mul (HasFDerivAt.const_mul hcrowd p.δ) uE)
      (HasFDerivAt.const_mul uL (p.ψ + p.μl))
    convert hd using 1
    · funext y; simp [field_inr, div_eq_mul_inv]
    · ext v
      simp [jacC, jacD, fromBlocks_mulVec, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      field_simp
      ring
  · have hd := HasFDerivAt.sub (HasFDerivAt.const_mul uL (p.bf * p.ψ))
      (HasFDerivAt.const_mul uF p.μfu)
    convert hd using 1
    · funext y; simp [field_inr]
    · ext v
      simp [jacC, jacD, fromBlocks_mulVec, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      ring
  · have hd := HasFDerivAt.sub (HasFDerivAt.const_mul uL (p.bm * p.ψ))
      (HasFDerivAt.const_mul uM p.μmu)
    convert hd using 1
    · funext y; simp [field_inr]
    · ext v
      simp [jacC, jacD, fromBlocks_mulVec, Matrix.toLin'_apply, dotProduct, Fin.sum_univ_four]
      ring

-- The field is `C¹` wherever `M_u + M_w ≠ 0`, which holds at both boundary equilibria; this is what
-- `exists_solution_and_decay_of_contDiffAt` needs to produce nearby forward solutions.
private theorem contDiffAt_field {x : Fin 4 ⊕ Fin 4 → ℝ} (hS : x (.inr 3) + x (.inl 3) ≠ 0) :
    ContDiffAt ℝ 1 (field p) x := by
  rw [contDiffAt_pi]
  rintro (i | i) <;> fin_cases i <;>
    simp only [field_inl, field_inr, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    fun_prop (disch := exact hS)

/-! ### Hurwitz blocks -/

-- A Metzler matrix (nonnegative off-diagonal entries) mapping a positive vector to a negative one
-- is Hurwitz: conjugating by the diagonal matrix of that vector gives a Metzler matrix with
-- negative row sums and the same characteristic polynomial. Main's `isHurwitz_of_sum_row_neg`
-- needs negative row sums, which the stage blocks below need not have, so it is applied to the
-- conjugate.
private theorem isHurwitz_of_metzler_of_mulVec_neg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, i ≠ j → 0 ≤ A i j) {v : ι → ℝ} (hv : ∀ i, 0 < v i)
    (hAv : ∀ i, (A *ᵥ v) i < 0) : A.IsHurwitz := by
  set D : Matrix ι ι ℝ := diagonal v with hD
  have hdet : IsUnit D.det := by
    rw [hD, det_diagonal]
    exact (Finset.prod_pos fun i _ => hv i).ne'.isUnit
  set U : (Matrix ι ι ℝ)ˣ := (D.isUnit_iff_isUnit_det.2 hdet).unit with hU
  have hDinv : D⁻¹ = diagonal v⁻¹ := by
    refine inv_eq_left_inv ?_
    rw [hD, diagonal_mul_diagonal, ← diagonal_one]
    congr 1
    funext i
    exact inv_mul_cancel₀ (hv i).ne'
  set B : Matrix ι ι ℝ := U.val⁻¹ * A * U.val with hB
  have hBapply : ∀ i j, B i j = (v i)⁻¹ * A i j * v j := by
    intro i j
    rw [hB, hU, IsUnit.unit_spec, hDinv, hD, mul_diagonal, diagonal_mul, Pi.inv_apply]
  have hBH : B.IsHurwitz := by
    refine isHurwitz_of_sum_row_neg (fun i j hij => ?_) (fun i => ?_)
    · rw [hBapply]
      exact mul_nonneg (mul_nonneg (inv_nonneg.2 (hv i).le) (hA i j hij)) (hv j).le
    · simp_rw [hBapply, mul_assoc, ← Finset.mul_sum]
      exact mul_neg_of_pos_of_neg (inv_pos.2 (hv i)) (by simpa [mulVec, dotProduct] using hAv i)
  have hchar : B.charpoly = A.charpoly := charpoly_units_conj' U A
  intro μ hμ
  apply hBH μ
  rw [mem_spectrum_iff_isRoot_charpoly, charpoly_map] at hμ ⊢
  rwa [hchar]

-- A stage block (eggs, larvae and pupae, females, males) whose gain `g φ b` around the egg, larva
-- and female cycle is below `a c μ` is Hurwitz: with `t > 0` small, the positive vector
-- `(μ' (1 + t)² φ b, μ' a μ, μ' (1 + t) a b, b' a μ + 1)` is mapped to a negative one.
private theorem isHurwitz_stage {a c φ g b b' μ μ' : ℝ} (ha : 0 < a) (hc : 0 < c) (hφ : 0 < φ)
    (hg : 0 ≤ g) (hb : 0 < b) (hb' : 0 ≤ b') (hμ : 0 < μ) (hμ' : 0 < μ')
    (hkey : g * φ * b < a * c * μ) :
    (!![-a, 0, φ, 0; g, -c, 0, 0; 0, b, -μ, 0; 0, b', 0, -μ'] :
      Matrix (Fin 4) (Fin 4) ℝ).IsHurwitz := by
  have hY : 0 < a * c * μ := by positivity
  have hX : 0 ≤ g * φ * b := by positivity
  set t := (a * c * μ - g * φ * b) / (4 * (a * c * μ)) with ht
  clear_value t
  have h4 : 4 * (a * c * μ) * t = a * c * μ - g * φ * b := by rw [ht]; field_simp
  have ht0 : 0 < t := by nlinarith
  have ht1 : t ≤ 1 / 4 := by nlinarith
  have hkey' : (1 + t) ^ 2 * (g * φ * b) < a * c * μ := by
    nlinarith [mul_nonneg ht0.le hX, mul_le_mul_of_nonneg_right ht1 (mul_nonneg ht0.le hX)]
  refine isHurwitz_of_metzler_of_mulVec_neg
    (v := ![μ' * (1 + t) ^ 2 * φ * b, μ' * a * μ, μ' * (1 + t) * a * b, b' * a * μ + 1])
    (fun i j hij => ?_) (fun i => ?_) (fun i => ?_)
  · fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith
  · fin_cases i
    · change 0 < μ' * (1 + t) ^ 2 * φ * b; positivity
    · change 0 < μ' * a * μ; positivity
    · change 0 < μ' * (1 + t) * a * b; positivity
    · change 0 < b' * a * μ + 1; positivity
  · fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four]
    · nlinarith [mul_pos (mul_pos (mul_pos (mul_pos hμ' ha) hφ) hb) (mul_pos ht0 (by linarith :
        (0 : ℝ) < 1 + t))]
    · nlinarith [mul_lt_mul_of_pos_left hkey' hμ']
    · nlinarith [mul_pos (mul_pos (mul_pos (mul_pos hμ' ha) hb) hμ) ht0]
    · nlinarith

/-! ### The Jacobian matrix at the boundary equilibria -/

private theorem jacA_infectionFree :
    jacA p (infectionFreeEquilibrium p) = newInfections p - transitions p := by
  have hK := p.Kl_pos.ne'
  have hG := (G0u_pos p).ne'
  rw [jacA, newInfections_eq, transitions_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [infectionFreeEquilibrium_inl, infectionFreeEquilibrium_inr]
  field_simp
  ring

private theorem jacB_infectionFree : jacB p (infectionFreeEquilibrium p) = 0 := by
  rw [jacB]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [infectionFreeEquilibrium_inl]

private theorem jacD_infectionFree_isHurwitz (h1 : 1 < G0u p) :
    (jacD p (infectionFreeEquilibrium p)).IsHurwitz := by
  have hG := G0u_pos p
  have := p.δ_pos; have := p.μeu_pos; have := p.μfu_pos; have := p.μmu_pos; have := p.ψ_pos
  have := p.μl_pos; have := p.bm_pos; have := p.bf_pos; have := p.φu_pos; have hK := p.Kl_pos
  have hsub : 0 < 1 - 1 / G0u p := by rw [sub_pos, div_lt_one hG]; exact h1
  have hsub' : 1 - (G0u p)⁻¹ ≠ 0 := by rw [← one_div]; exact hsub.ne'
  have hGm := G0u_mul p
  have hE0 : 0 < infectionFreeEquilibrium p (.inr 0) := by
    rw [infectionFreeEquilibrium_inr]; simp only [Matrix.cons_val_zero]; positivity
  have heq : jacD p (infectionFreeEquilibrium p) =
      !![-(p.δ + p.μeu), 0, p.φu, 0;
        p.δ / G0u p, -(p.δ * infectionFreeEquilibrium p (.inr 0) / p.Kl + (p.ψ + p.μl)), 0, 0;
        0, p.bf * p.ψ, -p.μfu, 0; 0, p.bm * p.ψ, 0, -p.μmu] := by
    have hK' := hK.ne'; have hG' := hG.ne'
    have := p.bm_pos.ne'; have := p.ψ_pos.ne'; have := p.μmu_pos.ne'
    rw [jacD]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [infectionFreeEquilibrium_inl, infectionFreeEquilibrium_inr] <;> field_simp <;> ring
  rw [heq]
  refine isHurwitz_stage (by positivity) (by positivity) p.φu_pos (by positivity) (by positivity)
    (by positivity) p.μfu_pos p.μmu_pos ?_
  have hL : p.δ / G0u p * p.φu * (p.bf * p.ψ) = p.μfu * (p.δ + p.μeu) * (p.ψ + p.μl) := by
    field_simp
    linear_combination -hGm
  have : 0 < (p.δ + p.μeu) * (p.δ * infectionFreeEquilibrium p (.inr 0) / p.Kl) * p.μfu := by
    positivity
  rw [hL]
  nlinarith

private theorem jacC_completeInfection (hvw : p.vw = 1) :
    jacC p (completeInfectionEquilibrium p) = 0 := by
  rw [jacC]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [completeInfectionEquilibrium_inr, hvw]

private theorem jacA_completeInfection_isHurwitz (h1 : 1 < G0w p) :
    (jacA p (completeInfectionEquilibrium p)).IsHurwitz := by
  have hG := G0w_pos p
  have := p.δ_pos; have := p.μew_pos; have := p.μfw_pos; have := p.μmw_pos; have := p.ψ_pos
  have := p.μl_pos; have := p.bm_pos; have := p.bf_pos; have := p.φw_pos; have := p.vw_pos
  have hK := p.Kl_pos
  have hsub : 0 < 1 - 1 / G0w p := by rw [sub_pos, div_lt_one hG]; exact h1
  have hGm := G0w_mul p
  have hE0 : 0 < completeInfectionEquilibrium p (.inl 0) := by
    rw [completeInfectionEquilibrium_inl]; simp only [Matrix.cons_val_zero]; positivity
  have heq : jacA p (completeInfectionEquilibrium p) =
      !![-(p.δ + p.μew), 0, p.vw * p.φw, 0;
        p.δ / G0w p, -(p.δ * completeInfectionEquilibrium p (.inl 0) / p.Kl + (p.ψ + p.μl)), 0, 0;
        0, p.bf * p.ψ, -p.μfw, 0; 0, p.bm * p.ψ, 0, -p.μmw] := by
    have hK' := hK.ne'; have hG' := hG.ne'
    rw [jacA]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [completeInfectionEquilibrium_inl, completeInfectionEquilibrium_inr] <;> field_simp <;>
      ring
  rw [heq]
  refine isHurwitz_stage (by positivity) (by positivity) (by positivity) (by positivity)
    (by positivity) (by positivity) p.μfw_pos p.μmw_pos ?_
  have hL : p.δ / G0w p * (p.vw * p.φw) * (p.bf * p.ψ) = p.μfw * (p.δ + p.μew) * (p.ψ + p.μl) := by
    field_simp
    linear_combination -hGm
  have : 0 < (p.δ + p.μew) * (p.δ * completeInfectionEquilibrium p (.inl 0) / p.Kl) * p.μfw := by
    positivity
  rw [hL]
  nlinarith

private theorem jacD_completeInfection_isHurwitz :
    (jacD p (completeInfectionEquilibrium p)).IsHurwitz := by
  have hG := G0w_pos p
  have := p.δ_pos; have := p.μeu_pos; have := p.μfu_pos; have := p.μmu_pos; have := p.ψ_pos
  have := p.μl_pos; have := p.bm_pos; have := p.bf_pos; have hK := p.Kl_pos
  have heq : jacD p (completeInfectionEquilibrium p) =
      !![-(p.δ + p.μeu), 0, 0, 0; p.δ / G0w p, -(p.ψ + p.μl), 0, 0;
        0, p.bf * p.ψ, -p.μfu, 0; 0, p.bm * p.ψ, 0, -p.μmu] := by
    have hK' := hK.ne'; have hG' := hG.ne'
    rw [jacD]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [completeInfectionEquilibrium_inl, completeInfectionEquilibrium_inr]
    field_simp
    ring
  -- without uninfected males no uninfected eggs are laid, so the block is lower triangular
  rw [heq]
  refine (IsLowerTriangular.isHurwitz_iff (fun i j hij => ?_)).2 (fun i => ?_)
  · rw [OrderDual.toDual_lt_toDual] at hij
    fin_cases i <;> fin_cases j <;> simp_all
  · fin_cases i <;> simp <;> linarith

/-! ### Local exponential stability of the boundary equilibria -/

private theorem infectionFree_males_ne_zero (h1 : 1 < G0u p) :
    infectionFreeEquilibrium p (.inr 3) + infectionFreeEquilibrium p (.inl 3) ≠ 0 := by
  have := p.bm_pos; have := p.ψ_pos; have := p.Kl_pos; have := p.μmu_pos
  have hsub : 0 < 1 - 1 / G0u p := by rw [sub_pos, div_lt_one (G0u_pos p)]; exact h1
  rw [infectionFreeEquilibrium_inl, add_zero, infectionFreeEquilibrium_inr]
  simp only [Matrix.cons_val]
  positivity

private theorem completeInfection_males_ne_zero (h1 : 1 < G0w p) :
    completeInfectionEquilibrium p (.inr 3) + completeInfectionEquilibrium p (.inl 3) ≠ 0 := by
  have := p.bm_pos; have := p.ψ_pos; have := p.Kl_pos; have := p.μmw_pos
  have hsub : 0 < 1 - 1 / G0w p := by rw [sub_pos, div_lt_one (G0w_pos p)]; exact h1
  rw [completeInfectionEquilibrium_inr, zero_add, completeInfectionEquilibrium_inl]
  simp only [Matrix.cons_val]
  positivity

private theorem hasFDerivAt_field_infectionFree (h1 : 1 < G0u p) :
    HasFDerivAt (field p) (LinearMap.toContinuousLinearMap (toLin' (fromBlocks
      (newInfections p - transitions p) 0 (jacC p (infectionFreeEquilibrium p))
      (jacD p (infectionFreeEquilibrium p))))) (infectionFreeEquilibrium p) := by
  have h := hasFDerivAt_field p (infectionFree_males_ne_zero p h1)
  rwa [jacA_infectionFree, jacB_infectionFree] at h

-- At the infection-free equilibrium the Jacobian matrix is block lower triangular,
-- `[[F - V, 0], [C, D]]`, and its uninfected block `D` is a Metzler matrix mapping a positive
-- vector to a negative one, hence Hurwitz. `F - V` is Hurwitz exactly when `R₀ < 1`
-- (`isHurwitz_sub_iff_R0_lt_one`), so `exists_solution_and_decay_of_contDiffAt` gives nearby
-- forward solutions, and the threshold theorem `globalSolution_decay_of_R0_lt_one` gives the decay.
private theorem stable_infectionFree (h1 : 1 < G0u p)
    (hR : R0 (newInfections p) (transitions p) < 1) :
    (∃ r > 0, ∀ x₀ : Fin 4 ⊕ Fin 4 → ℝ, ‖x₀ - infectionFreeEquilibrium p‖ < r →
      ∃ x : ℝ → Fin 4 ⊕ Fin 4 → ℝ, x 0 = x₀ ∧ IsForwardSolution (field p) x) ∧
      IsLocallyExponentiallyStable (field p) (infectionFreeEquilibrium p) := by
  have h0 := field_infectionFreeEquilibrium p
  have hJ := hasFDerivAt_field_infectionFree p h1
  have hF := newInfections_nonneg p
  have hV := transitions_isNonsingularMMatrix p
  have hD := jacD_infectionFree_isHurwitz p h1
  have hH : (fromBlocks (newInfections p - transitions p) 0 (jacC p (infectionFreeEquilibrium p))
      (jacD p (infectionFreeEquilibrium p))).IsHurwitz :=
    isHurwitz_fromBlocks_zero₁₂_iff.2 ⟨(isHurwitz_sub_iff_R0_lt_one hF hV).2 hR, hD⟩
  obtain ⟨r, _C, _α, hr, -, -, hex⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt h0 hJ hH
      (contDiffAt_field p (infectionFree_males_ne_zero p h1))
  exact ⟨⟨r, hr, fun x₀ hx₀ => (hex x₀ hx₀).1⟩,
    globalSolution_decay_of_R0_lt_one h0 hJ hF hV hD hR⟩

-- At the complete-infection equilibrium the Jacobian matrix is block upper triangular, with a
-- Metzler infected block and a lower triangular uninfected block, so it is Hurwitz; nearby forward
-- solutions come from `exists_solution_and_decay_of_contDiffAt`, and Lyapunov's indirect method,
-- `globalSolution_decay_of_hasFDerivAt`, gives the decay.
private theorem stable_completeInfection (hvw : p.vw = 1) (h1 : 1 < G0w p) :
    (∃ r > 0, ∀ x₀ : Fin 4 ⊕ Fin 4 → ℝ, ‖x₀ - completeInfectionEquilibrium p‖ < r →
      ∃ x : ℝ → Fin 4 ⊕ Fin 4 → ℝ, x 0 = x₀ ∧ IsForwardSolution (field p) x) ∧
      IsLocallyExponentiallyStable (field p) (completeInfectionEquilibrium p) := by
  have hS := completeInfection_males_ne_zero p h1
  have h0 := field_completeInfectionEquilibrium p hvw
  have hJ := hasFDerivAt_field p hS
  rw [jacC_completeInfection p hvw] at hJ
  -- the Jacobian matrix is block upper triangular; its transpose is block lower triangular
  have hH : (fromBlocks (jacA p (completeInfectionEquilibrium p))
      (jacB p (completeInfectionEquilibrium p)) 0
      (jacD p (completeInfectionEquilibrium p))).IsHurwitz := by
    rw [← isHurwitz_transpose_iff, fromBlocks_transpose, transpose_zero]
    exact isHurwitz_fromBlocks_zero₁₂_iff.2
      ⟨isHurwitz_transpose_iff.2 (jacA_completeInfection_isHurwitz p h1),
        isHurwitz_transpose_iff.2 (jacD_completeInfection_isHurwitz p)⟩
  obtain ⟨r, _C, _α, hr, -, -, hex⟩ :=
    MathlibExt.Analysis.ODE.LinearizedStability.exists_solution_and_decay_of_contDiffAt h0 hJ hH
      (contDiffAt_field p hS)
  exact ⟨⟨r, hr, fun x₀ hx₀ => (hex x₀ hx₀).1⟩,
    MathlibExt.Analysis.ODE.LinearizedStability.globalSolution_decay_of_hasFDerivAt h0 hJ hH⟩

/-! ### The main theorem -/

/-- **Invasion threshold and bistability in the stage-structured Wolbachia model.** For the rates
of the stage-structured Wolbachia model, among them the egg-laying rates $\phi_u, \phi_w$ of
uninfected and infected females, the maternal transmission fraction $v_w$ with $v_u = 1 - v_w$, the
hatching rate $\delta$ and the death rates $\mu_{eu}, \mu_{ew}$ of uninfected and infected eggs and
$\mu_{fu}, \mu_{fw}$ of uninfected and infected females, let $G_0^u$ and $G_0^w$ be the
next-generation numbers of uninfected and infected mosquitoes, $x^0$ the infection-free
equilibrium and $x^c$ the complete-infection equilibrium, $F$ and $V$ the new-infection and
transition matrices of the infected compartments at the infection-free equilibrium, and
$\mathcal R_0 = \rho(F V^{-1})$, the spectral radius of $F V^{-1}$, the basic reproduction number.
States are vectors $(E_w, L_w, F_w, M_w, E_u, L_u, F_u, M_u)$ of $\mathbb{R}^8$ giving the numbers
of eggs, larvae and pupae, adult females and adult males, infected ($w$) and uninfected ($u$).
Then:

* $x^0$ is an equilibrium, every nonzero equilibrium with no infected mosquitoes equals $x^0$, and
  $x^0$ is nonnegative and nonzero if and only if $G_0^u > 1$;
* if $v_w = 1$, then $x^c$ is an equilibrium; for every $v_w$, every nonzero equilibrium with no
  uninfected mosquitoes equals $x^c$, and $x^c$ is nonnegative and nonzero if and only if
  $G_0^w > 1$; and if $v_w < 1$, the only equilibrium with no uninfected mosquitoes is the zero
  state;
* $F$ is entrywise nonnegative and $V$ is a nonsingular M-matrix; if $G_0^u > 1$, the Jacobian
  matrix of the vector field at $x^0$ is $\begin{pmatrix} F - V & 0 \\ C & D \end{pmatrix}$ for
  some matrices $C$ and $D$; and $\mathcal R_0 = G_0^w / G_0^u = v_w \mu_{fu} \phi_w
  (\delta + \mu_{eu}) / (\mu_{fw} \phi_u (\delta + \mu_{ew}))$;
* if $G_0^u > 1$ and $\mathcal R_0 < 1$, then $x^0$ is locally exponentially stable;
* if $v_w = 1$ and $G_0^w > 1$, then $x^c$ is locally exponentially stable;
* if $v_w = 1$ and $\mathcal R_0 < 1 < G_0^w$, then $G_0^u > G_0^w$ and both $x^0$ and $x^c$ are
  locally exponentially stable: the system is bistable.

Here an equilibrium $x^*$ is locally exponentially stable when there are $r, K, \alpha > 0$ such
that every solution $x$ of the system on $[0, \infty)$ with $\lVert x(0) - x^* \rVert < r$
satisfies $\lVert x(t) - x^* \rVert \le K e^{-\alpha t} \lVert x(0) - x^* \rVert$ for $t \ge 0$,
for the supremum norm on $\mathbb{R}^8$; each stability statement also gives a radius within which
every initial state starts such a solution. Reading the page's existence conditions
$G_0^u > 1$ and $G_0^w > 1$ as $x^0$ and $x^c$ being nonnegative and nonzero is introduced here,
and so are reading the infection-free and complete-infection equilibria as the only nonzero
equilibria with no infected and with no uninfected mosquitoes, respectively, reading local
asymptotic stability as local exponential stability together with this existence of solutions,
and reading bistability as both boundary equilibria being stable in this sense.

Source: as stated on the repository page
[Next-generation numbers and bistability in a stage-structured Wolbachia model](https://github.com/facebookresearch/atlas-lean/blob/59c15124e53acaaffcf98f9888fad4b827fa182e/graph/roadmap/Biology/population-dynamics/lotka-volterra-predator-prey-model/stage-structured-wolbachia-invasion-model/next-generation-numbers-and-bistability-in-a-stage-structured-wolbachia-model.md),
which credits [D. Florez, A. J. Young, K. J. Bernabé, J. M. Hyman and Z. Qu, *Modeling Sustained
Transmission of Wolbachia among Anopheles Mosquitoes: Implications for Malaria Control in Haiti*
(model (1)-(3), next-generation numbers (4)-(5), equilibria (6)-(9), $\mathcal R_0$
(Section 2.2.2), Theorems 1-2 with Appendices A-B)][florez2023modeling] (not read; unverified). -/
theorem invasion_threshold_and_bistability :
    (field p (infectionFreeEquilibrium p) = 0 ∧
      (∀ x : Fin 4 ⊕ Fin 4 → ℝ, field p x = 0 → (∀ k, x (.inl k) = 0) → x ≠ 0 →
        x = infectionFreeEquilibrium p) ∧
      ((∀ i, 0 ≤ infectionFreeEquilibrium p i) ∧ infectionFreeEquilibrium p ≠ 0 ↔
        1 < G0u p)) ∧
    ((p.vw = 1 → field p (completeInfectionEquilibrium p) = 0) ∧
      (∀ x : Fin 4 ⊕ Fin 4 → ℝ, field p x = 0 → (∀ k, x (.inr k) = 0) → x ≠ 0 →
        x = completeInfectionEquilibrium p) ∧
      ((∀ i, 0 ≤ completeInfectionEquilibrium p i) ∧ completeInfectionEquilibrium p ≠ 0 ↔
        1 < G0w p) ∧
      (p.vw < 1 → ∀ x : Fin 4 ⊕ Fin 4 → ℝ, field p x = 0 → (∀ k, x (.inr k) = 0) → x = 0)) ∧
    ((∀ i j, 0 ≤ newInfections p i j) ∧ (transitions p).IsNonsingularMMatrix ∧
      (1 < G0u p → ∃ C D : Matrix (Fin 4) (Fin 4) ℝ, HasFDerivAt (field p)
        (LinearMap.toContinuousLinearMap
          (toLin' (fromBlocks (newInfections p - transitions p) 0 C D)))
        (infectionFreeEquilibrium p)) ∧
      R0 (newInfections p) (transitions p) = G0w p / G0u p ∧
      G0w p / G0u p =
        p.vw * p.μfu * p.φw * (p.δ + p.μeu) / (p.μfw * p.φu * (p.δ + p.μew))) ∧
    (1 < G0u p → R0 (newInfections p) (transitions p) < 1 →
      (∃ r > 0, ∀ x₀ : Fin 4 ⊕ Fin 4 → ℝ, ‖x₀ - infectionFreeEquilibrium p‖ < r →
        ∃ x : ℝ → Fin 4 ⊕ Fin 4 → ℝ, x 0 = x₀ ∧ IsForwardSolution (field p) x) ∧
        IsLocallyExponentiallyStable (field p) (infectionFreeEquilibrium p)) ∧
    (p.vw = 1 → 1 < G0w p →
      (∃ r > 0, ∀ x₀ : Fin 4 ⊕ Fin 4 → ℝ, ‖x₀ - completeInfectionEquilibrium p‖ < r →
        ∃ x : ℝ → Fin 4 ⊕ Fin 4 → ℝ, x 0 = x₀ ∧ IsForwardSolution (field p) x) ∧
        IsLocallyExponentiallyStable (field p) (completeInfectionEquilibrium p)) ∧
    (p.vw = 1 → R0 (newInfections p) (transitions p) < 1 → 1 < G0w p →
      G0w p < G0u p ∧
      ((∃ r > 0, ∀ x₀ : Fin 4 ⊕ Fin 4 → ℝ, ‖x₀ - infectionFreeEquilibrium p‖ < r →
        ∃ x : ℝ → Fin 4 ⊕ Fin 4 → ℝ, x 0 = x₀ ∧ IsForwardSolution (field p) x) ∧
        IsLocallyExponentiallyStable (field p) (infectionFreeEquilibrium p)) ∧
      ((∃ r > 0, ∀ x₀ : Fin 4 ⊕ Fin 4 → ℝ, ‖x₀ - completeInfectionEquilibrium p‖ < r →
        ∃ x : ℝ → Fin 4 ⊕ Fin 4 → ℝ, x 0 = x₀ ∧ IsForwardSolution (field p) x) ∧
        IsLocallyExponentiallyStable (field p) (completeInfectionEquilibrium p))) := by
  have hR := R0_eq p
  refine ⟨⟨field_infectionFreeEquilibrium p,
      fun x hx hw h0 => eq_infectionFreeEquilibrium p hx hw h0,
      infectionFreeEquilibrium_nonneg_iff p⟩,
    ⟨field_completeInfectionEquilibrium p,
      fun x hx hu h0 => eq_completeInfectionEquilibrium p hx hu h0,
      completeInfectionEquilibrium_nonneg_iff p,
      fun hvw x hx hu => eq_zero_of_maternal_lt_one p hvw hx hu⟩,
    ⟨newInfections_nonneg p, transitions_isNonsingularMMatrix p,
      fun h1 => ⟨_, _, hasFDerivAt_field_infectionFree p h1⟩, hR, G0w_div_G0u p⟩,
    stable_infectionFree p, stable_completeInfection p, fun hvw hR1 h1 => ?_⟩
  have hlt : G0w p < G0u p := by
    rw [hR, div_lt_one (G0u_pos p)] at hR1
    exact hR1
  exact ⟨hlt, stable_infectionFree p (h1.trans hlt) (hR ▸ (div_lt_one (G0u_pos p)).2 hlt),
    stable_completeInfection p hvw h1⟩

end Domains.Biology.PopulationDynamics.StageStructuredWolbachia
