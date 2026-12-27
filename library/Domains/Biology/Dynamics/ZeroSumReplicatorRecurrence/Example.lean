/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorStability
public import Mathlib.Topology.Algebra.Module.FiniteDimension
import Domains.Biology.Dynamics.ReplicatorUniqueness
import Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence.Collapse
import Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence.Cycles
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FinCases

/-!
# Rock–paper–scissors with a dominated fourth strategy

The example of Boone and Piliouras: rock–paper–scissors with a fourth strategy that loses `10`
against each of the others. The unique Nash equilibrium is `(1/3, 1/3, 1/3, 0)`. The solution of
the replicator equation from the barycenter converges to it, while along the solution from
`(3/16, 5/16, 1/4, 1/4)` the fourth strategy dies out and the relative entropy of the equilibrium
tends to `log (16/15) / 3 > 0`; that solution accumulates on periodic orbits of the face where the
fourth strategy is absent.

## References

* [V. Boone and G. Piliouras, *From Darwin to Poincaré and von Neumann: recurrence and cycles in
  evolutionary and algorithmic game theory* (§5.2, the example between Theorems 6 and 7,
  p. 13)][boone2019darwin]
-/

@[expose] public section

open Set Filter Matrix Topology
open MathlibExt.Biology.Dynamics.Replicator

namespace Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence.Example

/-- The payoff matrix of rock–paper–scissors with a dominated fourth strategy. -/
local notation "𝔸" => (!![0, -1, 1, 10; 1, 0, -1, 10; -1, 1, 0, 10; -10, -10, -10, 0] :
  Matrix (Fin 4) (Fin 4) ℝ)

/-- The Nash equilibrium `(1/3, 1/3, 1/3, 0)`. -/
local notation "𝕩" => (![1 / 3, 1 / 3, 1 / 3, 0] : Fin 4 → ℝ)

private theorem antisymm : ∀ i j, 𝔸 i j = -𝔸 j i := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num

private theorem mulVec_eq (x : Fin 4 → ℝ) :
    𝔸 *ᵥ x = ![-x 1 + x 2 + 10 * x 3, x 0 - x 2 + 10 * x 3, -x 0 + x 1 + 10 * x 3,
      -10 * x 0 - 10 * x 1 - 10 * x 2] := by
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_four] <;> ring

private theorem meanFitness_eq (x : Fin 4 → ℝ) : meanFitness (fun y => 𝔸 *ᵥ y) x = 0 := by
  rw [meanFitness_mulVec]
  exact dotProduct_mulVec_self antisymm x

-- The Nash equilibria of the game: `(1/3, 1/3, 1/3, 0)` only.
theorem isNash_iff (p : Fin 4 → ℝ) : IsNash 𝔸 p ↔ p = 𝕩 := by
  constructor
  · intro hp
    have h0 : -p 1 + p 2 + 10 * p 3 ≤ 0 := by
      have := mulVec_nonpos_of_isNash antisymm hp 0
      rw [mulVec_eq] at this
      exact this
    have h1 : p 0 - p 2 + 10 * p 3 ≤ 0 := by
      have := mulVec_nonpos_of_isNash antisymm hp 1
      rw [mulVec_eq] at this
      exact this
    have h2 : -p 0 + p 1 + 10 * p 3 ≤ 0 := by
      have := mulVec_nonpos_of_isNash antisymm hp 2
      rw [mulVec_eq] at this
      exact this
    have hs := hp.1.2
    have hp3 := hp.1.1 3
    simp only [Fin.sum_univ_four] at hs
    have h3 : p 3 = 0 := by linarith
    funext i
    fin_cases i <;> simp <;> linarith
  · rintro rfl
    refine ⟨⟨fun i => ?_, ?_⟩, fun q hq => ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_four]
      norm_num
    · rw [dotProduct_mulVec_self antisymm]
      simp only [mulVec_eq, dotProduct, Fin.sum_univ_four]
      simp
      nlinarith [hq.1 3]

/-- The fourth frequency `1 / (1 + 3 e^{10 t})` of the solutions in the example. -/
private noncomputable def fourth (t : ℝ) : ℝ := 1 / (1 + 3 * Real.exp (10 * t))

private theorem fourth_pos (t : ℝ) : 0 < fourth t := by unfold fourth; positivity

private theorem hasDerivAt_fourth (t : ℝ) :
    HasDerivAt fourth (fourth t * (-10 * (1 - fourth t))) t := by
  have hpos : 0 < 1 + 3 * Real.exp (10 * t) := by positivity
  have h := ((((hasDerivAt_id t).const_mul 10).exp.const_mul 3).const_add 1).inv hpos.ne'
  have e : fourth = fun s => (1 + 3 * Real.exp (10 * id s))⁻¹ := by
    funext s; simp [fourth]
  rw [e]
  convert h using 1
  simp only [id]
  field_simp
  ring

private theorem tendsto_fourth : Tendsto fourth atTop (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => 1 + 3 * Real.exp (10 * t)) atTop atTop :=
    tendsto_atTop_add_const_left _ 1 ((Real.tendsto_exp_atTop.comp
      (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 10))).const_mul_atTop
      (by norm_num : (0 : ℝ) < 3))
  refine h.inv_tendsto_atTop.congr fun t => ?_
  simp [fourth]

-- The fourth frequency of a solution from a point of the simplex with fourth frequency `1/4`.
private theorem fourth_eq {x : ℝ → Fin 4 → ℝ} (hx : IsSolution (fun y => 𝔸 *ᵥ y) x)
    (hpos : ∀ i, 0 < x 0 i) (hsum : ∑ i, x 0 i = 1) (h3 : x 0 3 = 1 / 4) {t : ℝ} (ht : 0 ≤ t) :
    x t 3 = fourth t := by
  have hcont : Continuous fun y : Fin 4 → ℝ => 𝔸 *ᵥ y := continuous_mulVec_fitness 𝔸
  have hp : ∀ s, 0 ≤ s → 0 < x s 3 := fun s hs => hx.pos_of_pos hcont (hpos 3) hs
  have hs : ∀ s, 0 ≤ s → ∑ i, x s i = 1 := fun s hs => hx.sum_eq_one hcont hsum hs
  have hd : ∀ s, 0 ≤ s → HasDerivAt (fun r => x r 3) (x s 3 * (-10 * (1 - x s 3))) s :=
    fun s hs' => by
      have h := hx.hasDerivAt 3 s hs'
      rw [meanFitness_eq, mulVec_eq] at h
      have h1 := hs s hs'
      simp only [Fin.sum_univ_four] at h1
      have e : (![-x s 1 + x s 2 + 10 * x s 3, x s 0 - x s 2 + 10 * x s 3,
          -x s 0 + x s 1 + 10 * x s 3, -10 * x s 0 - 10 * x s 1 - 10 * x s 2] : Fin 4 → ℝ) 3 - 0
          = -10 * (1 - x s 3) := by
        simp
        linarith
      rw [e] at h
      exact h
  set f : ℝ → ℝ := fun r => (1 / x r 3 - 1) * Real.exp (-(10 * r))
  have hf : ∀ s, 0 ≤ s → HasDerivAt f 0 s := fun s hs' => by
    have h1 := ((hd s hs').inv (hp s hs').ne').sub_const 1
    have hlin : HasDerivAt (fun r : ℝ => -(10 * r)) (-10) s :=
      (((hasDerivAt_id' s).const_mul (10 : ℝ)).neg).congr_deriv (by norm_num)
    have h2 : HasDerivAt (fun r => Real.exp (-(10 * r))) (Real.exp (-(10 * s)) * (-10)) s :=
      (Real.hasDerivAt_exp _).comp s hlin
    have h3 := h1.mul h2
    have hfe : f = fun r => ((x r 3)⁻¹ - 1) * Real.exp (-(10 * r)) := by
      funext r
      simp [f, one_div]
    rw [hfe]
    refine h3.congr_deriv ?_
    have hx3 := (hp s hs').ne'
    simp only [Pi.inv_apply]
    field_simp
    ring
  have hconst := constant_of_has_deriv_right_zero (f := f) (a := 0) (b := t)
    (fun s hs' => (hf s hs'.1).continuousAt.continuousWithinAt)
    (fun s hs' => (hf s hs'.1).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have hf0 : f 0 = 3 := by simp [f, h3]; norm_num
  rw [hf0] at hconst
  have hconst' : (1 / x t 3 - 1) * Real.exp (-(10 * t)) = 3 := hconst
  have hx3 := (hp t ht).ne'
  have he := Real.exp_pos (10 * t)
  have hee : Real.exp (-(10 * t)) * Real.exp (10 * t) = 1 := by
    rw [← Real.exp_add]; simp
  have key : 1 / x t 3 = 1 + 3 * Real.exp (10 * t) := by
    have : (1 / x t 3 - 1) * Real.exp (-(10 * t)) * Real.exp (10 * t) =
        3 * Real.exp (10 * t) := by rw [hconst']
    rw [mul_assoc, hee, mul_one] at this
    linarith
  rw [fourth, ← key, one_div_one_div]

-- From the barycenter, the solution converges to the Nash equilibrium.
theorem tendsto_of_barycenter {x : ℝ → Fin 4 → ℝ} (hx : IsSolution (fun y => 𝔸 *ᵥ y) x)
    (h0 : x 0 = ![1 / 4, 1 / 4, 1 / 4, 1 / 4]) : Tendsto x atTop (𝓝 𝕩) := by
  set y : ℝ → Fin 4 → ℝ :=
    fun t => ![(1 - fourth t) / 3, (1 - fourth t) / 3, (1 - fourth t) / 3, fourth t]
  have hthird : ∀ t, HasDerivAt (fun s => (1 - fourth s) / 3)
      ((1 - fourth t) / 3 * (10 * fourth t)) t := fun t => by
    convert ((hasDerivAt_fourth t).const_sub 1).div_const 3 using 1
    ring
  have hy : IsSolution (fun z => 𝔸 *ᵥ z) y := by
    refine ⟨fun i t _ => ?_⟩
    rw [meanFitness_eq, sub_zero, mulVec_eq]
    fin_cases i
    · refine (hthird t).congr_deriv ?_
      change _ = (1 - fourth t) / 3 * (-((1 - fourth t) / 3) + (1 - fourth t) / 3 + 10 * fourth t)
      ring
    · refine (hthird t).congr_deriv ?_
      change _ = (1 - fourth t) / 3 * ((1 - fourth t) / 3 - (1 - fourth t) / 3 + 10 * fourth t)
      ring
    · refine (hthird t).congr_deriv ?_
      change _ = (1 - fourth t) / 3 * (-((1 - fourth t) / 3) + (1 - fourth t) / 3 + 10 * fourth t)
      ring
    · refine (hasDerivAt_fourth t).congr_deriv ?_
      change _ = fourth t * (-10 * ((1 - fourth t) / 3) - 10 * ((1 - fourth t) / 3) -
        10 * ((1 - fourth t) / 3))
      ring
  have hy0 : y 0 = x 0 := by
    rw [h0]
    funext i
    fin_cases i <;> simp [y, fourth] <;> norm_num
  have heq : ∀ t, 0 ≤ t → x t = y t := fun t ht =>
    (Domains.Biology.Dynamics.Replicator.eq_of_initial
      (Domains.Biology.Dynamics.Replicator.contDiff_mulVec_fitness 𝔸) hy hx hy0 ht).symm
  have hlim : Tendsto y atTop (𝓝 𝕩) := by
    refine tendsto_pi_nhds.2 fun i => ?_
    have h1 : Tendsto (fun t => (1 - fourth t) / 3) atTop (𝓝 (1 / 3)) := by
      simpa using (tendsto_fourth.const_sub 1).div_const 3
    fin_cases i
    · simpa [y] using h1
    · simpa [y] using h1
    · simpa [y] using h1
    · simpa [y] using tendsto_fourth
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 0] with t ht
  exact (heq t ht).symm

private theorem log_pow_two (k : ℕ) : Real.log ((2 : ℝ) ^ k) = k * Real.log 2 := by
  rw [Real.log_pow]

-- The relative entropy of the equilibrium along the solution from `(3/16, 5/16, 1/4, 1/4)`.
theorem relEntropy_eq {x : ℝ → Fin 4 → ℝ} (hx : IsSolution (fun y => 𝔸 *ᵥ y) x)
    (h0 : x 0 = ![3 / 16, 5 / 16, 1 / 4, 1 / 4]) {t : ℝ} (ht : 0 ≤ t) :
    relEntropy 𝕩 (x t) =
      Real.log (16 / 15) / 3 + Real.log ((1 + 3 * Real.exp (10 * t)) / (3 * Real.exp (10 * t)))
    := by
  have hcont : Continuous fun y : Fin 4 → ℝ => 𝔸 *ᵥ y := continuous_mulVec_fitness 𝔸
  have hpos0 : ∀ i, 0 < x 0 i := fun i => by rw [h0]; fin_cases i <;> norm_num
  have hsum0 : ∑ i, x 0 i = 1 := by rw [h0]; simp [Fin.sum_univ_four]; norm_num
  have h30 : x 0 3 = 1 / 4 := by rw [h0]; rfl
  have hpos : ∀ s, 0 ≤ s → ∀ i, 0 < x s i := fun s hs i => hx.pos_of_pos hcont (hpos0 i) hs
  set g : ℝ → ℝ := fun s =>
    Real.log (16 / 15) / 3 + Real.log ((1 + 3 * Real.exp (10 * s)) / (3 * Real.exp (10 * s)))
  have hstar : ∑ i, (𝕩 : Fin 4 → ℝ) i = 1 := by simp [Fin.sum_univ_four]; norm_num
  have hL : ∀ s, 0 ≤ s → HasDerivAt (fun r => relEntropy 𝕩 (x r))
      (-(10 * fourth s)) s := fun s hs => by
    have h := hx.hasDerivAt_relEntropy hstar hs fun i => (hpos s hs i).ne'
    convert h using 1
    rw [dotProduct_mulVec_self antisymm, ← fourth_eq hx hpos0 hsum0 h30 hs, mulVec_eq]
    simp [dotProduct, Fin.sum_univ_four]
    ring
  have hR : ∀ s, HasDerivAt g (-(10 * fourth s)) s := fun s => by
    have he : 0 < Real.exp (10 * s) := Real.exp_pos _
    have h1e : 1 + 3 * Real.exp (10 * s) ≠ 0 := by positivity
    have hd1 := (((hasDerivAt_id s).const_mul 10).exp.const_mul 3).const_add 1
    have hd2 := ((hasDerivAt_id s).const_mul 10).exp.const_mul 3
    have hne2 : 3 * Real.exp (10 * id s) ≠ 0 := by simp only [id]; positivity
    have hne1 : (1 + 3 * Real.exp (10 * id s)) / (3 * Real.exp (10 * id s)) ≠ 0 := by
      simp only [id]; positivity
    have h := ((hd1.div hd2 hne2).log hne1).const_add (Real.log (16 / 15) / 3)
    have e : g = fun r => Real.log (16 / 15) / 3 +
        Real.log ((1 + 3 * Real.exp (10 * id r)) / (3 * Real.exp (10 * id r))) := by
      funext r; simp [g]
    rw [e]
    convert h using 1
    simp only [id, fourth, Pi.div_apply]
    field_simp
    ring
  have hdiff : ∀ s ∈ Icc 0 t, HasDerivAt (fun r => relEntropy 𝕩 (x r) - g r) 0 s :=
    fun s hs => ((hL s hs.1).sub (hR s)).congr_deriv (by ring)
  have hc := constant_of_has_deriv_right_zero (f := fun r => relEntropy 𝕩 (x r) - g r)
    (a := 0) (b := t) (fun s hs => (hdiff s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hdiff s (Ico_subset_Icc_self hs)).hasDerivWithinAt) t ⟨ht, le_rfl⟩
  have hval : relEntropy 𝕩 (x 0) - g 0 = 0 := by
    rw [h0]
    simp only [relEntropy, g, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, mul_zero,
      Real.exp_zero, zero_mul, add_zero, mul_one]
    have l3 : Real.log (1 / 3) = -Real.log 3 := by rw [one_div, Real.log_inv]
    have l316 : Real.log (3 / 16) = Real.log 3 - 4 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num,
        log_pow_two]
      push_cast; ring
    have l516 : Real.log (5 / 16) = Real.log 5 - 4 * Real.log 2 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num,
        log_pow_two]
      push_cast; ring
    have l14 : Real.log (1 / 4) = -(2 * Real.log 2) := by
      rw [one_div, Real.log_inv, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow_two]
      push_cast; ring
    have l1615 : Real.log (16 / 15) = 4 * Real.log 2 - Real.log 3 - Real.log 5 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (16 : ℝ) = 2 ^ 4 by norm_num,
        log_pow_two, show (15 : ℝ) = 3 * 5 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
      push_cast; ring
    have l43 : Real.log ((1 + 3) / 3) = 2 * Real.log 2 - Real.log 3 := by
      rw [show (1 + 3 : ℝ) / 3 = 2 ^ 2 / 3 by norm_num, Real.log_div (by norm_num) (by norm_num),
        log_pow_two]
      push_cast; ring
    rw [l3, l316, l516, l14, l1615, l43]
    ring
  have hc' : relEntropy 𝕩 (x t) - g t = relEntropy 𝕩 (x 0) - g 0 := hc
  change relEntropy 𝕩 (x t) = g t
  linarith [hc', hval]

-- Along the solution from `(3/16, 5/16, 1/4, 1/4)` the fourth strategy dies out, the relative
-- entropy of the equilibrium tends to `log (16/15) / 3 > 0`, and the solution does not converge
-- to the equilibrium.
theorem tendsto_of_second {x : ℝ → Fin 4 → ℝ} (hx : IsSolution (fun y => 𝔸 *ᵥ y) x)
    (h0 : x 0 = ![3 / 16, 5 / 16, 1 / 4, 1 / 4]) :
    Tendsto (fun t => x t 3) atTop (𝓝 0) ∧
      Tendsto (fun t => relEntropy 𝕩 (x t)) atTop (𝓝 (Real.log (16 / 15) / 3)) ∧
      0 < Real.log (16 / 15) / 3 ∧ ¬ Tendsto x atTop (𝓝 𝕩) := by
  have hpos0 : ∀ i, 0 < x 0 i := fun i => by rw [h0]; fin_cases i <;> norm_num
  have hsum0 : ∑ i, x 0 i = 1 := by rw [h0]; simp [Fin.sum_univ_four]; norm_num
  have h30 : x 0 3 = 1 / 4 := by rw [h0]; rfl
  have hL0 : 0 < Real.log (16 / 15) / 3 := div_pos (Real.log_pos (by norm_num)) (by norm_num)
  have h4 : Tendsto (fun t => x t 3) atTop (𝓝 0) := by
    refine tendsto_fourth.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (fourth_eq hx hpos0 hsum0 h30 ht).symm
  have hKL : Tendsto (fun t => relEntropy 𝕩 (x t)) atTop (𝓝 (Real.log (16 / 15) / 3)) := by
    have hlim : Tendsto (fun t : ℝ =>
        Real.log ((1 + 3 * Real.exp (10 * t)) / (3 * Real.exp (10 * t)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun t : ℝ => (1 + 3 * Real.exp (10 * t)) / (3 * Real.exp (10 * t)))
          atTop (𝓝 1) := by
        have h2 : Tendsto (fun t : ℝ => 1 / (3 * Real.exp (10 * t)) + 1) atTop (𝓝 (0 + 1)) := by
          refine Tendsto.add_const 1 ?_
          have := ((Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop
            (by norm_num : (0 : ℝ) < 10))).const_mul_atTop (by norm_num : (0 : ℝ) < 3))
          refine this.inv_tendsto_atTop.congr fun t => ?_
          simp [one_div]
        rw [zero_add] at h2
        refine h2.congr fun t => ?_
        have : 0 < 3 * Real.exp (10 * t) := by positivity
        field_simp
      have := (Real.continuousAt_log one_ne_zero).tendsto.comp h1
      rw [Real.log_one] at this
      exact this
    have := hlim.const_add (Real.log (16 / 15) / 3)
    rw [add_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact (relEntropy_eq hx h0 ht).symm
  refine ⟨h4, hKL, hL0, fun hconv => ?_⟩
  have hfun : relEntropy 𝕩 = fun y : Fin 4 → ℝ => 1 / 3 * (Real.log (1 / 3) - Real.log (y 0)) +
      1 / 3 * (Real.log (1 / 3) - Real.log (y 1)) +
        1 / 3 * (Real.log (1 / 3) - Real.log (y 2)) := by
    funext y
    simp [relEntropy, Fin.sum_univ_four]
  have hl : ∀ i : Fin 4, (𝕩 : Fin 4 → ℝ) i ≠ 0 →
      ContinuousAt (fun y : Fin 4 → ℝ => Real.log (y i)) 𝕩 := fun i hi =>
    (Real.continuousAt_log hi).comp (x := (𝕩 : Fin 4 → ℝ)) (f := fun y : Fin 4 → ℝ => y i)
      (continuous_apply i).continuousAt
  have hc : ContinuousAt (relEntropy 𝕩) 𝕩 := by
    rw [hfun]
    exact (((continuousAt_const.sub (hl 0 (by norm_num))).const_mul _).add
      ((continuousAt_const.sub (hl 1 (by norm_num))).const_mul _)).add
      ((continuousAt_const.sub (hl 2 (by norm_num))).const_mul _)
  have hto : Tendsto (fun t => relEntropy 𝕩 (x t)) atTop (𝓝 0) := by
    have := hc.tendsto.comp hconv
    rw [relEntropy_self] at this
    exact this
  have := tendsto_nhds_unique hKL hto
  linarith

private theorem eq_of_mapClusterPt {u : ℝ → Fin 4 → ℝ} {c : Fin 4 → ℝ}
    (hc : MapClusterPt c atTop u) {φ : (Fin 4 → ℝ) → ℝ} (hφ : ContinuousAt φ c) {L : ℝ}
    (hL : Tendsto (fun t => φ (u t)) atTop (𝓝 L)) : φ c = L := by
  have h := hc.continuousAt_comp hφ
  by_contra hne
  have hd : Disjoint (𝓝 (φ c)) (𝓝 L) := disjoint_nhds_nhds.2 hne
  exact (show (𝓝 (φ c) ⊓ map (φ ∘ u) atTop).NeBot from h).ne
    (disjoint_iff.1 (hd.mono_right hL))

private theorem mem_of_mapClusterPt {u : ℝ → Fin 4 → ℝ} {c : Fin 4 → ℝ}
    (hc : MapClusterPt c atTop u) {S : Set (Fin 4 → ℝ)} (hS : IsClosed S)
    (hev : ∀ᶠ t in atTop, u t ∈ S) : c ∈ S := by
  by_contra hcS
  obtain ⟨t, ht1, ht2⟩ := ((hc.frequently (hS.isOpen_compl.mem_nhds hcS)).and_eventually hev).exists
  exact ht1 ht2

private theorem relEntropy_eq_sum (y : Fin 4 → ℝ) : relEntropy 𝕩 y =
    1 / 3 * (Real.log (1 / 3) - Real.log (y 0)) + 1 / 3 * (Real.log (1 / 3) - Real.log (y 1)) +
      1 / 3 * (Real.log (1 / 3) - Real.log (y 2)) := by
  simp [relEntropy, Fin.sum_univ_four]

/-- The payoff matrix of rock–paper–scissors on the face where the fourth strategy is absent. -/
local notation "ℝ𝕡𝕤" => (!![0, -1, 1; 1, 0, -1; -1, 1, 0] : Matrix (Fin 3) (Fin 3) ℝ)

-- The cluster points of the solution from `(3/16, 5/16, 1/4, 1/4)` exist, lie on the face where
-- the fourth strategy is absent at relative entropy `log (16/15) / 3` from the equilibrium, and
-- every solution from such a point is periodic and not constant.
theorem mapClusterPt_of_second {x : ℝ → Fin 4 → ℝ} (hx : IsSolution (fun y => 𝔸 *ᵥ y) x)
    (h0 : x 0 = ![3 / 16, 5 / 16, 1 / 4, 1 / 4]) :
    (∃ c, MapClusterPt c atTop x) ∧ ∀ c, MapClusterPt c atTop x →
      c 3 = 0 ∧ relEntropy 𝕩 c = Real.log (16 / 15) / 3 ∧
      ∀ y : ℝ → Fin 4 → ℝ, IsSolution (fun z => 𝔸 *ᵥ z) y → y 0 = c →
        (∃ T, 0 < T ∧ ∀ t, 0 ≤ t → y (t + T) = y t) ∧ ∃ t, 0 ≤ t ∧ y t ≠ c := by
  obtain ⟨h4, hKL, hL0, -⟩ := tendsto_of_second hx h0
  have hcont : Continuous fun y : Fin 4 → ℝ => 𝔸 *ᵥ y := continuous_mulVec_fitness 𝔸
  have hpos0 : ∀ i, 0 < x 0 i := fun i => by rw [h0]; fin_cases i <;> norm_num
  have hsum0 : ∑ i, x 0 i = 1 := by rw [h0]; simp [Fin.sum_univ_four]; norm_num
  have hpos : ∀ t, 0 ≤ t → ∀ i, 0 < x t i := fun t ht i => hx.pos_of_pos hcont (hpos0 i) ht
  have hsum : ∀ t, 0 ≤ t → ∑ i, x t i = 1 := fun t ht => hx.sum_eq_one hcont hsum0 ht
  have hle1 : ∀ t, 0 ≤ t → ∀ i, x t i ≤ 1 := fun t ht i => by
    rw [← hsum t ht]
    exact Finset.single_le_sum (fun j _ => (hpos t ht j).le) (Finset.mem_univ i)
  set S : Set (Fin 4 → ℝ) := {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1}
  have hS : IsClosed S := by
    have : S = (⋂ i, {y : Fin 4 → ℝ | 0 ≤ y i}) ∩ {y | ∑ i, y i = 1} := by
      ext y; simp [S]
    rw [this]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have hxS : ∀ᶠ t in atTop, x t ∈ S := by
    filter_upwards [eventually_ge_atTop 0] with t ht
    exact ⟨fun i => (hpos t ht i).le, hsum t ht⟩
  -- existence of a cluster point
  have hex : ∃ c, MapClusterPt c atTop x := by
    have hSc : IsCompact S := by
      refine IsCompact.of_isClosed_subset (isCompact_Icc (a := (0 : Fin 4 → ℝ)) (b := 1)) hS
        fun y hy => ⟨fun i => hy.1 i, fun i => ?_⟩
      rw [Pi.one_apply, ← hy.2]
      exact Finset.single_le_sum (fun j _ => hy.1 j) (Finset.mem_univ i)
    obtain ⟨c, -, hc⟩ := hSc.exists_mapClusterPt (f := atTop) (u := x)
      (le_principal_iff.2 hxS)
    exact ⟨c, hc⟩
  -- a lower bound on the first three frequencies
  set K := Real.log (16 / 15) / 3 + Real.log (4 / 3)
  have hKt : ∀ t, 0 ≤ t → relEntropy 𝕩 (x t) ≤ K := fun t ht => by
    rw [relEntropy_eq hx h0 ht]
    have he : 1 ≤ Real.exp (10 * t) := Real.one_le_exp (by linarith)
    have hq : (1 + 3 * Real.exp (10 * t)) / (3 * Real.exp (10 * t)) ≤ 4 / 3 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    have := Real.log_le_log (by positivity) hq
    simp only [K]
    linarith
  set δ := Real.exp (-(3 * (K + Real.log 3)))
  have hδpos : 0 < δ := Real.exp_pos _
  have hδ : ∀ t, 0 ≤ t → ∀ k : Fin 4, k ≠ 3 → δ ≤ x t k := fun t ht k hk => by
    have hl : ∀ j, Real.log (x t j) ≤ 0 := fun j => Real.log_nonpos (hpos t ht j).le (hle1 t ht j)
    have hre := hKt t ht
    rw [relEntropy_eq_sum] at hre
    have l3 : Real.log (1 / 3) = -Real.log 3 := by rw [one_div, Real.log_inv]
    rw [l3] at hre
    have hlog : -(3 * (K + Real.log 3)) ≤ Real.log (x t k) := by
      fin_cases k
      · have := hl 1; have := hl 2; simp only [Fin.zero_eta]; linarith
      · have := hl 0; have := hl 2; simp only [Fin.mk_one]; linarith
      · have := hl 0; have := hl 1; simp only [Fin.reduceFinMk]; linarith
      · exact absurd rfl hk
    exact (Real.le_log_iff_exp_le (hpos t ht k)).1 hlog
  refine ⟨hex, fun c hc => ?_⟩
  have hcS : c ∈ S := mem_of_mapClusterPt hc hS hxS
  have hcδ : ∀ k : Fin 4, k ≠ 3 → δ ≤ c k := fun k hk =>
    mem_of_mapClusterPt hc (S := {y | δ ≤ y k}) (isClosed_le continuous_const (continuous_apply k))
      (by filter_upwards [eventually_ge_atTop 0] with t ht; exact hδ t ht k hk)
  have hc3 : c 3 = 0 :=
    eq_of_mapClusterPt hc (φ := fun y => y 3) (continuous_apply 3).continuousAt h4
  have hcont_re : ContinuousAt (relEntropy 𝕩) c := by
    have hfun : relEntropy 𝕩 = fun y : Fin 4 → ℝ => 1 / 3 * (Real.log (1 / 3) - Real.log (y 0)) +
        1 / 3 * (Real.log (1 / 3) - Real.log (y 1)) +
          1 / 3 * (Real.log (1 / 3) - Real.log (y 2)) := funext relEntropy_eq_sum
    have hl : ∀ i : Fin 4, c i ≠ 0 → ContinuousAt (fun y : Fin 4 → ℝ => Real.log (y i)) c :=
      fun i hi => (Real.continuousAt_log hi).comp (x := c) (f := fun y : Fin 4 → ℝ => y i)
        (continuous_apply i).continuousAt
    have hc0 := (hδpos.trans_le (hcδ 0 (by decide))).ne'
    have hc1 := (hδpos.trans_le (hcδ 1 (by decide))).ne'
    have hc2 := (hδpos.trans_le (hcδ 2 (by decide))).ne'
    rw [hfun]
    exact (((continuousAt_const.sub (hl 0 hc0)).const_mul _).add
      ((continuousAt_const.sub (hl 1 hc1)).const_mul _)).add
      ((continuousAt_const.sub (hl 2 hc2)).const_mul _)
  have hcre : relEntropy 𝕩 c = Real.log (16 / 15) / 3 := eq_of_mapClusterPt hc hcont_re hKL
  refine ⟨hc3, hcre, fun y hy hy0 => ?_⟩
  have hy3 : ∀ t, 0 ≤ t → y t 3 = 0 := fun t ht =>
    hy.eq_zero_of_eq_zero hcont (by rw [hy0]; exact hc3) ht
  have hRanti : ∀ i j, ℝ𝕡𝕤 i j = -ℝ𝕡𝕤 j i := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  set u : ℝ → Fin 3 → ℝ := fun t i => y t (Fin.castSucc i)
  have hu : IsSolution (fun z => ℝ𝕡𝕤 *ᵥ z) u := by
    refine ⟨fun i t ht => ?_⟩
    have hmR : meanFitness (fun z => ℝ𝕡𝕤 *ᵥ z) (u t) = 0 := by
      rw [meanFitness_mulVec]; exact dotProduct_mulVec_self hRanti (u t)
    rw [hmR, sub_zero]
    have h := hy.hasDerivAt (Fin.castSucc i) t ht
    rw [meanFitness_eq, sub_zero, mulVec_eq, hy3 t ht] at h
    fin_cases i
    · refine h.congr_deriv ?_
      simp [u, mulVec, dotProduct, Fin.sum_univ_three]
    · refine h.congr_deriv ?_
      simp [u, mulVec, dotProduct, Fin.sum_univ_three, sub_eq_add_neg]
    · refine h.congr_deriv ?_
      simp [u, mulVec, dotProduct, Fin.sum_univ_three]
  have hu0 : ∀ i, 0 < u 0 i := fun i => by
    simp only [u, hy0]
    exact hδpos.trans_le (hcδ _ (by fin_cases i <;> decide))
  have hu1 : ∑ i, u 0 i = 1 := by
    have := hcS.2
    simp only [Fin.sum_univ_four, hc3, add_zero] at this
    simp [u, hy0, Fin.sum_univ_three, this]
  have hnashR : ∃ p, IsNash ℝ𝕡𝕤 p ∧ ∀ i, 0 < p i := by
    refine ⟨![1 / 3, 1 / 3, 1 / 3], ⟨⟨fun i => ?_, ?_⟩, fun q _ => ?_⟩, fun i => ?_⟩
    · fin_cases i <;> norm_num
    · simp [Fin.sum_univ_three]; norm_num
    · simp [mulVec, dotProduct, Fin.sum_univ_three]
    · fin_cases i <;> norm_num
  obtain ⟨T, hT, hper⟩ := periodic_of_antisymm_three hRanti hnashR hu hu0 hu1
  refine ⟨⟨T, hT, fun t ht => ?_⟩, ?_⟩
  · funext j
    fin_cases j
    · exact congrFun (hper t ht) 0
    · exact congrFun (hper t ht) 1
    · exact congrFun (hper t ht) 2
    · change y (t + T) 3 = y t 3
      rw [hy3 t ht, hy3 (t + T) (by linarith)]
  · by_contra hall
    push Not at hall
    have hderiv : ∀ k, c k * ((𝔸 *ᵥ c) k - 0) = 0 := fun k => by
      have h1 := hy.hasDerivAt k 1 zero_le_one
      rw [meanFitness_eq, hall 1 zero_le_one] at h1
      have h2 : HasDerivAt (fun s => y s k) 0 1 := by
        refine (hasDerivAt_const (1 : ℝ) (c k)).congr_of_eventuallyEq ?_
        filter_upwards [Ioi_mem_nhds (zero_lt_one' ℝ)] with s hs
        rw [hall s hs.le]
      exact h1.unique h2
    have e0 := hderiv 0
    have e1 := hderiv 1
    rw [mulVec_eq] at e0 e1
    have hc0 : 0 < c 0 := hδpos.trans_le (hcδ 0 (by decide))
    have hc1 : 0 < c 1 := hδpos.trans_le (hcδ 1 (by decide))
    have f0 : -c 1 + c 2 + 10 * c 3 = 0 := by
      have := e0
      simp only [sub_zero] at this
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hc0.ne'
      · exact h
    have f1 : c 0 - c 2 + 10 * c 3 = 0 := by
      have := e1
      simp only [sub_zero] at this
      rcases mul_eq_zero.1 this with h | h
      · exact absurd h hc1.ne'
      · exact h
    have hs := hcS.2
    simp only [Fin.sum_univ_four] at hs
    have hcx : c = 𝕩 := by
      funext j
      fin_cases j <;> simp <;> linarith
    rw [hcx, relEntropy_self] at hcre
    linarith

end Domains.Biology.Dynamics.ZeroSumReplicatorRecurrence.Example
