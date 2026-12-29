/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.UniformSpace.HeineCantor

/-! # Critical branching: generator convergence on the entire population grid -/

public section

open Set Filter Function
open scoped Topology

namespace ProbabilityTheory

private noncomputable abbrev gridGen (γ : ℝ) (N : ℕ) (f : ℝ → ℝ) (z : ℝ) :=
  γ * (N : ℝ) ^ 2 * z / 2 * (f (z + 1 / N) - 2 * f z + f (z - 1 / N))

private lemma two_steps {f : ℝ → ℝ} (hf : ContDiff ℝ 2 f) (γ z : ℝ) {N : ℕ} (hN : 0 < N) :
    let h := 1 / (N : ℝ)
    ∃ u ∈ Ioo z (z + h), ∃ v ∈ Ioo (z - h) z,
      f (z + h) = f z + h * deriv f z + h ^ 2 / 2 * iteratedDeriv 2 f u ∧
      f (z - h) = f z - h * deriv f z + h ^ 2 / 2 * iteratedDeriv 2 f v ∧
      gridGen γ N f z = γ * z / 4 * (iteratedDeriv 2 f u + iteratedDeriv 2 f v) := by
  intro h
  have hp : 0 < h := by dsimp [h]; positivity
  have taylor (k : ℝ) (hk : k ≠ 0) : ∃ ξ ∈ uIoo z (z + k),
      f (z + k) = f z + k * deriv f z + (k ^ 2 / 2) * deriv (deriv f) ξ := by
    obtain ⟨ξ, hξ, heq⟩ :=
      taylor_mean_remainder_lagrange_iteratedDeriv (f := f) (x := z + k) (x₀ := z) (n := 1)
        (fun hcon => hk (by linarith [hcon])) hf.contDiffOn
    refine ⟨ξ, hξ, ?_⟩
    have hdiff : DifferentiableAt ℝ f z := (hf.differentiable (by simp)).differentiableAt
    have hpoly : taylorWithinEval f 1 (uIcc z (z + k)) z (z + k) = f z + k * deriv f z := by
      rw [taylorWithinEval_succ, taylor_within_zero_eval, iteratedDerivWithin_one,
        hdiff.derivWithin
          ((uniqueDiffOn_uIcc (fun hcon => hk (by linarith [hcon]))).uniqueDiffWithinAt
            left_mem_uIcc)]
      simp [smul_eq_mul]
    have hiter : iteratedDeriv (1 + 1) f ξ = deriv (deriv f) ξ := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    rw [hpoly, hiter] at heq
    have hpow : (z + k - z) ^ (1 + 1) = k ^ 2 := by ring
    have hfact : (Nat.factorial (1 + 1) : ℝ) = 2 := by norm_num [Nat.factorial]
    rw [hpow, hfact] at heq
    linarith
  obtain ⟨u, hu, hplus⟩ := taylor h hp.ne'
  obtain ⟨v, hv, hminus⟩ := taylor (-h) (neg_ne_zero.mpr hp.ne')
  simp only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero]
  rw [uIoo_of_lt (by linarith)] at hu
  rw [← sub_eq_add_neg, uIoo_of_gt (by linarith)] at hv
  rw [← sub_eq_add_neg, neg_mul, ← sub_eq_add_neg, neg_sq] at hminus
  refine ⟨u, hu, v, hv, hplus, hminus, ?_⟩
  change γ * (N : ℝ) ^ 2 * z / 2 * (f (z + h) - 2 * f z + f (z - h)) = _
  rw [hplus, hminus]; dsimp only [h]; field_simp; ring

/-- **Taylor expansions on the critical branching grid.**
For a critical birth–death chain on masses $z=k/N$, the two jumps of size $1/N$ have rate
$\gamma N^2 z/2$ each, where $\gamma>0$ and $N\ge1$. Write $A_N$ for its generator and
$Af(z)=\gamma z f''(z)/2$. For a compactly supported $C^2$ function $f$ on the real line,
$A_N f(0)=0$. At positive grid points the forward and backward Taylor expansions have quadratic
terms $f''(u)/(2N^2)$ and $f''(v)/(2N^2)$ at points strictly inside the respective steps.
Thus $A_N f(z)=\gamma z(f''(u)+f''(v))/4$. The supremum of $|A_N f-Af|$ over the grid tends to
zero as $N\to\infty$, and $|A_N f|$ is bounded uniformly in both $N$ and the grid point.

Sources:
- D. A. Dawson, *Introductory Lectures on Stochastic Population Systems*,
  [§4.3, (4.24), p. 41, and §4.4.1, (4.50), p. 45](https://arxiv.org/pdf/1705.03781#page=46),
  for the two generators, with zero drift and grid jump rates scaled by $\gamma/2$.
- D. Levy, *Introduction to Numerical Analysis* (2021),
  [§5.1, (5.2), p. 89](https://www.math.umd.edu/~dlevy/resources/notes.pdf#page=93).
  Levy gives the forward Taylor remainder; applying it to the reflected function gives the backward
  one. The whole-grid convergence and the bound uniform in $N$ are derived here. -/
theorem critical_branching_grid_limit {γ : ℝ} (hγ : 0 < γ) {f : ℝ → ℝ}
    (hf : ContDiff ℝ 2 f) (hc : HasCompactSupport f) :
    let z := fun (N k : ℕ) ↦ (k : ℝ) / N
    let G := fun (N : ℕ) (x : ℝ) ↦ γ * (N : ℝ) ^ 2 * x / 2 *
      (f (x + 1 / N) - 2 * f x + f (x - 1 / N))
    let A := fun x ↦ γ * x / 2 * iteratedDeriv 2 f x
    (∀ N : ℕ, 0 < N → G N 0 = 0 ∧ ∀ k : ℕ, 0 < k →
      let x := z N k
      let h := 1 / (N : ℝ)
      ∃ u ∈ Ioo x (x + h), ∃ v ∈ Ioo (x - h) x,
        f (x + h) = f x + h * deriv f x + h ^ 2 / 2 * iteratedDeriv 2 f u ∧
        f (x - h) = f x - h * deriv f x + h ^ 2 / 2 * iteratedDeriv 2 f v ∧
        G N x = γ * x / 4 * (iteratedDeriv 2 f u + iteratedDeriv 2 f v)) ∧
    Tendsto (fun N : ℕ ↦ ⨆ k : ℕ, |G N (z N k) - A (z N k)|) atTop (𝓝 0) ∧
    ∃ C : ℝ, ∀ N : ℕ, 0 < N → ∀ k : ℕ, |G N (z N k)| ≤ C := by
  intro z G A
  let d := iteratedDeriv 2 f
  have hd : Continuous d := hf.continuous_iteratedDeriv 2 le_rfl
  have hcd : HasCompactSupport d := by
    simpa only [d, iteratedDeriv_succ, iteratedDeriv_zero] using hc.deriv.deriv
  obtain ⟨B, hB⟩ := hcd.exists_bound_of_continuous hd
  obtain ⟨R, hR⟩ := hcd.bddAbove
  let K := max R 0 + 1
  have hK : 0 < K := by dsimp only [K]; linarith [le_max_right R 0]
  have hz0 (x : ℝ) (hx : R < x) : d x = 0 := by
    by_contra hn; exact hx.not_ge (hR (subset_tsupport d hn))
  have hb0 : 0 ≤ B := (norm_nonneg _).trans (hB 0)
  have hG (N k : ℕ) (hN : 0 < N) :
      |G N (z N k)| ≤ γ * K / 4 * (B + B) := by
    let x := z N k
    have hx : 0 ≤ x := by dsimp [x, z]; positivity
    obtain ⟨u, hu, v, hv, _, _, h⟩ := two_steps hf γ x hN
    change |gridGen γ N f x| ≤ _; rw [h, abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ * x / 4)]
    by_cases hxK : x ≤ K
    · exact mul_le_mul (by gcongr) ((abs_add_le ..).trans (add_le_add (hB u) (hB v)))
        (abs_nonneg _) (by positivity)
    · have hstep : 1 / (N : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hN)
      have hR' : R + 1 ≤ K := by dsimp [K]; linarith [le_max_left R 0]
      change γ * x / 4 * |d u + d v| ≤ _
      rw [hz0 u (by linarith [hu.1]), hz0 v (by linarith [hv.1]), zero_add, abs_zero, mul_zero]
      positivity
  refine ⟨fun N hN ↦ ⟨by simp [G], fun k _ ↦ two_steps hf γ (z N k) hN⟩, ?_,
    ⟨_, fun N hN k ↦ hG N k hN⟩⟩
  apply Metric.tendsto_nhds.mpr; intro ε hε
  let C := γ * K + 1
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.mp
    (hcd.uniformContinuous_of_continuous hd) (ε / C) (div_pos hε hC)
  filter_upwards [eventually_gt_atTop (0 : ℕ),
    (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually (eventually_lt_nhds hδ)] with N hN hn
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.iSup_nonneg (fun k ↦ abs_nonneg _))]
  apply lt_of_le_of_lt (ciSup_le fun k ↦ ?_) (half_lt_self hε)
  let x := z N k
  have hx : 0 ≤ x := by dsimp [x, z]; positivity
  obtain ⟨u, hu, v, hv, _, _, h⟩ := two_steps hf γ x hN
  change |gridGen γ N f x - γ * x / 2 * d x| ≤ ε / 2
  rw [h]; change |γ * x / 4 * (d u + d v) - γ * x / 2 * d x| ≤ _
  by_cases hxK : x ≤ K
  · have h₁ : |d u - d x| < ε / C :=
      hcont (by rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hu.1)]; linarith [hu.2])
    have h₂ : |d v - d x| < ε / C :=
      hcont (by rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hv.2)]; linarith [hv.1])
    rw [show γ * x / 4 * (d u + d v) - γ * x / 2 * d x =
      γ * x / 4 * ((d u - d x) + (d v - d x)) by ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ γ * x / 4)]
    calc _ ≤ C / 4 * (ε / C + ε / C) :=
           mul_le_mul (by dsimp [C]; nlinarith [mul_le_mul_of_nonneg_left hxK hγ.le])
           ((abs_add_le ..).trans (add_le_add h₁.le h₂.le)) (abs_nonneg _) (by positivity)
         _ = _ := by field_simp; ring
  · have hstep : 1 / (N : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hN)
    have hR' : R + 1 ≤ K := by dsimp [K]; linarith [le_max_left R 0]
    rw [hz0 u (by linarith [hu.1]), hz0 v (by linarith [hv.1]), hz0 x (by linarith)]
    simp only [add_zero, mul_zero, sub_self, abs_zero]; positivity

end ProbabilityTheory
