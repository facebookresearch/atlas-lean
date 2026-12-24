/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Analysis.ODE.TriangularPicard
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Real.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.MetricSpace.Cauchy

open Function Polynomial MeasureTheory intervalIntegral Filter Set
open scoped Topology
open MathlibExt.TriangularPicard

private def leblDrift : (i : ℕ) → ℝ → (Fin i → ℝ) → ℝ
  | 0 => fun _ _ ↦ 0
  | i+1 => fun t u ↦ t * u (Fin.last i)

private noncomputable abbrev P := step (E := fun _ ↦ ℝ) leblDrift 0 (fun _ ↦ 2)
private noncomputable def row (seed : ℕ → ℝ → ℝ) (i : ℕ) := (P^[i+1] seed) i

private lemma next_row (seed : ℕ → ℝ → ℝ) (i : ℕ) (p q : ℝ[X])
    (hp : ∀ x, row seed i x = p.eval x) (hq : q.eval 0 = 2)
    (hd : ∀ x, q.derivative.eval x = x * p.eval x) (t : ℝ) : row seed (i+1) t = q.eval t := by
  rw [row, iterate_succ_apply' P (i+1) seed]
  change 2 + (∫ s in 0..t, s * row seed i s) = q.eval t
  simp_rw [hp]
  have D (x : ℝ) : HasDerivAt (fun z ↦ q.eval z) (x*p.eval x) x := hd x ▸ q.hasDerivAt x
  have hc : Continuous (fun x : ℝ ↦ x * p.eval x) := continuous_id.mul
    (continuous_iff_continuousAt.mpr fun x ↦ (p.hasDerivAt x).continuousAt)
  rw [integral_eq_sub_of_hasDerivAt (fun x _ ↦ D x) (hc.intervalIntegrable ..), hq]; ring

-- Jiří Lebl, Basic Analysis I, v6.3, §6.3, Exercise 6.3.4, p. 252 asks for the scalar Picard
-- iterates through index four for y′=t y, y(0)=2. Encode the scalar recursion as a triangular
-- cascade: coordinate zero stays at two and the later drifts read the preceding coordinate.
-- Round five then contains all five polynomials simultaneously, regardless of the seed.
example (seed : ℕ → ℝ → ℝ) (t : ℝ) :
    let u := P^[5] seed
    u 0 t = 2 ∧ u 1 t = 2+t^2 ∧ u 2 t = 2+t^2+t^4/4 ∧
      u 3 t = 2+t^2+t^4/4+t^6/24 ∧ u 4 t = 2+t^2+t^4/4+t^6/24+t^8/192 := by
  let p₁ : ℝ[X] := 2+X^2
  let p₂ : ℝ[X] := p₁+C (1/4)*X^4
  let p₃ : ℝ[X] := p₂+C (1/24)*X^6
  let p₄ : ℝ[X] := p₃+C (1/192)*X^8
  have h₀ (x : ℝ) : row seed 0 x = (2 : ℝ[X]).eval x := by simp [row,P,step,leblDrift]
  have h₁ := next_row seed 0 2 p₁ h₀ (by simp [p₁]) (by intro x; norm_num [p₁]; ring)
  have h₂ := next_row seed 1 p₁ p₂ h₁ (by simp [p₂,p₁]) (by intro x; norm_num [p₂,p₁]; ring)
  have h₃ := next_row seed 2 p₂ p₃ h₂ (by simp [p₃,p₂,p₁]) (by intro x; norm_num [p₃,p₂,p₁]; ring)
  have h₄ := next_row seed 3 p₃ p₄ h₃ (by simp [p₄,p₃,p₂,p₁]) (by
    intro x; norm_num [p₄,p₃,p₂,p₁]; ring)
  have hit (i : ℕ) (hi : i < 5) : (P^[5] seed) i t = row seed i t :=
    congrFun (rounds_agree (E := fun _ ↦ ℝ) leblDrift 0 _ seed seed i 5 (i+1) hi (by omega)) t
  dsimp only; rw [hit 0 (by decide), hit 1 (by decide), hit 2 (by decide), hit 3 (by decide),
    hit 4 (by decide), h₀, h₁, h₂, h₃, h₄]
  norm_num [p₄,p₃,p₂,p₁]; and_intros <;> ring

-- Different seed paths and different round counts agree on the entire second coordinate path.
example (v w : ℕ → ℝ → ℝ) : (P^[3] v) 2 = (P^[9] w) 2 :=
  rounds_agree (E := fun _ ↦ ℝ) leblDrift 0 _ v w 2 3 9 (by decide) (by decide)

private noncomputable def rootDrift : (i : ℕ) → ℝ → (Fin i → ℝ) → ℝ
  | 0 => fun _ _ ↦ 0
  | 1 => fun _ v ↦ Real.sqrt |v 0|
  | _+2 => fun _ _ ↦ 0

private def rootPath : ℕ → ℝ → ℝ
  | 0 => fun _ ↦ 4
  | 1 => fun t ↦ 5+2*(t-3)
  | _+2 => fun _ ↦ 0

-- The square-root drift acts on a previous coordinate, not on the coordinate being solved.
-- At initial time three the first coordinate is four, so the next one has constant slope two.
example (seed : ℕ → ℝ → ℝ) :
    let y := fun i ↦ ((step (E := fun _ ↦ ℝ) rootDrift 3 (fun j ↦ rootPath j 3))^[i+1] seed) i
    y 1 3 = 5 ∧ (∀ t, HasDerivAt (y 1) (Real.sqrt |y 0 t|) t) ∧ y = rootPath := by
  have cont (i : ℕ) : Continuous (uncurry (rootDrift i)) := by
    rcases i with _ | i; exact continuous_const
    cases i with
    | zero => exact Real.continuous_sqrt.comp (((continuous_apply 0).comp continuous_snd).abs)
    | succ i => exact continuous_const
  obtain ⟨sol, unique⟩ := diagonal_unique_solution (E := fun _ ↦ ℝ) cont 3 _ seed
  refine ⟨?_, (sol 1).2, (unique rootPath ?_).symm⟩
  · simpa [rootPath] using (sol 1).1
  · intro i; refine ⟨rfl, fun t ↦ ?_⟩; rcases i with _ | i
    · exact hasDerivAt_const t 4
    · cases i with
      | zero =>
        have h₄ : Real.sqrt (4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        convert ((((hasDerivAt_id t).sub_const 3).const_mul 2).const_add 5) using 1 <;>
          norm_num [rootPath, rootDrift, h₄]
      | succ i => exact hasDerivAt_const t 0

-- The Banach space of coordinate i can itself depend on i. With zero drift all coordinates
-- of these growing vectors retain their own prescribed initial values.
example (a : (i : ℕ) → Fin (i+1) → ℝ) (seed : (i : ℕ) → ℝ → Fin (i+1) → ℝ) :
    let F := fun (i : ℕ) (_ : ℝ) (_ : (j : Fin i) → Fin (j.val+1) → ℝ) ↦ (0 : Fin (i+1) → ℝ)
    ∀ i, ((step F 7 a)^[i+1] seed) i = fun _ ↦ a i := by
  dsimp only
  obtain ⟨_, unique⟩ := diagonal_unique_solution (E := fun i ↦ Fin (i+1) → ℝ)
    (F := fun _ _ _ ↦ 0) (fun _ ↦ continuous_const) 7 a seed
  have eq := unique (fun j _ ↦ a j) (fun j ↦ ⟨rfl, fun t ↦ hasDerivAt_const t _⟩)
  exact fun i ↦ congrFun eq.symm i

-- At time one each coordinate eventually equals one, but the outputs are not uniformly
-- Cauchy in the coordinate index: rounds k and k+1 differ by one at index k.
example : ∃ F : (i : ℕ) → ℝ → (Fin i → ℝ) → ℝ,
    (∀ i, Continuous (uncurry (F i))) ∧
    let u := fun k i ↦ ((step (E := fun _ ↦ ℝ) F 0 (fun _ ↦ 0))^[k] (fun _ _ ↦ 0)) i 1
    (∀ i, Tendsto (fun k ↦ u k i) atTop (𝓝 1)) ∧ ¬ UniformCauchySeqOn u atTop univ := by
  obtain ⟨F, cont, H⟩ := sharp_rounds
  refine ⟨F, cont, ?_, ?_⟩
  · intro i; apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop i] with k hk; simp [H,hk]
  · intro hc
    obtain ⟨N, hN⟩ := Metric.uniformCauchySeqOn_iff.mp hc 1 zero_lt_one
    have b := hN (N+1) (by omega) N le_rfl N (mem_univ N)
    norm_num [H, Real.dist_eq] at b
