/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.Meromorphic.Divisor
public import MathlibExt.Data.Set.Density

import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Star
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Polynomial.MahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Monotonicity.Lemmas
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import MathlibExt.Data.Set.DensityLiminf

/-!
# Positive-density unimodular Taylor coefficients

`Complex.zeroCount` counts zeros with multiplicity in closed disks for nonzero entire
functions. `Complex.zeroCount_eq_finsum_analyticOrderNatAt` computes the count from
analytic orders. The exponential-type dichotomy
`Complex.le_liminf_zeroCount_div_or_eq_mul_exp` gives a uniform lower bound on zeros
per radius or a unit exponential representation under its Taylor coefficient and
growth hypotheses.

The dichotomy copies Theorem 3 (printed page 6) from a prior formalization of
Lior Hadassi and Mikhail Sodin's paper *Taylor coefficients and zeroes of entire
functions of exponential type* (arXiv:2504.13104v1, 2025),
`FormalizedPapers/Analysis/HadassiSodin2025/ZeroDensity/ZeroDensity.lean`.

The original producer of the legacy proof is unverified.
-/

open Filter
open scoped BigOperators Topology

namespace Complex

open scoped Classical in
/-- For a nonzero entire function, `zeroCount F R` counts zeros in the closed disk of radius
`R` centered at zero, with multiplicity. In general it sums the integer-valued meromorphic
divisor and casts the sum to `ℝ`. Poles contribute negative orders. The value is zero if
`F` is not meromorphic on the disk, if `F` is identically zero, or if `R < 0`. -/
@[expose] public noncomputable def zeroCount (F : ℂ → ℂ) (R : ℝ) : ℝ :=
  ((∑ᶠ z : ℂ, MeromorphicOn.divisor F (Metric.closedBall 0 R) z : ℤ) : ℝ)

open scoped Classical in
/-- For a function analytic at every point of the closed disk, the zero count is the finite
sum of the natural analytic orders there. Nonzeros and points of infinite order contribute
zero. -/
public theorem zeroCount_eq_finsum_analyticOrderNatAt {F : ℂ → ℂ} {R : ℝ}
    (hF : AnalyticOnNhd ℂ F (Metric.closedBall 0 R)) :
    zeroCount F R =
      ∑ᶠ z : ℂ, if z ∈ Metric.closedBall 0 R then (analyticOrderNatAt F z : ℝ) else 0 := by
  let D := MeromorphicOn.divisor F (Metric.closedBall 0 R)
  calc
    zeroCount F R = ∑ᶠ z : ℂ, (D z : ℝ) :=
      (Int.castAddHom ℝ).map_finsum (D.finiteSupport (isCompact_closedBall 0 R))
    _ = _ := by
      apply finsum_congr
      intro z
      split_ifs with hz
      · dsimp only [D]
        rw [MeromorphicOn.AnalyticOnNhd.divisor_apply hF hz, analyticOrderNatAt]
        cases analyticOrderAt F z using ENat.recTopCoe <;> simp
      · rw [D.apply_eq_zero_of_notMem hz, Int.cast_zero]

/-- The closed-disk zero count of a constant function is zero. -/
public theorem zeroCount_const (c : ℂ) (R : ℝ) : zeroCount (fun _ => c) R = 0 := by
  simp [zeroCount, MeromorphicOn.divisor_const]

/-- An entire function has a nonnegative zero count at every radius. -/
public theorem zeroCount_nonneg {F : ℂ → ℂ} (hF : Differentiable ℂ F) (R : ℝ) :
    0 ≤ zeroCount F R := by
  unfold zeroCount
  have hD := MeromorphicOn.AnalyticOnNhd.divisor_nonneg
    (show AnalyticOnNhd ℂ F (Metric.closedBall 0 R) from fun z _ => hF.analyticAt z)
  exact_mod_cast finsum_nonneg hD

/-- The closed-disk zero count of an entire function is monotone in the radius. -/
public theorem zeroCount_mono {F : ℂ → ℂ} (hF : Differentiable ℂ F) : Monotone (zeroCount F) := by
  classical
  intro r R hrR
  let Dr := MeromorphicOn.divisor F (Metric.closedBall 0 r)
  let DR := MeromorphicOn.divisor F (Metric.closedBall 0 R)
  have hFR : AnalyticOnNhd ℂ F (Metric.closedBall 0 R) := fun z _ => hF.analyticAt z
  have hsubset : Metric.closedBall (0 : ℂ) r ⊆ Metric.closedBall 0 R :=
    Metric.closedBall_subset_closedBall hrR
  have hle (z : ℂ) : Dr z ≤ DR z := by
    dsimp only [Dr, DR]
    rw [← hFR.meromorphicOn.divisor_restrict hsubset, Function.locallyFinsuppWithin.restrict_apply]
    split_ifs
    · exact le_rfl
    · exact MeromorphicOn.AnalyticOnNhd.divisor_nonneg hFR z
  have H := finsum_le_finsum (Dr.finiteSupport (isCompact_closedBall 0 r))
    (DR.finiteSupport (isCompact_closedBall 0 R)) hle
  change ((∑ᶠ z : ℂ, Dr z : ℤ) : ℝ) ≤ ((∑ᶠ z : ℂ, DR z : ℤ) : ℝ)
  exact_mod_cast H

end Complex

open Complex (zeroCount zeroCount_mono)

open scoped Classical in
private noncomputable def unitLowerDensity (ω : ℕ → ℂ) : ℝ :=
  liminf (fun N : ℕ =>
    ((Finset.Icc 1 N).filter (fun n => ‖ω n‖ = 1)).card / (N : ℝ)) atTop

private theorem small_disc_factor {F : ℂ → ℂ} {c : ℂ} {r R M : ℝ}
    (hr : 0 ≤ r) (hrR : r < R)
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 R))
    (hc : ‖c‖ ≤ r) (hFc : F c = 0)
    (hM : ∀ z ∈ Metric.sphere (0 : ℂ) R, ‖F z‖ ≤ M) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (Metric.closedBall 0 R) ∧
      (∀ z, F z = (z - c) * G z) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖G z‖ ≤ M / (R - r) := by
  classical
  have hR : 0 < R := lt_of_le_of_lt hr hrR
  have hcn : Metric.closedBall (0 : ℂ) R ∈ 𝓝 c :=
    Metric.closedBall_mem_nhds_of_mem (by simpa using lt_of_le_of_lt hc hrR)
  have hG := (Complex.differentiableOn_dslope hcn).mpr hF
  refine ⟨dslope F c, hG, ?_, ?_⟩
  · intro z
    simpa [smul_eq_mul, hFc] using (sub_smul_dslope F c z).symm
  · intro z hz
    apply Complex.norm_le_of_forall_mem_frontier_norm_le (Metric.isBounded_ball)
      (hG.mono Metric.closure_ball_subset_closedBall).diffContOnCl ?_
      (by simpa [closure_ball (0 : ℂ) hR.ne'] using hz)
    intro w hw
    have hwR : ‖w‖ = R := by simpa [frontier_ball (0 : ℂ) hR.ne'] using hw
    have hwc : w ≠ c := by intro h; subst w; linarith
    rw [dslope_of_ne F hwc, slope, hFc, vsub_eq_sub, sub_zero, norm_smul, norm_inv]
    calc ‖w - c‖⁻¹ * ‖F w‖ = ‖F w‖ / ‖w - c‖ := by ring
      _ ≤ M / (R - r) := by
        apply div_le_div₀ ((norm_nonneg _).trans (hM w (by simpa using hwR)))
          (hM w (by simpa using hwR))
          (sub_pos.mpr hrR)
        have hn := norm_sub_norm_le w c
        linarith

private theorem finite_zero_bound {F : ℂ → ℂ} {r R M : ℝ}
    (hr : 0 ≤ r) (hrR : r < R)
    (hF : DifferentiableOn ℂ F (Metric.closedBall 0 R))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖F z‖ ≤ M)
    (s : Finset ℂ) (hs : ∀ c ∈ s, ‖c‖ ≤ r ∧ F c = 0) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r,
      ‖F z‖ ≤ M * (2 * r / (R - r)) ^ s.card := by
  classical
  induction s using Finset.induction_on generalizing F M with
  | empty =>
      intro z hz
      simpa using hM z (Metric.closedBall_subset_closedBall hrR.le hz)
  | @insert c s hcs ih =>
      have hc := hs c (Finset.mem_insert_self c s)
      obtain ⟨G, hG, hFG, hGM⟩ := small_disc_factor hr hrR hF hc.1 hc.2
        (fun z hz => hM z (Metric.sphere_subset_closedBall hz))
      have hsG : ∀ b ∈ s, ‖b‖ ≤ r ∧ G b = 0 := by
        intro b hb
        refine ⟨(hs b (Finset.mem_insert_of_mem hb)).1, ?_⟩
        have hbF := (hs b (Finset.mem_insert_of_mem hb)).2
        rw [hFG b] at hbF
        exact (mul_eq_zero.mp hbF).resolve_left
          (sub_ne_zero.mpr (fun h => hcs (h ▸ hb)))
      intro z hz
      have hz' : ‖z‖ ≤ r := by simpa using hz
      have hzero : 0 ≤ M / (R - r) :=
        (norm_nonneg _).trans (hGM 0 (by simpa using hr.trans hrR.le))
      calc ‖F z‖ = ‖z - c‖ * ‖G z‖ := by rw [hFG z, norm_mul]
        _ ≤ (2 * r) * ((M / (R - r)) * (2 * r / (R - r)) ^ s.card) := by
          apply mul_le_mul
          · exact (norm_sub_le z c).trans (by linarith)
          · exact ih hG hGM hsG z hz
          · exact norm_nonneg _
          · positivity
        _ = M * (2 * r / (R - r)) ^ (insert c s).card := by
          rw [Finset.card_insert_of_notMem hcs, pow_succ]
          ring

private theorem logarithm_on_ball {f : ℂ → ℂ} {R : ℝ} (hR : 0 < R)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 R))
    (hn : ∀ z ∈ Metric.ball (0 : ℂ) R, f z ≠ 0) :
    ∃ g : ℂ → ℂ, g 0 = 0 ∧ DifferentiableOn ℂ g (Metric.ball 0 R) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) R, f z = f 0 * Complex.exp (g z) := by
  classical
  have hq : DifferentiableOn ℂ (fun z => deriv f z / f z) (Metric.ball 0 R) :=
    (hf.deriv Metric.isOpen_ball).div hf hn
  obtain ⟨g, hg0, hg⟩ := hq.isExactOn_ball.with_val_at 0 0
  have hgD : DifferentiableOn ℂ g (Metric.ball 0 R) :=
    fun z hz => (hg z hz).differentiableAt.differentiableWithinAt
  refine ⟨g, hg0, hgD, ?_⟩
  have hprod : ∀ z ∈ Metric.ball (0 : ℂ) R,
      HasDerivAt (fun z => f z * Complex.exp (-g z)) 0 z := by
    intro z hz
    convert ((hf.differentiableAt (Metric.isOpen_ball.mem_nhds hz)).hasDerivAt.mul
      (hg z hz).neg.cexp) using 1
    field_simp [hn z hz]
    ring
  have heq : ∀ z ∈ Metric.ball (0 : ℂ) R,
      f z * Complex.exp (-g z) = f 0 := by
    intro z hz
    have H := Metric.isOpen_ball.is_const_of_deriv_eq_zero
      (convex_ball (0 : ℂ) R).isPreconnected
      (fun z hz => (hprod z hz).differentiableAt.differentiableWithinAt)
      (fun z hz => (hprod z hz).deriv) hz (Metric.mem_ball_self hR)
    simpa [hg0] using H
  intro z hz
  have H := congrArg (fun w : ℂ => w * Complex.exp (g z)) (heq z hz)
  simpa [mul_assoc, ← Complex.exp_add] using H

private theorem analytic_linear_remainder {g : ℂ → ℂ} {R M : ℝ} (hR : 0 < R)
    (hg : DifferentiableOn ℂ g (Metric.closedBall 0 R)) (hg0 : g 0 = 0)
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖g z‖ ≤ M) :
    ∃ a : ℂ, ‖a‖ ≤ M / R ∧ ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖g z - z * a‖ ≤ 2 * M / R ^ 2 * ‖z‖ ^ 2 := by
  classical
  obtain ⟨G, hG, hgG, hGM⟩ := small_disc_factor (le_refl 0) hR hg
    (by simp) hg0 (fun z hz => hM z (Metric.sphere_subset_closedBall hz))
  simp only [sub_zero] at hgG hGM
  have hH : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖G z - G 0‖ ≤ 2 * M / R := by
    intro z hz
    calc ‖G z - G 0‖ ≤ ‖G z‖ + ‖G 0‖ := norm_sub_le _ _
      _ ≤ M / R + M / R := add_le_add (hGM z hz) (hGM 0 (by simpa using hR.le))
      _ = 2 * M / R := by ring
  obtain ⟨H, hHd, hGH, hHM⟩ := small_disc_factor (c := 0) (le_refl 0) hR (hG.sub_const (G 0))
    (by simp) (by simp) (fun z hz => hH z (Metric.sphere_subset_closedBall hz))
  refine ⟨G 0, hGM 0 (by simpa using hR.le), ?_⟩
  intro z hz
  calc ‖g z - z * G 0‖ = ‖z * (G z - G 0)‖ := by rw [hgG z]; congr 1; ring
    _ = ‖z‖ ^ 2 * ‖H z‖ := by rw [hGH z]; simp [pow_two, mul_assoc]
    _ ≤ ‖z‖ ^ 2 * ((2 * M / R) / (R - 0)) :=
      mul_le_mul_of_nonneg_left (hHM z hz) (sq_nonneg _)
    _ = 2 * M / R ^ 2 * ‖z‖ ^ 2 := by ring

private theorem spaced_product (m i : ℕ) (hi : i ≤ m) :
    ∏ j ∈ (Finset.range (m + 1)).erase i, |(i : ℝ) - j| =
      (i.factorial : ℝ) * ((m - i).factorial : ℝ) := by
  classical
  induction m generalizing i with
  | zero =>
      have : i = 0 := Nat.eq_zero_of_le_zero hi
      simp [this]
  | succ m ih =>
      by_cases him : i = m + 1
      · subst i
        rw [Finset.range_add_one, Finset.erase_insert (by simp)]
        simp only [Nat.sub_self, Nat.factorial_zero, Nat.cast_one, mul_one]
        have heq : ∀ j ∈ Finset.range (m + 1),
            |((m + 1 : ℕ) : ℝ) - j| = (m + 1 - j : ℕ) := by
          intro j hj
          have hj' : j ≤ m + 1 := (Finset.mem_range.mp hj).le
          rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hj')),
            Nat.cast_sub hj']
        rw [Finset.prod_congr rfl heq, ← Finset.prod_range_reflect]
        have hrfl : ∀ j ∈ Finset.range (m + 1),
            m + 1 - (m + 1 - 1 - j) = j + 1 := by
          intro j hj
          have := Finset.mem_range.mp hj
          omega
        simp_rw [← Nat.cast_prod]
        congr 1
        simpa only [Finset.prod_congr rfl hrfl] using
          (Finset.prod_range_add_one_eq_factorial (m + 1))
      · have him' : i ≤ m := by omega
        rw [Finset.range_add_one, Finset.erase_insert_of_ne (Ne.symm him),
          Finset.prod_insert (by simp), ih i him']
        have hmi : m + 1 - i = (m - i) + 1 := by omega
        rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast him'.trans (Nat.le_succ m))),
          hmi, Nat.factorial_succ]
        push_cast
        rw [Nat.cast_sub him']
        ring

private theorem nat_node_injective {v : ℕ → ℝ} {m : ℕ}
    (hv : ∀ i ≤ m, ∀ j ≤ m, |(i : ℝ) - j| ≤ |v i - v j|) :
    Set.InjOn (fun i => (v i : ℂ)) (Finset.range (m + 1)) := by
  classical
  intro i hi j hj hij
  have heq : v i = v j := Complex.ofReal_injective hij
  have hh := hv i (by simpa using Finset.mem_range.mp hi) j
    (by simpa using Finset.mem_range.mp hj)
  rw [heq, sub_self, abs_zero] at hh
  exact_mod_cast sub_eq_zero.mp (abs_nonpos_iff.mp hh)

private theorem lagrange_basis_bound {v : ℕ → ℝ} {m i : ℕ} {T : ℝ} {z : ℂ}
    (hi : i ≤ m) (hT : 0 ≤ T)
    (hv : ∀ i ≤ m, ∀ j ≤ m, |(i : ℝ) - j| ≤ |v i - v j|)
    (hz : ∀ j ≤ m, ‖z - (v j : ℂ)‖ ≤ T) :
    ‖(Lagrange.basis (Finset.range (m + 1)) (fun j => (v j : ℂ)) i).eval z‖ ≤
      T ^ m / ((i.factorial : ℝ) * ((m - i).factorial : ℝ)) := by
  classical
  have hcard : ((Finset.range (m + 1)).erase i).card = m := by
    rw [Finset.card_erase_of_mem (by simpa using hi), Finset.card_range]
    omega
  simp only [Lagrange.basis, Polynomial.eval_prod, Lagrange.basisDivisor,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_sub, Polynomial.eval_X,
    norm_prod, norm_mul, norm_inv]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, ← div_eq_inv_mul]
  have hp : 0 < (i.factorial : ℝ) * ((m - i).factorial : ℝ) := by positivity
  have hden : (i.factorial : ℝ) * ((m - i).factorial : ℝ) ≤
      ∏ j ∈ (Finset.range (m + 1)).erase i, ‖(v i : ℂ) - v j‖ := by
    rw [← spaced_product m i hi]
    apply Finset.prod_le_prod₀
    · intro j hj; positivity
    · intro j hj
      simpa only [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        using hv i hi j (by have := Finset.mem_range.mp (Finset.mem_erase.mp hj).2; omega)
  apply div_le_div₀ (pow_nonneg hT _) ?_ hp hden
  calc (∏ j ∈ (Finset.range (m + 1)).erase i, ‖z - (v j : ℂ)‖)
      ≤ ∏ _j ∈ (Finset.range (m + 1)).erase i, T := by
        apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        intro j hj
        apply hz j
        have := Finset.mem_range.mp (Finset.mem_erase.mp hj).2
        omega
    _ = T ^ m := by simp [hcard]

private theorem factorial_reciprocal_sum (m : ℕ) :
    ∑ i ∈ Finset.range (m + 1),
      (1 : ℝ) / ((i.factorial : ℝ) * ((m - i).factorial : ℝ)) =
      2 ^ m / (m.factorial : ℝ) := by
  classical
  have hi (i : ℕ) (hi : i ∈ Finset.range (m + 1)) :
      (1 : ℝ) / ((i.factorial : ℝ) * ((m - i).factorial : ℝ)) =
        (m.choose i : ℝ) / (m.factorial : ℝ) := by
    have H := Nat.choose_mul_factorial_mul_factorial (show i ≤ m by simpa using hi)
    have H' : (m.choose i : ℝ) * i.factorial * (m - i).factorial = m.factorial := by
      exact_mod_cast H
    field_simp
    nlinarith [H']
  rw [Finset.sum_congr rfl hi, ← Finset.sum_div, ← Nat.cast_sum, Nat.sum_range_choose,
    Nat.cast_pow, Nat.cast_ofNat]

private theorem polynomial_interpolation_bound {p : Polynomial ℂ} {v : ℕ → ℝ} {m : ℕ}
    {T E : ℝ} {z : ℂ} (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hp : p.natDegree ≤ m)
    (hv : ∀ i ≤ m, ∀ j ≤ m, |(i : ℝ) - j| ≤ |v i - v j|)
    (hz : ∀ j ≤ m, ‖z - (v j : ℂ)‖ ≤ T)
    (hval : ∀ j ≤ m, ‖p.eval (v j : ℂ)‖ ≤ E) :
    ‖p.eval z‖ ≤ E * (2 * T) ^ m / (m.factorial : ℝ) := by
  classical
  have hdeg : p.degree < ((Finset.range (m + 1)).card : WithBot ℕ) := by
    rw [Finset.card_range]
    exact lt_of_le_of_lt (Polynomial.degree_le_of_natDegree_le hp) (by exact_mod_cast Nat.lt_succ_self m)
  have heq := Lagrange.eq_interpolate (nat_node_injective hv) hdeg
  conv_lhs => rw [heq, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
  calc ‖∑ i ∈ Finset.range (m + 1),
        (Polynomial.C (p.eval (v i : ℂ)) *
          Lagrange.basis (Finset.range (m + 1)) (fun j => (v j : ℂ)) i).eval z‖
      ≤ ∑ i ∈ Finset.range (m + 1),
        E * (T ^ m / ((i.factorial : ℝ) * ((m - i).factorial : ℝ))) := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro i hi
        simp only [Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
        apply mul_le_mul (hval i (by simpa using hi))
          (lagrange_basis_bound (by simpa using hi) hT hv hz) (norm_nonneg _) hE
    _ = E * (2 * T) ^ m / (m.factorial : ℝ) := by
      have H (i : ℕ) : E * (T ^ m / ((i.factorial : ℝ) * ((m - i).factorial : ℝ))) =
          (E * T ^ m) * ((1 : ℝ) / ((i.factorial : ℝ) * ((m - i).factorial : ℝ))) := by ring
      simp_rw [H]
      rw [← Finset.mul_sum, factorial_reciprocal_sum]
      rw [mul_pow]
      ring

private theorem polynomial_interpolation_exp_bound {p : Polynomial ℂ} {v : ℕ → ℝ} {m : ℕ}
    {T E : ℝ} {z : ℂ} (hT : 0 ≤ T) (hE : 0 ≤ E)
    (hp : p.natDegree ≤ m)
    (hv : ∀ i ≤ m, ∀ j ≤ m, |(i : ℝ) - j| ≤ |v i - v j|)
    (hz : ∀ j ≤ m, ‖z - (v j : ℂ)‖ ≤ T)
    (hval : ∀ j ≤ m, ‖p.eval (v j : ℂ)‖ ≤ E) :
    ‖p.eval z‖ ≤ E * Real.exp (2 * T) := by
  classical
  apply (polynomial_interpolation_bound hT hE hp hv hz hval).trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left
    (Real.pow_div_factorial_le_exp (2 * T) (mul_nonneg (by norm_num) hT) m) hE

private theorem factorial_lower (m : ℕ) : (m / Real.exp 1) ^ m ≤ (m.factorial : ℝ) := by
  classical
  by_cases hm : m = 0
  · simp [hm]
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hm
  have hroot : (1 : ℝ) ≤ Real.sqrt (2 * Real.pi * m) := by
    rw [Real.le_sqrt (by norm_num) (by positivity)]
    nlinarith [Real.two_le_pi]
  exact (le_mul_of_one_le_left (by positivity) hroot).trans (Stirling.le_factorial_stirling m)

private theorem interpolation_linear_scale {p : Polynomial ℂ} {v : ℕ → ℝ} {m : ℕ}
    {B E : ℝ} {z : ℂ} (hm : m ≠ 0) (hB : 0 ≤ B) (hE : 0 ≤ E)
    (hp : p.natDegree ≤ m)
    (hv : ∀ i ≤ m, ∀ j ≤ m, |(i : ℝ) - j| ≤ |v i - v j|)
    (hz : ∀ j ≤ m, ‖z - (v j : ℂ)‖ ≤ B * m)
    (hval : ∀ j ≤ m, ‖p.eval (v j : ℂ)‖ ≤ E) :
    ‖p.eval z‖ ≤ E * (2 * B * Real.exp 1) ^ m := by
  classical
  apply (polynomial_interpolation_bound (mul_nonneg hB (Nat.cast_nonneg _)) hE hp hv hz hval).trans
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  calc E * (2 * (B * m)) ^ m / (m.factorial : ℝ)
      ≤ E * (2 * (B * m)) ^ m / (m / Real.exp 1) ^ m :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) (factorial_lower m)
    _ = E * (2 * B * Real.exp 1) ^ m := by
      rw [mul_div_assoc, ← div_pow]
      congr 2
      field_simp

private theorem coefficients_from_series {F : ℂ → ℂ} {ω : ℕ → ℂ}
    (hs : ∀ z : ℂ, HasSum (fun n : ℕ => ω n * z ^ n / (n.factorial : ℂ)) (F z))
    (n : ℕ) : iteratedDeriv n F 0 = ω n := by
  classical
  let p := FormalMultilinearSeries.ofScalars ℂ (fun k => ω k / (k.factorial : ℂ))
  have hp : HasFPowerSeriesAt F p 0 := by
    rw [hasFPowerSeriesAt_iff]
    apply Filter.Eventually.of_forall
    intro z
    convert hs z using 1
    · ext k
      simp only [p, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
      ring
    · simp
  obtain ⟨r, hr⟩ := hp
  have H := hr.factorial_smul (1 : ℂ) n
  rw [iteratedDeriv_eq_iteratedFDeriv]
  rw [← H]
  simp [p, nsmul_eq_mul,
    Nat.factorial_ne_zero, mul_div_cancel₀]

private theorem entire_order_finite {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hn : ∃ z, F z ≠ 0) (z : ℂ) : meromorphicOrderAt F z ≠ ⊤ := by
  classical
  obtain ⟨w, hw⟩ := hn
  have ha : AnalyticOnNhd ℂ F Set.univ := fun x _ => hF.analyticAt x
  apply ha.meromorphicOn.meromorphicOrderAt_ne_top_of_isPreconnected
    isPreconnected_univ (Set.mem_univ w) (Set.mem_univ z)
  simp [(hF.analyticAt w).meromorphicOrderAt_eq,
    (hF.analyticAt w).analyticOrderAt_eq_zero.mpr hw]

open scoped Classical in
private noncomputable def zeroPolynomial (F : ℂ → ℂ) (T : ℝ) : Polynomial ℂ :=
  let D := MeromorphicOn.divisor F (Metric.closedBall 0 T)
  let s := (D.finiteSupport (isCompact_closedBall 0 T)).toFinset
  ∏ z ∈ s, (Polynomial.X - Polynomial.C z) ^ (D z).toNat

private theorem zeroPolynomial_eval {F : ℂ → ℂ} (hF : Differentiable ℂ F) (T : ℝ) :
    (zeroPolynomial F T).eval =
      (∏ᶠ c : ℂ, (fun z => z - c) ^ MeromorphicOn.divisor F (Metric.closedBall 0 T) c) := by
  classical
  let D := MeromorphicOn.divisor F (Metric.closedBall 0 T)
  have ha : AnalyticOnNhd ℂ F (Metric.closedBall 0 T) := fun x _ => hF.analyticAt x
  have hD : ∀ z, 0 ≤ D z := MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha
  let hs := D.finiteSupport (isCompact_closedBall 0 T)
  rw [finprod_eq_prod_of_mulSupport_subset (s := hs.toFinset)]
  · ext z
    simp only [zeroPolynomial, Polynomial.eval_prod, Polynomial.eval_pow,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, Finset.prod_apply, Pi.pow_apply]
    apply Finset.prod_congr rfl
    intro c hc
    rw [← zpow_natCast, Int.toNat_of_nonneg (hD c)]
  · intro z hz
    simp only [Function.FactorizedRational.mulSupport] at hz
    exact hs.mem_toFinset.mpr hz

private theorem zeroPolynomial_order {F : ℂ → ℂ} (hF : Differentiable ℂ F) (T : ℝ) (z : ℂ) :
    meromorphicOrderAt (zeroPolynomial F T).eval z =
      (MeromorphicOn.divisor F (Metric.closedBall 0 T) z : WithTop ℤ) := by
  classical
  rw [zeroPolynomial_eval hF T]
  exact Function.FactorizedRational.meromorphicOrderAt_eq _
    ((MeromorphicOn.divisor F (Metric.closedBall 0 T)).finiteSupport (isCompact_closedBall 0 T))

private theorem divide_zeroPolynomial {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    (hn : ∃ z, F z ≠ 0) (T : ℝ) :
    ∃ G : ℂ → ℂ, Differentiable ℂ G ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) T, G z ≠ 0) ∧
      ∀ z, F z = (zeroPolynomial F T).eval z * G z := by
  classical
  let P := (zeroPolynomial F T).eval
  let q := fun z => F z / P z
  have hP : Differentiable ℂ P := (zeroPolynomial F T).differentiable
  have hq : MeromorphicOn q Set.univ := by
    intro z hz
    exact (hF.analyticAt z).meromorphicAt.div (hP.analyticAt z).meromorphicAt
  have hqo (z : ℂ) : meromorphicOrderAt q z =
      meromorphicOrderAt F z -
        (MeromorphicOn.divisor F (Metric.closedBall 0 T) z : WithTop ℤ) := by
    rw [fun_meromorphicOrderAt_div (hF.analyticAt z).meromorphicAt (hP.analyticAt z).meromorphicAt]
    rw [zeroPolynomial_order hF]
  have hqnn (z : ℂ) : 0 ≤ meromorphicOrderAt q z := by
    rw [hqo]
    by_cases hz : z ∈ Metric.closedBall (0 : ℂ) T
    · rw [MeromorphicOn.divisor_apply (fun x _ => (hF.analyticAt x).meromorphicAt) hz,
        WithTop.coe_untop₀_of_ne_top (entire_order_finite hF hn z),
        LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_of_ne_top (entire_order_finite hF hn z)]
    · simp only [Function.locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz,
        WithTop.coe_zero, sub_zero]
      exact (hF.analyticAt z).meromorphicOrderAt_nonneg
  let G := toMeromorphicNFOn q Set.univ
  have hGN : MeromorphicNFOn G Set.univ := meromorphicNFOn_toMeromorphicNFOn q Set.univ
  have hGo (z : ℂ) : meromorphicOrderAt G z = meromorphicOrderAt q z :=
    meromorphicOrderAt_congr (hq.toMeromorphicNFOn_eq_self_on_nhdsNE (Set.mem_univ z))
  have hGA (z : ℂ) : AnalyticAt ℂ G z :=
    (hGN (Set.mem_univ z)).meromorphicOrderAt_nonneg_iff_analyticAt.mp
      (hGo z ▸ hqnn z)
  have hG : Differentiable ℂ G := fun z => (hGA z).differentiableAt
  refine ⟨G, hG, ?_, ?_⟩
  · intro z hz
    apply (hGN (Set.mem_univ z)).meromorphicOrderAt_eq_zero_iff.mp
    rw [hGo, hqo, MeromorphicOn.divisor_apply (fun x _ => (hF.analyticAt x).meromorphicAt) hz,
      WithTop.coe_untop₀_of_ne_top (entire_order_finite hF hn z),
      LinearOrderedAddCommGroupWithTop.sub_self_eq_zero_of_ne_top (entire_order_finite hF hn z)]
  · intro z
    by_cases hpz : P z = 0
    · have hfz : F z = 0 := by
        by_contra hfz
        have hd : MeromorphicOn.divisor F (Metric.closedBall 0 T) z = 0 := by
          by_cases hz : z ∈ Metric.closedBall (0 : ℂ) T
          · simp [MeromorphicOn.divisor_apply (fun x _ => (hF.analyticAt x).meromorphicAt) hz,
              (hF.analyticAt z).meromorphicOrderAt_eq,
              (hF.analyticAt z).analyticOrderAt_eq_zero.mpr hfz]
          · simp [hz]
        have ho : meromorphicOrderAt P z = 0 := by rw [zeroPolynomial_order hF, hd]; rfl
        exact ((hP.analyticAt z).meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mp ho) hpz
      simpa only [show (zeroPolynomial F T).eval z = 0 from hpz, zero_mul] using hfz
    · have hqA : AnalyticAt ℂ q z := (hF.analyticAt z).div (hP.analyticAt z) hpz
      have hGz : G z = q z := by
        dsimp [G]
        rw [toMeromorphicNFOn_eq_toMeromorphicNFAt hq (Set.mem_univ z),
          toMeromorphicNFAt_eq_self.mpr hqA.meromorphicNFAt]
      rw [hGz]
      exact (mul_div_cancel₀ (F z) hpz).symm

private theorem zeroPolynomial_degree (F : ℂ → ℂ) (T : ℝ) :
    (zeroPolynomial F T).natDegree =
      ∑ z ∈ ((MeromorphicOn.divisor F (Metric.closedBall 0 T)).finiteSupport
        (isCompact_closedBall 0 T)).toFinset,
        (MeromorphicOn.divisor F (Metric.closedBall 0 T) z).toNat := by
  classical
  unfold zeroPolynomial
  dsimp only
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun z hz => (Polynomial.monic_X_sub_C z).pow _)]
  simp

private theorem zeroPolynomial_degree_count {F : ℂ → ℂ} (hF : Differentiable ℂ F) (T : ℝ) :
    ((zeroPolynomial F T).natDegree : ℤ) =
      ∑ᶠ z : ℂ, MeromorphicOn.divisor F (Metric.closedBall 0 T) z := by
  classical
  let D := MeromorphicOn.divisor F (Metric.closedBall 0 T)
  have ha : AnalyticOnNhd ℂ F (Metric.closedBall 0 T) := fun x _ => hF.analyticAt x
  have hD : ∀ z, 0 ≤ D z := MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha
  rw [zeroPolynomial_degree, Nat.cast_sum]
  rw [finsum_eq_sum_of_support_subset (s := (D.finiteSupport (isCompact_closedBall 0 T)).toFinset)
    _ (by simp [D])]
  apply Finset.sum_congr rfl
  intro z hz
  exact Int.toNat_of_nonneg (hD z)

private theorem zeroPolynomial_norm_lower {F : ℂ → ℂ} {T : ℝ} (hT : 0 ≤ T) {z : ℂ}
    (hz : ‖z‖ = 2 * T) :
    T ^ (zeroPolynomial F T).natDegree ≤ ‖(zeroPolynomial F T).eval z‖ := by
  classical
  rw [zeroPolynomial_degree]
  simp only [zeroPolynomial, Polynomial.eval_prod, Polynomial.eval_pow,
    Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, norm_prod, norm_pow]
  rw [← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀
  · intro c hc; positivity
  · intro c hc
    apply pow_le_pow_left₀ hT
    have hc' : c ∈ Metric.closedBall (0 : ℂ) T :=
      (MeromorphicOn.divisor F (Metric.closedBall 0 T)).supportWithinDomain
        (by simpa only [Set.Finite.mem_toFinset, Function.mem_support] using hc)
    have hh : ‖c‖ ≤ T := by simpa using hc'
    have := norm_sub_norm_le z c
    linarith

private theorem zeroPolynomial_trailing_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F)
    {T : ℝ} (hT : 1 ≤ T) :
    ‖meromorphicTrailingCoeffAt (zeroPolynomial F T).eval 0‖ ≤
      T ^ (zeroPolynomial F T).natDegree := by
  classical
  let D := MeromorphicOn.divisor F (Metric.closedBall 0 T)
  let hs := D.finiteSupport (isCompact_closedBall 0 T)
  rw [zeroPolynomial_eval hF T]
  change ‖meromorphicTrailingCoeffAt (Function.factorizedRational (D : ℂ → ℤ)) 0‖ ≤ _
  rw [Function.FactorizedRational.meromorphicTrailingCoeffAt_factorizedRational hs]
  rw [finprod_eq_prod_of_mulSupport_subset (s := hs.toFinset) _ (by
    intro c hc
    by_contra hh
    have hd : D c = 0 := by simpa [hs, Function.mem_support] using hh
    simp [Function.update_apply, hd] at hc)]
  rw [norm_prod, zeroPolynomial_degree, ← Finset.prod_pow_eq_pow_sum]
  apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
  intro c hc
  by_cases hc0 : c = 0
  · subst c
    simp only [Function.update_self, zpow_zero, norm_one]
    exact one_le_pow₀ hT
  · have ha : AnalyticOnNhd ℂ F (Metric.closedBall 0 T) := fun x _ => hF.analyticAt x
    have hD : 0 ≤ D c := MeromorphicOn.AnalyticOnNhd.divisor_nonneg ha c
    rw [Function.update_of_ne hc0, ← Int.toNat_of_nonneg hD, zpow_natCast,
      norm_pow, zero_sub, norm_neg]
    apply pow_le_pow_left₀ (norm_nonneg _)
    have hc' := D.supportWithinDomain (hs.mem_toFinset.mp hc)
    simpa using hc'

private theorem polynomial_norm_le_mahler (p : Polynomial ℂ) (z : ℂ) :
    ‖p.eval z‖ ≤ p.mahlerMeasure * (1 + ‖z‖) ^ p.natDegree := by
  classical
  rw [Polynomial.eval_eq_sum_range]
  apply (norm_sum_le _ _).trans
  calc (∑ i ∈ Finset.range (p.natDegree + 1), ‖p.coeff i * z ^ i‖)
      ≤ ∑ i ∈ Finset.range (p.natDegree + 1),
        p.mahlerMeasure * ((p.natDegree.choose i : ℝ) * ‖z‖ ^ i) := by
        apply Finset.sum_le_sum
        intro i hi
        rw [norm_mul, norm_pow]
        have H := mul_le_mul_of_nonneg_right (p.norm_coeff_le_choose_mul_mahlerMeasure i)
          (pow_nonneg (norm_nonneg z) i)
        convert H using 1
        ring
    _ = p.mahlerMeasure * (1 + ‖z‖) ^ p.natDegree := by
      rw [← Finset.mul_sum]
      congr 1
      rw [add_comm 1 ‖z‖, add_pow]
      apply Finset.sum_congr rfl
      intro i hi
      simp [mul_comm]

private theorem polynomial_norm_scale (p : Polynomial ℂ) {t : ℝ} (ht : 0 < t) (z : ℂ) :
    ‖p.eval z‖ ≤ (p.comp (Polynomial.C (t : ℂ) * Polynomial.X)).mahlerMeasure *
      (1 + ‖z‖ / t) ^ p.natDegree := by
  classical
  have H := polynomial_norm_le_mahler (p.comp (Polynomial.C (t : ℂ) * Polynomial.X))
    (z / (t : ℂ))
  simpa [Polynomial.eval_comp, ht.ne', mul_div_cancel₀, abs_of_pos ht,
    norm_div, Complex.norm_of_nonneg ht.le, Polynomial.natDegree_comp,
    Polynomial.natDegree_C_mul_X] using H

private theorem logMahler_scale (p : Polynomial ℂ) (t : ℝ) :
    (p.comp (Polynomial.C (t : ℂ) * Polynomial.X)).logMahlerMeasure =
      Real.circleAverage (fun z => Real.log ‖p.eval z‖) 0 t := by
  classical
  simp only [Polynomial.logMahlerMeasure_def, Real.circleAverage_def]
  congr 2
  ext θ
  simp [Polynomial.eval_comp, circleMap]

private theorem logarithmic_circle_mul {F G H : ℂ → ℂ} {t : ℝ} (ht : 0 < t)
    (hG : Differentiable ℂ G) (hH : Differentiable ℂ H)
    (hGn : ∃ z, G z ≠ 0) (hHn : ∃ z, H z ≠ 0)
    (hFGH : ∀ z, F z = G z * H z) :
    Real.circleAverage (fun z => Real.log ‖F z‖) 0 t =
      Real.circleAverage (fun z => Real.log ‖G z‖) 0 t +
        Real.circleAverage (fun z => Real.log ‖H z‖) 0 t := by
  classical
  have haG : MeromorphicOn G (Metric.sphere 0 |t|) := fun z _ => (hG.analyticAt z).meromorphicAt
  have haH : MeromorphicOn H (Metric.sphere 0 |t|) := fun z _ => (hH.analyticAt z).meromorphicAt
  have heq : (fun z => Real.log ‖F z‖) =ᶠ[codiscreteWithin (Metric.sphere 0 |t|)]
      fun z => Real.log ‖G z‖ + Real.log ‖H z‖ := by
    filter_upwards [MeromorphicOn.codiscreteWithin_setOfPred_ne_zero haG
      (fun z _ => entire_order_finite hG hGn z),
      MeromorphicOn.codiscreteWithin_setOfPred_ne_zero haH
        (fun z _ => entire_order_finite hH hHn z)]
      with z hzG hzH
    rw [hFGH z, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hzG) (norm_ne_zero_iff.mpr hzH)]
  rw [Real.circleAverage_congr_codiscreteWithin heq ht.ne', Real.circleAverage_fun_add
    haG.circleIntegrable_log_norm haH.circleIntegrable_log_norm]

private theorem circle_log_bound {F : ℂ → ℂ} (hF : Differentiable ℂ F) {t L : ℝ} (hL : 0 ≤ L)
    (h : ∀ z ∈ Metric.sphere (0 : ℂ) |t|, ‖F z‖ ≤ Real.exp L) :
    Real.circleAverage (fun z => Real.log ‖F z‖) 0 t ≤ L := by
  classical
  apply Real.circleAverage_mono_on_of_le_circle
    (show MeromorphicOn F (Metric.sphere 0 |t|) from
      fun z _ => (hF.analyticAt z).meromorphicAt).circleIntegrable_log_norm
  intro z hz
  by_cases hfz : F z = 0
  · simpa [hfz] using hL
  · exact (Real.log_le_iff_le_exp (norm_pos_iff.mpr hfz)).mpr (h z hz)

private theorem factor_mahler_bound {F G : ℂ → ℂ} {p : Polynomial ℂ} {t L : ℝ}
    (ht : 0 < t) (hL : 0 ≤ L) (hF : Differentiable ℂ F) (hG : Differentiable ℂ G)
    (hFn : ∃ z, F z ≠ 0)
    (hGnz : ∀ z ∈ Metric.closedBall (0 : ℂ) t, G z ≠ 0)
    (hFG : ∀ z, F z = p.eval z * G z)
    (hB : ∀ z ∈ Metric.sphere (0 : ℂ) t, ‖F z‖ ≤ Real.exp L) :
    ‖G 0‖ * (p.comp (Polynomial.C (t : ℂ) * Polynomial.X)).mahlerMeasure ≤ Real.exp L := by
  classical
  have hG0 : G 0 ≠ 0 := hGnz 0 (by simpa using ht.le)
  have hpE : ∃ z, p.eval z ≠ 0 := by
    obtain ⟨z, hz⟩ := hFn
    exact ⟨z, fun h => hz (by rw [hFG z, h, zero_mul])⟩
  have hp : p ≠ 0 := by rintro rfl; simp at hpE
  have hscale : p.comp (Polynomial.C (t : ℂ) * Polynomial.X) ≠ 0 := by
    intro h
    obtain ⟨z, hz⟩ := hpE
    have H := congrArg (fun q : Polynomial ℂ => q.eval (z / (t : ℂ))) h
    exact hz (by simpa [Polynomial.eval_comp, ht.ne', mul_div_cancel₀] using H)
  have haG : AnalyticOnNhd ℂ G (Metric.closedBall 0 |t|) := fun z _ => hG.analyticAt z
  have hm := logarithmic_circle_mul ht p.differentiable hG hpE ⟨0, hG0⟩ hFG
  rw [haG.circleAverage_log_norm_of_ne_zero (by simpa [abs_of_pos ht] using hGnz)] at hm
  have hlog : Real.log ‖G 0‖ +
      (p.comp (Polynomial.C (t : ℂ) * Polynomial.X)).logMahlerMeasure ≤ L := by
    rw [logMahler_scale]
    rw [add_comm, ← hm]
    apply circle_log_bound hF hL
    simpa [abs_of_pos ht] using hB
  have H := Real.exp_le_exp.mpr hlog
  simpa [Polynomial.mahlerMeasure, hscale, Real.exp_add,
    Real.exp_log (norm_pos_iff.mpr hG0)] using H

private theorem divide_large_ball_bound {F G : ℂ → ℂ} {T B : ℝ} (hT : 0 < T)
    (hG : Differentiable ℂ G)
    (hFG : ∀ z, F z = (zeroPolynomial F T).eval z * G z)
    (hB : ∀ z ∈ Metric.sphere (0 : ℂ) (2 * T), ‖F z‖ ≤ B) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * T),
      ‖G z‖ ≤ B / T ^ (zeroPolynomial F T).natDegree := by
  classical
  intro z hz
  apply Complex.norm_le_of_forall_mem_frontier_norm_le
    (U := Metric.ball (0 : ℂ) (2 * T)) Metric.isBounded_ball hG.diffContOnCl
    ?_ (by simpa [closure_ball (0 : ℂ) (by positivity : 2 * T ≠ 0)] using hz)
  intro w hw
  have hw' : w ∈ Metric.sphere (0 : ℂ) (2 * T) := by
    simpa [frontier_ball (0 : ℂ) (by positivity : 2 * T ≠ 0)] using hw
  have hl := zeroPolynomial_norm_lower (F := F) hT.le (by simpa using hw')
  have hB' := hB w hw'
  rw [hFG w, norm_mul] at hB'
  apply (le_div_iff₀ (pow_pos hT _)).mpr
  calc ‖G w‖ * T ^ (zeroPolynomial F T).natDegree
      ≤ ‖G w‖ * ‖(zeroPolynomial F T).eval w‖ := mul_le_mul_of_nonneg_left hl (norm_nonneg _)
    _ ≤ B := by simpa [mul_comm] using hB'

private theorem local_exponential_factor {F : ℂ → ℂ} {K C T S t : ℝ}
    (hF : Differentiable ℂ F) (hFn : ∃ z, F z ≠ 0)
    (hK : 0 < K) (hC : 0 ≤ C) (hT : 1 ≤ T)
    (hS : 0 ≤ S) (hST : S ≤ T / 2) (ht : 0 < t) (htT : t ≤ T)
    (hlarge : C - Real.log ‖meromorphicTrailingCoeffAt F 0‖ ≤ K * T)
    (hB : ∀ z, ‖F z‖ ≤ Real.exp (C + K * ‖z‖)) :
    ∃ (a : ℂ) (H : ℂ → ℂ), ‖a‖ ≤ 12 * K ∧ Differentiable ℂ H ∧
      (∀ z, F z = Complex.exp (a * z) * H z) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) S,
        ‖H z‖ ≤ Real.exp (C + K * t +
          (zeroPolynomial F T).natDegree * Real.log (1 + S / t) + 48 * K * S ^ 2 / T) := by
  classical
  have hT0 : 0 < T := lt_of_lt_of_le zero_lt_one hT
  obtain ⟨G, hG, hGn, hFG⟩ := divide_zeroPolynomial hF hFn T
  let P := zeroPolynomial F T
  let m := P.natDegree
  have hG0 : G 0 ≠ 0 := hGn 0 (by simpa using hT0.le)
  have hc : meromorphicTrailingCoeffAt F 0 = meromorphicTrailingCoeffAt P.eval 0 * G 0 := by
    have hEq : F = fun z => P.eval z * G z := funext hFG
    rw [hEq, (P.differentiable.analyticAt 0).meromorphicAt.meromorphicTrailingCoeffAt_fun_mul
      (hG.analyticAt 0).meromorphicAt, (hG.analyticAt 0).meromorphicTrailingCoeffAt_of_ne_zero hG0]
  have hc0 : meromorphicTrailingCoeffAt F 0 ≠ 0 :=
    (hF.analyticAt 0).meromorphicAt.meromorphicTrailingCoeffAt_ne_zero (entire_order_finite hF hFn 0)
  have hcoef : ‖meromorphicTrailingCoeffAt F 0‖ ≤ T ^ m * ‖G 0‖ := by
    rw [hc, norm_mul]
    exact mul_le_mul_of_nonneg_right (zeroPolynomial_trailing_bound hF hT) (norm_nonneg _)
  have hGb' : ∀ z ∈ Metric.closedBall (0 : ℂ) (2 * T),
      ‖G z‖ ≤ Real.exp (C + K * (2 * T)) / T ^ m := by
    apply divide_large_ball_bound hT0 hG hFG
    intro z hz
    have hz' : ‖z‖ = 2 * T := by simpa using hz
    simpa only [hz'] using hB z
  obtain ⟨g, hg0, hg, hGg⟩ := logarithm_on_ball hT0 hG.differentiableOn
    (fun z hz => hGn z (Metric.ball_subset_closedBall hz))
  have hreg : ∀ z ∈ Metric.ball (0 : ℂ) T, (g z).re ≤ 3 * K * T := by
    intro z hz
    have hgz := hGb' z (Metric.closedBall_subset_closedBall (by linarith)
      (Metric.ball_subset_closedBall hz))
    rw [hGg z hz, norm_mul, Complex.norm_exp] at hgz
    have hmul := mul_le_mul_of_nonneg_right hcoef (Real.exp_nonneg (g z).re)
    have he : ‖meromorphicTrailingCoeffAt F 0‖ * Real.exp (g z).re ≤
        Real.exp (C + K * (2 * T)) := by
      apply hmul.trans
      have hh := (le_div_iff₀ (pow_pos hT0 m)).mp hgz
      simpa [mul_assoc, mul_comm, mul_left_comm] using hh
    have hlog := Real.log_le_log (mul_pos (norm_pos_iff.mpr hc0) (Real.exp_pos _)) he
    rw [Real.log_mul (norm_ne_zero_iff.mpr hc0) (Real.exp_ne_zero _), Real.log_exp,
      Real.log_exp] at hlog
    linarith
  have hgB : ∀ z ∈ Metric.closedBall (0 : ℂ) (T / 2), ‖g z‖ ≤ 6 * K * T := by
    intro z hz
    have hz' : ‖z‖ ≤ T / 2 := by simpa using hz
    have hzT : z ∈ Metric.ball (0 : ℂ) T := by simpa using (show ‖z‖ < T by linarith)
    apply (Complex.borelCaratheodory_zero (by positivity : 0 < 3 * K * T) hg
      (fun z hz => hreg z hz) hT0 hzT hg0).trans
    apply (div_le_iff₀ (by linarith : 0 < T - ‖z‖)).mpr
    nlinarith [mul_nonneg (by positivity : 0 ≤ 6 * K) (sub_nonneg.mpr hz')]
  have hgD : DifferentiableOn ℂ g (Metric.closedBall 0 (T / 2)) :=
    hg.mono (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨a, ha, hrem⟩ := analytic_linear_remainder (by positivity : 0 < T / 2) hgD hg0 hgB
  have ha' : ‖a‖ ≤ 12 * K := by
    apply ha.trans_eq
    field_simp
    norm_num
  let H : ℂ → ℂ := fun z => Complex.exp (-a * z) * F z
  have hHD : Differentiable ℂ H := by dsimp [H]; fun_prop
  have hFH : ∀ z, F z = Complex.exp (a * z) * H z := by
    intro z
    dsimp [H]
    rw [← mul_assoc, ← Complex.exp_add]
    simp
  refine ⟨a, H, ha', hHD, hFH, ?_⟩
  have hm : ‖G 0‖ * (P.comp (Polynomial.C (t : ℂ) * Polynomial.X)).mahlerMeasure ≤
      Real.exp (C + K * t) := by
    apply factor_mahler_bound ht (by positivity) hF hG hFn
      (fun z hz => hGn z (Metric.closedBall_subset_closedBall htT hz)) hFG
    intro z hz
    have hz' : ‖z‖ = t := by simpa using hz
    simpa only [hz'] using hB z
  intro z hz
  have hzS : ‖z‖ ≤ S := by simpa using hz
  have hzhalf : z ∈ Metric.closedBall (0 : ℂ) (T / 2) :=
    Metric.closedBall_subset_closedBall hST hz
  have hzT : z ∈ Metric.ball (0 : ℂ) T :=
    Metric.closedBall_subset_ball (by linarith) hzhalf
  have hrem' : ‖g z - a * z‖ ≤ 48 * K * S ^ 2 / T := by
    have hremz : ‖g z - a * z‖ ≤ 2 * (6 * K * T) / (T / 2) ^ 2 * ‖z‖ ^ 2 := by
      simpa [mul_comm z a] using hrem z hzhalf
    apply hremz.trans
    have hsq : ‖z‖ ^ 2 ≤ S ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hzS 2
    have heq : 2 * (6 * K * T) / (T / 2) ^ 2 * ‖z‖ ^ 2 =
        48 * K * ‖z‖ ^ 2 / T := by field_simp; ring
    rw [heq]
    gcongr
  have hval : H z = G 0 * P.eval z * Complex.exp (g z - a * z) := by
    dsimp [H]
    rw [hFG z, hGg z hzT, sub_eq_add_neg, Complex.exp_add, neg_mul]
    dsimp [P]
    ring
  rw [hval, norm_mul, norm_mul]
  calc ‖G 0‖ * ‖P.eval z‖ * ‖Complex.exp (g z - a * z)‖
      ≤ (Real.exp (C + K * t) * (1 + S / t) ^ m) *
          Real.exp (48 * K * S ^ 2 / T) := by
        apply mul_le_mul _ ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr hrem'))
          (norm_nonneg _) (by positivity)
        calc ‖G 0‖ * ‖P.eval z‖
            ≤ ‖G 0‖ * ((P.comp (Polynomial.C (t : ℂ) * Polynomial.X)).mahlerMeasure *
                (1 + S / t) ^ m) := by
                  apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
                  exact (polynomial_norm_scale P ht z).trans
                    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
                      (by gcongr) _) (Polynomial.mahlerMeasure_nonneg _))
          _ ≤ Real.exp (C + K * t) * (1 + S / t) ^ m := by
            rw [← mul_assoc]
            exact mul_le_mul_of_nonneg_right hm (by positivity)
    _ = Real.exp (C + K * t + m * Real.log (1 + S / t) + 48 * K * S ^ 2 / T) := by
      simp only [Real.exp_add, Real.exp_nat_mul,
        Real.exp_log (by positivity : 0 < 1 + S / t)]

private theorem finite_strict_spacing {v : ℕ → ℕ} {m : ℕ}
    (hv : ∀ i < m, v i < v (i + 1)) :
    ∀ i ≤ m, ∀ j ≤ m, |(i : ℝ) - j| ≤ |(v i : ℝ) - v j| := by
  classical
  have hle : ∀ j ≤ m, ∀ i ≤ j, v i + (j - i) ≤ v j := by
    intro j hj
    induction j with
    | zero => intro i hi; have : i = 0 := Nat.eq_zero_of_le_zero hi; simp [this]
    | succ j ih =>
      intro i hi
      by_cases hij : i = j + 1
      · simp [hij]
      · have hij' : i ≤ j := by omega
        have H := ih (by omega) i hij'
        have V := hv j (by omega)
        omega
  intro i hi j hj
  rcases le_total i j with hij | hji
  · have H := hle j hj i hij
    have hvij : v i ≤ v j := by omega
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hij)),
      abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hvij))]
    have H' : (v i : ℝ) + ((j : ℝ) - i) ≤ v j := by
      have HH : (v i : ℝ) + (j - i : ℕ) ≤ v j := by exact_mod_cast H
      simpa only [Nat.cast_sub hij] using HH
    linarith
  · have H := hle i hi j hji
    have hvji : v j ≤ v i := by omega
    rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hji)),
      abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast hvji))]
    have H' : (v j : ℝ) + ((i : ℝ) - j) ≤ v i := by
      have HH : (v j : ℝ) + (i - j : ℕ) ≤ v i := by exact_mod_cast H
      simpa only [Nat.cast_sub hji] using HH
    linarith

private theorem enumerate_nat_finset (s : Finset ℕ) (hs : s.Nonempty) :
    ∃ m : ℕ, s.card = m + 1 ∧ ∃ v : ℕ → ℕ,
      (∀ i ≤ m, v i ∈ s) ∧
      (∀ i < m, v i < v (i + 1)) ∧
      (∀ n ∈ s, ∃ i ≤ m, v i = n) := by
  classical
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hs)
  refine ⟨m, hm, ?_⟩
  let e := s.orderEmbOfFin hm
  let v : ℕ → ℕ := fun i => if hi : i < m + 1 then e ⟨i, hi⟩ else 0
  refine ⟨v, ?_, ?_, ?_⟩
  · intro i hi
    simp only [v, dite_eq_left (show i < m + 1 by omega)]
    exact s.orderEmbOfFin_mem hm _
  · intro i hi
    simp only [v, dite_eq_left (show i < m + 1 by omega), dite_eq_left (show i + 1 < m + 1 by omega)]
    apply e.strictMono
    exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self i)
  · intro n hn
    have H : n ∈ Set.range e := by simpa [e, Finset.range_orderEmbOfFin] using hn
    obtain ⟨i, hi⟩ := H
    exact ⟨i.val, by omega, by simpa only [v, dite_eq_left i.isLt] using hi⟩

private theorem approximation_from_dense_nodes {f : ℂ → ℂ} {N M E : ℝ}
    (hN : 0 < N) (hE : 0 ≤ E)
    (hf : DifferentiableOn ℂ f (Metric.closedBall 0 (8 * N)))
    (hM : ∀ z ∈ Metric.closedBall (0 : ℂ) (8 * N), ‖f z‖ ≤ M)
    (s : Finset ℕ) (hs : s.Nonempty)
    (hsN : ∀ n ∈ s, (n : ℝ) ≤ N)
    (hsf : ∀ n ∈ s, ‖f (n : ℂ)‖ ≤ E) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) N,
      ‖f z‖ ≤ (M + E * Real.exp (18 * N)) * (2 / 7 : ℝ) ^ s.card +
        E * Real.exp (4 * N) := by
  classical
  obtain ⟨m, hm, v, hvs, hv, hvr⟩ := enumerate_nat_finset s hs
  let vR : ℕ → ℝ := fun i => v i
  let p := Lagrange.interpolate (Finset.range (m + 1)) (fun i => (v i : ℂ)) (fun i => f (v i : ℂ))
  have hvsp := finite_strict_spacing hv
  have hvI : Set.InjOn (fun i => (v i : ℂ)) (Finset.range (m + 1)) := by
    simpa [vR] using nat_node_injective (v := vR) hvsp
  have hpnode : ∀ n ∈ s, p.eval (n : ℂ) = f (n : ℂ) := by
    intro n hn
    obtain ⟨i, hi, hvi⟩ := hvr n hn
    rw [← hvi]
    change (Lagrange.interpolate (Finset.range (m + 1)) (fun j => (v j : ℂ))
      (fun j => f (v j : ℂ))).eval (v i : ℂ) = f (v i : ℂ)
    exact Lagrange.eval_interpolate_at_node (fun j => f (v j : ℂ)) hvI
      (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hpdeg : p.natDegree ≤ m := by
    apply Polynomial.natDegree_le_of_degree_le
    have H := Lagrange.degree_interpolate_le (fun i => f (v i : ℂ)) hvI
    simpa only [Finset.card_range, Nat.add_sub_cancel] using H
  have hpval (A : ℝ) (hA : 0 ≤ A) {z : ℂ} (hz : ‖z‖ ≤ A) :
      ‖p.eval z‖ ≤ E * Real.exp (2 * (A + N)) := by
    apply polynomial_interpolation_exp_bound (v := vR) (by linarith) hE hpdeg hvsp
    · intro j hj
      have hNj := hsN (v j) (hvs j hj)
      calc ‖z - (vR j : ℂ)‖ ≤ ‖z‖ + ‖(vR j : ℂ)‖ := norm_sub_le _ _
        _ ≤ A + N := by simpa [vR] using add_le_add hz hNj
    · intro j hj
      simpa [vR, hpnode (v j) (hvs j hj)] using hsf (v j) (hvs j hj)
  have hp8 : ∀ z ∈ Metric.closedBall (0 : ℂ) (8 * N), ‖p.eval z‖ ≤ E * Real.exp (18 * N) := by
    intro z hz
    convert hpval (8 * N) (by positivity) (by simpa using hz) using 1
    congr 2
    ring
  have hp1 : ∀ z ∈ Metric.closedBall (0 : ℂ) N, ‖p.eval z‖ ≤ E * Real.exp (4 * N) := by
    intro z hz
    convert hpval N hN.le (by simpa using hz) using 1
    congr 2
    ring
  let sc := s.image (fun n : ℕ => (n : ℂ))
  have hsc : sc.card = s.card := Finset.card_image_of_injective _ Nat.cast_injective
  have hzero : ∀ c ∈ sc, ‖c‖ ≤ N ∧ f c - p.eval c = 0 := by
    intro c hc
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨by simpa using hsN n hn, sub_eq_zero.mpr (hpnode n hn).symm⟩
  have hbound := finite_zero_bound hN.le (by linarith : N < 8 * N)
    (hf.sub p.differentiable.differentiableOn)
    (fun z hz => (norm_sub_le _ _).trans (add_le_add (hM z hz) (hp8 z hz))) sc hzero
  intro z hz
  have H := hbound z hz
  have hratio : 2 * N / (8 * N - N) = (2 / 7 : ℝ) := by field_simp; ring
  rw [hsc, hratio] at H
  exact (norm_le_norm_sub_add (f z) (p.eval z)).trans (add_le_add H (hp1 z hz))

open scoped Classical in
private noncomputable def coefficientPolynomial (H : ℂ → ℂ) (a : ℂ) (m : ℕ) : Polynomial ℂ :=
  ∑ k ∈ Finset.range (m + 1),
    Polynomial.C (iteratedDeriv k H 0 / (k.factorial : ℂ) / a ^ k) * descPochhammer ℂ k

private theorem coefficientPolynomial_degree (H : ℂ → ℂ) (a : ℂ) (m : ℕ) :
    (coefficientPolynomial H a m).natDegree ≤ m := by
  classical
  apply Polynomial.natDegree_le_of_degree_le
  unfold coefficientPolynomial
  apply (Polynomial.degree_sum_le _ _).trans
  rw [Finset.sup_le_iff]
  intro k hk
  apply Polynomial.degree_le_of_natDegree_le
  apply (Polynomial.natDegree_C_mul_le _ _).trans
  rw [descPochhammer_natDegree]
  have := Finset.mem_range.mp hk
  omega

private theorem coefficientPolynomial_eval (H : ℂ → ℂ) (a : ℂ) (m n : ℕ) :
    (coefficientPolynomial H a m).eval (n : ℂ) =
      ∑ k ∈ Finset.range (m + 1), (n.descFactorial k : ℂ) *
        (iteratedDeriv k H 0 / (k.factorial : ℂ) / a ^ k) := by
  classical
  simp only [coefficientPolynomial, Polynomial.eval_finsetSum, Polynomial.eval_mul,
    Polynomial.eval_C, descPochhammer_eval_eq_descFactorial]
  apply Finset.sum_congr rfl
  intro k hk
  ring

private theorem exponential_coefficients {F H : ℂ → ℂ} {a : ℂ} (ha : a ≠ 0)
    (hH : Differentiable ℂ H) (hF : ∀ z, F z = Complex.exp (a * z) * H z) (n : ℕ) :
    iteratedDeriv n F 0 / a ^ n =
      ∑ k ∈ Finset.range (n + 1), (n.descFactorial k : ℂ) *
        (iteratedDeriv k H 0 / (k.factorial : ℂ) / a ^ k) := by
  classical
  have hEq : F = fun z => H z * Complex.exp (a * z) := by ext z; rw [hF z]; ring
  rw [hEq, iteratedDeriv_fun_mul ((hH.analyticAt 0).contDiffAt)
    (by fun_prop : ContDiffAt ℂ n (fun z => Complex.exp (a * z)) 0), Finset.sum_div]
  apply Finset.sum_congr rfl
  intro k hk
  have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
  simp only [iteratedDeriv_cexp_const_mul, mul_zero, Complex.exp_zero, mul_one]
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  have hnpow : a ^ n = a ^ k * a ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le hkn]
  rw [hnpow]
  field_simp [Nat.factorial_ne_zero]

private theorem geometric_partial_le {q : ℝ} (hq : 0 ≤ q) (hq1 : q ≤ 1 / 2) (n : ℕ) :
    ∑ k ∈ Finset.range n, q ^ k ≤ 2 := by
  classical
  have h := geom_sum_mul_neg q n
  have hsum : 0 ≤ ∑ k ∈ Finset.range n, q ^ k := Finset.sum_nonneg (fun _ _ => pow_nonneg hq _)
  nlinarith [pow_nonneg hq n, mul_nonneg hsum (sub_nonneg.mpr hq1)]

private theorem descending_polynomial_bound {H : ℂ → ℂ} {a : ℂ} {m : ℕ} {S E U : ℝ}
    (hS : 0 < S) (ha : a ≠ 0) (hE : 0 ≤ E) (hU : 0 ≤ U)
    (hHS : DifferentiableOn ℂ H (Metric.closedBall 0 S))
    (hB : ∀ z ∈ Metric.sphere (0 : ℂ) S, ‖H z‖ ≤ E)
    (hUle : (U + m) / (‖a‖ * S) ≤ 1 / 2) :
    ∀ z : ℂ, ‖z‖ ≤ U → ‖(coefficientPolynomial H a m).eval z‖ ≤ 2 * E := by
  classical
  have ha0 : 0 < ‖a‖ := norm_pos_iff.mpr ha
  have hcoef (k : ℕ) : ‖iteratedDeriv k H 0 / (k.factorial : ℂ) / a ^ k‖ ≤
      E / (‖a‖ * S) ^ k := by
    have Hk := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hS
      (hHS.mono Metric.closure_ball_subset_closedBall).diffContOnCl hB
    simp only [norm_div, norm_pow, Complex.norm_natCast]
    calc ‖iteratedDeriv k H 0‖ / (k.factorial : ℝ) / ‖a‖ ^ k
        ≤ ((k.factorial : ℝ) * E / S ^ k) / (k.factorial : ℝ) / ‖a‖ ^ k := by
          gcongr
      _ = E / (‖a‖ * S) ^ k := by rw [mul_pow]; field_simp
  intro z hz
  simp only [coefficientPolynomial, Polynomial.eval_finsetSum]
  calc ‖∑ k ∈ Finset.range (m + 1),
        (Polynomial.C (iteratedDeriv k H 0 / (k.factorial : ℂ) / a ^ k) * descPochhammer ℂ k).eval z‖
      ≤ ∑ k ∈ Finset.range (m + 1), E * ((U + m) / (‖a‖ * S)) ^ k := by
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro k hk
        have hkm : k ≤ m := by have := Finset.mem_range.mp hk; omega
        simp only [Polynomial.eval_mul, Polynomial.eval_C, norm_mul]
        have hp : ‖(descPochhammer ℂ k).eval z‖ ≤ (U + m) ^ k := by
          rw [descPochhammer_eval_eq_prod_range, norm_prod]
          calc (∏ j ∈ Finset.range k, ‖z - (j : ℂ)‖)
              ≤ ∏ _j ∈ Finset.range k, (U + m) := by
                apply Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
                intro j hj
                apply (norm_sub_le _ _).trans
                simp only [Complex.norm_natCast]
                have hjm : (j : ℝ) ≤ m := by
                  have := Finset.mem_range.mp hj
                  exact_mod_cast (show j ≤ m by omega)
                exact add_le_add hz hjm
            _ = (U + m) ^ k := by simp
        calc ‖iteratedDeriv k H 0 / (k.factorial : ℂ) / a ^ k‖ * ‖(descPochhammer ℂ k).eval z‖
            ≤ (E / (‖a‖ * S) ^ k) * (U + m) ^ k :=
              mul_le_mul (hcoef k) hp (norm_nonneg _) (by positivity)
          _ = E * ((U + m) / (‖a‖ * S)) ^ k := by rw [div_pow]; ring
    _ ≤ 2 * E := by
      rw [← Finset.mul_sum, mul_comm 2 E]
      apply mul_le_mul_of_nonneg_left (geometric_partial_le (by positivity) hUle (m + 1)) hE

private theorem coefficientPolynomial_error {F H : ℂ → ℂ} {a : ℂ} {m n : ℕ} {S E : ℝ}
    (hS : 0 < S) (ha : a ≠ 0) (hE : 0 ≤ E)
    (hH : Differentiable ℂ H) (hF : ∀ z, F z = Complex.exp (a * z) * H z)
    (hB : ∀ z ∈ Metric.sphere (0 : ℂ) S, ‖H z‖ ≤ E)
    (hn : (n : ℝ) / (‖a‖ * S) ≤ 1 / 2) :
    ‖iteratedDeriv n F 0 / a ^ n - (coefficientPolynomial H a m).eval (n : ℂ)‖ ≤
      2 * E * ((n : ℝ) / (‖a‖ * S)) ^ (m + 1) := by
  classical
  rw [exponential_coefficients ha hH hF, coefficientPolynomial_eval]
  let u : ℕ → ℂ := fun k => (n.descFactorial k : ℂ) *
    (iteratedDeriv k H 0 / (k.factorial : ℂ) / a ^ k)
  have hcoef (k : ℕ) : ‖u k‖ ≤ E * ((n : ℝ) / (‖a‖ * S)) ^ k := by
    have Hk := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hS hH.diffContOnCl hB
    have hd : (n.descFactorial k : ℝ) ≤ (n : ℝ) ^ k := by exact_mod_cast Nat.descFactorial_le_pow n k
    dsimp [u]
    rw [norm_mul, norm_div, norm_div, norm_pow, Complex.norm_natCast, Complex.norm_natCast]
    calc (n.descFactorial k : ℝ) * (‖iteratedDeriv k H 0‖ / k.factorial / ‖a‖ ^ k)
        ≤ (n : ℝ) ^ k * (((k.factorial : ℝ) * E / S ^ k) / k.factorial / ‖a‖ ^ k) := by
          apply mul_le_mul hd _ (by positivity) (by positivity)
          gcongr
      _ = E * ((n : ℝ) / (‖a‖ * S)) ^ k := by rw [div_pow, mul_pow]; field_simp
  change ‖(∑ k ∈ Finset.range (n + 1), u k) - ∑ k ∈ Finset.range (m + 1), u k‖ ≤ _
  by_cases hmn : m < n
  · have hsum : (∑ k ∈ Finset.range (n + 1), u k) - ∑ k ∈ Finset.range (m + 1), u k =
        ∑ k ∈ Finset.range (n - m), u (m + 1 + k) := by
      have hnm : n + 1 = (m + 1) + (n - m) := by omega
      rw [hnm, Finset.sum_range_add, add_sub_cancel_left]
    rw [hsum]
    apply (norm_sum_le _ _).trans
    calc (∑ k ∈ Finset.range (n - m), ‖u (m + 1 + k)‖)
        ≤ ∑ k ∈ Finset.range (n - m), E * ((n : ℝ) / (‖a‖ * S)) ^ (m + 1 + k) :=
          Finset.sum_le_sum (fun k _ => hcoef _)
      _ = E * ((n : ℝ) / (‖a‖ * S)) ^ (m + 1) *
          ∑ k ∈ Finset.range (n - m), ((n : ℝ) / (‖a‖ * S)) ^ k := by
            simp_rw [pow_add, ← mul_assoc, Finset.mul_sum]
      _ ≤ 2 * E * ((n : ℝ) / (‖a‖ * S)) ^ (m + 1) := by
        have hh := mul_le_mul_of_nonneg_left (geometric_partial_le (by positivity) hn (n - m))
          (by positivity : 0 ≤ E * ((n : ℝ) / (‖a‖ * S)) ^ (m + 1))
        convert hh using 1
        ring
  · have hnm : n ≤ m := by omega
    have hsum : ∑ k ∈ Finset.range (m + 1), u k = ∑ k ∈ Finset.range (n + 1), u k := by
      symm
      apply Finset.sum_subset (Finset.range_mono (by omega))
      intro k hk hkn
      have hnk : n < k := by simp only [Finset.mem_range] at hkn; omega
      simp [u, Nat.descFactorial_eq_zero_iff_lt.mpr hnk]
    rw [hsum, sub_self, norm_zero]
    positivity

private theorem coefficientPolynomial_exact {F H : ℂ → ℂ} {a : ℂ} {m n : ℕ}
    (ha : a ≠ 0) (hH : Differentiable ℂ H)
    (hF : ∀ z, F z = Complex.exp (a * z) * H z) (hnm : n ≤ m) :
    (coefficientPolynomial H a m).eval (n : ℂ) = iteratedDeriv n F 0 / a ^ n := by
  classical
  rw [coefficientPolynomial_eval, exponential_coefficients ha hH hF]
  symm
  apply Finset.sum_subset (Finset.range_mono (by omega))
  intro k hk hkn
  have hnk : n < k := by simp only [Finset.mem_range] at hkn; omega
  simp [Nat.descFactorial_eq_zero_iff_lt.mpr hnk]

private theorem coefficient_growth_ball {F H : ℂ → ℂ} {a : ℂ} {S E : ℝ}
    (hS : 0 < S) (hE : 0 ≤ E) (hH : Differentiable ℂ H)
    (hF : ∀ z, F z = Complex.exp (a * z) * H z)
    (hB : ∀ z ∈ Metric.sphere (0 : ℂ) S, ‖H z‖ ≤ E) (n : ℕ) :
    ‖iteratedDeriv n F 0‖ ≤ E * (‖a‖ + n / S) ^ n := by
  classical
  have hEq : F = fun z => H z * Complex.exp (a * z) := by ext z; rw [hF z]; ring
  rw [hEq, iteratedDeriv_fun_mul ((hH.analyticAt 0).contDiffAt)
    (by fun_prop : ContDiffAt ℂ n (fun z => Complex.exp (a * z)) 0)]
  apply (norm_sum_le _ _).trans
  calc (∑ k ∈ Finset.range (n + 1),
      ‖(n.choose k : ℂ) * iteratedDeriv k H 0 * iteratedDeriv (n - k) (fun z => Complex.exp (a * z)) 0‖)
      ≤ ∑ k ∈ Finset.range (n + 1), E * ((n / S) ^ k * ‖a‖ ^ (n - k) * n.choose k) := by
        apply Finset.sum_le_sum
        intro k hk
        have hkn : k ≤ n := by have := Finset.mem_range.mp hk; omega
        have hfac : (k.factorial : ℝ) ≤ (n : ℝ) ^ k := by
          exact_mod_cast (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left hkn k)
        have Hk := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hS hH.diffContOnCl hB
        simp only [iteratedDeriv_cexp_const_mul, mul_zero, Complex.exp_zero, mul_one,
          norm_mul, norm_pow, Complex.norm_natCast]
        calc (n.choose k : ℝ) * ‖iteratedDeriv k H 0‖ * ‖a‖ ^ (n - k)
            ≤ (n.choose k : ℝ) * ((n : ℝ) ^ k * E / S ^ k) * ‖a‖ ^ (n - k) := by
              gcongr
              exact Hk.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hfac hE)
                (pow_nonneg hS.le _))
          _ = E * ((n / S) ^ k * ‖a‖ ^ (n - k) * n.choose k) := by rw [div_pow]; ring
    _ = E * (‖a‖ + n / S) ^ n := by rw [← Finset.mul_sum, ← add_pow, add_comm]

private theorem pow_le_exp {x t : ℝ} (hx : 0 < x) (hxt : Real.log x ≤ t) (n : ℕ) :
    x ^ n ≤ Real.exp (t * n) := by
  classical
  rw [← Real.exp_log hx, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private theorem eventually_exp_small {c b : ℝ} (hc : 0 < c) (hb : 0 < b) (A : ℝ) :
    ∀ᶠ N : ℕ in atTop, A * Real.exp (-c * N) < b := by
  classical
  have ht : Tendsto (fun N : ℕ => (-c) * (N : ℝ)) atTop atBot :=
    tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hc)
  have hh : Tendsto (fun N : ℕ => A * Real.exp (-c * N)) atTop (𝓝 0) := by
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp ht)
  exact hh.eventually (gt_mem_nhds hb)

private theorem interpolate_from_nat_set {p : Polynomial ℂ} {N θ E : ℝ} {m : ℕ} {z : ℂ}
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hE : 0 ≤ E)
    (hm : m ≠ 0) (hmlo : θ * N / 2 ≤ m) (hmhi : (m : ℝ) ≤ θ * N)
    (hp : p.natDegree ≤ m) (hz : ‖z‖ ≤ N)
    (s : Finset ℕ) (hcard : m + 1 ≤ s.card)
    (hsN : ∀ n ∈ s, (n : ℝ) ≤ N)
    (hsval : ∀ n ∈ s, ‖p.eval (n : ℂ)‖ ≤ E) :
    ‖p.eval z‖ ≤ E * Real.exp (θ * Real.log (8 * Real.exp 1 / θ) * N) := by
  classical
  obtain ⟨s', hs's, hs'c⟩ := Finset.exists_subset_card_eq hcard
  have hs'ne : s'.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨m', hm', v, hvs, hv, hvr⟩ := enumerate_nat_finset s' hs'ne
  have heq : m' = m := by omega
  subst m'
  have hbound : ‖p.eval z‖ ≤ E * (2 * (4 / θ) * Real.exp 1) ^ m := by
    apply interpolation_linear_scale (v := fun i => (v i : ℝ)) hm (by positivity) hE hp
      (finite_strict_spacing hv)
    · intro j hj
      have hNj := hsN (v j) (hs's (hvs j hj))
      calc ‖z - ((v j : ℝ) : ℂ)‖ ≤ ‖z‖ + ‖((v j : ℝ) : ℂ)‖ := norm_sub_le _ _
        _ ≤ 2 * N := by simpa only [Complex.ofReal_natCast, Complex.norm_natCast] using
            (add_le_add hz hNj).trans_eq (by ring)
        _ ≤ 4 / θ * m := by
          rw [div_mul_eq_mul_div]
          apply (le_div_iff₀ hθ).mpr
          nlinarith [hmlo]
    · intro j hj
      simpa only [Complex.ofReal_natCast] using hsval (v j) (hs's (hvs j hj))
  have hbase : 1 ≤ 8 * Real.exp 1 / θ := by
    apply (le_div_iff₀ hθ).mpr
    have := Real.one_le_exp_iff.mpr (by norm_num : (0 : ℝ) ≤ 1)
    linarith
  apply hbound.trans
  have heqbase : 2 * (4 / θ) * Real.exp 1 = 8 * Real.exp 1 / θ := by ring
  rw [heqbase]
  apply mul_le_mul_of_nonneg_left _ hE
  rw [← Real.exp_log (lt_of_lt_of_le zero_lt_one hbase), ← Real.exp_nat_mul]
  rw [Real.log_exp]
  apply Real.exp_le_exp.mpr
  nlinarith [mul_le_mul_of_nonneg_right hmhi (Real.log_nonneg hbase)]

open scoped Classical in
private noncomputable def reflected (f : ℂ → ℂ) : ℂ → ℂ := fun z => star (f (star z))

private theorem differentiable_reflected {f : ℂ → ℂ} (hf : Differentiable ℂ f) :
    Differentiable ℂ (reflected f) := by
  classical
  intro z
  have H := (hf (star z)).conj_conj
  change DifferentiableAt ℂ (reflected f) (star (star z)) at H
  simpa only [star_star] using H

private theorem product_reflected_real (f : ℂ → ℂ) (x : ℝ) :
    f (x : ℂ) * reflected f (x : ℂ) = (‖f (x : ℂ)‖ ^ 2 : ℝ) := by
  classical
  rw [show reflected f (x : ℂ) = star (f (x : ℂ)) by simp [reflected]]
  exact (Complex.mul_conj _).trans (by rw [Complex.normSq_eq_norm_sq])

private theorem absolute_square_error {z w : ℂ} {E : ℝ} (hw : ‖w‖ = 1) (hE : 0 ≤ E)
    (hE1 : E ≤ 1) (hzw : ‖z - w‖ ≤ E) :
    |‖z‖ ^ 2 - 1| ≤ 3 * E := by
  classical
  have hd : |‖z‖ - 1| ≤ E := by simpa [hw] using (abs_norm_sub_norm_le z w).trans hzw
  have hz : ‖z‖ ≤ 1 + E := by linarith [(abs_le.mp hd).2]
  rw [show ‖z‖ ^ 2 - 1 = (‖z‖ - 1) * (‖z‖ + 1) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ ‖z‖ + 1)]
  calc
    |‖z‖ - 1| * (‖z‖ + 1) ≤ E * 3 := by
      apply mul_le_mul hd (by linarith) (by positivity) hE
    _ = 3 * E := by ring

private theorem density_le_one (ω : ℕ → ℂ) : unitLowerDensity ω ≤ 1 := by
  classical
  apply liminf_le_of_le (isBoundedUnder_of ⟨0, fun N => by positivity⟩)
  intro b hb
  obtain ⟨N, hN, hbN⟩ := ((eventually_ge_atTop 1).and hb).exists
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc : (((Finset.Icc 1 N).filter (fun n => ‖ω n‖ = 1)).card : ℝ) ≤ N := by
    exact_mod_cast ((Finset.card_filter_le _ _).trans_eq (by simp))
  exact hbN.trans ((div_le_one hn).mpr hc)

open scoped Classical in
private theorem dense_nodes_eventually {ω : ℕ → ℂ} {d : ℝ}
    (hd : 0 < d) (hden : unitLowerDensity ω = d) :
    ∀ᶠ N : ℕ in atTop,
      d * N / 2 < (((Finset.Icc 1 N).filter (fun n => ‖ω n‖ = 1)).card : ℝ) := by
  classical
  have hl : d / 2 < unitLowerDensity ω := by rw [hden]; linarith
  have he := eventually_lt_of_lt_liminf hl (isBoundedUnder_of ⟨0, fun N => by positivity⟩)
  filter_upwards [he, eventually_ge_atTop 1] with N hN hN1
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have HH := (lt_div_iff₀ hn).mp hN
  linarith

private theorem dense_nodes_nontrivial {F : ℂ → ℂ} {ω : ℕ → ℂ} {d : ℝ}
    (hd : 0 < d) (hden : unitLowerDensity ω = d)
    (hs : ∀ z : ℂ, HasSum (fun n : ℕ => ω n * z ^ n / (n.factorial : ℂ)) (F z)) :
    ∃ z, F z ≠ 0 := by
  classical
  by_contra h
  push Not at h
  have hF : F = fun _ => 0 := funext h
  obtain ⟨N, hN, hN1⟩ := ((dense_nodes_eventually hd hden).and (eventually_ge_atTop 1)).exists
  have hc : 0 < ((Finset.Icc 1 N).filter (fun n => ‖ω n‖ = 1)).card := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have : 0 < (((Finset.Icc 1 N).filter (fun n => ‖ω n‖ = 1)).card : ℝ) :=
      lt_trans (by positivity) hN
    exact_mod_cast this
  obtain ⟨n, hn⟩ := Finset.card_pos.mp hc
  have hunit := (Finset.mem_filter.mp hn).2
  have H := coefficients_from_series hs n
  rw [hF] at H
  have hz : ω n = 0 := by simpa using H.symm
  simp [hz] at hunit

private theorem growth_envelope {σ : ℝ} {F : ℂ → ℂ}
    (hg : ∀ δ : ℝ, 0 < δ → ∃ A : ℝ, ∀ z : ℂ, ‖F z‖ ≤ A * Real.exp ((σ + δ) * ‖z‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ‖F z‖ ≤ Real.exp (C + (|σ| + 1) * ‖z‖) := by
  classical
  obtain ⟨A, hA⟩ := hg 1 (by norm_num)
  refine ⟨max 0 (Real.log (max 1 A)), le_max_left _ _, ?_⟩
  intro z
  apply (hA z).trans
  rw [Real.exp_add]
  apply mul_le_mul
  · calc A ≤ max 1 A := le_max_right _ _
      _ = Real.exp (Real.log (max 1 A)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (max 0 (Real.log (max 1 A))) := Real.exp_le_exp.mpr (le_max_right _ _)
  · apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith [le_abs_self σ]) (norm_nonneg _)
  · positivity
  · positivity

private theorem logarithmic_parameter {d : ℝ} (hd : 0 < d) :
    ∃ θ : ℝ, 0 < θ ∧ θ < min (d / 16) (1 / 16) ∧
      θ * Real.log (8 * Real.exp 1 / θ) < d / 128 := by
  classical
  have ht : Tendsto (fun θ : ℝ => θ * Real.log (8 * Real.exp 1) - θ * Real.log θ)
      (𝓝 0) (𝓝 0) := by
    convert (continuous_id.mul_const (Real.log (8 * Real.exp 1))).continuousAt.tendsto.sub
      Real.continuous_mul_log.continuousAt.tendsto using 1 <;> simp
  have he := ht.eventually (gt_mem_nhds (by positivity : (0 : ℝ) < d / 128))
  have he' : ∀ᶠ θ : ℝ in 𝓝[>] 0,
      θ * Real.log (8 * Real.exp 1 / θ) < d / 128 := by
    filter_upwards [he.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with θ hθ hpos
    rw [Real.log_div (by positivity) (ne_of_gt hpos)]
    nlinarith [hθ]
  have he'' : ∀ᶠ θ : ℝ in 𝓝[>] 0, θ < min (d / 16) (1 / 16) :=
    (eventually_lt_nhds (by positivity : (0 : ℝ) < min (d / 16) (1 / 16))).filter_mono nhdsWithin_le_nhds
  have hpos : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ := self_mem_nhdsWithin
  obtain ⟨θ, ⟨hθ, hθsmall⟩, hθlog⟩ := ((hpos.and he'').and he').exists
  exact ⟨θ, hθ, hθsmall, hθlog⟩

private theorem sparse_factor_parameters {K B η : ℝ} (hK : 1 ≤ K) (hB : 1 ≤ B)
    (hη : 0 < η) (hη1 : η ≤ 1) :
    ∃ A μ : ℝ, 1 ≤ A ∧ 0 < μ ∧ ∀ (F : ℂ → ℂ) (C : ℝ),
      Differentiable ℂ F → (∃ z, F z ≠ 0) → 0 ≤ C →
      (∀ z, ‖F z‖ ≤ Real.exp (C + K * ‖z‖)) →
      ∀ᶠ N : ℕ in atTop, zeroCount F (A * N) ≤ μ * N →
        ∃ (a : ℂ) (H : ℂ → ℂ), ‖a‖ ≤ 12 * K ∧ Differentiable ℂ H ∧
          (∀ z, F z = Complex.exp (a * z) * H z) ∧
          ∀ z ∈ Metric.closedBall (0 : ℂ) (B * N), ‖H z‖ ≤ Real.exp (η * N) := by
  classical
  have hK0 : 0 < K := lt_of_lt_of_le zero_lt_one hK
  have hB0 : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let τ := η / (4 * K)
  have hτ : 0 < τ := by dsimp [τ]; positivity
  have hτ1 : τ ≤ 1 := by dsimp [τ]; apply (div_le_iff₀ (by positivity)).mpr; linarith
  let A := 2 * B + 192 * K * B ^ 2 / η + 1
  have hA : 1 ≤ A := by
    dsimp [A]
    have : 0 ≤ 192 * K * B ^ 2 / η := by positivity
    linarith
  have hAB : 2 * B ≤ A := by
    dsimp [A]
    have : 0 ≤ 192 * K * B ^ 2 / η := by positivity
    linarith
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hArem : 48 * K * B ^ 2 / A ≤ η / 4 := by
    apply (div_le_iff₀ hA0).mpr
    have hL : 192 * K * B ^ 2 / η ≤ A := by dsimp [A]; linarith
    have HH := (div_le_iff₀ hη).mp hL
    nlinarith
  let L := Real.log (1 + B / τ)
  have hL : 0 < L := Real.log_pos (by have := div_pos hB0 hτ; linarith)
  let μ := η / (4 * L)
  have hμ : 0 < μ := by dsimp [μ]; positivity
  refine ⟨A, μ, hA, hμ, ?_⟩
  intro F C hF hn hC hgrowth
  have hlimN : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he1 : ∀ᶠ N : ℕ in atTop, 4 * C / η ≤ (N : ℝ) := hlimN.eventually (eventually_ge_atTop _)
  have he2 : ∀ᶠ N : ℕ in atTop,
      (C - Real.log ‖meromorphicTrailingCoeffAt F 0‖) / (K * A) ≤ (N : ℝ) :=
    hlimN.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop 1, he1, he2] with N hN hNC hlarge hzero
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le zero_lt_one hN1
  have hT : 1 ≤ A * N := one_le_mul_of_one_le_of_one_le hA hN1
  have hCsmall : C ≤ η * N / 4 := by have := (div_le_iff₀ hη).mp hNC; nlinarith
  have hlarge' : C - Real.log ‖meromorphicTrailingCoeffAt F 0‖ ≤ K * (A * N) := by
    have := (div_le_iff₀ (mul_pos hK0 hA0)).mp hlarge
    nlinarith
  obtain ⟨a, H, ha, hH, hFH, hHB⟩ := local_exponential_factor hF hn hK0 hC hT
    (by positivity : 0 ≤ B * N)
    (by nlinarith [mul_le_mul_of_nonneg_right hAB hN0.le] : B * N ≤ A * N / 2)
    (mul_pos hτ hN0)
    (mul_le_mul_of_nonneg_right (hτ1.trans hA) hN0.le) hlarge' hgrowth
  refine ⟨a, H, ha, hH, hFH, ?_⟩
  intro z hz
  apply (hHB z hz).trans
  apply Real.exp_le_exp.mpr
  have hlogeq : Real.log (1 + B * N / (τ * N)) = L := by
    congr 2
    field_simp
  rw [hlogeq]
  have hm : ((zeroPolynomial F (A * N)).natDegree : ℝ) ≤ μ * N := by
    simpa only [zeroCount, ← zeroPolynomial_degree_count hF, Int.cast_natCast] using hzero
  have hmL : ((zeroPolynomial F (A * N)).natDegree : ℝ) * L ≤ η * N / 4 := by
    apply (mul_le_mul_of_nonneg_right hm hL.le).trans_eq
    dsimp [μ]
    field_simp
  have hτeq : K * (τ * N) = η * N / 4 := by dsimp [τ]; field_simp
  have hr : 48 * K * (B * N) ^ 2 / (A * N) ≤ η * N / 4 := by
    have H := mul_le_mul_of_nonneg_right hArem hN0.le
    convert H using 1 <;> field_simp
  linarith

private theorem dense_node_high {ω : ℕ → ℂ} {d : ℝ} (hd : 0 < d)
    (hden : unitLowerDensity ω = d) :
    ∀ᶠ N : ℕ in atTop, ∃ n : ℕ, d * N / 4 ≤ (n : ℝ) ∧ n ≤ N ∧ ‖ω n‖ = 1 := by
  classical
  filter_upwards [dense_nodes_eventually hd hden, eventually_ge_atTop 1] with N hN hN1
  let s := (Finset.Icc 1 N).filter (fun n => ‖ω n‖ = 1)
  by_contra hc
  push Not at hc
  have hs : s ⊆ Finset.Icc 1 ⌊d * N / 4⌋₊ := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnI := Finset.mem_Icc.mp hn'.1
    have hnlt : (n : ℝ) < d * N / 4 := by
      by_contra hnlt
      exact hc n (le_of_not_gt hnlt) hnI.2 hn'.2
    exact Finset.mem_Icc.mpr ⟨hnI.1, Nat.le_floor hnlt.le⟩
  have hcard : (s.card : ℝ) ≤ d * N / 4 := by
    apply (show (s.card : ℝ) ≤ (⌊d * N / 4⌋₊ : ℝ) from by
      exact_mod_cast ((Finset.card_le_card hs).trans_eq (by simp))).trans
    exact Nat.floor_le (by positivity)
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change d * N / 2 < (s.card : ℝ) at hN
  nlinarith [mul_pos hd hNr]

private theorem unit_coefficient_exists {ω : ℕ → ℂ} {d : ℝ} (hd : 0 < d)
    (hden : unitLowerDensity ω = d) : ∃ n, ‖ω n‖ = 1 := by
  classical
  obtain ⟨N, n, hn, hnN, hunit⟩ := (dense_node_high hd hden).exists
  exact ⟨n, hunit⟩

open scoped Classical in
private theorem dense_high_card {ω : ℕ → ℂ} {d : ℝ} {N : ℕ} (hd : 0 < d)
    (hden : d * N / 2 < (((Finset.Icc 1 N).filter (fun n => ‖ω n‖ = 1)).card : ℝ)) :
    d * N / 4 <
      ((((Finset.Icc 1 N).filter (fun n => ‖ω n‖ = 1)).filter
        (fun n : ℕ => d * N / 4 ≤ (n : ℝ))).card : ℝ) := by
  classical
  let s := (Finset.Icc 1 N).filter (fun n => ‖ω n‖ = 1)
  let t := s.filter (fun n : ℕ => d * N / 4 ≤ (n : ℝ))
  let u := s.filter (fun n : ℕ => ¬ d * N / 4 ≤ (n : ℝ))
  have hu : u ⊆ Finset.Icc 1 ⌊d * N / 4⌋₊ := by
    intro n hn
    obtain ⟨hns, hnlt⟩ := Finset.mem_filter.mp hn
    have hnI := Finset.mem_Icc.mp (Finset.mem_filter.mp hns).1
    exact Finset.mem_Icc.mpr ⟨hnI.1, Nat.le_floor (le_of_lt (lt_of_not_ge hnlt))⟩
  have huc : (u.card : ℝ) ≤ d * N / 4 := by
    have hc : u.card ≤ ⌊d * N / 4⌋₊ := (Finset.card_le_card hu).trans_eq (by simp)
    have hh : (u.card : ℝ) ≤ (⌊d * N / 4⌋₊ : ℝ) := by exact_mod_cast hc
    exact hh.trans (Nat.floor_le (by positivity))
  have hc : t.card + u.card = s.card := Finset.card_filter_add_card_filter_not _
  have hc' : (t.card : ℝ) + u.card = s.card := by exact_mod_cast hc
  change d * N / 4 < (t.card : ℝ)
  change d * N / 2 < (s.card : ℝ) at hden
  linarith

private theorem factor_slope_lower {F H : ℂ → ℂ} {ω : ℕ → ℂ} {a : ℂ} {d η B : ℝ} {N n : ℕ}
    (hd : 0 < d) (hηd : η ≤ d / 32) (hB : 4 ≤ B) (hN : 0 < N)
    (hH : Differentiable ℂ H) (hF : ∀ z, F z = Complex.exp (a * z) * H z)
    (hcoef : iteratedDeriv n F 0 = ω n) (hunit : ‖ω n‖ = 1)
    (hnlo : d * N / 4 ≤ (n : ℝ)) (hnhi : n ≤ N)
    (hHB : ∀ z ∈ Metric.sphere (0 : ℂ) (B * N), ‖H z‖ ≤ Real.exp (η * N)) :
    1 / 2 ≤ ‖a‖ := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hBr : 0 < B := by linarith
  have hbn : 0 < B * (N : ℝ) := mul_pos hBr hNr
  by_contra ha
  have hnrat : (n : ℝ) / (B * N) ≤ 1 / 4 := by
    apply (div_le_iff₀ hbn).mpr
    have hnn : (n : ℝ) ≤ N := by exact_mod_cast hnhi
    nlinarith [mul_le_mul_of_nonneg_right hB hNr.le]
  have hbase : ‖a‖ + n / (B * N) ≤ 3 / 4 := by linarith
  have hgc := coefficient_growth_ball hbn (Real.exp_nonneg _) hH hF hHB n
  rw [hcoef, hunit] at hgc
  have hpow : (3 / 4 : ℝ) ^ n ≤ Real.exp (-(1 / 4 : ℝ) * n) :=
    pow_le_exp (by norm_num) (by
      have H := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3 / 4)
      linarith) n
  have he : 1 ≤ Real.exp ((η * N) - n / 4) := by
    apply hgc.trans
    calc Real.exp (η * N) * (‖a‖ + n / (B * N)) ^ n
        ≤ Real.exp (η * N) * Real.exp (-(1 / 4 : ℝ) * n) :=
          mul_le_mul_of_nonneg_left ((pow_le_pow_left₀ (by positivity) hbase _).trans hpow)
            (Real.exp_nonneg _)
      _ = Real.exp (η * N - n / 4) := by rw [← Real.exp_add]; congr 1; ring
  have he' := Real.one_le_exp_iff.mp he
  nlinarith [mul_le_mul_of_nonneg_right hηd hNr.le, mul_pos hd hNr]

private theorem small_geometric_tail {q θ η N : ℝ} {m : ℕ}
    (hq : 0 ≤ q) (hθ : 0 < θ) (hη : η ≤ 1) (hN : 0 ≤ N)
    (hm : θ * N / 2 ≤ m + 1) (hqB : q ≤ Real.exp (-400 / θ)) :
    2 * Real.exp (η * N) * q ^ (m + 1) ≤ 2 * Real.exp (-100 * N) := by
  classical
  have he : q ^ (m + 1) ≤ Real.exp (-200 * N) := by
    apply (pow_le_pow_left₀ hq hqB _).trans
    rw [← Real.exp_nat_mul]
    apply Real.exp_le_exp.mpr
    have H := mul_le_mul_of_nonneg_right hm (le_of_lt (div_pos (by norm_num : (0 : ℝ) < 400) hθ))
    have hcancel : θ * N / 2 * (400 / θ) = 200 * N := by field_simp; ring
    rw [hcancel] at H
    push_cast
    rw [neg_div]
    nlinarith
  calc 2 * Real.exp (η * N) * q ^ (m + 1)
      ≤ 2 * Real.exp (η * N) * Real.exp (-200 * N) :=
        mul_le_mul_of_nonneg_left he (by positivity)
    _ = 2 * Real.exp (η * N - 200 * N) := by rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ 2 * Real.exp (-100 * N) := by
      gcongr
      nlinarith [mul_le_mul_of_nonneg_right hη hN]

private theorem polynomial_tail_uniform {F H : ℂ → ℂ} {a : ℂ} {B η θ : ℝ} {N m : ℕ}
    (hN : 0 < N) (ha : 1 / 2 ≤ ‖a‖) (hB : 4 ≤ B) (hη : η ≤ 1)
    (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hmlo : θ * N / 2 ≤ m + 1)
    (hmhi : (m : ℝ) ≤ θ * N) (hbig : 2 / B ≤ Real.exp (-400 / θ))
    (hH : Differentiable ℂ H) (hF : ∀ z, F z = Complex.exp (a * z) * H z)
    (hHB : ∀ z ∈ Metric.sphere (0 : ℂ) (B * N), ‖H z‖ ≤ Real.exp (η * N)) :
    (∀ n : ℕ, n ≤ N →
      ‖iteratedDeriv n F 0 / a ^ n - (coefficientPolynomial H a m).eval (n : ℂ)‖ ≤
        2 * Real.exp (-100 * N)) ∧
    (∀ z : ℂ, ‖z‖ ≤ 8 * N →
      ‖(coefficientPolynomial H a m).eval z‖ ≤ 2 * Real.exp (η * N)) := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hBr : 0 < B := by linarith
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have hden : 0 < ‖a‖ * (B * N) := by positivity
  have hratio : (N : ℝ) / (‖a‖ * (B * N)) ≤ 2 / B := by
    apply (div_le_div_iff₀ hden hBr).mpr
    nlinarith [mul_le_mul_of_nonneg_right ha (mul_nonneg hBr.le hNr.le)]
  have hb2 : 2 / B ≤ 1 / 2 := (div_le_iff₀ hBr).mpr (by linarith)
  constructor
  · intro n hn
    have hn' : (n : ℝ) ≤ N := by exact_mod_cast hn
    have hr : (n : ℝ) / (‖a‖ * (B * N)) ≤ 2 / B :=
      (div_le_div_of_nonneg_right hn' hden.le).trans hratio
    apply (coefficientPolynomial_error (mul_pos hBr hNr) ha0 (Real.exp_nonneg _) hH hF hHB
      (hr.trans hb2)).trans
    exact small_geometric_tail (by positivity) hθ hη hNr.le hmlo (hr.trans hbig)
  · intro z hz
    apply descending_polynomial_bound (mul_pos hBr hNr) ha0 (Real.exp_nonneg _)
      (by positivity : (0 : ℝ) ≤ 8 * N) hH.differentiableOn hHB _ z hz
    have hU : (8 * N + m) / (‖a‖ * (B * N)) ≤ 9 * (2 / B) := by
      calc (8 * N + m) / (‖a‖ * (B * N)) ≤ (9 * N) / (‖a‖ * (B * N)) := by
            apply div_le_div_of_nonneg_right _ hden.le
            nlinarith [mul_le_mul_of_nonneg_right hθ1 hNr.le]
        _ = 9 * ((N : ℝ) / (‖a‖ * (B * N))) := by ring
        _ ≤ 9 * (2 / B) := mul_le_mul_of_nonneg_left hratio (by norm_num)
    apply hU.trans
    have hexp : Real.exp (-400 / θ) ≤ 1 / 32 := by
      apply (Real.exp_le_exp.mpr (show -400 / θ ≤ -(5 : ℝ) by
        have hh := (div_le_iff₀ hθ).mpr (show (-400 : ℝ) ≤ -5 * θ by linarith)
        exact hh)).trans
      rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num)]
      have he : (2 : ℝ) ≤ Real.exp 1 := by
        have H := Real.add_one_le_exp (1 : ℝ)
        norm_num at H ⊢
        exact H
      have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) he 5
      norm_num [← Real.exp_nat_mul] at hh ⊢
      exact hh
    nlinarith [hbig.trans hexp]

private theorem exponential_two_term_decay {d θ k N l Q : ℝ} {n : ℕ}
    (hd : 0 < d) (hN : 0 ≤ N) (hk1 : k ≤ 1)
    (hθ : θ ≤ d / 16) (hn : (n : ℝ) ≤ θ * N)
    (hl : (16 / d) * k ≤ l) (hl0 : 0 ≤ l)
    (hQ : Real.exp (l * n) ≤ Q ^ n) :
    (Real.exp (-l * (d * N / 4)) + 2 * Real.exp (-100 * N)) * Real.exp (k * N) *
      Real.exp (l * n) ≤ (1 + 2 * Q ^ n) * Real.exp (-k * N) := by
  classical
  have hmargin : d * N / 8 ≤ d * N / 4 - n := by
    nlinarith [mul_le_mul_of_nonneg_right hθ hN]
  have hfirst : Real.exp (-l * (d * N / 4)) * Real.exp (k * N) * Real.exp (l * n) ≤
      Real.exp (-k * N) := by
    rw [← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have H1 := mul_le_mul_of_nonneg_left hmargin hl0
    have H2 := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ d * N / 8)
    have heq : (16 / d) * k * (d * N / 8) = 2 * k * N := by field_simp; ring
    rw [heq] at H2
    nlinarith
  have he : Real.exp (-100 * N) * Real.exp (k * N) ≤ Real.exp (-k * N) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hk1 hN]
  have hsecond : 2 * Real.exp (-100 * N) * Real.exp (k * N) * Real.exp (l * n) ≤
      2 * Q ^ n * Real.exp (-k * N) := by
    calc 2 * Real.exp (-100 * N) * Real.exp (k * N) * Real.exp (l * n)
        ≤ 2 * Real.exp (-k * N) * Q ^ n := by
          exact mul_le_mul (by nlinarith [he]) hQ (Real.exp_nonneg _) (by positivity)
      _ = 2 * Q ^ n * Real.exp (-k * N) := by ring
  calc (Real.exp (-l * (d * N / 4)) + 2 * Real.exp (-100 * N)) * Real.exp (k * N) * Real.exp (l * n)
      ≤ Real.exp (-k * N) + 2 * Q ^ n * Real.exp (-k * N) := by
        rw [add_mul, add_mul]
        exact add_le_add hfirst hsecond
    _ = (1 + 2 * Q ^ n) * Real.exp (-k * N) := by ring

private theorem factor_slope_upper_eventually {F : ℂ → ℂ} {ω : ℕ → ℂ} {d θ η B Q : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hθd : θ ≤ d / 16)
    (hθlog : θ * Real.log (8 * Real.exp 1 / θ) < d / 128)
    (hη : η ≤ 1) (hB : 4 ≤ B) (hbig : 2 / B ≤ Real.exp (-400 / θ))
    (hden : unitLowerDensity ω = d) (hcoef : ∀ n, iteratedDeriv n F 0 = ω n)
    (hnz : ∃ n, ω n ≠ 0) :
    ∀ᶠ N : ℕ in atTop, ∀ (a : ℂ) (H : ℂ → ℂ),
      1 / 2 ≤ ‖a‖ → ‖a‖ ≤ Q → Differentiable ℂ H →
      (∀ z, F z = Complex.exp (a * z) * H z) →
      (∀ z ∈ Metric.sphere (0 : ℂ) (B * N), ‖H z‖ ≤ Real.exp (η * N)) →
      Real.log ‖a‖ ≤ (16 / d) * θ * Real.log (8 * Real.exp 1 / θ) := by
  classical
  let k := θ * Real.log (8 * Real.exp 1 / θ)
  have hk0 : 0 < k := by
    have he : 1 ≤ Real.exp 1 := Real.one_le_exp_iff.mpr (by norm_num)
    have hbase : 1 < 8 * Real.exp 1 / θ := (lt_div_iff₀ hθ).mpr (by linarith)
    exact mul_pos hθ (Real.log_pos hbase)
  have hk1 : k < 1 := by dsimp [k]; linarith
  obtain ⟨n₀, hn₀⟩ := hnz
  have heN : ∀ᶠ N : ℕ in atTop, max (2 / θ) (max (8 / d) (n₀ / θ + 1)) ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  have he0 := eventually_exp_small (by positivity : 0 < k) (norm_pos_iff.mpr hn₀)
    (1 + 2 * Q ^ n₀)
  filter_upwards [eventually_ge_atTop 1, dense_nodes_eventually hd hden, heN, he0] with N hN hdenN hsize hsmall
  intro a H ha hQa hH hF hHB
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  let m := ⌊θ * N⌋₊
  have h2 : 2 ≤ θ * N := by
    have hh : 2 / θ ≤ (N : ℝ) := (le_max_left _ _).trans hsize
    nlinarith [(div_le_iff₀ hθ).mp hh]
  have hmlo : θ * N / 2 ≤ m := by have := Nat.sub_one_lt_floor (θ * N); dsimp [m]; linarith
  have hmhi : (m : ℝ) ≤ θ * N := Nat.floor_le (by positivity)
  have hm : m ≠ 0 := Nat.ne_of_gt (Nat.floor_pos.mpr (by linarith))
  have hn0m : n₀ ≤ m := by
    apply Nat.le_floor
    have hh : n₀ / θ + 1 ≤ (N : ℝ) := (le_max_right _ _).trans ((le_max_right _ _).trans hsize)
    have := (div_le_iff₀ hθ).mp (show (n₀ : ℝ) / θ ≤ N by linarith)
    nlinarith
  have hn0N : (n₀ : ℝ) ≤ N := le_trans (by exact_mod_cast hn0m) (hmhi.trans (by nlinarith))
  have hmd : 1 ≤ d * N / 8 := by
    have hh : 8 / d ≤ (N : ℝ) := (le_max_left _ _).trans ((le_max_right _ _).trans hsize)
    have := (div_le_iff₀ hd).mp hh
    nlinarith
  by_contra hbad
  have hloga : (16 / d) * k < Real.log ‖a‖ := by
    dsimp [k]
    nlinarith [lt_of_not_ge hbad]
  have hloga0 : 0 < Real.log ‖a‖ := lt_trans (by positivity) hloga
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨herr, _⟩ := polynomial_tail_uniform (by omega : 0 < N) ha hB hη hθ hθ1
    (by linarith : θ * N / 2 ≤ m + 1) hmhi hbig hH hF hHB
  let s := ((Finset.Icc 1 N).filter (fun n => ‖ω n‖ = 1)).filter
    (fun n : ℕ => d * N / 4 ≤ (n : ℝ))
  have hcard : m + 1 ≤ s.card := by
    have hc := dense_high_card hd hdenN
    have hmc : (m : ℝ) + 1 ≤ d * N / 4 := by
      nlinarith [mul_le_mul_of_nonneg_right hθd hNr.le]
    exact_mod_cast (show ((m + 1 : ℕ) : ℝ) ≤ s.card by push_cast; linarith)
  have hpN : ‖(coefficientPolynomial H a m).eval (n₀ : ℂ)‖ ≤
      (Real.exp (-Real.log ‖a‖ * (d * N / 4)) + 2 * Real.exp (-100 * N)) * Real.exp (k * N) := by
    apply interpolate_from_nat_set hθ hθ1 (by positivity) hm hmlo hmhi
      (coefficientPolynomial_degree H a m) (by simpa using hn0N) s hcard
    · intro n hn
      exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).1).2
    · intro n hn
      have hn' := Finset.mem_filter.mp hn
      have hn'' := Finset.mem_filter.mp hn'.1
      have hnN := (Finset.mem_Icc.mp hn''.1).2
      have hx : ‖iteratedDeriv n F 0 / a ^ n‖ ≤ Real.exp (-Real.log ‖a‖ * (d * N / 4)) := by
        rw [hcoef, norm_div, hn''.2, norm_pow, one_div,
          ← Real.exp_log (norm_pos_iff.mpr ha0), ← Real.exp_nat_mul, ← Real.exp_neg]
        rw [Real.log_exp]
        apply Real.exp_le_exp.mpr
        have := mul_le_mul_of_nonneg_left hn'.2 hloga0.le
        nlinarith
      exact (norm_le_norm_add_norm_sub _ _).trans (add_le_add hx
        (by simpa [norm_sub_rev] using herr n hnN))
  rw [coefficientPolynomial_exact ha0 hH hF hn0m, hcoef, norm_div, norm_pow] at hpN
  have hpow : ‖a‖ ^ n₀ = Real.exp (Real.log ‖a‖ * n₀) := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (norm_pos_iff.mpr ha0)]
  rw [hpow] at hpN
  have H' := (div_le_iff₀ (Real.exp_pos _)).mp hpN
  have hcombined : ‖ω n₀‖ ≤ (1 + 2 * Q ^ n₀) * Real.exp (-k * N) := H'.trans
    (exponential_two_term_decay hd hNr.le hk1.le hθd
      ((Nat.cast_le.mpr hn0m).trans hmhi) hloga.le hloga0.le
      (by rw [← hpow]; exact pow_le_pow_left₀ (norm_nonneg a) hQa n₀))
  exact (not_lt_of_ge hcombined) hsmall

private theorem factor_log_lower {F H : ℂ → ℂ} {ω : ℕ → ℂ} {a : ℂ}
    {d θ η B : ℝ} {N m n : ℕ}
    (hd : 0 < d) (hθ : 0 < θ) (hθ1 : θ ≤ 1) (hη : 0 < η) (hη1 : η ≤ 1)
    (hN : 0 < N) (hB : 4 ≤ B) (hbig : 2 / B ≤ Real.exp (-400 / θ))
    (ha : 1 / 2 ≤ ‖a‖) (hmlo : θ * N / 2 ≤ m + 1) (hmhi : (m : ℝ) ≤ θ * N)
    (hH : Differentiable ℂ H) (hF : ∀ z, F z = Complex.exp (a * z) * H z)
    (hcoef : iteratedDeriv n F 0 = ω n) (hunit : ‖ω n‖ = 1)
    (hnlo : d * N / 4 ≤ (n : ℝ)) (hnhi : n ≤ N)
    (hsize : Real.log 4 ≤ η * N)
    (hHB : ∀ z ∈ Metric.sphere (0 : ℂ) (B * N), ‖H z‖ ≤ Real.exp (η * N)) :
    -(8 * η / d) ≤ Real.log ‖a‖ := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
  obtain ⟨herr, hp⟩ := polynomial_tail_uniform hN ha hB hη1 hθ hθ1 hmlo hmhi hbig hH hF hHB
  have hpn := hp (n : ℂ) (by
    rw [Complex.norm_natCast]
    have hnn : (n : ℝ) ≤ N := by exact_mod_cast hnhi
    linarith)
  have hxb : ‖iteratedDeriv n F 0 / a ^ n‖ ≤ 4 * Real.exp (η * N) := by
    have he : Real.exp (-100 * N) ≤ Real.exp (η * N) := by
      apply Real.exp_le_exp.mpr
      nlinarith
    have Hx := norm_le_norm_sub_add (iteratedDeriv n F 0 / a ^ n)
      ((coefficientPolynomial H a m).eval (n : ℂ))
    have He := herr n hnhi
    nlinarith
  rw [hcoef, norm_div, hunit, norm_pow, one_div,
    ← Real.exp_log (norm_pos_iff.mpr ha0), ← Real.exp_nat_mul, ← Real.exp_neg] at hxb
  have hxlog := Real.log_le_log (Real.exp_pos _) hxb
  rw [Real.log_mul (by norm_num) (Real.exp_ne_zero _), Real.log_exp, Real.log_exp] at hxlog
  by_cases hl : 0 ≤ Real.log ‖a‖
  · have : 0 < 8 * η / d := by positivity
    linarith
  · have hl0 : 0 ≤ -Real.log ‖a‖ := by linarith
    have hh := mul_le_mul_of_nonneg_left hnlo hl0
    have hval : -Real.log ‖a‖ * d ≤ 8 * η := by nlinarith
    have hfinal := (le_div_iff₀ hd).mpr hval
    linarith

private theorem square_reflection_norm {g : ℂ → ℂ} {M : ℝ} {R : ℝ}
    (hM : 0 ≤ M) (hg : ∀ z ∈ Metric.closedBall (0 : ℂ) R, ‖g z‖ ≤ M) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖g z * reflected g z - 1‖ ≤ M ^ 2 + 1 := by
  classical
  intro z hz
  have hz' : star z ∈ Metric.closedBall (0 : ℂ) R := by simpa using hz
  calc
    ‖g z * reflected g z - 1‖ ≤ ‖g z‖ * ‖reflected g z‖ + 1 := by
      simpa [norm_mul] using norm_sub_le (g z * reflected g z) 1
    _ ≤ M ^ 2 + 1 := by
      have hgs : ‖reflected g z‖ ≤ M := by
        change ‖star (g (star z))‖ ≤ M
        simpa only [norm_star] using hg (star z) hz'
      nlinarith [mul_le_mul (hg z hz) hgs (norm_nonneg _) hM]

private theorem real_exp_scale_nat {a : ℂ} (ha : a ≠ 0) (n : ℕ) :
    Complex.exp ((Real.log ‖a‖ : ℂ) * (n : ℂ)) / a ^ n = ((‖a‖ : ℂ) / a) ^ n := by
  classical
  rw [mul_comm, Complex.exp_nat_mul, ← Complex.ofReal_exp,
    Real.exp_log (norm_pos_iff.mpr ha), div_pow]

private theorem norm_phase {a : ℂ} (ha : a ≠ 0) : ‖((‖a‖ : ℂ) / a)‖ = 1 := by
  classical
  rw [norm_div, Complex.norm_of_nonneg (norm_nonneg _), div_self (norm_ne_zero_iff.mpr ha)]

private theorem normalized_polynomial_bounds {F H : ℂ → ℂ} {ω : ℕ → ℂ} {a : ℂ}
    {θ η B d : ℝ} {N m : ℕ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hθ : 0 < θ) (hθ1 : θ ≤ 1)
    (hη : 0 < η) (hηd : η ≤ d / 1024) (hN : 0 < N)
    (ha : 1 / 2 ≤ ‖a‖) (hl : |Real.log ‖a‖| ≤ d / 1024)
    (hB : 4 ≤ B) (hbig : 2 / B ≤ Real.exp (-400 / θ))
    (hmlo : θ * N / 2 ≤ m + 1) (hmhi : (m : ℝ) ≤ θ * N)
    (hH : Differentiable ℂ H) (hF : ∀ z, F z = Complex.exp (a * z) * H z)
    (hcoef : ∀ n, iteratedDeriv n F 0 = ω n)
    (hHB : ∀ z ∈ Metric.sphere (0 : ℂ) (B * N), ‖H z‖ ≤ Real.exp (η * N)) :
    ∃ (g : ℂ → ℂ) (q : ℂ), Differentiable ℂ g ∧ ‖q‖ = 1 ∧
      (∀ z ∈ Metric.closedBall (0 : ℂ) (8 * N), ‖g z‖ ≤ 2 * Real.exp (d * N / 64)) ∧
      (∀ n : ℕ, n ≤ N → ‖g (n : ℂ) - ω n * q ^ n‖ ≤ 2 * Real.exp (-99 * N)) ∧
      (∀ n : ℕ, n ≤ m → g (n : ℂ) = ω n * q ^ n) := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have ha0 : a ≠ 0 := norm_pos_iff.mp (by linarith)
  have hη1 : η ≤ 1 := by linarith
  obtain ⟨herr, hp⟩ := polynomial_tail_uniform hN ha hB hη1 hθ hθ1 hmlo hmhi hbig hH hF hHB
  let p := coefficientPolynomial H a m
  let l := Real.log ‖a‖
  let g := fun z : ℂ => Complex.exp ((l : ℂ) * z) * p.eval z
  let q : ℂ := (‖a‖ : ℂ) / a
  have hg : Differentiable ℂ g := by
    exact ((differentiable_id.const_mul (l : ℂ)).cexp).mul p.differentiable
  have hq : ‖q‖ = 1 := norm_phase ha0
  have he (z : ℂ) : ‖Complex.exp ((l : ℂ) * z)‖ ≤ Real.exp (|l| * ‖z‖) := by
    apply (Complex.norm_exp_le_exp_norm _).trans_eq
    congr 1
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine ⟨g, q, hg, hq, ?_, ?_, ?_⟩
  · intro z hz
    have hz' : ‖z‖ ≤ 8 * N := by simpa using hz
    have hpb := hp z hz'
    calc ‖g z‖ = ‖Complex.exp ((l : ℂ) * z)‖ * ‖p.eval z‖ := norm_mul _ _
      _ ≤ Real.exp (|l| * ‖z‖) * (2 * Real.exp (η * N)) :=
        mul_le_mul (he z) hpb (norm_nonneg _) (Real.exp_nonneg _)
      _ = 2 * Real.exp (|l| * ‖z‖ + η * N) := by rw [Real.exp_add]; ring
      _ ≤ 2 * Real.exp (d * N / 64) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
        have HH := mul_le_mul hl hz' (norm_nonneg _) (by positivity : 0 ≤ d / 1024)
        nlinarith [mul_le_mul_of_nonneg_right hηd hNr.le]
  · intro n hn
    have hnn : (n : ℝ) ≤ N := by exact_mod_cast hn
    have hx : Complex.exp ((l : ℂ) * (n : ℂ)) * (iteratedDeriv n F 0 / a ^ n) = ω n * q ^ n := by
      rw [hcoef, ← mul_div_assoc, mul_comm (Complex.exp _) (ω n), mul_div_assoc,
        real_exp_scale_nat ha0]
    calc ‖g (n : ℂ) - ω n * q ^ n‖
        = ‖Complex.exp ((l : ℂ) * (n : ℂ))‖ * ‖p.eval (n : ℂ) - iteratedDeriv n F 0 / a ^ n‖ := by
          rw [← hx, ← mul_sub, norm_mul]
      _ ≤ Real.exp (|l| * n) * (2 * Real.exp (-100 * N)) := by
        apply mul_le_mul (by simpa only [Complex.norm_natCast] using he (n : ℂ))
          (by simpa only [norm_sub_rev] using herr n hn) (norm_nonneg _) (Real.exp_nonneg _)
      _ = 2 * Real.exp (|l| * n - 100 * N) := by rw [sub_eq_add_neg, Real.exp_add, neg_mul]; ring
      _ ≤ 2 * Real.exp (-99 * N) := by
        apply mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr _) (by norm_num)
        have hl1 : |l| ≤ 1 := by change |Real.log ‖a‖| ≤ 1; linarith
        nlinarith [mul_le_mul hl1 hnn (Nat.cast_nonneg (α := ℝ) n) (by norm_num : (0 : ℝ) ≤ 1)]
  · intro n hn
    dsimp [g]
    rw [coefficientPolynomial_exact ha0 hH hF hn, hcoef, ← mul_div_assoc,
      mul_comm (Complex.exp _) (ω n), mul_div_assoc, real_exp_scale_nat ha0]

open scoped Classical in
private theorem dense_analytic_reflection {g : ℂ → ℂ} {ω : ℕ → ℂ} {q : ℂ} {d : ℝ} {N : ℕ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hN : 0 < N)
    (hg : Differentiable ℂ g) (hq : ‖q‖ = 1)
    (hB : ∀ z ∈ Metric.closedBall (0 : ℂ) (8 * N), ‖g z‖ ≤ 2 * Real.exp (d * N / 64))
    (he : ∀ n : ℕ, n ≤ N → ‖g (n : ℂ) - ω n * q ^ n‖ ≤ 2 * Real.exp (-99 * N))
    (he1 : 2 * Real.exp (-99 * N) ≤ 1)
    (hden : d * N / 2 < (((Finset.Icc 1 N).filter (fun n => ‖ω n‖ = 1)).card : ℝ)) :
    ∀ z ∈ Metric.closedBall (0 : ℂ) (N : ℝ),
      ‖g z * reflected g z - 1‖ ≤ 17 * Real.exp (-d * N / 4) := by
  classical
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  let f := fun z => g z * reflected g z - 1
  have hf : Differentiable ℂ f := (hg.mul (differentiable_reflected hg)).sub_const 1
  let s := (Finset.Icc 1 N).filter (fun n => ‖ω n‖ = 1)
  have hs : s.Nonempty := by
    apply Finset.card_pos.mp
    exact_mod_cast (show (0 : ℝ) < s.card from lt_trans (by positivity) hden)
  have hfb : ∀ z ∈ Metric.closedBall (0 : ℂ) (8 * N),
      ‖f z‖ ≤ 5 * Real.exp (d * N / 32) := by
    intro z hz
    apply (square_reflection_norm (by positivity) hB z hz).trans
    have hexp : Real.exp (d * N / 64) ^ 2 = Real.exp (d * N / 32) := by
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    rw [mul_pow, hexp]
    have he0 : 1 ≤ Real.exp (d * N / 32) := Real.one_le_exp_iff.mpr (by positivity)
    nlinarith
  have hfs : ∀ n ∈ s, ‖f (n : ℂ)‖ ≤ 6 * Real.exp (-99 * N) := by
    intro n hn
    have hn' := Finset.mem_filter.mp hn
    have hnN := (Finset.mem_Icc.mp hn'.1).2
    have hsq := absolute_square_error (z := g (n : ℂ)) (w := ω n * q ^ n)
      (by rw [norm_mul, norm_pow, hn'.2, hq, one_pow, mul_one]) (by positivity) he1 (he n hnN)
    have hfreal : f (n : ℂ) = ((‖g (n : ℂ)‖ ^ 2 - 1 : ℝ) : ℂ) := by
      dsimp [f]
      rw [show (n : ℂ) = ((n : ℝ) : ℂ) by norm_cast, product_reflected_real, Complex.ofReal_sub,
        Complex.ofReal_one]
    rw [hfreal, Complex.norm_real, Real.norm_eq_abs]
    nlinarith
  have hj := approximation_from_dense_nodes hNr (by positivity) hf.differentiableOn hfb s hs
    (fun n hn => by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1).2) hfs
  have hpow : (2 / 7 : ℝ) ^ s.card ≤ Real.exp (-5 * d * N / 14) := by
    have hp := pow_le_exp (by norm_num : (0 : ℝ) < 2 / 7)
      (show Real.log (2 / 7 : ℝ) ≤ -(5 / 7 : ℝ) by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2 / 7)
        linarith) s.card
    apply hp.trans
    apply Real.exp_le_exp.mpr
    change d * N / 2 < (s.card : ℝ) at hden
    nlinarith
  have hexp1 : Real.exp (d * N / 32) * Real.exp (-5 * d * N / 14) ≤ Real.exp (-d * N / 4) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_nonneg hd.le hNr.le]
  have hexp2 : Real.exp (-99 * N) * Real.exp (18 * N) ≤ Real.exp (-d * N / 4) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hd1 hNr.le]
  have hexp3 : Real.exp (-99 * N) * Real.exp (4 * N) ≤ Real.exp (-d * N / 4) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith [mul_le_mul_of_nonneg_right hd1 hNr.le]
  have hp1 : (2 / 7 : ℝ) ^ s.card ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  intro z hz
  apply (hj z hz).trans
  have H1 := mul_le_mul_of_nonneg_left hpow (by positivity : 0 ≤ 5 * Real.exp (d * N / 32))
  have H2 := mul_le_of_le_one_right (by positivity : 0 ≤ 6 * Real.exp (-99 * N) * Real.exp (18 * N)) hp1
  nlinarith [hexp1, hexp2, hexp3]

private theorem reflection_norm_close {g : ℂ → ℂ} {δ R : ℝ}
    (hδ : δ < 1) (h : ∀ z ∈ Metric.closedBall (0 : ℂ) R,
      ‖g z * reflected g z - 1‖ ≤ δ) :
    (∀ z ∈ Metric.closedBall (0 : ℂ) R, g z ≠ 0) ∧
      ∀ x : ℝ, |x| ≤ R → |‖g (x : ℂ)‖ - 1| ≤ δ := by
  classical
  constructor
  · intro z hz hg
    have H := h z hz
    simp [hg] at H
    linarith
  · intro x hx
    have H := h (x : ℂ) (by simpa using hx)
    rw [product_reflected_real, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs] at H
    have hfac : |‖g (x : ℂ)‖ - 1| ≤ |‖g (x : ℂ)‖ ^ 2 - 1| := by
      rw [show ‖g (x : ℂ)‖ ^ 2 - 1 = (‖g (x : ℂ)‖ - 1) * (‖g (x : ℂ)‖ + 1) by ring,
        abs_mul, abs_of_nonneg (by positivity : 0 ≤ ‖g (x : ℂ)‖ + 1)]
      exact le_mul_of_one_le_right (abs_nonneg _) (by linarith [norm_nonneg (g (x : ℂ))])
    exact hfac.trans H

private theorem small_logarithmic_remainder {g : ℂ → ℂ} {R L : ℝ}
    (hR : 0 < R) (hL : 0 < L) (hg : Differentiable ℂ g)
    (hn : ∀ z ∈ Metric.ball (0 : ℂ) R, g z ≠ 0)
    (hB : ∀ z ∈ Metric.ball (0 : ℂ) R, ‖g z‖ ≤ ‖g 0‖ * Real.exp L) :
    ∃ (a : ℂ) (r : ℂ → ℂ),
      (∀ z ∈ Metric.closedBall (0 : ℂ) (R / 2),
        g z = g 0 * Complex.exp (a * z + r z)) ∧
      ∀ z ∈ Metric.closedBall (0 : ℂ) (R / 2), ‖r z‖ ≤ 16 * L * ‖z‖ ^ 2 / R ^ 2 := by
  classical
  obtain ⟨f, hf0, hf, hgf⟩ := logarithm_on_ball hR hg.differentiableOn hn
  have hg0 : 0 < ‖g 0‖ := norm_pos_iff.mpr (hn 0 (Metric.mem_ball_self hR))
  have hfRe : ∀ z ∈ Metric.ball (0 : ℂ) R, (f z).re ≤ L := by
    intro z hz
    have H := hB z hz
    rw [hgf z hz, norm_mul, Complex.norm_exp] at H
    exact Real.exp_le_exp.mp ((mul_le_mul_iff_right₀ hg0).mp H)
  have hfB : ∀ z ∈ Metric.closedBall (0 : ℂ) (R / 2), ‖f z‖ ≤ 2 * L := by
    intro z hz
    have hz' : ‖z‖ ≤ R / 2 := by simpa using hz
    have hzR : z ∈ Metric.ball (0 : ℂ) R := by simpa using (show ‖z‖ < R by linarith)
    apply (Complex.borelCaratheodory_zero hL hf (fun z hz => hfRe z hz) hR hzR hf0).trans
    apply (div_le_iff₀ (by linarith : 0 < R - ‖z‖)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hz' hL.le]
  have hfD : DifferentiableOn ℂ f (Metric.closedBall 0 (R / 2)) :=
    hf.mono (Metric.closedBall_subset_ball (by linarith))
  obtain ⟨a, ha, hrem⟩ := analytic_linear_remainder (by positivity) hfD hf0 hfB
  refine ⟨a, fun z => f z - a * z, ?_, ?_⟩
  · intro z hz
    simpa only [add_sub_cancel] using hgf z (Metric.closedBall_subset_ball (by linarith) hz)
  · intro z hz
    have h := hrem z hz
    rw [mul_comm z a] at h
    apply h.trans_eq
    field_simp
    ring

private theorem analytic_second_difference {g : ℂ → ℂ} {N : ℝ} {n : ℕ}
    (hN : 0 < N) (hg : Differentiable ℂ g)
    (hn : ∀ z ∈ Metric.ball (0 : ℂ) N, g z ≠ 0)
    (hB : ∀ z ∈ Metric.ball (0 : ℂ) N, ‖g z‖ ≤ ‖g 0‖ * Real.exp N)
    (hnN : (n : ℝ) + 2 ≤ N / 2)
    (hsmall : 64 * ((n : ℝ) + 2) ^ 2 / N ≤ 1)
    (hreal : ∀ x : ℝ, |x| ≤ N → ‖g (x : ℂ)‖ ≤ 2) :
    ‖g ((n + 1 : ℕ) : ℂ) ^ 2 - g (n : ℂ) * g ((n + 2 : ℕ) : ℂ)‖ ≤
      512 * ((n : ℝ) + 2) ^ 2 / N := by
  classical
  obtain ⟨a, r, hgr, hr⟩ := small_logarithmic_remainder hN hN hg hn hB
  have hidx (i : ℕ) (hi : i ≤ n + 2) : (i : ℂ) ∈ Metric.closedBall (0 : ℂ) (N / 2) := by
    simp only [Metric.mem_closedBall, dist_zero_right, Complex.norm_natCast]
    have hii : (i : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hi
    linarith
  have hrv (i : ℕ) (hi : i ≤ n + 2) : ‖r (i : ℂ)‖ ≤ 16 * ((n : ℝ) + 2) ^ 2 / N := by
    have h := hr (i : ℂ) (hidx i hi)
    simp only [Complex.norm_natCast] at h
    have hEq : 16 * N * (i : ℝ) ^ 2 / N ^ 2 = 16 * (i : ℝ) ^ 2 / N := by field_simp
    rw [hEq] at h
    apply h.trans
    have hii : (i : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hi
    gcongr
  let e := 2 * r ((n + 1 : ℕ) : ℂ) - r (n : ℂ) - r ((n + 2 : ℕ) : ℂ)
  have he : ‖e‖ ≤ 64 * ((n : ℝ) + 2) ^ 2 / N := by
    dsimp [e]
    have h1 := norm_sub_le (2 * r ((n + 1 : ℕ) : ℂ) - r (n : ℂ)) (r ((n + 2 : ℕ) : ℂ))
    have h2 := norm_sub_le (2 * r ((n + 1 : ℕ) : ℂ)) (r (n : ℂ))
    rw [norm_mul, Complex.norm_ofNat] at h2
    have r0 := hrv n (by omega)
    have r1 := hrv (n + 1) (by omega)
    have r2 := hrv (n + 2) (by omega)
    have hsum : ‖2 * r ((n + 1 : ℕ) : ℂ) - r (n : ℂ) - r ((n + 2 : ℕ) : ℂ)‖ ≤
        4 * (16 * ((n : ℝ) + 2) ^ 2 / N) := by linarith only [h1, h2, r0, r1, r2]
    convert hsum using 1
    ring
  have he1 : ‖e‖ ≤ 1 := he.trans hsmall
  have hprod : g ((n + 1 : ℕ) : ℂ) ^ 2 =
      (g (n : ℂ) * g ((n + 2 : ℕ) : ℂ)) * Complex.exp e := by
    rw [hgr _ (hidx (n + 1) (by omega)), hgr _ (hidx n (by omega)), hgr _ (hidx (n + 2) (by omega))]
    simp only [mul_pow, ← Complex.exp_nat_mul]
    have H : (a * (n : ℂ) + r (n : ℂ)) + (a * ((n + 2 : ℕ) : ℂ) + r ((n + 2 : ℕ) : ℂ)) + e =
        (2 : ℂ) * (a * ((n + 1 : ℕ) : ℂ) + r ((n + 1 : ℕ) : ℂ)) := by
      dsimp [e]
      push_cast
      ring
    calc g 0 ^ 2 * Complex.exp ((2 : ℂ) * (a * ((n + 1 : ℕ) : ℂ) + r ((n + 1 : ℕ) : ℂ)))
        = g 0 ^ 2 * (Complex.exp (a * (n : ℂ) + r (n : ℂ)) *
          Complex.exp (a * ((n + 2 : ℕ) : ℂ) + r ((n + 2 : ℕ) : ℂ)) * Complex.exp e) := by
            rw [← Complex.exp_add, ← Complex.exp_add, H]
      _ = _ := by ring
  have hnval (i : ℕ) (hi : i ≤ n + 2) : ‖g (i : ℂ)‖ ≤ 2 := by
    have hi' : (i : ℝ) ≤ N := by
      have hii : (i : ℝ) ≤ (n : ℝ) + 2 := by exact_mod_cast hi
      linarith
    simpa only [Complex.ofReal_natCast] using hreal (i : ℝ) (by simpa using hi')
  rw [hprod, ← mul_sub_one, norm_mul, norm_mul]
  have hp : ‖g (n : ℂ)‖ * ‖g ((n + 2 : ℕ) : ℂ)‖ ≤ 4 := by
    have hh := mul_le_mul (hnval n (by omega)) (hnval (n + 2) (by omega)) (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 2)
    norm_num at hh
    simpa only [Nat.cast_add, Nat.cast_ofNat] using hh
  calc ‖g (n : ℂ)‖ * ‖g ((n + 2 : ℕ) : ℂ)‖ * ‖Complex.exp e - 1‖
      ≤ 4 * (2 * (64 * ((n : ℝ) + 2) ^ 2 / N)) :=
        mul_le_mul hp ((Complex.norm_exp_sub_one_le he1).trans (by linarith [he])) (norm_nonneg _) (by norm_num)
    _ = 512 * ((n : ℝ) + 2) ^ 2 / N := by ring

private theorem rigidity_parameters {d K : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hK : 1 ≤ K) :
    ∃ θ η B A μ : ℝ,
      0 < θ ∧ θ ≤ 1 ∧ 0 < η ∧ 4 ≤ B ∧ 1 ≤ A ∧ 0 < μ ∧
      ∀ (F : ℂ → ℂ) (ω : ℕ → ℂ) (C : ℝ),
        Differentiable ℂ F →
        (∀ n, iteratedDeriv n F 0 = ω n) →
        unitLowerDensity ω = d → (∃ z, F z ≠ 0) →
        0 ≤ C → (∀ z, ‖F z‖ ≤ Real.exp (C + K * ‖z‖)) →
        ∀ᶠ N : ℕ in atTop, zeroCount F (A * N) ≤ μ * N →
          ∃ (g : ℂ → ℂ) (q : ℂ), Differentiable ℂ g ∧ ‖q‖ = 1 ∧
            (∀ z ∈ Metric.closedBall (0 : ℂ) (8 * N), ‖g z‖ ≤ 2 * Real.exp (d * N / 64)) ∧
            (∀ n : ℕ, n ≤ N → ‖g (n : ℂ) - ω n * q ^ n‖ ≤ 2 * Real.exp (-99 * N)) ∧
            (∀ n : ℕ, n ≤ ⌊θ * N⌋₊ → g (n : ℂ) = ω n * q ^ n) := by
  classical
  obtain ⟨θ, hθ, hθs, hθlog⟩ := logarithmic_parameter (by positivity : 0 < d ^ 2 / 512)
  have hd2 : d ^ 2 ≤ d := by nlinarith
  have hθ1 : θ ≤ 1 := by have := hθs.trans_le (min_le_right _ _); linarith
  have hθd : θ ≤ d / 16 := by have := hθs.trans_le (min_le_left _ _); nlinarith
  have hk : θ * Real.log (8 * Real.exp 1 / θ) < d / 128 := by nlinarith
  let η := d ^ 2 / 65536
  have hη : 0 < η := by dsimp [η]; positivity
  have hη1 : η ≤ 1 := by dsimp [η]; nlinarith
  have hηd : η ≤ d / 1024 := by dsimp [η]; nlinarith
  have hη32 : η ≤ d / 32 := by linarith
  let B := 4 + 2 / Real.exp (-400 / θ)
  have hB : 4 ≤ B := by
    dsimp [B]
    have : 0 < 2 / Real.exp (-400 / θ) := by positivity
    linarith
  have hBbig : 2 / B ≤ Real.exp (-400 / θ) := by
    apply (div_le_iff₀ (by linarith : 0 < B)).mpr
    dsimp [B]
    field_simp
    have he := Real.exp_pos (-(400 / θ))
    nlinarith
  obtain ⟨A, μ, hA, hμ, hfactor⟩ := sparse_factor_parameters hK (by linarith : 1 ≤ B) hη hη1
  refine ⟨θ, η, B, A, μ, hθ, hθ1, hη, hB, hA, hμ, ?_⟩
  intro F ω C hF hcoef hden hn hC hgrowth
  obtain ⟨n₀, hn₀⟩ := unit_coefficient_exists hd hden
  have hnz : ∃ n, ω n ≠ 0 := ⟨n₀, norm_ne_zero_iff.mp (by rw [hn₀]; norm_num)⟩
  have hu := factor_slope_upper_eventually (Q := 12 * K) hd hd1 hθ hθ1 hθd hk hη1 hB hBbig
    hden hcoef hnz
  have he : ∀ᶠ N : ℕ in atTop, Real.log 4 / η ≤ (N : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hfactor F C hF hn hC hgrowth, hu, dense_node_high hd hden,
    eventually_ge_atTop 1, he] with N hfac hupper hnode hN hlog hzero
  obtain ⟨a, H, ha, hH, hFH, hHB⟩ := hfac hzero
  obtain ⟨n, hnlo, hnhi, hunit⟩ := hnode
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hHsp : ∀ z ∈ Metric.sphere (0 : ℂ) (B * N), ‖H z‖ ≤ Real.exp (η * N) :=
    fun z hz => hHB z (Metric.sphere_subset_closedBall hz)
  have hal : 1 / 2 ≤ ‖a‖ := factor_slope_lower hd hη32 hB hN0 hH hFH (hcoef n)
    hunit hnlo hnhi hHsp
  have hlu := hupper a H hal ha hH hFH hHsp
  let m := ⌊θ * N⌋₊
  have hmhi : (m : ℝ) ≤ θ * N := Nat.floor_le (by positivity)
  have hmlo : θ * N / 2 ≤ m + 1 := by
    have h := Nat.lt_floor_add_one (θ * N)
    change θ * N < (m : ℝ) + 1 at h
    nlinarith [mul_nonneg hθ.le hNr.le]
  have hsize : Real.log 4 ≤ η * N := by
    have := (div_le_iff₀ hη).mp hlog
    nlinarith
  have hll := factor_log_lower hd hθ hθ1 hη hη1 hN0 hB hBbig hal hmlo hmhi hH hFH
    (hcoef n) hunit hnlo hnhi hsize hHsp
  have hl : |Real.log ‖a‖| ≤ d / 1024 := by
    apply abs_le.mpr
    constructor
    · have hηl : 8 * η / d ≤ d / 1024 := by
        dsimp [η]
        apply (div_le_iff₀ hd).mpr
        nlinarith
      linarith
    · have hkl : (16 / d) * θ * Real.log (8 * Real.exp 1 / θ) ≤ d / 1024 := by
        rw [div_mul_eq_mul_div, div_mul_eq_mul_div]
        apply (div_le_iff₀ hd).mpr
        nlinarith [hθlog]
      exact hlu.trans hkl
  exact normalized_polynomial_bounds hd hd1 hθ hθ1 hη hηd hN0 hal hl hB hBbig hmlo hmhi
    hH hFH hcoef hHsp

private theorem frequent_sparse_integer_radii {F : ℂ → ℂ} {A μ : ℝ}
    (hF : Differentiable ℂ F) (hA : 1 ≤ A) (hμ : 0 < μ)
    (hlim : liminf (fun R : ℝ => ((zeroCount F R / R : ℝ) : EReal)) atTop < (μ / (4 * A) : ℝ)) :
    ∃ᶠ N : ℕ in atTop, zeroCount F (A * N) ≤ μ * N := by
  classical
  have hA0 : 0 < A := lt_of_lt_of_le zero_lt_one hA
  have hf := frequently_lt_of_liminf_lt (by isBoundedDefault) hlim
  rw [frequently_atTop]
  intro N₀
  obtain ⟨R, hRsmall, hR⟩ := (hf.and_eventually (eventually_ge_atTop (2 * A * (N₀ + 1)))).exists
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  let N := ⌊R / A⌋₊
  have hN₀ : N₀ ≤ N := by
    apply Nat.le_floor
    apply (le_div_iff₀ hA0).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) N₀]
  have hN1 : 1 ≤ N := by
    apply Nat.le_floor
    simp only [Nat.cast_one]
    apply (le_div_iff₀ hA0).mpr
    nlinarith [Nat.cast_nonneg (α := ℝ) N₀]
  have hAN : A * N ≤ R := by
    have h := Nat.floor_le (le_of_lt (div_pos hR0 hA0))
    change (N : ℝ) ≤ R / A at h
    have := (le_div_iff₀ hA0).mp h
    nlinarith
  have hRAN : R ≤ 2 * (A * N) := by
    have h := Nat.lt_floor_add_one (R / A)
    change R / A < (N : ℝ) + 1 at h
    have hh := (div_lt_iff₀ hA0).mp h
    have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    nlinarith
  refine ⟨N, hN₀, ?_⟩
  have hsmall : zeroCount F R / R < μ / (4 * A) := by exact_mod_cast hRsmall
  have hsmall' := (div_lt_iff₀ hR0).mp hsmall
  have hmono := zeroCount_mono hF hAN
  have hc : μ / (4 * A) * R ≤ μ * N := by
    have HH := mul_le_mul_of_nonneg_left hRAN (by positivity : 0 ≤ μ / (4 * A))
    have hEq : μ / (4 * A) * (2 * (A * N)) = μ * N / 2 := by field_simp; ring
    rw [hEq] at HH
    have hNN : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    nlinarith
  exact hmono.trans (hsmall'.le.trans hc)

private theorem interpolant_global_rigidity {F : ℂ → ℂ} {ω : ℕ → ℂ} {d θ A μ : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hθ : 0 < θ)
    (hden : unitLowerDensity ω = d)
    (hgood : ∃ᶠ N : ℕ in atTop, zeroCount F (A * N) ≤ μ * N)
    (hg : ∀ᶠ N : ℕ in atTop, zeroCount F (A * N) ≤ μ * N →
      ∃ (g : ℂ → ℂ) (q : ℂ), Differentiable ℂ g ∧ ‖q‖ = 1 ∧
        (∀ z ∈ Metric.closedBall (0 : ℂ) (8 * N), ‖g z‖ ≤ 2 * Real.exp (d * N / 64)) ∧
        (∀ n : ℕ, n ≤ N → ‖g (n : ℂ) - ω n * q ^ n‖ ≤ 2 * Real.exp (-99 * N)) ∧
        (∀ n : ℕ, n ≤ ⌊θ * N⌋₊ → g (n : ℂ) = ω n * q ^ n)) :
    (∀ n, ‖ω n‖ = 1) ∧ (∀ n, ω (n + 1) ^ 2 = ω n * ω (n + 2)) := by
  classical
  have he1 := eventually_exp_small (by norm_num : (0 : ℝ) < 99) (by norm_num : (0 : ℝ) < 1) 2
  have hdsmall := eventually_exp_small (by positivity : 0 < d / 4) (by norm_num : (0 : ℝ) < 1 / 2) 17
  have hratio := eventually_exp_small (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1) 4
  have hNreal : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hdelta : Tendsto (fun N : ℕ => 17 * Real.exp (-d * N / 4)) atTop (𝓝 0) := by
    have h := Real.tendsto_exp_atBot.comp
      (hNreal.const_mul_atTop_of_neg (show -(d / 4) < 0 by linarith))
    have hh := h.const_mul (17 : ℝ)
    convert hh using 1
    · ext N
      congr 2
      ring
    · simp
  have hdata : ∀ᶠ N : ℕ in atTop, zeroCount F (A * N) ≤ μ * N →
      ∃ (g : ℂ → ℂ) (q : ℂ), Differentiable ℂ g ∧ ‖q‖ = 1 ∧
        (∀ z ∈ Metric.ball (0 : ℂ) (N : ℝ), g z ≠ 0) ∧
        (∀ z ∈ Metric.ball (0 : ℂ) (N : ℝ), ‖g z‖ ≤ ‖g 0‖ * Real.exp N) ∧
        (∀ x : ℝ, |x| ≤ N → ‖g (x : ℂ)‖ ≤ 2) ∧
        (∀ n : ℕ, n ≤ ⌊θ * N⌋₊ → g (n : ℂ) = ω n * q ^ n) ∧
        (∀ n : ℕ, n ≤ N → n ≤ ⌊θ * N⌋₊ → |‖ω n‖ - 1| ≤ 17 * Real.exp (-d * N / 4)) := by
    filter_upwards [hg, dense_nodes_eventually hd hden, he1, hdsmall, hratio, eventually_ge_atTop 1]
      with N hgN hdenN heN hdN hrN hN hzero
    obtain ⟨g, q, hgd, hq, hB, he, hex⟩ := hgN hzero
    have hN0 : 0 < N := by omega
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
    have hdN' : 17 * Real.exp (-d * N / 4) < 1 / 2 := by
      convert hdN using 1
      congr 2
      ring
    have hrf := dense_analytic_reflection hd hd1 hN0 hgd hq hB he heN.le hdenN
    obtain ⟨hgn, hgr⟩ := reflection_norm_close (by linarith : 17 * Real.exp (-d * N / 4) < 1) hrf
    have hg0 : 1 / 2 ≤ ‖g 0‖ := by
      have H := hgr 0 (by simpa only [abs_zero] using hNr.le)
      simp only [Complex.ofReal_zero] at H
      have hhh := (abs_le.mp H).1
      linarith
    have hrel : ∀ z ∈ Metric.ball (0 : ℂ) (N : ℝ), ‖g z‖ ≤ ‖g 0‖ * Real.exp N := by
      intro z hz
      have hzb : ‖g z‖ ≤ 2 * Real.exp (d * N / 64) :=
        hB z (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith) hz))
      have hxp : Real.exp (d * N / 64) ≤ Real.exp ((N : ℝ) / 2) := by
        apply Real.exp_le_exp.mpr
        nlinarith [mul_le_mul_of_nonneg_right hd1 hNr.le]
      have hh : 4 * Real.exp ((N : ℝ) / 2) ≤ Real.exp N := by
        have H := mul_le_mul_of_nonneg_right hrN.le (Real.exp_nonneg (N : ℝ))
        have hEq : Real.exp (-(1 / 2 : ℝ) * N) * Real.exp N = Real.exp ((N : ℝ) / 2) := by
          rw [← Real.exp_add]; congr 1; ring
        rw [mul_assoc, hEq, one_mul] at H
        exact H
      have H := mul_le_mul_of_nonneg_right hg0 (Real.exp_nonneg (N : ℝ))
      nlinarith
    refine ⟨g, q, hgd, hq, fun z hz => hgn z (Metric.ball_subset_closedBall hz), hrel, ?_, hex, ?_⟩
    · intro x hx
      have H := (abs_le.mp (hgr x hx)).2
      linarith
    · intro n hnN hnm
      have H := hgr (n : ℝ) (by simpa using (show (n : ℝ) ≤ N by exact_mod_cast hnN))
      simpa only [Complex.ofReal_natCast, hex n hnm, norm_mul, norm_pow, hq, one_pow, mul_one] using H
  constructor
  · intro n
    have hsize : ∀ᶠ N : ℕ in atTop, (n : ℝ) / θ + n + 1 ≤ N :=
      hNreal.eventually (eventually_ge_atTop _)
    have hfr : ∃ᶠ N : ℕ in atTop, |‖ω n‖ - 1| ≤ 17 * Real.exp (-d * N / 4) := by
      apply ((hgood.and_eventually hdata).and_eventually hsize).mono
      intro N hN
      obtain ⟨g, q, hgd, hq, hn, hB, hr, hex, hclose⟩ := hN.1.2 hN.1.1
      have hnN : n ≤ N := by exact_mod_cast (show (n : ℝ) ≤ N by
        have : 0 ≤ (n : ℝ) / θ := by positivity
        linarith [hN.2])
      have hnm : n ≤ ⌊θ * N⌋₊ := by
        apply Nat.le_floor
        have hh : (n : ℝ) / θ ≤ N := by linarith [hN.2, Nat.cast_nonneg (α := ℝ) n]
        have := (div_le_iff₀ hθ).mp hh
        nlinarith
      exact hclose n hnN hnm
    have H : |‖ω n‖ - 1| ≤ 0 := le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds hdelta hfr
    exact sub_eq_zero.mp (abs_nonpos_iff.mp H)
  · intro n
    let C := 512 * ((n : ℝ) + 2) ^ 2
    have hsize : ∀ᶠ N : ℕ in atTop,
        max (((n : ℝ) + 2) / θ) (max (2 * ((n : ℝ) + 2)) (64 * ((n : ℝ) + 2) ^ 2)) ≤ N :=
      hNreal.eventually (eventually_ge_atTop _)
    have hfr : ∃ᶠ N : ℕ in atTop, ‖ω (n + 1) ^ 2 - ω n * ω (n + 2)‖ ≤ C / N := by
      apply (((hgood.and_eventually hdata).and_eventually hsize).and_eventually (eventually_ge_atTop 1)).mono
      intro N hN
      obtain ⟨g, q, hgd, hq, hgn, hB, hr, hex, hclose⟩ := hN.1.1.2 hN.1.1.1
      have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
      have hnN : (n : ℝ) + 2 ≤ N / 2 := by
        have H := (le_max_left _ _).trans ((le_max_right _ _).trans hN.1.2)
        linarith
      have hsm : 64 * ((n : ℝ) + 2) ^ 2 / N ≤ 1 := by
        apply (div_le_one hNr).mpr
        exact (le_max_right _ _).trans ((le_max_right _ _).trans hN.1.2)
      have hnm : n + 2 ≤ ⌊θ * N⌋₊ := by
        apply Nat.le_floor
        have HH := (le_max_left _ _).trans hN.1.2
        have := (div_le_iff₀ hθ).mp HH
        push_cast
        nlinarith
      have H := analytic_second_difference hNr hgd hgn hB hnN hsm hr
      rw [hex (n + 1) (by omega), hex n (by omega), hex (n + 2) hnm] at H
      have heq : (ω (n + 1) * q ^ (n + 1)) ^ 2 - (ω n * q ^ n) * (ω (n + 2) * q ^ (n + 2)) =
          (ω (n + 1) ^ 2 - ω n * ω (n + 2)) * q ^ (2 * (n + 1)) := by
        simp only [pow_add, pow_mul, pow_one]
        ring
      rw [heq, norm_mul, norm_pow, hq, one_pow, mul_one] at H
      exact H
    have ht : Tendsto (fun N : ℕ => C / (N : ℝ)) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat C
    have H : ‖ω (n + 1) ^ 2 - ω n * ω (n + 2)‖ ≤ 0 :=
      le_of_tendsto_of_tendsto_of_frequently tendsto_const_nhds ht hfr
    exact sub_eq_zero.mp (norm_le_zero_iff.mp H)

private theorem geometric_of_second_difference {ω : ℕ → ℂ}
    (hu : ∀ n, ‖ω n‖ = 1) (hs : ∀ n, ω (n + 1) ^ 2 = ω n * ω (n + 2)) :
    ∃ Θ α : ℂ, ‖α‖ = 1 ∧ ‖Θ‖ = 1 ∧ ∀ n, ω n = Θ * α ^ n := by
  classical
  have hn (n : ℕ) : ω n ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  let α := ω 1 / ω 0
  have hα : ‖α‖ = 1 := by dsimp [α]; rw [norm_div, hu, hu, div_self one_ne_zero]
  have hratio : ∀ n, ω (n + 1) / ω n = α := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have heq : ω (n + 1 + 1) / ω (n + 1) = ω (n + 1) / ω n := by
        apply (div_eq_div_iff (hn (n + 1)) (hn n)).mpr
        calc
          ω (n + 1 + 1) * ω n = ω n * ω (n + 2) := by
            rw [show n + 1 + 1 = n + 2 by omega, mul_comm]
          _ = ω (n + 1) ^ 2 := (hs n).symm
          _ = ω (n + 1) * ω (n + 1) := pow_two _
      exact heq.trans ih
  refine ⟨ω 0, α, hα, hu 0, ?_⟩
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
      have H := (div_eq_iff (hn n)).mp (hratio n)
      rw [H, ih, pow_succ]
      ring

private theorem function_eq_exponential {F : ℂ → ℂ} {ω : ℕ → ℂ}
    (hF : Differentiable ℂ F) (hcoef : ∀ n, iteratedDeriv n F 0 = ω n)
    {Θ α : ℂ} (hω : ∀ n, ω n = Θ * α ^ n) :
    ∀ z : ℂ, F z = Θ * Complex.exp (α * z) := by
  classical
  let G : ℂ → ℂ := fun z => Θ * Complex.exp (α * z)
  have hG : Differentiable ℂ G := by dsimp [G]; fun_prop
  have hGcoef (n : ℕ) : iteratedDeriv n G 0 = Θ * α ^ n := by
    dsimp [G]
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_cexp_const_mul]
    simp
  intro z
  change F z = G z
  rw [← Complex.taylorSeries_eq_of_entire' hF (c := 0) (z := z),
    ← Complex.taylorSeries_eq_of_entire' hG (c := 0) (z := z)]
  apply tsum_congr
  intro n
  rw [hcoef, hω, hGcoef]

private theorem le_liminf_zeroCount_div_or_eq_mul_exp_of_unitLowerDensity_eq (σ d : ℝ) (hd : 0 < d) :
    ∃ χ : ℝ, 0 < χ ∧
      ∀ (F : ℂ → ℂ) (ω : ℕ → ℂ),
        Differentiable ℂ F →
        (∀ z : ℂ, HasSum (fun n : ℕ => ω n * z ^ n / (n.factorial : ℂ)) (F z)) →
        (∀ δ : ℝ, 0 < δ → ∃ A : ℝ,
          ∀ z : ℂ, ‖F z‖ ≤ A * Real.exp ((σ + δ) * ‖z‖)) →
        unitLowerDensity ω = d →
        ((χ : EReal) ≤ liminf (fun R : ℝ => ((zeroCount F R / R : ℝ) : EReal)) atTop ∨
          ∃ Θ α : ℂ, ‖α‖ = 1 ∧ ‖Θ‖ = 1 ∧
            ∀ z : ℂ, F z = Θ * Complex.exp (α * z)) := by
  classical
  by_cases hd1 : d ≤ 1
  · obtain ⟨θ, η, B, A, μ, hθ, hθ1, hη, hB, hA, hμ, hrig⟩ :=
      rigidity_parameters hd hd1 (show 1 ≤ |σ| + 1 by linarith [abs_nonneg σ])
    refine ⟨μ / (4 * A), by positivity, ?_⟩
    intro F ω hF hs hg hden
    by_cases hlim : (μ / (4 * A) : EReal) ≤
        liminf (fun R : ℝ => ((zeroCount F R / R : ℝ) : EReal)) atTop
    · exact Or.inl hlim
    · right
      have hgood := frequent_sparse_integer_radii hF hA hμ (lt_of_not_ge hlim)
      obtain ⟨C, hC, hCB⟩ := growth_envelope hg
      have hcoef : ∀ n, iteratedDeriv n F 0 = ω n := coefficients_from_series hs
      have hn : ∃ z, F z ≠ 0 := dense_nodes_nontrivial hd hden hs
      have hinter := hrig F ω C hF hcoef hden hn hC hCB
      obtain ⟨hu, hsecond⟩ := interpolant_global_rigidity hd hd1 hθ hden hgood hinter
      obtain ⟨Θ, α, hα, hΘ, hω⟩ := geometric_of_second_difference hu hsecond
      exact ⟨Θ, α, hα, hΘ, function_eq_exponential hF hcoef hω⟩
  · refine ⟨1, by norm_num, ?_⟩
    intro F ω hF hs hg hden
    exact False.elim (hd1 (hden ▸ density_le_one ω))

namespace Complex

/-- Hadassi and Sodin's uniform zero-density gap (Theorem 3). For any real exponential type
bound `σ` and any prescribed positive lower density `d`, there is a constant `χ > 0`
depending only on `σ` and `d`. Suppose `F` is entire and its normalized Taylor series with
coefficients `ω n` sums to `F z` at every `z`. Suppose also that for each `δ > 0` there is a
real `A` with `‖F z‖ ≤ A * Real.exp ((σ + δ) * ‖z‖)` for every `z`, and that the indices
with `‖ω n‖ = 1` have lower density exactly `d`. Then the limit inferior of the closed-disk
zero count divided by the real radius is at least `χ`, or `F z = Θ * Complex.exp (α * z)`
for every `z`, with `‖Θ‖ = ‖α‖ = 1`. -/
public theorem le_liminf_zeroCount_div_or_eq_mul_exp (σ d : ℝ) (hd : 0 < d) :
    ∃ χ : ℝ, 0 < χ ∧
      ∀ (F : ℂ → ℂ) (ω : ℕ → ℂ),
        Differentiable ℂ F →
        (∀ z : ℂ, HasSum (fun n : ℕ => ω n * z ^ n / (n.factorial : ℂ)) (F z)) →
        (∀ δ : ℝ, 0 < δ → ∃ A : ℝ,
          ∀ z : ℂ, ‖F z‖ ≤ A * Real.exp ((σ + δ) * ‖z‖)) →
        Set.lowerDensity {n : ℕ | ‖ω n‖ = 1} = d →
        ((χ : EReal) ≤ liminf (fun R : ℝ => ((zeroCount F R / R : ℝ) : EReal)) atTop ∨
          ∃ Θ α : ℂ, ‖α‖ = 1 ∧ ‖Θ‖ = 1 ∧
            ∀ z : ℂ, F z = Θ * Complex.exp (α * z)) := by
  obtain ⟨χ, hχ, h⟩ := le_liminf_zeroCount_div_or_eq_mul_exp_of_unitLowerDensity_eq σ d hd
  refine ⟨χ, hχ, ?_⟩
  intro F ω hF hs hg hden
  apply h F ω hF hs hg
  rw [Set.lowerDensity_eq_liminf_Icc] at hden
  exact hden

end Complex
