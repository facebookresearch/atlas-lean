/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.PowerLawContactProcess
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Tests for the contact process on power-law random graphs

The degree law `p_k = k^(-4) / ∑_{j ≥ 3} j^(-4)` for `k ≥ 3` and `p_0 = p_1 = p_2 = 0` satisfies
every hypothesis of `exists_pos_forall_annealedProb`, with `α = 4`. For this law:

* for every infection rate `λ > 0` the theorem applies, and its hypothesis on the rate matrices
  holds;
* the conclusion is not an artefact of the convention `x / 0 = 0`: for all large `n` the total
  weight of the simple graphs is not `0`;
* at time `0` and at time `n`, for all large `n`, a positive proportion of the vertices is infected
  with probability at least `9 / 10`.

Small values of the definitions are also checked: on the graph with one edge, the rates of an
infection and of a recovery.
-/

namespace DomainsTest.Biology.Epidemiology.PowerLawContactProcess

open WantedExt.Biology.Epidemiology.PowerLawContactProcessWanted
open MeasureTheory ProbabilityTheory Finset Filter Topology
open scoped NNReal

/-- The contact process has a rate matrix for every infection rate `λ ≥ 0`. -/
private theorem isRateMatrix {n : ℕ} (G : SimpleGraph (Fin n)) {lam : ℝ} (hlam : 0 ≤ lam) :
    IsRateMatrix (contactRateMatrix G lam) := by
  constructor
  · intro S T h
    unfold contactRateMatrix
    rw [ite_eq_right h.symm]
    unfold jumpRate
    refine sum_nonneg fun i _ => add_nonneg ?_ ?_ <;> split_ifs <;> positivity
  · intro S
    unfold contactRateMatrix
    rw [← add_sum_erase _ _ (mem_univ S), ite_eq_left rfl,
      sum_congr rfl fun T hT => ite_eq_right (ne_of_mem_erase hT)]
    exact neg_add_cancel _

/-- The unnormalized degree law. -/
private noncomputable def w (k : ℕ) : ℝ := if k < 3 then 0 else (k : ℝ) ^ (-4 : ℝ)

private theorem w_nonneg (k : ℕ) : 0 ≤ w k := by
  unfold w; split_ifs <;> positivity

private theorem summable_w : Summable w := by
  refine Summable.of_nonneg_of_le w_nonneg (fun k => ?_)
    (Real.summable_nat_rpow.2 (by norm_num : (-4 : ℝ) < -1))
  unfold w; split_ifs
  · positivity
  · exact le_rfl

private theorem tsum_w_pos : 0 < ∑' k, w k :=
  summable_w.tsum_pos w_nonneg 3 (by unfold w; norm_num)

/-- The degree law. -/
private noncomputable def p (k : ℕ) : ℝ := w k / ∑' j, w j

private theorem hasSum_p : HasSum p 1 := by
  have h := summable_w.hasSum.div_const (∑' j, w j)
  rwa [div_self tsum_w_pos.ne'] at h

private theorem p_asymp :
    Tendsto (fun k : ℕ => p k / ((∑' j, w j)⁻¹ * (k : ℝ) ^ (-4 : ℝ))) atTop (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop 3] with k hk
  have h1 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have h2 : (0 : ℝ) < (k : ℝ) ^ (-4 : ℝ) := by positivity
  have h3 := tsum_w_pos
  unfold p
  rw [show w k = (k : ℝ) ^ (-4 : ℝ) by unfold w; rw [ite_eq_right (by omega)]]
  field_simp

/-- The theorem applies to this degree law, for every infection rate `λ > 0`. -/
private theorem main {lam : ℝ} (hlam : 0 < lam) :
    ∃ q > 0, ∀ δ : ℝ, 0 < δ → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ t : ℝ≥0,
      (t : ℝ) ≤ Real.exp ((n : ℝ) ^ (1 - δ)) →
        1 - ε ≤ annealedProb p lam (fun _ G => isRateMatrix G hlam.le) n t q :=
  exists_pos_forall_annealedProb p (fun k => div_nonneg (w_nonneg k) tsum_w_pos.le) hasSum_p
    (by simp [p, w]) (∑' j, w j)⁻¹ 4 (inv_pos.2 tsum_w_pos) (by norm_num) p_asymp lam hlam _

/-- The random graph exists for all large `n`: the total weight is not `0`. -/
example : ∀ᶠ n : ℕ in atTop, ∑ G : SimpleGraph (Fin n), nswWeight p G ≠ 0 := by
  obtain ⟨q, -, h⟩ := main one_pos
  filter_upwards [h 1 one_pos (1 / 2) (by norm_num)] with n hn h0
  have h1 := hn 0 (by simpa using (Real.exp_pos _).le)
  simp only [annealedProb, nswLaw, h0, div_zero, zero_mul, sum_const_zero] at h1
  norm_num at h1

/-- A small infection rate, at time `0`. -/
example : ∃ q > 0, ∀ᶠ n : ℕ in atTop, 9 / 10 ≤
    annealedProb p (1 / 1000) (fun _ G => isRateMatrix G (by norm_num)) n 0 q := by
  obtain ⟨q, hq, h⟩ := main (lam := 1 / 1000) (by norm_num)
  refine ⟨q, hq, ?_⟩
  filter_upwards [h 1 one_pos (1 / 10) (by norm_num)] with n hn
  have h1 := hn 0 (by simpa using (Real.exp_pos _).le)
  norm_num at h1 ⊢
  exact h1

/-- A small infection rate, at time `n ≤ exp (n^(1/2))`. -/
example : ∃ q > 0, ∀ᶠ n : ℕ in atTop, 9 / 10 ≤
    annealedProb p (1 / 1000) (fun _ G => isRateMatrix G (by norm_num)) n (n : ℝ≥0) q := by
  obtain ⟨q, hq, h⟩ := main (lam := 1 / 1000) (by norm_num)
  refine ⟨q, hq, ?_⟩
  have h2 := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).def one_pos
  filter_upwards [h (1 / 2) (by norm_num) (1 / 10) (by norm_num),
    tendsto_natCast_atTop_atTop.eventually h2, eventually_ge_atTop 1] with n hn hn2 hn1
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
  have h1 := hn n (by
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_natCast_nonneg n),
      abs_of_nonneg (by positivity)] at hn2
    calc ((n : ℝ≥0) : ℝ) = Real.exp (Real.log n) := by
          rw [Real.exp_log hn0]; simp
      _ ≤ _ := Real.exp_le_exp.2 (hn2.trans (le_of_eq (by norm_num))))
  norm_num at h1 ⊢
  exact h1

/-- On one edge with only the vertex `0` infected, the vertex `1` is infected at rate `λ`. -/
example (lam : ℝ) : jumpRate (⊤ : SimpleGraph (Fin 2)) lam {0} {0, 1} = lam := by
  unfold jumpRate
  rw [Fin.sum_univ_two]
  simp [Finset.ext_iff, Fin.forall_fin_two, filter_singleton]

/-- On one edge with only the vertex `0` infected, it recovers at rate `1`. -/
example (lam : ℝ) : jumpRate (⊤ : SimpleGraph (Fin 2)) lam {0} ∅ = 1 := by
  unfold jumpRate
  rw [Fin.sum_univ_two]
  simp [Finset.ext_iff, Fin.forall_fin_two]

end DomainsTest.Biology.Epidemiology.PowerLawContactProcess
