/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.RandomGameEquilibria

import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.NormNum

/-!
# Tests for the Descartes bounds on random games

Independent standard normal payoff differences satisfy the hypotheses of
`probInternalEquilibria_le_of_iid_symmetric` and `probInternalEquilibria_sign_biased`; the bounds
and the exact values are evaluated for two and three players.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Domains.Biology.Dynamics.RandomGameEquilibria

namespace DomainsTest.Biology.Dynamics.RandomGameEquilibria

/-- `d` independent standard normal coordinates. -/
private noncomputable abbrev stdNormal (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi fun _ => gaussianReal 0 1

/-- The payoff `a k` of the witness: the `k`-th coordinate for `k < d`, and `0` beyond. -/
private noncomputable def coordPayoff (d k : ℕ) (ω : Fin d → ℝ) : ℝ :=
  if h : k < d then ω ⟨k, h⟩ else 0

instance : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero

private lemma gaussianReal_symm : (gaussianReal 0 1).map (fun x => -x) = gaussianReal 0 1 := by
  rw [gaussianReal_map_neg, neg_zero]

private lemma iIndepFun_coordPayoff (d : ℕ) :
    iIndepFun (fun (k : Fin d) ω => coordPayoff d k ω - (0 : ℕ → (Fin d → ℝ) → ℝ) k ω)
      (stdNormal d) := by
  have h : (fun (k : Fin d) (ω : Fin d → ℝ) =>
      coordPayoff d k ω - (0 : ℕ → (Fin d → ℝ) → ℝ) k ω) = fun k ω => id (ω k) := by
    funext k ω
    simp [coordPayoff]
  rw [h]
  exact iIndepFun_pi (X := fun _ => id) fun _ => aemeasurable_id

private lemma hasLaw_coordPayoff {d k : ℕ} (hk : k < d) :
    HasLaw (fun ω => coordPayoff d k ω - (0 : ℕ → (Fin d → ℝ) → ℝ) k ω) (gaussianReal 0 1)
      (stdNormal d) := by
  have h : (fun ω : Fin d → ℝ => coordPayoff d k ω - (0 : ℕ → (Fin d → ℝ) → ℝ) k ω) =
      fun ω => ω ⟨k, hk⟩ := by
    funext ω
    simp [coordPayoff, hk]
  rw [h]
  exact (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) ⟨k, hk⟩).hasLaw

/-- With three players and independent standard normal payoff differences, the probability of
exactly one internal equilibrium is at most `1/2`, and that of two is at most `1/4`. -/
example : probInternalEquilibria (stdNormal 3) 3 (coordPayoff 3) 0 1 ≤ 1 / 2 ∧
    probInternalEquilibria (stdNormal 3) 3 (coordPayoff 3) 0 2 ≤ 1 / 4 := by
  have h := probInternalEquilibria_le_of_iid_symmetric gaussianReal_symm (by norm_num)
    (iIndepFun_coordPayoff 3) fun k hk => hasLaw_coordPayoff hk
  refine ⟨(h.1 1).2.2.2, ?_⟩
  have h2 := h.2.1
  norm_num at h2 ⊢
  exact h2

/-- For three players the bound on one internal equilibrium is
`2⁻² (C(2,1) + C(2,3) + C(2,5)) = 1/2`, and its closed form is
`2⁻³ (C(2,0) + C(2,1) + C(1,0)) = 1/2`. -/
example : (∑ i ∈ Finset.range 3, ((3 - 1).choose (1 + 2 * i) : ℝ)) / 2 ^ (3 - 1) = 1 / 2 ∧
    (∑ j ∈ Finset.range (3 - 1), ((3 - 1).choose j : ℝ) + ((3 - 2).choose (1 - 1) : ℝ)) / 2 ^ 3 =
      1 / 2 := by
  have h5 : Nat.choose 2 5 = 0 := by decide
  simp [Finset.sum_range_succ, h5]
  norm_num

/-- With two players and independent standard normal payoff differences, the exact value
`p₁ = 2α(1 - α)` holds with `α` the probability that a standard normal is positive. -/
example : probInternalEquilibria (stdNormal 2) 2 (coordPayoff 2) 0 1 =
    2 * (gaussianReal 0 1).real (Set.Ioi 0) * (1 - (gaussianReal 0 1).real (Set.Ioi 0)) := by
  have hα : ∀ k < 2, (stdNormal 2).real {ω | 0 < coordPayoff 2 k ω -
      (0 : ℕ → (Fin 2 → ℝ) → ℝ) k ω} = (gaussianReal 0 1).real (Set.Ioi 0) := by
    intro k hk
    rw [measureReal_def, (hasLaw_coordPayoff hk).measure_eq (p := fun x => 0 < x)
      measurableSet_Ioi]
    rfl
  exact ((probInternalEquilibria_sign_biased (by norm_num) (iIndepFun_coordPayoff 2)
    (fun k hk => (hasLaw_coordPayoff hk).aemeasurable)
    (fun k hk => by rw [(hasLaw_coordPayoff hk).map_eq]; infer_instance) hα).2.1 rfl).2

end DomainsTest.Biology.Dynamics.RandomGameEquilibria
