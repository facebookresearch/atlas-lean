/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Transcriptomics.FragmentReassignment
public import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Data.EReal.BigOperators

/-!
# Fragment reassignment on the closed simplex

The M-step may set coordinates to zero. The extended logarithm assigns `⊥` to zero,
so a missing coordinate with positive weight incurs an infinite penalty, whereas one
with zero weight contributes zero.
-/

@[expose] public section

open Finset MathlibExt.Probability.FiniteDist ProbabilityTheory.FiniteMixtureEM
open Convexity.StdSimplex

namespace Domains.Biology.Transcriptomics.FragmentReassignment.ReassignmentData

variable {ι κ : Type*} [Fintype ι] [Fintype κ] (D : ReassignmentData ι κ)

/-- The expected parameter log likelihood with pseudo-counts for fragment reassignment,
using the extended logarithm on the closed simplex, with `0 * log 0 = 0`. -/
noncomputable def extendedMObjective (x : ι → κ → ℝ) (π θ : κ → ℝ) : EReal :=
  ∑ i, ∑ j, (x i j : EReal) * (ENNReal.log (ENNReal.ofReal (π j)) +
    ((D.y i : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (θ j))) +
  ∑ j, (D.a j : EReal) * ENNReal.log (ENNReal.ofReal (π j)) +
  ∑ j, (D.b j : EReal) * ENNReal.log (ENNReal.ofReal (θ j))

private theorem log_sum_le {w p : κ → ℝ} (hw : ∀ j, 0 ≤ w j) (hp : IsDist p) :
    ∑ j, (w j : EReal) * ENNReal.log (ENNReal.ofReal (p j)) ≤
      ∑ j, (w j : EReal) * ENNReal.log (ENNReal.ofReal (normalizeWeightsOrZero w j)) := by
  classical
  have eq (v : κ → ℝ) (hv : ∀ j, 0 ≤ v j) (s : Finset κ) :
      ∑ j ∈ s, (w j : EReal) * ENNReal.log (ENNReal.ofReal (v j)) =
        ENNReal.log (ENNReal.ofReal (∏ j ∈ s, v j ^ w j)) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [prod_insert hj, sum_insert hj, ih, ENNReal.ofReal_mul (Real.rpow_nonneg (hv j) _),
        ENNReal.log_mul_add, ← ENNReal.ofReal_rpow_of_nonneg (hv j) (hw j), ENNReal.log_rpow]
  rw [eq p hp.1, eq _ (normalizeWeightsOrZero_nonneg hw)]
  exact ENNReal.log_le_log (ENNReal.ofReal_le_ofReal
    (prod_rpow_le_prod_normalizeWeightsOrZero_rpow hw hp))

private theorem extendedMObjective_eq {x : ι → κ → ℝ} (hx : ∀ i j, 0 ≤ x i j) (π θ : κ → ℝ) :
    D.extendedMObjective x π θ =
      ∑ j, ((∑ i, x i j + D.a j : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (π j)) +
      ∑ j, ((∑ i, x i j * D.y i + D.b j : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (θ j)) := by
  have collect (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (a : ℝ) (ha : 0 ≤ a) (z : EReal) :
      ((∑ i, w i + a : ℝ) : EReal) * z = (∑ i, (w i : EReal) * z) + (a : EReal) * z := by
    rw [EReal.coe_add, EReal.right_distrib_of_nonneg
      (EReal.coe_nonneg.mpr (sum_nonneg fun i _ => hw i)) (EReal.coe_nonneg.mpr ha),
      EReal.coe_finsetSum, EReal.sum_mul_of_nonneg fun i _ => EReal.coe_nonneg.mpr (hw i)]
  simp only [extendedMObjective, collect _ (fun i => hx i _) _ (D.a_nonneg _),
    collect _ (fun i => mul_nonneg (hx i _) (Nat.cast_nonneg _)) _ (D.b_nonneg _),
    EReal.left_distrib_of_nonneg_of_ne_top (EReal.coe_nonneg.mpr (hx _ _)) (EReal.coe_ne_top _),
    EReal.coe_mul, mul_assoc, sum_add_distrib]
  rw [sum_comm, sum_comm (f := fun i j => (x i j : EReal) *
    (((D.y i : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal (θ j))))]
  ac_rfl

/-- Given nonnegative membership weights with row sums one, the M-step objective at any
pair of probability vectors, including boundary points, is at most its value at the two
updates. This comparison does not require positive update denominators. Derived here. -/
theorem extendedMObjective_le {x : ι → κ → ℝ} (hx : ∀ i j, 0 ≤ x i j)
    (hrow : ∀ i, ∑ j, x i j = 1) {π θ : κ → ℝ} (hπ : IsDist π) (hθ : IsDist θ) :
    D.extendedMObjective x π θ ≤ D.extendedMObjective x (D.piStep x) (D.thetaStep x) := by
  have ha : ∑ j, (∑ i, x i j + D.a j) = ∑ i, ∑ k, x i k + ∑ k, D.a k := by
    rw [sum_add_distrib, sum_comm]
  have hb : ∑ j, (∑ i, x i j * D.y i + D.b j) = ∑ i, (D.y i : ℝ) + ∑ k, D.b k := by
    rw [sum_add_distrib, sum_comm]
    simp only [← sum_mul, hrow, one_mul]
  have hπ' := log_sum_le (w := fun j => ∑ i, x i j + D.a j)
    (fun j => add_nonneg (sum_nonneg fun i _ => hx i j) (D.a_nonneg j)) hπ
  have hθ' := log_sum_le (w := fun j => ∑ i, x i j * D.y i + D.b j)
    (fun j => add_nonneg (sum_nonneg fun i _ => mul_nonneg (hx i j) (Nat.cast_nonneg _))
      (D.b_nonneg j)) hθ
  simp only [normalizeWeightsOrZero_eq_div, ha] at hπ'
  simp only [normalizeWeightsOrZero_eq_div, hb] at hθ'
  rw [D.extendedMObjective_eq hx, D.extendedMObjective_eq hx]
  exact add_le_add hπ' hθ'

/-- **Reassignment mixture model for multi-mapped fragments.** Start with strictly positive
probability vectors on the transcripts. Suppose the finite fragment set is nonempty, each
fragment has some positive mapping quality, and ambiguity plus reassignment pseudo-counts
has positive total mass. At every iteration the fragment likelihood factors and both update
denominators are positive. The posterior rows are distributions with unit mass on a singleton
alignment. Both updates are distributions, maximize the extended M-step objective on the
closed simplices, and do not decrease the penalized log likelihood.

An ambiguous fragment of constant quality on its hits has posterior proportional to `π j * θ j`
there and zero elsewhere. After the first update, its posterior on a hit is bounded below by
substituting the unique-fragment contribution (including the prior) for the proportion in the
numerator. The boundary comparison and quantitative bound are derived here.

Source: M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate
estimation of transposable element expression*, PLoS Computational Biology 15 (2019) e1006453,
Methods, Fragment reassignment mixture model and Parameter estimation and fragment reassignment
by EM (not read; unverified).

Source: [A. P. Dempster, N. M. Laird, D. B. Rubin, *Maximum Likelihood from Incomplete Data
via the EM Algorithm* (pp. 1–38)][dempster1977maximum] (not read; unverified). -/
theorem reassignment_em [Nonempty ι] [DecidableEq κ] {π θ : κ → ℝ}
    (hπ : IsDist π) (hθ : IsDist θ) (hπ0 : ∀ j, 0 < π j) (hθ0 : ∀ j, 0 < θ j)
    (hq : ∀ i, ∃ j, 0 < D.q i j) (hY : 0 < ∑ i, (D.y i : ℝ) + ∑ k, D.b k) (n : ℕ) :
    let p := D.emStep^[n] (π, θ)
    let x := D.eStep p.1 p.2
    let u := D.emStep p
    (∀ i, 0 < D.fragmentLik p.1 p.2 i) ∧
    0 < ∑ i, ∑ k, x i k + ∑ k, D.a k ∧
    (∀ i, IsDist (x i)) ∧ (∀ i j, D.aligned i = {j} → x i j = 1) ∧
    IsDist u.1 ∧ IsDist u.2 ∧
    (∀ v w, IsDist v → IsDist w →
      D.extendedMObjective x v w ≤ D.extendedMObjective x u.1 u.2) ∧
    D.penalizedLogLik p.1 p.2 ≤ D.penalizedLogLik u.1 u.2 ∧
    ∀ i, 1 < #(D.aligned i) → ∀ c, (∀ j ∈ D.aligned i, D.q i j = c) →
      let z := ∑ k ∈ D.aligned i, p.1 k * p.2 k
      0 < z ∧ (∀ j, x i j = (if j ∈ D.aligned i then p.1 j * p.2 j else 0) / z) ∧
      (0 < n → ∀ j ∈ D.aligned i,
        ((D.uniqueCount j : ℝ) + D.a j) / ((Fintype.card ι : ℝ) + ∑ k, D.a k) * p.2 j / z ≤
          x i j) := by
  intro p x u
  have hN : 0 < (Fintype.card ι : ℝ) + ∑ k, D.a k :=
    add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr Fintype.card_pos)
      (sum_nonneg fun k _ => D.a_nonneg k)
  have iter := D.emStep_iterate_isDist hπ hθ hπ0 hθ0 hq hN hY
  obtain ⟨hp, ht, hf⟩ := iter n
  have hx : ∀ i j, 0 ≤ x i j := D.eStep_nonneg hp.1 ht.1
  have hr : ∀ i, ∑ j, x i j = 1 := fun i => D.sum_eStep (hf i).ne'
  have hu := D.isDist_emStep hp.1 ht.1 (fun i => (hf i).ne') hN hY
  refine ⟨hf, ?_, fun i => ⟨hx i, hr i⟩,
    fun i _ h => D.eStep_eq_one_of_aligned_eq_singleton h (hf i).ne', hu.1, hu.2,
    fun _ _ hv hw => D.extendedMObjective_le hx hr hv hw, ?_, ?_⟩
  · simpa only [hr, sum_const, card_univ, nsmul_eq_mul, mul_one] using hN
  · have h := D.monotone_penalizedLogLik_iterate hπ hθ hπ0 hθ0 hq hN hY (Nat.le_succ n)
    simpa only [Function.iterate_succ_apply'] using h
  intro i hy c hc z
  obtain ⟨k, hk⟩ := hq i
  have hmem : k ∈ D.aligned i := by
    by_contra h
    exact hk.ne' (D.q_eq_zero_of_notMem i k h)
  have post : ∀ j, x i j = (if j ∈ D.aligned i then p.1 j * p.2 j else 0) / z :=
    D.eStep_eq_of_q_eq hy (hc k hmem ▸ hk : 0 < c) hc p.1 p.2
  have hz : 0 < z := by
    refine lt_of_le_of_ne (sum_nonneg fun j _ => mul_nonneg (hp.1 j) (ht.1 j)) ?_
    intro h
    have := hr i
    simp only [post, ← h, div_zero, sum_const_zero, zero_ne_one] at this
  refine ⟨hz, post, fun hn j hj => ?_⟩
  rw [post, ite_eq_left hj]
  apply div_le_div_of_nonneg_right _ hz.le
  apply mul_le_mul_of_nonneg_right _ (ht.1 j)
  obtain ⟨hv, hw, hl⟩ := iter (n - 1)
  have h := D.uniqueCount_add_div_le_emStep_fst hv.1 hw.1 (fun i => (hl i).ne') j
  rw [Prod.mk.eta, ← Function.iterate_succ_apply' D.emStep,
    show (n - 1).succ = n from Nat.sub_add_cancel hn] at h
  exact h

end Domains.Biology.Transcriptomics.FragmentReassignment.ReassignmentData
