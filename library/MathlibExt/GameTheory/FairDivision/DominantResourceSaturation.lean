/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.DominantResourceFairness

/-!
# Saturation in dominant resource fairness

Surpluses never increase. If every resource a user needs still has positive surplus, that
user must have remained active throughout the preceding rounds.
-/

public section

namespace MathlibExt.GameTheory.FairDivision.Leontief

/-- **Each user needs a resource saturated by DRF.** Let `D` give nonnegative, nonzero task
vectors for finitely many users with decidable equality and finitely many resources of unit
supply. For each user `i`, unweighted dominant resource fairness with divisible tasks and
resources allocates the entire supply of some resource `r` for which `i` has positive
normalized demand. Other entries of the demand vector may vanish. The user `i` and its
nonzero demand ensure both index types are nonempty.

Source: [A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica,
*Dominant resource fairness: fair allocation of multiple resource types* (Appendices A.1 and
A.2, Lemma 8, p. 13)][ghodsi2011dominant], formalized here using the equal-weight rounds of
[D. C. Parkes, A. D. Procaccia and N. Shah, *Beyond dominant resource fairness: extensions,
limitations, and indivisibilities* (§§2.1–2.2, pp. 3:5–3:6; §3, Algorithm 1,
pp. 3:7–3:8)][parkes2015beyond]. -/
theorem drf_exists_saturated_resource {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ]
    (D : TaskDemands ι ρ) (i : ι) :
    ∃ r, 0 < D.normalized i r ∧ ∑ j, (drf D).share j r = 1 := by
  have active (t : ℕ) (h : ∀ r, 0 < D.normalized i r → 0 < (DRF.state D t).surplus r) :
      i ∈ (DRF.state D t).active := by
    induction t with
    | zero => exact Finset.mem_univ _
    | succ t ih =>
      rw [DRF.state, DRF.step, Finset.mem_filter]
      refine ⟨ih ?_, h⟩
      intro r hr
      exact (h r hr).trans_le (sub_le_self _ (mul_nonneg
        (DRF.increment_nonneg D (DRF.surplus_nonneg D t)) (DRF.load_nonneg D _ r)))
  by_contra h
  have hi := active (Fintype.card ι) fun r hr => by
    refine lt_of_le_of_ne (DRF.surplus_nonneg D _ r) fun hz => h ⟨r, hr, ?_⟩
    change ∑ j, DRF.share D j r = 1
    rw [DRF.sum_share, ← hz, sub_zero]
  rw [DRF.active_card_eq_empty] at hi
  exact Finset.notMem_empty i hi

end MathlibExt.GameTheory.FairDivision.Leontief
