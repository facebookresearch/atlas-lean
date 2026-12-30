/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.DominantResourceFairness

/-! # Sharing incentive and bottleneck fairness of dominant resource fairness -/

@[expose] public section

set_option autoImplicit false

open Finset

namespace MathlibExt.GameTheory.FairDivision.Leontief

variable {ι ρ : Type*} [Fintype ι] [DecidableEq ι] [Fintype ρ] [Nonempty ι]

open DRF in
private theorem equalShare_le_of_dominant (D : TaskDemands ι ρ) (i : ι) {r : ρ}
    (hr : D.normalized i r = 1) : 1 / (Fintype.card ι : ℝ) ≤ (drf D).share i r := by
  have hi : i ∈ (state D 0).active := mem_univ _
  obtain ⟨_, k, hk, _⟩ := (drf_rounds D).1 0 ⟨i, hi⟩
  have hne : (demanded D (state D 0)).Nonempty := ⟨k, (mem_demanded D).2 hk⟩
  calc
    1 / (Fintype.card ι : ℝ) ≤ increment D (state D 0) := by
      rw [increment, dite_eq_left hne]
      refine le_inf' hne _ fun s hs => ?_
      have hload : load D (state D 0) s ≤ (Fintype.card ι : ℝ) := by
        calc
          _ ≤ ∑ _i ∈ (state D 0).active, (1 : ℝ) :=
            sum_le_sum fun j _ => ((D.normalized_spec j).1 s).2
          _ = _ := by simp [state]
      exact one_div_le_one_div_of_le ((mem_demanded D).1 hs) hload
    _ = roundShare D 0 i r := by rw [roundShare, ite_eq_left hi, hr, mul_one]
    _ ≤ (drf D).share i r :=
      single_le_sum (f := fun t => roundShare D t i r)
        (fun t _ => roundShare_nonneg D t i r) (mem_range.mpr Fintype.card_pos)

variable [Nonempty ρ]

/-- **Sharing incentive and bottleneck fairness of DRF.** For $n$ users and a finite
resource set, both nonempty, let $A$ be the unweighted progressive filling allocation
of divisible unit resources for Leontief task demands. Each user has a nonzero
nonnegative demand vector, normalized by its maximum. Every user's largest share is
at least $1/n$, and their utility is at least that of receiving $1/n$ of every resource.
For any resource on which every normalized demand equals one, each user receives
exactly $1/n$ of that resource.

Source: [A. Ghodsi, M. Zaharia, B. Hindman, A. Konwinski, S. Shenker and I. Stoica,
*Dominant Resource Fairness: Fair Allocation of Multiple Resource Types* (Section 3,
p. 3, and Appendices A.1 and A.2, Theorem 10, pp. 13–14)][ghodsi2011dominant]
(not read; unverified)

Source: [D. C. Parkes, A. D. Procaccia and N. Shah, *Beyond Dominant Resource Fairness:
Extensions, Limitations, and Indivisibilities* (Sections 2.1–2.3, pp. 3:5–3:6, and Section 3,
equal weights, Algorithm 1 and Theorem 3.1, pp. 3:7–3:8)][parkes2015beyond]
(not read; unverified)
-/
theorem drf_sharing_incentive (D : TaskDemands ι ρ) :
    (∀ i, 1 / (Fintype.card ι : ℝ) ≤ univ.sup' univ_nonempty ((drf D).share i) ∧
      D.utility i (fun _ => 1 / (Fintype.card ι : ℝ)) ≤ D.utility i ((drf D).share i)) ∧
    ∀ k, (∀ i, D.normalized i k = 1) → ∀ i,
      (drf D).share i k = 1 / (Fintype.card ι : ℝ) := by
  constructor
  · intro i
    obtain ⟨r, hr⟩ := (D.normalized_spec i).2.2
    have hd := ((D.normalized_spec i).2.1 r).2 hr
    have lower := equalShare_le_of_dominant D i hd
    refine ⟨lower.trans (le_sup' _ (mem_univ r)), ?_⟩
    have bound := ((D.utility_spec i).1 (fun _ => 1 / (Fintype.card ι : ℝ))
      (fun _ => div_nonneg zero_le_one (Nat.cast_nonneg _))).1.2 r
    rw [hd, mul_one] at bound
    have prop : (drf D).share i = fun s => DRF.dominantShare D i * D.normalized i s :=
      funext (DRF.share_eq D i)
    simp only [prop, hd, mul_one] at lower
    rw [prop, (D.utility_spec i).2 _ (DRF.dominantShare_nonneg D i)]
    exact bound.trans lower
  · intro k hk i
    have lower : ∀ j ∈ univ, 1 / (Fintype.card ι : ℝ) ≤ (drf D).share j k :=
      fun j _ => equalShare_le_of_dominant D j (hk j)
    have total : (∑ _j : ι, 1 / (Fintype.card ι : ℝ)) = ∑ j, (drf D).share j k := by
      refine le_antisymm (sum_le_sum lower) (((drf D).sum_share_le_one k).trans ?_)
      simp [Fintype.card_ne_zero]
    exact ((sum_eq_sum_iff_of_le lower).mp total i (mem_univ i)).symm

end MathlibExt.GameTheory.FairDivision.Leontief
