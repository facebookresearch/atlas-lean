/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.StatisticalGenetics.AssociationTests.ReplicabilityLocalFdr

/-! # Tests for the at-least-$k$-of-$m$ replicability local fdr

A witness two-groups model: half the cases are null with z-values uniform on $[0, 1]$, and
non-null z-values are uniform on $[0, 1/2]$. At $z = 1/4$ its local fdr is $1/3$. For two
independent such studies, both at $z = 1/4$, a gene is non-null in both with posterior probability
$(2/3)^2$, so $\mathrm{fdr}_2 = 5/9$, and it is null in both with posterior probability $1/9$, which
is $\mathrm{fdr}_1$. With $k = 0$ no configuration counts, and with $k > m$ every configuration
counts. The cluster formula is applied with every study its own cluster.
-/

@[expose] public section

namespace DomainsTest.Biology.StatisticalGenetics.ReplicabilityLocalFdr

open Finset MeasureTheory ProbabilityTheory
open MathlibExt.Probability.Statistics.TwoGroupsTesting
open Domains.Biology.StatisticalGenetics.ReplicabilityLocalFdr

/-- The witness model: null proportion $1/2$, null density $1$ on $[0, 1]$ and non-null density
$2$ on $[0, 1/2]$. -/
noncomputable def W : TwoGroupsModel where
  π₀ := 1 / 2
  f₀ := Set.indicator (Set.Icc 0 1) fun _ => 1
  f₁ := Set.indicator (Set.Icc 0 (1 / 2)) fun _ => 2
  π₀_nonneg := by norm_num
  π₀_le_one := by norm_num
  f₀_nonneg z := Set.indicator_nonneg (fun _ _ => zero_le_one) z
  f₁_nonneg z := Set.indicator_nonneg (fun _ _ => zero_le_two) z
  measurable_f₀ := measurable_const.indicator measurableSet_Icc
  measurable_f₁ := measurable_const.indicator measurableSet_Icc
  integrable_f₀ := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const (by simp) (by simp))
  integrable_f₁ := (integrable_indicator_iff measurableSet_Icc).2
    (integrableOn_const (by simp) (by simp))
  integral_f₀ := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const]
    simp
  integral_f₁ := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const]
    norm_num

/-- The witness mixture density at $1/4$ is $3/2$. -/
theorem W_mixtureDensity : W.mixtureDensity (1 / 4) = 3 / 2 := by
  norm_num [TwoGroupsModel.mixtureDensity, W, Set.indicator_apply]

/-- The witness local fdr at $1/4$ is $1/3$. -/
theorem W_localFdr : W.localFdr (1 / 4) = 1 / 3 := by
  norm_num [TwoGroupsModel.localFdr, TwoGroupsModel.mixtureDensity, W, Set.indicator_apply]

/-- Two independent witness studies at $z = 1/4$: replication in both has local fdr $5/9$. -/
example : replicabilityLocalFdr (fun _ : Fin 2 => W)
    (fun h => ∏ j, if j ∈ h then 1 - W.π₀ else W.π₀) 2 (fun _ => 1 / 4) = 5 / 9 := by
  rw [(replicabilityLocalFdr_of_indep _ (fun _ => rfl) 2 _
    (fun _ => by rw [W_mixtureDensity]; norm_num)).2]
  simp only [poissonBinomialPMF_const, W_localFdr]
  norm_num [sum_range_succ]

/-- The same studies: replication in at least one has local fdr $1/9$, the posterior
probability of being null in both. -/
example : replicabilityLocalFdr (fun _ : Fin 2 => W)
    (fun h => ∏ j, if j ∈ h then 1 - W.π₀ else W.π₀) 1 (fun _ => 1 / 4) = 1 / 9 := by
  rw [(replicabilityLocalFdr_of_indep _ (fun _ => rfl) 1 _
    (fun _ => by rw [W_mixtureDensity]; norm_num)).2]
  simp only [poissonBinomialPMF_const, W_localFdr]
  norm_num

/-- With $k = 0$ no configuration has fewer than $k$ non-null studies. -/
example {m : ℕ} (D : Fin m → TwoGroupsModel) (π : Finset (Fin m) → ℝ) (z : Fin m → ℝ) :
    replicabilityLocalFdr D π 0 z = 0 := by
  simp [replicabilityLocalFdr]

/-- With $k > m$ every configuration has fewer than $k$ non-null studies, so the replicability
local fdr is $1$ whenever the marginal likelihood is nonzero. -/
example {m : ℕ} (D : Fin m → TwoGroupsModel) (π : Finset (Fin m) → ℝ) (z : Fin m → ℝ)
    (h0 : ∑ h : Finset (Fin m),
      (∏ j, if j ∈ h then (D j).f₁ (z j) else (D j).f₀ (z j)) * π h ≠ 0) :
    replicabilityLocalFdr D π (m + 1) z = 1 := by
  unfold replicabilityLocalFdr
  rw [filter_true_of_mem fun h _ => Nat.lt_succ_of_le (by simpa using card_le_univ h)]
  exact div_self h0

/-- The cluster formula with every study its own cluster. -/
example {m : ℕ} (D : Fin m → TwoGroupsModel) (P : Fin m → Finset (Fin m) → ℝ)
    (π : Finset (Fin m) → ℝ) (hπ : ∀ h, π h = ∏ l, P l (h.filter (fun j => j = l)))
    (k : ℕ) (z : Fin m → ℝ) :
    replicabilityLocalFdr D π k z =
      ∑ s ∈ range k, ∑ t ∈ Finset.Nat.antidiagonalTuple m s, ∏ l,
        (∑ g ∈ (univ.filter (fun j => j = l)).powersetCard (t l),
            (∏ j ∈ univ.filter (fun j => j = l),
              if j ∈ g then (D j).f₁ (z j) else (D j).f₀ (z j)) * P l g) /
          ∑ g ∈ (univ.filter (fun j => j = l)).powerset,
            (∏ j ∈ univ.filter (fun j => j = l),
              if j ∈ g then (D j).f₁ (z j) else (D j).f₀ (z j)) * P l g :=
  replicabilityLocalFdr_of_clusters id D P hπ k z

end DomainsTest.Biology.StatisticalGenetics.ReplicabilityLocalFdr
