/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.EmpiricalDeviations
public import MathlibExt.GameTheory.EmpiricalJointLaw

/-!
# Mixed histories and conditional gains

In each round `t < T` of a finite game in cost form, let the players use independent mixed
strategies `σ t i`, so that the round's law on profiles is the product
`CorrelatedEquilibrium.productDist (σ t)` and player `i`'s expected loss vector is
`mixedLoss cost σ i t a = CorrelatedEquilibrium.pureCost cost (σ t) i a`. The time average of
these product laws is `𝔼 t, productDist (σ t)` (`Finset.expect`); it is a mixture of products and
need not be a product itself (`EmpiricalJointLaw`).

Blum and Mansour's Theorem 4.12 says that if every player's swap regret against its expected
losses is at most `T ε`, this average is an `ε`-correlated equilibrium in the all-map model of
their Definition 4.11, `CorrelatedEquilibrium.IsSwitchingCorrelatedEq`. Here it is an
equivalence (`isSwitchingCorrelatedEq_expect_productDist_iff_swapRegret`). For the one-switch
model `CorrelatedEquilibrium.IsCorrelatedEq`, swap regret gives the same error and the converse
needs the factor `|Sᵢ|`; internal regret gives it exactly, and external regret gives coarse
correlated equilibria exactly. Realized histories are the special case of point masses, both
for the averaged law (`expect_productDist_diracPlay`) and for the losses (`mixedLoss_diracPlay`).

The one-switch inequality bounds the unconditional gain of a switch; dividing by the probability
`EmpiricalJointLaw.marginal ψ i j` of the recommendation gives the conditional gain `condGain`,
which is used only on recommendations of positive probability: `isCorrelatedEq_zero_iff_condGain`
never divides on a null event.

## Main results

* `sum_sum_mul_sub_mixedLoss_eq`, `sum_mul_sub_mixedLoss_eq`,
  `expectedLoss_sub_cumulativeLoss_mixed`:
  total expected all-map, pair and fixed-comparator gains are `T` times the gains under the
  averaged law.
* `isSwitchingCorrelatedEq_expect_productDist_iff_swapRegret`: Blum and Mansour, Theorem 4.12,
  as an equivalence; `swapRegret_mixed_le_iff` is its per-player identity.
* `isCorrelatedEq_expect_productDist_of_swapRegret_le`,
  `swapRegret_mixed_le_of_isCorrelatedEq_expect_productDist`: the one-switch model.
* `isCorrelatedEq_expect_productDist_iff_internalRegret`,
  `isCoarseCorrelatedEq_expect_productDist_iff_externalRegret`.
* `expect_productDist_diracPlay`, `mixedLoss_diracPlay`: realized play is mixed play of point
  masses, for the averaged law and for the losses.
* `condGain`, `sum_mul_switchGain_eq_mul_condGain`,
  `sum_mul_switchGain_eq_zero_of_marginal_eq_zero`, `isCorrelatedEq_zero_iff_condGain`.

## References

* A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", Chapter 4 of
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, Definition 4.11 and Theorem 4.12.
* S. Hart and A. Mas-Colell, "A simple adaptive procedure leading to correlated equilibrium",
  Econometrica 68(5) (2000), 1127–1150, §2.
-/

@[expose] public section

namespace MathlibExt.GameTheory.EmpiricalDeviations

open Finset
open MathlibExt.GameTheory.NoRegretDynamics (IsDistribution IsCoarseCorrelatedEq empirical)
open MathlibExt.GameTheory.CorrelatedEquilibrium (IsCorrelatedEq IsSwitchingCorrelatedEq switchGain
  productDist
  pureCost sum_productDist_mul sum_productDist_mul_switchGain isDistribution_productDist)
open MathlibExt.GameTheory.EmpiricalJointLaw (marginal sum_expect_mul empirical_eq_expect_single
  productDist_single isDistribution_expect)
open scoped BigOperators
open MathlibExt.GameTheory.Regret (expectedLoss cumulativeLoss externalRegret swapRegret
  internalRegret internalRegret_eq_sup' modificationRegret le_modificationRegret
  modificationRegret_id_eq_swapRegret)

variable {ι : Type*} [DecidableEq ι] {S : ι → Type*} [∀ i, DecidableEq (S i)]

/-! ### Mixed histories: time averages of product distributions -/

section Mixed

variable [Fintype ι] [∀ i, Fintype (S i)]
variable (cost : ι → (∀ i, S i) → ℝ) {T : ℕ}

/-- Player `i`'s expected loss vector in round `t`: the expected cost
`CorrelatedEquilibrium.pureCost cost (σ t) i a` of each pure strategy `a` against the others'
mixed strategies `σ t`. -/
noncomputable def mixedLoss (σ : Fin T → ∀ i, S i → ℝ) (i : ι) : Fin T → S i → ℝ :=
  fun t a => pureCost cost (σ t) i a

omit [∀ i, DecidableEq (S i)] in
/-- For `T ≥ 1` laws `μ t` on profiles and any function `g`, `T` times the expectation of `g`
under the average `𝔼 t, μ t` is `∑ t, ∑ s, μ t s * g s`. -/
theorem natCast_mul_sum_expect_mul [NeZero T] (μ : Fin T → (∀ i, S i) → ℝ)
    (g : (∀ i, S i) → ℝ) :
    (T : ℝ) * ∑ s, (𝔼 t, μ t) s * g s = ∑ t, ∑ s, μ t s * g s := by
  have hT : (T : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne T
  rw [sum_expect_mul, Finset.expect_eq_sum_div_card, card_univ, Fintype.card_fin,
    mul_div_cancel₀ _ hT]

omit [∀ i, DecidableEq (S i)] in
/-- If every `σ t i` is a probability distribution and `T ≥ 1`, the average
`𝔼 t, productDist (σ t)` of the product laws is a distribution on profiles. -/
theorem isDistribution_expect_productDist [NeZero T] {σ : Fin T → ∀ i, S i → ℝ}
    (hσ0 : ∀ t i a, 0 ≤ σ t i a) (hσ1 : ∀ t i, ∑ a, σ t i a = 1) :
    IsDistribution (𝔼 t, productDist (σ t)) :=
  isDistribution_expect fun t => isDistribution_productDist (hσ0 t) (hσ1 t)

/-- Under a product law, the expected all-map gain of `δ` is
`∑ a, σ i a * (pureCost cost σ i a - pureCost cost σ i (δ a))`. -/
theorem sum_productDist_mul_mapGain (σ : ∀ i, S i → ℝ) (i : ι) (δ : S i → S i) :
    ∑ s, productDist σ s * mapGain cost i δ s =
      ∑ a, σ i a * (pureCost cost σ i a - pureCost cost σ i (δ a)) := by
  rw [sum_mul_mapGain]
  exact sum_congr rfl fun j _ => sum_productDist_mul_switchGain cost σ i j (δ j)

/-- **Total expected gain of a remapping.** For mixed strategies over `T ≥ 1` rounds, the total
expected gain of the remapping `δ` of player `i`'s strategies against its expected losses is
`T` times the expected all-map gain of `δ` under the average of the product laws. -/
theorem sum_sum_mul_sub_mixedLoss_eq [NeZero T] (σ : Fin T → ∀ i, S i → ℝ) (i : ι) (δ : S i → S i) :
    ∑ t, ∑ a, σ t i a * (mixedLoss cost σ i t a - mixedLoss cost σ i t (δ a)) =
      T * ∑ s, (𝔼 t, productDist (σ t)) s * mapGain cost i δ s := by
  rw [natCast_mul_sum_expect_mul]
  exact sum_congr rfl fun t _ => (sum_productDist_mul_mapGain cost (σ t) i δ).symm

/-- **Total expected gain of a switch.** For mixed strategies over `T ≥ 1` rounds, the total
expected gain of moving player `i`'s weight from `j` to `k` is `T` times the expected pair gain
for `j → k` under the average of the product laws. -/
theorem sum_mul_sub_mixedLoss_eq [NeZero T] (σ : Fin T → ∀ i, S i → ℝ) (i : ι) (j k : S i) :
    ∑ t, σ t i j * (mixedLoss cost σ i t j - mixedLoss cost σ i t k) =
      T * ∑ s, (𝔼 t, productDist (σ t)) s * switchGain cost i j k s := by
  rw [natCast_mul_sum_expect_mul]
  exact sum_congr rfl fun t _ => (sum_productDist_mul_switchGain cost (σ t) i j k).symm

/-- Under a product distribution whose `i`-th factor sums to one, the expected cost after
deviating to `k` is the pure cost of `k`. -/
theorem sum_productDist_mul_update (σ : ∀ i, S i → ℝ) (i : ι) (hσ1 : ∑ a, σ i a = 1) (k : S i) :
    ∑ s, productDist σ s * cost i (Function.update s i k) = pureCost cost σ i k := by
  have h1 := sum_productDist_mul cost σ i
  have h2 : ∑ s, productDist σ s * (cost i s - cost i (Function.update s i k)) =
      ∑ j, ∑ s, productDist σ s * switchGain cost i j k s := by
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← mul_sum]
    congr 1
    simp [switchGain]
  rw [sum_congr rfl fun j _ => sum_productDist_mul_switchGain cost σ i j k] at h2
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hσ1, one_mul] at h2
  linarith

/-- **Mixed fixed-comparator identity.** If player `i`'s mixed strategies each sum to one, its
expected loss minus the cumulative expected loss of always playing `k` is `T` times the drop in
its expected cost under the averaged law when it deviates to `k`. -/
theorem expectedLoss_sub_cumulativeLoss_mixed [NeZero T] {σ : Fin T → ∀ i, S i → ℝ} (i : ι)
    (hσ1 : ∀ t, ∑ a, σ t i a = 1) (k : S i) :
    expectedLoss (fun t => σ t i) (mixedLoss cost σ i) - cumulativeLoss (mixedLoss cost σ i) k =
      T * (∑ s, (𝔼 t, productDist (σ t)) s * cost i s -
        ∑ s, (𝔼 t, productDist (σ t)) s * cost i (Function.update s i k)) := by
  have e1 : expectedLoss (fun t => σ t i) (mixedLoss cost σ i) =
      ∑ t, ∑ s, productDist (σ t) s * cost i s :=
    sum_congr rfl fun t _ => (sum_productDist_mul cost (σ t) i).symm
  have e2 : cumulativeLoss (mixedLoss cost σ i) k =
      ∑ t, ∑ s, productDist (σ t) s * cost i (Function.update s i k) :=
    sum_congr rfl fun t _ => (sum_productDist_mul_update cost (σ t) i (hσ1 t) k).symm
  have h2 := natCast_mul_sum_expect_mul (fun t => productDist (σ t))
    (fun s => cost i (Function.update s i k))
  beta_reduce at h2
  rw [e1, e2, mul_sub, natCast_mul_sum_expect_mul (fun t => productDist (σ t)) (cost i), h2]

/-- External regret is at most `r` iff every fixed comparator's regret is at most `r`. This
restates a lemma of `CSLibExt`, which this library cannot import, so it stays private. -/
private theorem externalRegret_le_iff {K : Type*} [Fintype K] [Nonempty K] {T : ℕ}
    (play loss : Fin T → K → ℝ) (r : ℝ) :
    externalRegret play loss ≤ r ↔ ∀ k, expectedLoss play loss - cumulativeLoss loss k ≤ r := by
  rw [externalRegret, sub_le_comm, Finset.le_inf'_iff]
  simp only [Finset.mem_univ, true_implies]
  exact forall_congr' fun k => sub_le_comm

variable [∀ i, Nonempty (S i)] [NeZero T] {cost}

/-- **Mixed external regret and CCE.** If every `σ t i` is a probability distribution and
`T ≥ 1`, the average of the product laws is an `ε`-CCE iff, for every player `i`, the external
regret of `i`'s mixed strategies against its expected losses is at most `T ε`. -/
theorem isCoarseCorrelatedEq_expect_productDist_iff_externalRegret {σ : Fin T → ∀ i, S i → ℝ}
    (hσ0 : ∀ t i a, 0 ≤ σ t i a) (hσ1 : ∀ t i, ∑ a, σ t i a = 1) (ε : ℝ) :
    IsCoarseCorrelatedEq cost (𝔼 t, productDist (σ t)) ε ↔
      ∀ i, externalRegret (fun t => σ t i) (mixedLoss cost σ i) ≤ T * ε := by
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  constructor
  · rintro ⟨-, h⟩ i
    rw [externalRegret_le_iff]
    intro k
    rw [expectedLoss_sub_cumulativeLoss_mixed cost i fun t => hσ1 t i]
    have := h i k
    exact mul_le_mul_of_nonneg_left (by linarith) hT.le
  · intro h
    refine ⟨isDistribution_expect_productDist hσ0 hσ1, fun i k => ?_⟩
    have := (externalRegret_le_iff _ _ _).1 (h i) k
    rw [expectedLoss_sub_cumulativeLoss_mixed cost i fun t => hσ1 t i] at this
    linarith [le_of_mul_le_mul_left this hT]

/-- **Mixed internal regret and CE.** If every `σ t i` is a probability distribution and
`T ≥ 1`, the average of the product laws is an `ε`-correlated equilibrium in the one-switch model
iff, for every player `i`, the internal regret of `i`'s mixed strategies against its expected
losses is at most `T ε`. -/
theorem isCorrelatedEq_expect_productDist_iff_internalRegret {σ : Fin T → ∀ i, S i → ℝ}
    (hσ0 : ∀ t i a, 0 ≤ σ t i a) (hσ1 : ∀ t i, ∑ a, σ t i a = 1) (ε : ℝ) :
    IsCorrelatedEq cost (𝔼 t, productDist (σ t)) ε ↔
      ∀ i, internalRegret (fun t => σ t i) (mixedLoss cost σ i) ≤ T * ε := by
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  have hpair : ∀ i (j k : S i),
      (∑ t, σ t i j * (mixedLoss cost σ i t j - mixedLoss cost σ i t k) ≤ T * ε ↔
        ∑ s, (𝔼 t, productDist (σ t)) s * switchGain cost i j k s ≤ ε) :=
      fun i j k => by
    rw [sum_mul_sub_mixedLoss_eq]
    exact ⟨fun h => le_of_mul_le_mul_left h hT, fun h => mul_le_mul_of_nonneg_left h hT.le⟩
  constructor
  · rintro ⟨-, h⟩ i
    rw [internalRegret_eq_sup', sup'_le_iff]
    rintro ⟨j, k⟩ -
    exact (hpair i j k).2 (h i j k)
  · intro h
    refine ⟨isDistribution_expect_productDist hσ0 hσ1, fun i j k => (hpair i j k).1 ?_⟩
    have hi := h i
    rw [internalRegret_eq_sup', sup'_le_iff] at hi
    exact hi (j, k) (mem_univ _)

/-- **Mixed swap regret and all-map gains.** For `T ≥ 1`, player `i`'s swap regret against its
expected losses is at most `T ε` iff every remapping `δ` of its strategies has expected all-map
gain at most `ε` under the average of the product laws. -/
theorem swapRegret_mixed_le_iff (σ : Fin T → ∀ i, S i → ℝ) (i : ι) (ε : ℝ) :
    swapRegret (fun t => σ t i) (mixedLoss cost σ i) ≤ T * ε ↔
      ∀ δ : S i → S i,
        ∑ s, (𝔼 t, productDist (σ t)) s * mapGain cost i δ s ≤ ε := by
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  rw [← modificationRegret_id_eq_swapRegret, modificationRegret, sup'_le_iff]
  simp only [mem_univ, true_implies]
  refine forall_congr' fun δ => ⟨fun h => ?_, fun h => ?_⟩
  · have h' : (T : ℝ) * ∑ s, (𝔼 t, productDist (σ t)) s * mapGain cost i δ s ≤
        T * ε := by
      rw [← sum_sum_mul_sub_mixedLoss_eq]
      exact h
    exact le_of_mul_le_mul_left h' hT
  · calc _ = (T : ℝ) * ∑ s, (𝔼 t, productDist (σ t)) s * mapGain cost i δ s :=
          sum_sum_mul_sub_mixedLoss_eq cost σ i δ
      _ ≤ T * ε := mul_le_mul_of_nonneg_left h hT.le

/-- **Blum and Mansour, Theorem 4.12, exact form.** If in each round the players use independent
mixed strategies, the time average of the product laws is an all-map approximate correlated
equilibrium (`CorrelatedEquilibrium.IsSwitchingCorrelatedEq`, Definition 4.11) with errors `ε i`
iff each player's swap regret against its expected losses is at most `T ε i`. Theorem 4.12 is the
direction from swap regret to the all-map model (`Iff.mpr`). -/
theorem isSwitchingCorrelatedEq_expect_productDist_iff_swapRegret {σ : Fin T → ∀ i, S i → ℝ}
    (hσ0 : ∀ t i a, 0 ≤ σ t i a) (hσ1 : ∀ t i, ∑ a, σ t i a = 1) (ε : ι → ℝ) :
    IsSwitchingCorrelatedEq cost (𝔼 t, productDist (σ t)) ε ↔
      ∀ i, swapRegret (fun t => σ t i) (mixedLoss cost σ i) ≤ T * ε i := by
  simp only [isSwitchingCorrelatedEq_iff_sum_mul_mapGain_le, swapRegret_mixed_le_iff,
    isDistribution_expect_productDist hσ0 hσ1, true_and]

/-- **Mixed swap regret to the one-switch model.** If every `σ t i` is a probability
distribution, `T ≥ 1`, and every player's swap regret against its expected losses is at most
`T ε`, the average of the product laws is an `ε`-correlated equilibrium in the one-switch
model. -/
theorem isCorrelatedEq_expect_productDist_of_swapRegret_le {σ : Fin T → ∀ i, S i → ℝ}
    (hσ0 : ∀ t i a, 0 ≤ σ t i a) (hσ1 : ∀ t i, ∑ a, σ t i a = 1) {ε : ℝ}
    (h : ∀ i, swapRegret (fun t => σ t i) (mixedLoss cost σ i) ≤ T * ε) :
    IsCorrelatedEq cost (𝔼 t, productDist (σ t)) ε :=
  isCorrelatedEq_of_isSwitchingCorrelatedEq
    ((isSwitchingCorrelatedEq_expect_productDist_iff_swapRegret hσ0 hσ1 _).2 h)

/-- **Mixed one-switch model to swap regret.** For `T ≥ 1`, if the average of the product laws
is an `ε`-correlated equilibrium in the one-switch model, player `i`'s swap regret against its
expected losses is at most `T |Sᵢ| ε`. -/
theorem swapRegret_mixed_le_of_isCorrelatedEq_expect_productDist {σ : Fin T → ∀ i, S i → ℝ}
    {ε : ℝ} (h : IsCorrelatedEq cost (𝔼 t, productDist (σ t)) ε) (i : ι) :
    swapRegret (fun t => σ t i) (mixedLoss cost σ i) ≤ T * (Fintype.card (S i) * ε) := by
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  rw [← modificationRegret_id_eq_swapRegret, modificationRegret, sup'_le_iff]
  intro δ _
  calc _ = (T : ℝ) * ∑ s, (𝔼 t, productDist (σ t)) s * mapGain cost i δ s :=
        sum_sum_mul_sub_mixedLoss_eq cost σ i δ
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_mul_mapGain_le_of_isCorrelatedEq h i δ) hT.le

omit [DecidableEq ι] [∀ i, Fintype (S i)] [∀ i, Nonempty (S i)] in
/-- **Point-mass law of a realized history.** For `T ≥ 1`, the average of the product laws of
the point masses at the realized actions is the empirical distribution of the history. -/
theorem expect_productDist_diracPlay (play : Fin T → ∀ i, S i) :
    (𝔼 t, productDist fun i => diracPlay play i t) = empirical play := by
  rw [empirical_eq_expect_single]
  refine Finset.expect_congr rfl fun t _ => ?_
  rw [← productDist_single]
  congr 1
  funext i a
  simp only [diracPlay, Pi.single_apply, @eq_comm _ (play t i)]

omit [∀ i, Nonempty (S i)] [NeZero T] in
/-- **Point-mass losses of a realized history.** Against the point masses at the realized
actions, player `i`'s expected loss vector `mixedLoss` is its counterfactual loss vector
`inducedLoss`. -/
theorem mixedLoss_diracPlay (play : Fin T → ∀ i, S i) (i : ι) :
    mixedLoss cost (fun t l => diracPlay play l t) i = inducedLoss cost play i := by
  funext t a
  simp only [mixedLoss, inducedLoss, pureCost, CorrelatedEquilibrium.othersWeight, diracPlay]
  rw [Finset.sum_eq_single (Function.update (play t) i a)]
  · simp only [Function.update_self, ↓reduceIte]
    rw [Finset.prod_eq_one fun l hl => by
      simp only [Function.update_of_ne (ne_of_mem_erase hl), ↓reduceIte], one_mul]
  · intro s _ hs
    split_ifs with hsi
    · obtain ⟨l, hl⟩ : ∃ l, s l ≠ Function.update (play t) i a l := Function.ne_iff.1 hs
      have hli : l ≠ i := by rintro rfl; exact hl (by rw [hsi, Function.update_self])
      have hne : ¬ play t l = s l := fun h => hl (by rw [← h, Function.update_of_ne hli])
      rw [Finset.prod_eq_zero (mem_erase.2 ⟨hli, mem_univ l⟩) (by simp only [hne, ↓reduceIte]),
        zero_mul]
    · rfl
  · simp

end Mixed

/-! ### Conditional gains -/

section Conditional

variable [Fintype ι] [∀ i, Fintype (S i)]
variable {cost : ι → (∀ i, S i) → ℝ}

variable (cost) in
/-- The gain of switching `j → k` conditional on the recommendation `j`: the unconditional pair
gain `∑ s, ψ s * switchGain cost i j k s` divided by the probability
`EmpiricalJointLaw.marginal ψ i j` that `i` is told `j`. When that probability is zero the
quotient is `0` by convention; the results below use it only when the probability is positive. -/
noncomputable def condGain (ψ : (∀ i, S i) → ℝ) (i : ι) (j k : S i) : ℝ :=
  (∑ s, ψ s * switchGain cost i j k s) / marginal ψ i j

/-- If the recommendation `j` has positive probability, the unconditional pair gain for `j → k`
is that probability times the conditional gain. -/
theorem sum_mul_switchGain_eq_mul_condGain (ψ : (∀ i, S i) → ℝ) (i : ι) (j k : S i)
    (hpos : 0 < marginal ψ i j) :
    ∑ s, ψ s * switchGain cost i j k s = marginal ψ i j * condGain cost ψ i j k := by
  rw [condGain, mul_div_cancel₀ _ hpos.ne']

/-- If `ψ` is nonnegative and the recommendation `j` has probability zero, the unconditional pair
gain for `j → k` is zero. -/
theorem sum_mul_switchGain_eq_zero_of_marginal_eq_zero {ψ : (∀ i, S i) → ℝ}
    (hψ : ∀ s, 0 ≤ ψ s) (i : ι) (j k : S i) (h0 : marginal ψ i j = 0) :
    ∑ s, ψ s * switchGain cost i j k s = 0 := by
  rw [marginal, sum_filter] at h0
  have hz := (sum_eq_zero_iff_of_nonneg fun s _ => by
    split_ifs
    · exact hψ s
    · exact le_rfl).1 h0
  refine sum_eq_zero fun s hs => ?_
  unfold switchGain
  split_ifs with h
  · have : ψ s = 0 := by simpa [h] using hz s hs
    rw [this, zero_mul]
  · rw [mul_zero]

/-- **Correlated equilibria via conditional gains.** `ψ` is a correlated equilibrium iff it is a
distribution and every switch `j → k` from a recommendation `j` of positive probability has
nonpositive conditional gain. -/
theorem isCorrelatedEq_zero_iff_condGain (ψ : (∀ i, S i) → ℝ) :
    IsCorrelatedEq cost ψ 0 ↔
      IsDistribution ψ ∧ ∀ i (j k : S i), 0 < marginal ψ i j → condGain cost ψ i j k ≤ 0 := by
  constructor
  · rintro ⟨hψ, h⟩
    refine ⟨hψ, fun i j k hpos => ?_⟩
    have := h i j k
    rw [sum_mul_switchGain_eq_mul_condGain ψ i j k hpos] at this
    by_contra hc
    exact absurd this (not_le.2 (mul_pos hpos (lt_of_not_ge hc)))
  · rintro ⟨hψ, h⟩
    refine ⟨hψ, fun i j k => ?_⟩
    have hnn : 0 ≤ marginal ψ i j := sum_nonneg fun s _ => hψ.1 s
    rcases hnn.lt_or_eq with hpos | h0
    · rw [sum_mul_switchGain_eq_mul_condGain ψ i j k hpos]
      exact mul_nonpos_of_nonneg_of_nonpos hpos.le (h i j k hpos)
    · rw [sum_mul_switchGain_eq_zero_of_marginal_eq_zero hψ.1 i j k h0.symm]

end Conditional

end MathlibExt.GameTheory.EmpiricalDeviations
