/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.ApproximateCorrelatedSmoothness
public import MathlibExt.GameTheory.RegretModificationRules

/-!
# Regrets of play in games and empirical deviations

This file connects the game-free regret vocabulary of `MathlibExt.GameTheory.Regret`
(weights `play t : K → ℝ`, losses `loss t : K → ℝ`) to the equilibrium notions of
`MathlibExt.GameTheory.NoRegretDynamics` and `MathlibExt.GameTheory.CorrelatedEquilibrium`
for a finite game in cost form (players `ι`, finite strategy sets `S i`, costs `cost i s`).

It covers realized pure play. For a history `play : Fin T → ∀ i, S i` of pure profiles, player
`i`'s played weights are the point masses `diracPlay play i` at its realized actions, and its loss
vector in round `t` is the counterfactual cost `inducedLoss cost play i t a = cost i (a, s₋ᵢ(t))`.
No independence across players is assumed: the history is arbitrary, and its empirical
distribution need not be a product of distributions. The sources also state the results for
averages of the product laws of mixed play, which this file does not treat.

## Main results

Realized histories in the weighted-loss vocabulary:

* `externalRegret_diracPlay_eq_sup'`: external regret is the largest fixed-deviation regret
  `NoRegretDynamics.regret`, which can be negative for a single comparator
  (`expectedLoss_sub_cumulativeLoss_diracPlay`);
* `internalRegret_diracPlay_eq_sup'`: internal regret is the largest conditional regret
  `CorrelatedEquilibrium.condRegret`;
* `swapRegret_diracPlay_eq_sup'` and `sum_mapGain_eq_sum_condRegret`: swap regret is the largest
  all-map gain `mapGain`, and each all-map gain is the sum over recommendations `j` of the
  conditional regrets for `j → δ j`.

External regret and coarse correlated equilibria:

* `regret_eq_mul_sub`: the signed identity `regret = T · (E_z[cost] − E_z[cost after a])` for the
  empirical distribution `z`.
* `isCoarseCorrelatedEq_empirical_iff`, `isCoarseCorrelatedEq_empirical_iff_externalRegret`:
  with the converse `regret_le_of_isCoarseCorrelatedEq_empirical` of
  `NoRegretDynamics.isCoarseCorrelatedEq_empirical` (the realized-play form of Roughgarden,
  CS364A Lecture 17, Proposition 3.1), the empirical distribution is an `ε`-CCE exactly when every
  external regret is at most `T ε`.

Two models of approximate correlated equilibrium, kept apart:

* the one-switch model `CorrelatedEquilibrium.IsCorrelatedEq`, where no single switch `j → k`
  gains more than `ε`; `isCorrelatedEq_empirical_iff_internalRegret` is the native internal
  regret form of `CorrelatedEquilibrium.isCorrelatedEq_empirical_iff`;
* the all-map model `CorrelatedEquilibrium.IsSwitchingCorrelatedEq` of Blum and Mansour's
  Definition 4.11, where no remapping of a player's strategies gains more than its error;
  `isSwitchingCorrelatedEq_empirical_iff_swapRegret` matches it exactly with swap regret.

`isCorrelatedEq_of_isSwitchingCorrelatedEq` and `isSwitchingCorrelatedEq_of_isCorrelatedEq`
compare them: the all-map model gives the one-switch model at the same error, and the one-switch
model gives the all-map model with error `|Sᵢ| ε`. They agree at `ε = 0`
(`CorrelatedEquilibrium.isSwitchingCorrelatedEq_zero_iff`).
`isCorrelatedEq_empirical_of_swapRegret_le`,
`swapRegret_diracPlay_le_of_isCorrelatedEq_empirical` and
`isCorrelatedEq_empirical_zero_iff_swapRegret` are the corresponding statements for swap regret
and the one-switch model.

## References

* A. Blum and Y. Mansour, "Learning, Regret Minimization, and Equilibria", Chapter 4 of
  N. Nisan, T. Roughgarden, É. Tardos and V. V. Vazirani (eds.), *Algorithmic Game Theory*,
  Cambridge University Press, 2007, §§4.2–4.4, Definition 4.11 and Theorem 4.12.
* T. Roughgarden, CS364A *Algorithmic Game Theory*, Lecture #17 "No-regret dynamics", Stanford,
  2013, Proposition 3.1.
* S. Hart and A. Mas-Colell, "A simple adaptive procedure leading to correlated equilibrium",
  Econometrica 68(5) (2000), 1127–1150, §§2–3.
-/

@[expose] public section

namespace MathlibExt.GameTheory.EmpiricalDeviations

open Finset
open MathlibExt.GameTheory.NoRegretDynamics (IsDistribution IsCoarseCorrelatedEq empirical regret
  sum_empirical_mul isDistribution_empirical isCoarseCorrelatedEq_empirical)
open MathlibExt.GameTheory.CorrelatedEquilibrium (IsCorrelatedEq IsSwitchingCorrelatedEq switchGain
  condRegret isCorrelatedEq_empirical_iff)
open MathlibExt.GameTheory.Regret (IsSimplex isSimplex_iff expectedLoss cumulativeLoss
  externalRegret swapRegret internalRegret internalRegret_eq_sup' modificationRegret
  modificationRegret_const_eq_externalRegret modificationRegret_id_eq_swapRegret)

variable {ι : Type*} [DecidableEq ι] {S : ι → Type*} [∀ i, DecidableEq (S i)]

/-! ### Realized histories in the weighted-loss vocabulary -/

section Realized

variable [∀ i, Fintype (S i)] (cost : ι → (∀ i, S i) → ℝ) {T : ℕ} (play : Fin T → ∀ i, S i) (i : ι)

/-- The point masses at player `i`'s realized actions: in round `t`, weight `1` on `play t i`
and `0` elsewhere. -/
def diracPlay : Fin T → S i → ℝ :=
  fun t a => if play t i = a then 1 else 0

/-- Player `i`'s counterfactual loss vector: in round `t`, the cost `cost i (a, s₋ᵢ(t))` it would
have had playing `a` while the others play as in `play t`. -/
def inducedLoss : Fin T → S i → ℝ :=
  fun t a => cost i (Function.update (play t) i a)

set_option linter.unusedFintypeInType false in
omit [DecidableEq ι] in
/-- The point mass at a realized action is a distribution. -/
theorem isSimplex_diracPlay (t : Fin T) : IsSimplex (diracPlay play i t) := by
  rw [isSimplex_iff]
  refine ⟨fun a => ?_, ?_⟩
  · unfold diracPlay
    split_ifs <;> norm_num
  · simp [diracPlay]

omit [DecidableEq ι] in
/-- Integrating against the point mass at the realized action evaluates there. -/
theorem sum_diracPlay_mul (t : Fin T) (f : S i → ℝ) :
    ∑ a, diracPlay play i t a * f a = f (play t i) := by
  simp [diracPlay]

/-- Against the counterfactual losses, the played loss of the point masses is the realized
cost. -/
theorem expectedLoss_diracPlay :
    expectedLoss (diracPlay play i) (inducedLoss cost play i) = ∑ t, cost i (play t) := by
  unfold expectedLoss
  refine sum_congr rfl fun t _ => ?_
  simp [diracPlay, inducedLoss]

omit [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)] in
/-- The comparator `a`'s cumulative counterfactual loss is the cost of always deviating to `a`:
the quantity `CumulativeBestResponse.counterfactualCost cost play i a`. -/
theorem cumulativeLoss_inducedLoss (a : S i) :
    cumulativeLoss (inducedLoss cost play i) a = ∑ t, cost i (Function.update (play t) i a) :=
  rfl

/-- **Fixed-comparator regret, realized form.** The played loss minus the comparator `a`'s
cumulative loss is the native fixed-deviation regret `NoRegretDynamics.regret`. -/
theorem expectedLoss_sub_cumulativeLoss_diracPlay (a : S i) :
    expectedLoss (diracPlay play i) (inducedLoss cost play i) -
        cumulativeLoss (inducedLoss cost play i) a = regret cost play i a := by
  rw [expectedLoss_diracPlay]
  rfl

/-- **External regret of a realized history.** Against the counterfactual losses, the external
regret of the point masses at player `i`'s realized actions is the largest fixed-deviation
regret `NoRegretDynamics.regret cost play i a` over the comparators `a`. -/
theorem externalRegret_diracPlay_eq_sup' [Nonempty (S i)] :
    externalRegret (diracPlay play i) (inducedLoss cost play i) =
      univ.sup' univ_nonempty (regret cost play i) := by
  rw [← modificationRegret_const_eq_externalRegret _ _ fun t =>
    ((isSimplex_iff _).1 (isSimplex_diracPlay play i t)).2, modificationRegret]
  refine sup'_congr _ rfl fun b _ => ?_
  have h : ∀ t, ∑ a, diracPlay play i t a *
      (inducedLoss cost play i t a - inducedLoss cost play i t (Function.const (S i) b a)) =
      cost i (play t) - cost i (Function.update (play t) i b) := fun t => by
    simp [diracPlay, inducedLoss]
  rw [sum_congr rfl fun t _ => h t, sum_sub_distrib]
  rfl

omit [∀ i, Fintype (S i)] in
/-- **Pair gain of a realized history.** Moving player `i`'s weight on `j` to `k` gains the
conditional regret `CorrelatedEquilibrium.condRegret`. -/
theorem sum_diracPlay_mul_sub_eq_condRegret (j k : S i) :
    ∑ t, diracPlay play i t j * (inducedLoss cost play i t j - inducedLoss cost play i t k) =
      condRegret cost play i j k := by
  unfold condRegret
  refine sum_congr rfl fun t _ => ?_
  unfold diracPlay inducedLoss switchGain
  split_ifs with h
  · rw [one_mul, ← h, Function.update_eq_self]
  · rw [zero_mul]

/-- **Internal regret of a realized history.** Against the counterfactual losses, the internal
regret of the point masses at player `i`'s realized actions is the largest conditional regret
`CorrelatedEquilibrium.condRegret cost play i j k` over the pairs `(j, k)`. -/
theorem internalRegret_diracPlay_eq_sup' [Nonempty (S i)] :
    internalRegret (diracPlay play i) (inducedLoss cost play i) =
      univ.sup' univ_nonempty fun jk : S i × S i => condRegret cost play i jk.1 jk.2 := by
  rw [internalRegret_eq_sup']
  exact sup'_congr _ rfl fun jk _ => sum_diracPlay_mul_sub_eq_condRegret cost play i jk.1 jk.2

end Realized

/-- The gain of player `i` at the profile `s` from the remapping `δ` of its own strategies:
`cost i s − cost i (δ sᵢ, s₋ᵢ)`. -/
def mapGain (cost : ι → (∀ i, S i) → ℝ) (i : ι) (δ : S i → S i) (s : ∀ i, S i) : ℝ :=
  cost i s - cost i (Function.update s i (δ (s i)))

/-- An all-map gain is the sum over recommendations `j` of the pair gains for `j → δ j`. -/
theorem mapGain_eq_sum_switchGain [∀ i, Fintype (S i)] (cost : ι → (∀ i, S i) → ℝ) (i : ι)
    (δ : S i → S i) (s : ∀ i, S i) : mapGain cost i δ s = ∑ j, switchGain cost i j (δ j) s := by
  simp [switchGain, mapGain]

/-- The elementary swap `j ↦ k` (fixing every other strategy) gains the pair gain `j → k`. -/
theorem mapGain_update_id (cost : ι → (∀ i, S i) → ℝ) (i : ι) (j k : S i) (s : ∀ i, S i) :
    mapGain cost i (Function.update id j k) s = switchGain cost i j k s := by
  unfold mapGain switchGain
  split_ifs with h
  · rw [h, Function.update_self]
  · simp [Function.update_of_ne h]

section Realized

variable [∀ i, Fintype (S i)] (cost : ι → (∀ i, S i) → ℝ) {T : ℕ} (play : Fin T → ∀ i, S i) (i : ι)

/-- **All-map gain of a realized history.** Against the counterfactual losses, the total gain of
the remapping `δ` for the point masses at player `i`'s realized actions is
`∑ t, mapGain cost i δ (play t)`. -/
theorem sum_sum_diracPlay_mul_sub_eq_sum_mapGain (δ : S i → S i) :
    ∑ t, ∑ a, diracPlay play i t a *
        (inducedLoss cost play i t a - inducedLoss cost play i t (δ a)) =
      ∑ t, mapGain cost i δ (play t) := by
  refine sum_congr rfl fun t _ => ?_
  simp [diracPlay, inducedLoss, mapGain]

/-- **All-map decomposition.** The total gain of a remapping `δ` is the sum over recommendations
`j` of the conditional regrets for `j → δ j`. -/
theorem sum_mapGain_eq_sum_condRegret (δ : S i → S i) :
    ∑ t, mapGain cost i δ (play t) = ∑ j, condRegret cost play i j (δ j) := by
  simp only [mapGain_eq_sum_switchGain, condRegret]
  exact sum_comm

/-- **Swap regret of a realized history.** Against the counterfactual losses, the swap regret of
the point masses at player `i`'s realized actions is the largest total all-map gain
`∑ t, mapGain cost i δ (play t)` over the remappings `δ`. -/
theorem swapRegret_diracPlay_eq_sup' [Nonempty (S i)] :
    swapRegret (diracPlay play i) (inducedLoss cost play i) =
      univ.sup' univ_nonempty fun δ : S i → S i => ∑ t, mapGain cost i δ (play t) := by
  rw [← modificationRegret_id_eq_swapRegret, modificationRegret]
  exact sup'_congr _ rfl fun δ _ => sum_sum_diracPlay_mul_sub_eq_sum_mapGain cost play i δ

end Realized

/-! ### External regret and coarse correlated equilibria -/

section External

variable [Fintype ι] [∀ i, Fintype (S i)]
variable {cost : ι → (∀ i, S i) → ℝ} {T : ℕ} [NeZero T]

/-- **Signed identity.** A fixed-deviation regret is `T` times the difference of the empirical
expectations of the cost and of the cost after deviating to `a`. The identity for the second term
alone is `CumulativeBestResponse.counterfactualCost_eq_mul_empirical`. -/
theorem regret_eq_mul_sub (play : Fin T → ∀ i, S i) (i : ι) (a : S i) :
    regret cost play i a = T * (∑ s, empirical play s * cost i s -
      ∑ s, empirical play s * cost i (Function.update s i a)) := by
  have hT : (T : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne T
  rw [sum_empirical_mul play (cost i),
    sum_empirical_mul play (fun s => cost i (Function.update s i a)), ← sub_div,
    mul_div_cancel₀ _ hT]
  rfl

/-- **Converse of Roughgarden's Proposition 3.1** (realized play). If the empirical distribution
is an `ε`-CCE, every fixed-deviation regret is at most `T ε`. -/
theorem regret_le_of_isCoarseCorrelatedEq_empirical {play : Fin T → ∀ i, S i} {ε : ℝ}
    (h : IsCoarseCorrelatedEq cost (empirical play) ε) (i : ι) (a : S i) :
    regret cost play i a ≤ T * ε := by
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  rw [regret_eq_mul_sub]
  have := h.2 i a
  exact mul_le_mul_of_nonneg_left (by linarith) hT.le

/-- **Empirical CCE characterization.** After `T ≥ 1` rounds, the empirical distribution of any
history is an `ε`-CCE iff every fixed-deviation regret is at most `T ε`. -/
theorem isCoarseCorrelatedEq_empirical_iff (play : Fin T → ∀ i, S i) (ε : ℝ) :
    IsCoarseCorrelatedEq cost (empirical play) ε ↔ ∀ i a, regret cost play i a ≤ T * ε :=
  ⟨fun h => regret_le_of_isCoarseCorrelatedEq_empirical h, isCoarseCorrelatedEq_empirical⟩

/-- **Empirical CCE iff bounded external regret.** After `T ≥ 1` rounds, the empirical
distribution of a history is an `ε`-CCE iff, for every player `i`, the external regret
`Regret.externalRegret` of the point masses at `i`'s realized actions against its counterfactual
losses is at most `T ε`. -/
theorem isCoarseCorrelatedEq_empirical_iff_externalRegret [∀ i, Nonempty (S i)]
    (play : Fin T → ∀ i, S i) (ε : ℝ) :
    IsCoarseCorrelatedEq cost (empirical play) ε ↔
      ∀ i, externalRegret (diracPlay play i) (inducedLoss cost play i) ≤ T * ε := by
  simp only [isCoarseCorrelatedEq_empirical_iff, externalRegret_diracPlay_eq_sup', sup'_le_iff,
    mem_univ, true_implies]

end External

/-! ### Swap and internal regret and correlated equilibria -/

section Swap

variable [Fintype ι] [∀ i, Fintype (S i)]
variable {cost : ι → (∀ i, S i) → ℝ}

/-- **Empirical CE iff bounded internal regret.** After `T ≥ 1` rounds, the empirical
distribution of a history is an `ε`-correlated equilibrium in the one-switch model iff, for every
player `i`, the internal regret `Regret.internalRegret` of the point masses at `i`'s realized
actions against its counterfactual losses is at most `T ε`. -/
theorem isCorrelatedEq_empirical_iff_internalRegret [∀ i, Nonempty (S i)] {T : ℕ} [NeZero T]
    (play : Fin T → ∀ i, S i) (ε : ℝ) :
    IsCorrelatedEq cost (empirical play) ε ↔
      ∀ i, internalRegret (diracPlay play i) (inducedLoss cost play i) ≤ T * ε := by
  simp only [isCorrelatedEq_empirical_iff, internalRegret_diracPlay_eq_sup', sup'_le_iff,
    mem_univ, true_implies, Prod.forall]

/-- **All-map gains of a distribution.** Under any weight function `ψ` on profiles, the expected
gain of the remapping `δ` of player `i`'s strategies is the sum over `j` of the expected pair
gains for `j → δ j`. -/
theorem sum_mul_mapGain (ψ : (∀ i, S i) → ℝ) (i : ι) (δ : S i → S i) :
    ∑ s, ψ s * mapGain cost i δ s = ∑ j, ∑ s, ψ s * switchGain cost i j (δ j) s := by
  simp only [mapGain_eq_sum_switchGain, mul_sum]
  exact sum_comm

/-- In an `ε`-correlated equilibrium every all-map gain is at most `|Sᵢ| ε`. -/
theorem sum_mul_mapGain_le_of_isCorrelatedEq {ψ : (∀ i, S i) → ℝ} {ε : ℝ}
    (h : IsCorrelatedEq cost ψ ε) (i : ι) (δ : S i → S i) :
    ∑ s, ψ s * mapGain cost i δ s ≤ Fintype.card (S i) * ε := by
  rw [sum_mul_mapGain]
  calc _ ≤ ∑ _j : S i, ε := sum_le_sum fun j _ => h.2 i j (δ j)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

omit [∀ i, DecidableEq (S i)] in
/-- The all-map model `CorrelatedEquilibrium.IsSwitchingCorrelatedEq` in terms of all-map
gains: every remapping `δ` of player `i`'s strategies gains at most `ε i` in expectation. -/
theorem isSwitchingCorrelatedEq_iff_sum_mul_mapGain_le (ψ : (∀ i, S i) → ℝ) (ε : ι → ℝ) :
    IsSwitchingCorrelatedEq cost ψ ε ↔
      IsDistribution ψ ∧ ∀ i (δ : S i → S i), ∑ s, ψ s * mapGain cost i δ s ≤ ε i := by
  refine and_congr Iff.rfl (forall_congr' fun i => forall_congr' fun δ => ?_)
  simp only [mapGain, mul_sub, sum_sub_distrib]
  constructor <;> intro h <;> linarith

/-- **All-map to one-switch, at the same error.** If no remapping gains more than `ε`, no single
switch does. -/
theorem isCorrelatedEq_of_isSwitchingCorrelatedEq {ψ : (∀ i, S i) → ℝ} {ε : ℝ}
    (h : IsSwitchingCorrelatedEq cost ψ fun _ => ε) : IsCorrelatedEq cost ψ ε := by
  rw [isSwitchingCorrelatedEq_iff_sum_mul_mapGain_le] at h
  exact ⟨h.1, fun i j k => by simpa only [mapGain_update_id] using h.2 i (Function.update id j k)⟩

/-- **One-switch to all-map, with the factor `|Sᵢ|`.** If no single switch gains more than `ε`,
no remapping of player `i`'s strategies gains more than `|Sᵢ| ε`. -/
theorem isSwitchingCorrelatedEq_of_isCorrelatedEq {ψ : (∀ i, S i) → ℝ} {ε : ℝ}
    (h : IsCorrelatedEq cost ψ ε) :
    IsSwitchingCorrelatedEq cost ψ fun i => Fintype.card (S i) * ε :=
  (isSwitchingCorrelatedEq_iff_sum_mul_mapGain_le ψ _).2
    ⟨h.1, fun i δ => sum_mul_mapGain_le_of_isCorrelatedEq h i δ⟩

variable [∀ i, Nonempty (S i)] {T : ℕ} [NeZero T]

/-- **Realized all-map identity.** Player `i`'s swap regret is at most `T ε` iff every remapping
`δ` of its strategies gains at most `ε` under the empirical distribution. -/
theorem swapRegret_diracPlay_le_iff (play : Fin T → ∀ i, S i) (i : ι) (ε : ℝ) :
    swapRegret (diracPlay play i) (inducedLoss cost play i) ≤ T * ε ↔
      ∀ δ : S i → S i, ∑ s, empirical play s * mapGain cost i δ s ≤ ε := by
  have hT : (0 : ℝ) < T := by exact_mod_cast NeZero.pos T
  rw [swapRegret_diracPlay_eq_sup', sup'_le_iff]
  simp only [mem_univ, true_implies]
  refine forall_congr' fun δ => ?_
  rw [sum_empirical_mul play (mapGain cost i δ), div_le_iff₀ hT, mul_comm ε]

/-- **Realized all-map model.** The empirical distribution is an all-map approximate correlated
equilibrium (`CorrelatedEquilibrium.IsSwitchingCorrelatedEq`, the model of Blum and Mansour,
Definition 4.11) with errors `ε i` iff each player's swap regret is at most `T ε i`. The
direction from swap regret to the all-map model (`Iff.mpr`) is the realized-play form of Blum and
Mansour, Theorem 4.12. -/
theorem isSwitchingCorrelatedEq_empirical_iff_swapRegret (play : Fin T → ∀ i, S i)
    (ε : ι → ℝ) :
    IsSwitchingCorrelatedEq cost (empirical play) ε ↔
      ∀ i, swapRegret (diracPlay play i) (inducedLoss cost play i) ≤ T * ε i := by
  simp only [isSwitchingCorrelatedEq_iff_sum_mul_mapGain_le, swapRegret_diracPlay_le_iff,
    isDistribution_empirical, true_and]

/-- **Realized swap regret to the one-switch model.** If every player's swap regret is at most
`T ε`, the empirical distribution is an `ε`-correlated equilibrium in the one-switch model. -/
theorem isCorrelatedEq_empirical_of_swapRegret_le {play : Fin T → ∀ i, S i} {ε : ℝ}
    (h : ∀ i, swapRegret (diracPlay play i) (inducedLoss cost play i) ≤ T * ε) :
    IsCorrelatedEq cost (empirical play) ε := by
  rw [isCorrelatedEq_empirical_iff]
  intro i j k
  have hi := h i
  rw [swapRegret_diracPlay_eq_sup', sup'_le_iff] at hi
  simpa only [mapGain_update_id, condRegret] using hi (Function.update id j k) (mem_univ _)

/-- **Realized CE to swap regret.** If the empirical distribution is an `ε`-correlated
equilibrium, player `i`'s swap regret is at most `T |Sᵢ| ε`. -/
theorem swapRegret_diracPlay_le_of_isCorrelatedEq_empirical {play : Fin T → ∀ i, S i} {ε : ℝ}
    (h : IsCorrelatedEq cost (empirical play) ε) (i : ι) :
    swapRegret (diracPlay play i) (inducedLoss cost play i) ≤
      T * (Fintype.card (S i) * ε) := by
  rw [swapRegret_diracPlay_eq_sup', sup'_le_iff]
  intro δ _
  rw [sum_mapGain_eq_sum_condRegret]
  have hc := (isCorrelatedEq_empirical_iff play ε).1 h i
  calc _ ≤ ∑ _j : S i, (T : ℝ) * ε := sum_le_sum fun j _ => hc j (δ j)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]; ring

/-- At `ε = 0`: the empirical distribution is a correlated equilibrium iff no player has
positive swap regret. -/
theorem isCorrelatedEq_empirical_zero_iff_swapRegret (play : Fin T → ∀ i, S i) :
    IsCorrelatedEq cost (empirical play) 0 ↔
      ∀ i, swapRegret (diracPlay play i) (inducedLoss cost play i) ≤ 0 :=
  ⟨fun h i => by simpa using swapRegret_diracPlay_le_of_isCorrelatedEq_empirical h i,
    fun h => isCorrelatedEq_empirical_of_swapRegret_le fun i => by simpa using h i⟩

end Swap

end MathlibExt.GameTheory.EmpiricalDeviations
