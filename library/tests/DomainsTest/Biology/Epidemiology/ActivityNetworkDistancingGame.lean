/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Epidemiology.ActivityNetworkDistancingGame
import MathlibExt.Analysis.Convex.StdSimplexWeights

/-!
# Tests for the Nash equilibria of the activity-network distancing game

Witnesses for `nash_equilibria`, on networks given by Boolean adjacency tables:

* the weighted connectivity matrix of the path `0 — 1 — 2` with contact values `1, 2, 4`;
* on that path, the single activities `{0, 2}`, with `1 / λ* = 1 / 1 + 1 / 4`, give the Nash
  equilibrium `(4/5, 0, 1/5)` with `4/5` contacts (item 4); the strategy that uses only the
  middle activity fails the conditions of Theorem 1 (item 2) and is no equilibrium;
* through `isNashEquilibrium_iff_isSymmetricBimatrixNash` and
  `isNashEquilibrium_iff_isMeanFieldEquilibrium`, `(4/5, 0, 1/5)` is a symmetric Nash
  equilibrium of the bimatrix game with payoff matrix `-A^α` and a mean field equilibrium of the
  cost `m ↦ A^α *ᵥ m`, and the point mass on the middle activity is neither;
* on the cycle `0 — 1 — 2 — 3 — 0` with contact value `1`, the whole cycle is one regular group
  of degree `2`, and `1 / λ* = 4 / 3` gives the equilibrium `(1/4, 1/4, 1/4, 1/4)` with `3/4`
  contacts (item 3); `(2/5, 1/10, 2/5, 1/10)` has the same group total but unequal payoffs, and
  is no equilibrium;
* on four activities, the connected pair `{0, 1}` with contact value `2` and the single
  activity `{2}` with contact value `1`, both connected to activity `3`, give
  `1 / λ* = 2 / (2 · 2) + 1 / 1`; the uniform choice of item 3 is `(1/6, 1/6, 2/3, 0)`, with
  the group totals `1/3` and `2/3`, and both it and `(1/4, 1/12, 2/3, 0)` are equilibria with
  `2/3` contacts (item 3).
-/

open Finset Matrix Convexity

namespace DomainsTest.Biology.Epidemiology.ActivityNetworkDistancingGame

open Domains.Biology.Epidemiology.ActivityNetworkDistancingGame
  MathlibExt.GameTheory.LemkeHowsonWanted MathlibExt.GameTheory.MeanFieldEquilibrium

-- The `0`/`1` matrix of a Boolean adjacency table.
private def ofAdj {n : ℕ} (adj : Fin n → Fin n → Bool) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j k => if adj j k then 1 else 0

-- The entries `1` of `ofAdj adj` are the pairs of `adj`.
private lemma ofAdj_eq_one {n : ℕ} (adj : Fin n → Fin n → Bool) (j k : Fin n) :
    ofAdj adj j k = 1 ↔ adj j k = true := by
  by_cases h : adj j k <;> simp [ofAdj, h]

-- The entries `0` of `ofAdj adj` are the other pairs.
private lemma ofAdj_eq_zero {n : ℕ} (adj : Fin n → Fin n → Bool) (j k : Fin n) :
    ofAdj adj j k = 0 ↔ adj j k = false := by
  by_cases h : adj j k <;> simp [ofAdj, h]

-- `ofAdj adj` is a `0`/`1` matrix.
private lemma ofAdj_mem {n : ℕ} (adj : Fin n → Fin n → Bool) (j k : Fin n) :
    ofAdj adj j k = 0 ∨ ofAdj adj j k = 1 := by
  by_cases h : adj j k <;> simp [ofAdj, h]

-- A symmetric table gives a symmetric matrix.
private lemma ofAdj_isSymm {n : ℕ} {adj : Fin n → Fin n → Bool} (h : ∀ j k, adj j k = adj k j) :
    (ofAdj adj).IsSymm := by
  ext j k
  simp [ofAdj, h j k]

-- A reflexive table gives a unit diagonal.
private lemma ofAdj_self {n : ℕ} {adj : Fin n → Fin n → Bool} (h : ∀ j, adj j j = true)
    (j : Fin n) : ofAdj adj j j = 1 := by
  simp [ofAdj, h j]

-- The activities connected to `j` in `s`, read off the table.
private lemma filter_ofAdj {n : ℕ} (adj : Fin n → Fin n → Bool) (s : Finset (Fin n)) (j : Fin n) :
    ({k ∈ s | k ≠ j ∧ ofAdj adj j k = 1} : Finset (Fin n)) = {k ∈ s | k ≠ j ∧ adj j k = true} :=
  filter_congr fun k _ => by rw [ofAdj_eq_one]

/-! ### The path `0 — 1 — 2` -/

-- The path `0 — 1 — 2`.
private def pathAdj : Fin 3 → Fin 3 → Bool :=
  ![![true, true, false], ![true, true, true], ![false, true, true]]

-- Its contact values.
private def pathα : Fin 3 → ℝ := ![1, 2, 4]

-- The contact values of the path are positive.
private lemma pathα_pos : ∀ j, 0 < pathα j := by
  intro j
  fin_cases j <;> norm_num [pathα]

-- The path is symmetric and reflexive.
private lemma pathAdj_symm : ∀ j k, pathAdj j k = pathAdj k j := by decide

private lemma pathAdj_self : ∀ j, pathAdj j j = true := by decide

/-- The weighted connectivity matrix of the path with contact values `1, 2, 4`. -/
example : weightedConnectivity pathα (ofAdj pathAdj) = !![1, 3 / 2, 0; 3 / 2, 2, 3; 0, 3, 4] := by
  ext j k
  fin_cases j <;> fin_cases k <;> norm_num [weightedConnectivity, ofAdj, pathAdj, pathα]

/-- On the path, the single activities `{0, 2}` give the Nash equilibrium `(4/5, 0, 1/5)` with
`4/5` contacts: activity `1` has the payoff `9/5 ≥ 4/5`. -/
example : ∃ σ : StdSimplex ℝ (Fin 3), ⇑σ.weights = ![4 / 5, 0, 1 / 5] ∧
    IsNashEquilibrium pathα (ofAdj pathAdj) σ ∧
    ![4 / 5, 0, 1 / 5] ⬝ᵥ (weightedConnectivity pathα (ofAdj pathAdj) *ᵥ ![4 / 5, 0, 1 / 5]) =
      4 / 5 := by
  have hindep : ∀ j ∈ ({0, 2} : Finset (Fin 3)), ∀ k ∈ ({0, 2} : Finset (Fin 3)), j ≠ k →
      ofAdj pathAdj j k = 0 := by
    have hb : ∀ j ∈ ({0, 2} : Finset (Fin 3)), ∀ k ∈ ({0, 2} : Finset (Fin 3)), j ≠ k →
        pathAdj j k = false := by decide
    exact fun j hj k hk hjk => (ofAdj_eq_zero _ _ _).2 (hb j hj k hk hjk)
  have hlam : 1 / (4 / 5 : ℝ) = ∑ j ∈ ({0, 2} : Finset (Fin 3)), 1 / pathα j := by
    rw [sum_pair (by decide)]
    norm_num [pathα]
  have hx0 : ∀ j ∉ ({0, 2} : Finset (Fin 3)), (![4 / 5, 0, 1 / 5] : Fin 3 → ℝ) j = 0 := by
    intro j hj
    fin_cases j <;> simp_all
  obtain ⟨-, h⟩ := (nash_equilibria pathα (ofAdj pathAdj) pathα_pos (ofAdj_isSymm pathAdj_symm)
    (ofAdj_mem pathAdj) (ofAdj_self pathAdj_self)).2.2.2 {0, 2} (4 / 5) hindep
    (insert_nonempty 0 {2}) hlam _ hx0
  have hval : ∀ j ∈ ({0, 2} : Finset (Fin 3)),
      (![4 / 5, 0, 1 / 5] : Fin 3 → ℝ) j = 4 / 5 / pathα j := by
    intro j hj
    simp only [mem_insert, mem_singleton] at hj
    rcases hj with rfl | rfl <;> norm_num [pathα]
  obtain ⟨-, -, hnash⟩ := h hval
  obtain ⟨⟨σ, hσ, hσnash⟩, hcontacts⟩ := hnash fun j hj => by
    obtain rfl : j = 1 := by
      revert j
      decide
    norm_num [mulVec_apply_eq_sum, Fin.sum_univ_three, weightedConnectivity, ofAdj, pathAdj, pathα]
  exact ⟨σ, hσ, hσnash, hcontacts⟩

-- The point mass on the middle activity of the path fails the conditions of Theorem 1: the
-- unused activity `0` has the payoff `3/2`, less than the payoff `2` of the activity in use.
private lemma path_single_not_nash :
    ¬ IsNashEquilibrium pathα (ofAdj pathAdj) (StdSimplex.single 1) := by
  rw [((nash_equilibria pathα (ofAdj pathAdj) pathα_pos (ofAdj_isSymm pathAdj_symm)
    (ofAdj_mem pathAdj) (ofAdj_self pathAdj_self)).2.1 _).1]
  rintro ⟨lam, hpos, hzero⟩
  have h1 := hpos 1 (by simp)
  have h0 := hzero 0 (by simp)
  simp only [mulVec_apply_eq_sum, Fin.sum_univ_three, StdSimplex.weights_single,
    Finsupp.single_apply] at h1 h0
  norm_num [weightedConnectivity, ofAdj, pathAdj, pathα] at h1 h0
  linarith

/-- On the path, the strategy that uses only the middle activity is no Nash equilibrium: it
fails the conditions of Theorem 1, as the unused activity `0` has the payoff `3/2`, less than
the payoff `2` of the activity in use. -/
example : ¬ IsNashEquilibrium pathα (ofAdj pathAdj) (StdSimplex.single 1) :=
  path_single_not_nash

-- The strategy `(4/5, 0, 1/5)` of the path.
private noncomputable def pathEq : StdSimplex ℝ (Fin 3) :=
  StdSimplex.ofWeights ![4 / 5, 0, 1 / 5] (by intro j; fin_cases j <;> norm_num)
    (by rw [Fin.sum_univ_three]; norm_num)

/-- The strategy `(4/5, 0, 1/5)` of the path meets the conditions of Theorem 1 with `λ* = 4/5`,
so it is a symmetric Nash equilibrium of the bimatrix game with payoff matrix `-A^α` and a mean
field equilibrium of the cost `m ↦ A^α *ᵥ m`; the point mass on the middle activity is
neither. -/
example : IsSymmetricBimatrixNash (fun i j => -weightedConnectivity pathα (ofAdj pathAdj) i j)
      pathEq ∧
    IsMeanFieldEquilibrium (fun m => weightedConnectivity pathα (ofAdj pathAdj) *ᵥ m)
      ⇑pathEq.weights ∧
    ¬ IsSymmetricBimatrixNash (fun i j => -weightedConnectivity pathα (ofAdj pathAdj) i j)
      (StdSimplex.single 1) ∧
    ¬ IsMeanFieldEquilibrium (fun m => weightedConnectivity pathα (ofAdj pathAdj) *ᵥ m)
      ⇑(StdSimplex.single (R := ℝ) (1 : Fin 3)).weights := by
  have h : IsNashEquilibrium pathα (ofAdj pathAdj) pathEq := by
    refine ((nash_equilibria pathα (ofAdj pathAdj) pathα_pos (ofAdj_isSymm pathAdj_symm)
      (ofAdj_mem pathAdj) (ofAdj_self pathAdj_self)).2.1 pathEq).1.2
      ⟨4 / 5, fun j hj => ?_, fun j hj => ?_⟩
    · fin_cases j
      · norm_num [pathEq, mulVec_apply_eq_sum, Fin.sum_univ_three, weightedConnectivity, ofAdj,
          pathAdj, pathα]
      · norm_num [pathEq] at hj
      · norm_num [pathEq, mulVec_apply_eq_sum, Fin.sum_univ_three, weightedConnectivity, ofAdj,
          pathAdj, pathα]
    · fin_cases j
      · norm_num [pathEq] at hj
      · norm_num [pathEq, mulVec_apply_eq_sum, Fin.sum_univ_three, weightedConnectivity, ofAdj,
          pathAdj, pathα]
      · norm_num [pathEq] at hj
  exact ⟨(isNashEquilibrium_iff_isSymmetricBimatrixNash _ _ _).1 h,
    (isNashEquilibrium_iff_isMeanFieldEquilibrium _ _ _).1 h,
    fun h' => path_single_not_nash ((isNashEquilibrium_iff_isSymmetricBimatrixNash _ _ _).2 h'),
    fun h' => path_single_not_nash ((isNashEquilibrium_iff_isMeanFieldEquilibrium _ _ _).2 h')⟩

/-! ### The cycle `0 — 1 — 2 — 3 — 0` -/

-- The cycle `0 — 1 — 2 — 3 — 0`.
private def cycleAdj : Fin 4 → Fin 4 → Bool :=
  ![![true, true, false, true], ![true, true, true, false], ![false, true, true, true],
    ![true, false, true, true]]

-- The cycle is symmetric and reflexive.
private lemma cycleAdj_symm : ∀ j k, cycleAdj j k = cycleAdj k j := by decide

private lemma cycleAdj_self : ∀ j, cycleAdj j j = true := by decide

-- Each activity of the cycle is connected to two others.
private lemma cycle_regular : ∀ _ : Fin 1, ∀ j ∈ (univ : Finset (Fin 4)),
    #{k ∈ univ | k ≠ j ∧ ofAdj cycleAdj j k = 1} = 2 := by
  intro _ j _
  rw [filter_ofAdj]
  revert j
  decide

-- `1 / λ* = 4 / (1 · (2 + 1))` for `λ* = 3/4`.
private lemma cycle_lam : 1 / (3 / 4 : ℝ) =
    ∑ i : Fin 1, (((fun _ => univ) i : Finset (Fin 4)).card : ℝ) /
      ((fun _ => (1 : ℝ)) i * (((fun _ => 2) i : ℕ) + 1)) := by
  simp only [Fin.sum_univ_one, card_univ, Fintype.card_fin]
  norm_num

/-- On the cycle with contact value `1`, the uniform strategy `(1/4, 1/4, 1/4, 1/4)` is a Nash
equilibrium with `3/4` contacts. -/
example : ∃ σ : StdSimplex ℝ (Fin 4), ⇑σ.weights = (fun _ => 1 / 4) ∧
    IsNashEquilibrium (fun _ => 1) (ofAdj cycleAdj) σ ∧
    (fun _ => (1 / 4 : ℝ)) ⬝ᵥ (weightedConnectivity (fun _ => 1) (ofAdj cycleAdj) *ᵥ
      fun _ => 1 / 4) = 3 / 4 := by
  obtain ⟨-, h⟩ := (nash_equilibria (fun _ : Fin 4 => (1 : ℝ)) (ofAdj cycleAdj) (fun _ => one_pos)
    (ofAdj_isSymm cycleAdj_symm) (ofAdj_mem cycleAdj) (ofAdj_self cycleAdj_self)).2.2.1 1
    (fun _ => univ) (fun _ => 1) (fun _ => 2) (fun i i' h => absurd (Subsingleton.elim i i') h)
    cycle_regular (fun _ _ _ => rfl)
  obtain ⟨-, -, -, hnash⟩ := (h (3 / 4) ⟨0, univ_nonempty⟩ cycle_lam).2 (fun _ => 1 / 4)
    (fun j hj => absurd (mem_univ j) (hj 0)) (fun _ _ _ => by norm_num) fun i j hj => by
      rw [sum_const, cycle_regular i j hj, nsmul_eq_mul]
      norm_num
  obtain ⟨hσ, hcontacts, -⟩ := hnash fun j hj => absurd (mem_univ j) (hj 0)
  obtain ⟨σ, hσw, hσnash⟩ := hσ
  exact ⟨σ, hσw, hσnash, hcontacts⟩

-- The strategy `(2/5, 1/10, 2/5, 1/10)` of the cycle.
private noncomputable def cycleUneven : StdSimplex ℝ (Fin 4) :=
  StdSimplex.ofWeights ![2 / 5, 1 / 10, 2 / 5, 1 / 10] (by intro j; fin_cases j <;> norm_num)
    (by rw [Fin.sum_univ_four]; norm_num)

/-- On the cycle, `(2/5, 1/10, 2/5, 1/10)` has the group total `λ* m / (α (r + 1)) = 1` of the
equilibrium `λ* = 3/4`, but the payoffs `3/5` and `9/10` of activities `0` and `1`, both in
use, differ: it fails the conditions of Theorem 1 and is no Nash equilibrium. -/
example : ∑ j, cycleUneven.weights j = 3 / 4 * 4 / (1 * (2 + 1)) ∧
    ¬ IsNashEquilibrium (fun _ => 1) (ofAdj cycleAdj) cycleUneven := by
  refine ⟨by simp [cycleUneven, Fin.sum_univ_four]; norm_num, ?_⟩
  rw [((nash_equilibria (fun _ : Fin 4 => (1 : ℝ)) (ofAdj cycleAdj) (fun _ => one_pos)
    (ofAdj_isSymm cycleAdj_symm) (ofAdj_mem cycleAdj) (ofAdj_self cycleAdj_self)).2.1 _).1]
  rintro ⟨lam, hpos, -⟩
  have h0 := hpos 0 (by norm_num [cycleUneven])
  have h1 := hpos 1 (by norm_num [cycleUneven])
  simp only [mulVec_apply_eq_sum, Fin.sum_univ_four, cycleUneven, StdSimplex.ofWeights_weights]
    at h0 h1
  norm_num [weightedConnectivity, ofAdj, cycleAdj] at h0 h1
  linarith

/-! ### A connected pair and a single activity -/

-- Activities `0 — 1` and `2`, both connected to activity `3`.
private def pairAdj : Fin 4 → Fin 4 → Bool :=
  ![![true, true, false, false], ![true, true, false, true], ![false, false, true, true],
    ![false, true, true, true]]

-- Their contact values.
private def pairα : Fin 4 → ℝ := ![2, 2, 1, 1]

-- The contact values are positive.
private lemma pairα_pos : ∀ j, 0 < pairα j := by
  intro j
  fin_cases j <;> norm_num [pairα]

-- The table is symmetric and reflexive.
private lemma pairAdj_symm : ∀ j k, pairAdj j k = pairAdj k j := by decide

private lemma pairAdj_self : ∀ j, pairAdj j j = true := by decide

-- The groups `{0, 1}` and `{2}`.
private def pairGroups : Fin 2 → Finset (Fin 4) := ![{0, 1}, {2}]

-- No connections between the two groups.
private lemma pairGroups_indep : ∀ i i', i ≠ i' → ∀ j ∈ pairGroups i, ∀ k ∈ pairGroups i',
    ofAdj pairAdj j k = 0 := by
  have hb : ∀ i i', i ≠ i' → ∀ j ∈ pairGroups i, ∀ k ∈ pairGroups i', pairAdj j k = false := by
    decide
  exact fun i i' h j hj k hk => (ofAdj_eq_zero _ _ _).2 (hb i i' h j hj k hk)

-- The pair is regular of degree `1`, the single activity of degree `0`.
private lemma pairGroups_regular : ∀ i, ∀ j ∈ pairGroups i,
    #{k ∈ pairGroups i | k ≠ j ∧ ofAdj pairAdj j k = 1} = ![1, 0] i := by
  intro i j hj
  rw [filter_ofAdj]
  revert i j
  decide

-- The contact values of the groups are `2` and `1`.
private lemma pairGroups_contact : ∀ i, ∀ j ∈ pairGroups i, pairα j = ![2, 1] i := by
  intro i j hj
  fin_cases i <;> simp [pairGroups] at hj <;> rcases hj with rfl | rfl <;> simp [pairα]

-- The members of the groups.
private lemma mem_pairGroups : ∀ i j, j ∈ pairGroups i →
    (i = 0 ∧ j = 0) ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 2) := by
  decide

-- `1 / λ* = 2 / (2 · 2) + 1 / 1` for `λ* = 2/3`.
private lemma pair_lam : 1 / (2 / 3 : ℝ) =
    ∑ i, ((pairGroups i).card : ℝ) / ((![2, 1] : Fin 2 → ℝ) i * ((![1, 0] : Fin 2 → ℕ) i + 1)) := by
  simp [Fin.sum_univ_two, pairGroups]
  norm_num

-- A strategy `(a, b, 2/3, 0)` with `a, b > 0` and `a + b = 1/3` satisfies the hypotheses on `x`
-- for these groups, and gives activity `3` a payoff at least `2/3`.
private lemma pair_hyps {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1 / 3) :
    (∀ j, (∀ i, j ∉ pairGroups i) → (![a, b, 2 / 3, 0] : Fin 4 → ℝ) j = 0) ∧
    (∀ i, ∀ j ∈ pairGroups i, 0 < (![a, b, 2 / 3, 0] : Fin 4 → ℝ) j) ∧
    (∀ i, ∀ j ∈ pairGroups i, (![a, b, 2 / 3, 0] : Fin 4 → ℝ) j +
      ∑ k ∈ pairGroups i with k ≠ j ∧ ofAdj pairAdj j k = 1, (![a, b, 2 / 3, 0] : Fin 4 → ℝ) k =
        2 / 3 / (![2, 1] : Fin 2 → ℝ) i) ∧
    (∀ j, (∀ i, j ∉ pairGroups i) →
      2 / 3 ≤ (weightedConnectivity pairα (ofAdj pairAdj) *ᵥ ![a, b, 2 / 3, 0]) j) := by
  refine ⟨fun j hj => ?_, fun i j hj => ?_, fun i j hj => ?_, fun j hj => ?_⟩
  · fin_cases j
    · exact absurd (by simp [pairGroups]) (hj 0)
    · exact absurd (by simp [pairGroups]) (hj 0)
    · exact absurd (by simp [pairGroups]) (hj 1)
    · rfl
  · rcases mem_pairGroups i j hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [ha, hb]
  · rw [filter_ofAdj]
    rcases mem_pairGroups i j hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [show ({k ∈ pairGroups 0 | k ≠ 0 ∧ pairAdj 0 k = true}) = {1} by decide]
      simp
      linarith
    · rw [show ({k ∈ pairGroups 0 | k ≠ 1 ∧ pairAdj 1 k = true}) = {0} by decide]
      simp
      linarith
    · rw [show ({k ∈ pairGroups 1 | k ≠ 2 ∧ pairAdj 2 k = true}) = ∅ by decide]
      simp
  · fin_cases j
    · exact absurd (by simp [pairGroups]) (hj 0)
    · exact absurd (by simp [pairGroups]) (hj 0)
    · exact absurd (by simp [pairGroups]) (hj 1)
    · simp [mulVec_apply_eq_sum, Fin.sum_univ_four, weightedConnectivity, ofAdj, pairAdj, pairα]
      nlinarith

/-- The uniform choice of item 3 is `(1/6, 1/6, 2/3, 0)`: `λ* / (2 · (1 + 1)) = 1/6` on the
pair, `λ* / (1 · (0 + 1)) = 2/3` on the single activity and `0` off the groups; it is positive
on the groups and solves the equations `x j + ∑_{k ∼ j} x k = λ* / αᵢ`. -/
example : ∃ x : Fin 4 → ℝ, x = ![1 / 6, 1 / 6, 2 / 3, 0] ∧ ∀ i, ∀ j ∈ pairGroups i, 0 < x j ∧
    x j + ∑ k ∈ pairGroups i with k ≠ j ∧ ofAdj pairAdj j k = 1, x k = 2 / 3 / ![2, 1] i := by
  obtain ⟨x, hx0, hx⟩ := (((nash_equilibria pairα (ofAdj pairAdj) pairα_pos
    (ofAdj_isSymm pairAdj_symm) (ofAdj_mem pairAdj) (ofAdj_self pairAdj_self)).2.2.1 2 pairGroups
    ![2, 1] ![1, 0] pairGroups_indep pairGroups_regular pairGroups_contact).2 (2 / 3)
    ⟨0, by simp [pairGroups]⟩ pair_lam).1
  have h0 : x 0 = 1 / 6 := by
    rw [(hx 0 0 (by simp [pairGroups])).1]
    norm_num
  have h1 : x 1 = 1 / 6 := by
    rw [(hx 0 1 (by simp [pairGroups])).1]
    norm_num
  have h2 : x 2 = 2 / 3 := by
    rw [(hx 1 2 (by simp [pairGroups])).1]
    norm_num
  have h3 : x 3 = 0 := hx0 3 fun i => by fin_cases i <;> simp [pairGroups]
  refine ⟨x, funext fun j => ?_, fun i j hj => (hx i j hj).2⟩
  fin_cases j <;> simp [h0, h1, h2, h3]

/-- The uniform choice `(1/6, 1/6, 2/3, 0)` has the group totals `λ* mᵢ / (αᵢ (rᵢ + 1))`, `1/3` on
the pair and `2/3` on the single activity, and is a Nash equilibrium with `2/3` contacts:
activity `3` has the payoff `11/12 ≥ 2/3`. -/
example : ∑ j ∈ pairGroups 0, (![1 / 6, 1 / 6, 2 / 3, 0] : Fin 4 → ℝ) j = 1 / 3 ∧
    ∑ j ∈ pairGroups 1, (![1 / 6, 1 / 6, 2 / 3, 0] : Fin 4 → ℝ) j = 2 / 3 ∧
    (∃ σ : StdSimplex ℝ (Fin 4), ⇑σ.weights = ![1 / 6, 1 / 6, 2 / 3, 0] ∧
      IsNashEquilibrium pairα (ofAdj pairAdj) σ) ∧
    ![1 / 6, 1 / 6, 2 / 3, 0] ⬝ᵥ (weightedConnectivity pairα (ofAdj pairAdj) *ᵥ
      ![1 / 6, 1 / 6, 2 / 3, 0]) = 2 / 3 := by
  obtain ⟨h0, hpos, heq, hout⟩ := pair_hyps (a := 1 / 6) (b := 1 / 6) (by norm_num) (by norm_num)
    (by norm_num)
  obtain ⟨hsum, -, -, hnash⟩ := (((nash_equilibria pairα (ofAdj pairAdj) pairα_pos
    (ofAdj_isSymm pairAdj_symm) (ofAdj_mem pairAdj) (ofAdj_self pairAdj_self)).2.2.1 2 pairGroups
    ![2, 1] ![1, 0] pairGroups_indep pairGroups_regular pairGroups_contact).2 (2 / 3)
    ⟨0, by simp [pairGroups]⟩ pair_lam).2 _ h0 hpos heq
  obtain ⟨hσ, hcontacts, -⟩ := hnash hout
  refine ⟨?_, ?_, hσ, hcontacts⟩
  · rw [hsum 0]
    norm_num [pairGroups]
  · rw [hsum 1]
    norm_num [pairGroups]

/-- The non-uniform choice `(1/4, 1/12, 2/3, 0)`, with the same group totals, is a Nash
equilibrium with `2/3` contacts too. -/
example : (∃ σ : StdSimplex ℝ (Fin 4), ⇑σ.weights = ![1 / 4, 1 / 12, 2 / 3, 0] ∧
    IsNashEquilibrium pairα (ofAdj pairAdj) σ) ∧
    ![1 / 4, 1 / 12, 2 / 3, 0] ⬝ᵥ (weightedConnectivity pairα (ofAdj pairAdj) *ᵥ
      ![1 / 4, 1 / 12, 2 / 3, 0]) = 2 / 3 := by
  obtain ⟨h0, hpos, heq, hout⟩ := pair_hyps (a := 1 / 4) (b := 1 / 12) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨-, -, -, hnash⟩ := (((nash_equilibria pairα (ofAdj pairAdj) pairα_pos
    (ofAdj_isSymm pairAdj_symm) (ofAdj_mem pairAdj) (ofAdj_self pairAdj_self)).2.2.1 2 pairGroups
    ![2, 1] ![1, 0] pairGroups_indep pairGroups_regular pairGroups_contact).2 (2 / 3)
    ⟨0, by simp [pairGroups]⟩ pair_lam).2 _ h0 hpos heq
  obtain ⟨hσ, hcontacts, -⟩ := hnash hout
  exact ⟨hσ, hcontacts⟩

end DomainsTest.Biology.Epidemiology.ActivityNetworkDistancingGame
