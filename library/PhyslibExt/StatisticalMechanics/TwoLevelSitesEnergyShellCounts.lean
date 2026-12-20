/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Nat.Choose.Basic
public import MathlibExt.Data.Finset.PowersetCardOverlap
public import PhyslibExt.Chemistry.FiniteEnsembles

/-!

# Computing the energy-shell counts of two-level sites

## i. Overview

`N` labeled sites each have occupancy `0` or `1`, with site energies `0` and `ε`
(`Chemistry.FiniteEnsembles.twoLevelEnergy ε`) and additive total energy. A descending in-place
integer algorithm on one row of `N + 1` cells computes, for every `r ≤ N`, the number of
configurations of total energy `r * ε`, which is `N.choose r`.

The declarations keep the names they had as wanted statements, so that their pages stay linked.

## ii. Key results

- `WantedExt.StatisticalMechanics.twoLevelSites_energyShell_counts`: the algorithm's invariants
  and output, and the energy-shell counts.

## iii. Table of contents

- A. The site model and the counting algorithm
- B. Proof of the energy-shell counts

-/

@[expose] public section

open scoped BigOperators

namespace WantedExt.StatisticalMechanics

/-!

## A. The site model and the counting algorithm

-/

/-- **Total energy of `N` two-level sites.** The additive total energy of the configuration `x`,
summing the single-site energies `Chemistry.FiniteEnsembles.twoLevelEnergy ε` over the `N`
labeled sites. -/
noncomputable def totalEnergySites {N : ℕ} (ε : ℝ) (x : Fin N → Fin 2) : ℝ :=
  ∑ i, Chemistry.FiniteEnsembles.twoLevelEnergy ε (x i)

/-- **Number of excited sites.** The number of sites with occupancy `1` in the configuration `x`. -/
def numExcitedSites {N : ℕ} (x : Fin N → Fin 2) : ℕ :=
  (Finset.univ.filter fun i => x i = 1).card

/-- **Energy-shell count.** The number of configurations of `N` sites with total energy `r * ε`. -/
noncomputable def energyShellCard (N : ℕ) (ε : ℝ) (r : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin N → Fin 2 => totalEnergySites ε x = (r : ℝ) * ε).card

/-- **Ones-shell count.** The number of length-`N` binary strings with exactly `r` ones. -/
def onesShellCard (N r : ℕ) : ℕ :=
  (Finset.univ.filter fun x : Fin N → Fin 2 => numExcitedSites x = r).card

/-- **Initial counting array.** `a[0] = 1` and `a[r] = 0` for `1 ≤ r ≤ N`: the empty configuration
is the unique length-`0` string with `0` ones. -/
def initCounts (N : ℕ) : Fin (N + 1) → ℕ :=
  fun r => if r.val = 0 then 1 else 0

/-- **Predecessor index.** The array index `r - 1` for `1 ≤ r`. -/
def predIndex {N : ℕ} (r : Fin (N + 1)) (h : 1 ≤ r.val) : Fin (N + 1) :=
  ⟨r.val - 1, Nat.lt_trans (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.one_pos h) Nat.one_pos) r.isLt⟩

/-- **One descending sweep.** `sweepDescend N a K` updates the row `a` in place at the indices
`j = K, K - 1, …, 1`, in this order, skipping any `j > N`: each such entry becomes its current value
plus the current entry at index `j - 1`. Index `0` is never touched. -/
def sweepDescend (N : ℕ) (a : Fin (N + 1) → ℕ) : ℕ → (Fin (N + 1) → ℕ)
  | 0 => a
  | k + 1 =>
    if h : k + 1 < N + 1 then
      let r : Fin (N + 1) := ⟨k + 1, h⟩
      let rPred : Fin (N + 1) := ⟨k, Nat.lt_of_succ_lt h⟩
      sweepDescend N (Function.update a r (a r + a rPred)) k
    else
      sweepDescend N a k

/-- **One site update.** For site `m < N`, sweep indices `m + 1, …, 1` downwards; later sites leave
the array unchanged. -/
def stepCounts (N : ℕ) (a : Fin (N + 1) → ℕ) (m : ℕ) : Fin (N + 1) → ℕ :=
  if m < N then sweepDescend N a (m + 1) else a

/-- **Full run.** The array after `m` sites: the initial array updated once per site below `N`. -/
def runCounts (N : ℕ) : ℕ → (Fin (N + 1) → ℕ)
  | 0 => initCounts N
  | m + 1 => stepCounts N (runCounts N m) m

/-!

## B. Proof of the energy-shell counts

-/

/- The total energy of a configuration is its number of excited sites times `ε`. -/
private lemma totalEnergySites_eq {N : ℕ} (ε : ℝ) (x : Fin N → Fin 2) :
    totalEnergySites ε x = (numExcitedSites x : ℝ) * ε := by
  have h (j : Fin 2) :
      Chemistry.FiniteEnsembles.twoLevelEnergy ε j = ((if j = 1 then 1 else 0 : ℕ) : ℝ) * ε := by
    fin_cases j <;> simp
  simp only [totalEnergySites, numExcitedSites, h, Finset.card_filter, Nat.cast_sum,
    Finset.sum_mul]

/- A descending sweep reads only old entries: it adds the old entry at `r - 1` to the entry at
each `1 ≤ r ≤ k` and leaves the other entries unchanged. -/
private lemma sweepDescend_apply {N : ℕ} (k : ℕ) (a : Fin (N + 1) → ℕ) (r : Fin (N + 1)) :
    sweepDescend N a k r =
      if h : 1 ≤ r.val ∧ r.val ≤ k then a r + a (predIndex r h.1) else a r := by
  induction k generalizing a with
  | zero =>
    rw [dite_eq_right (by omega)]
    rfl
  | succ k ih =>
    by_cases hk : k + 1 < N + 1
    · simp only [sweepDescend, dite_eq_left hk]
      rw [ih]
      by_cases hr : 1 ≤ r.val ∧ r.val ≤ k
      · have hne : r ≠ ⟨k + 1, hk⟩ := fun h => by rw [Fin.ext_iff] at h; simp at h; omega
        have hne' : predIndex r hr.1 ≠ ⟨k + 1, hk⟩ := fun h => by
          rw [Fin.ext_iff] at h; simp [predIndex] at h; omega
        rw [dite_eq_left hr, dite_eq_left ⟨hr.1, by omega⟩, Function.update_of_ne hne,
          Function.update_of_ne hne']
      · rw [dite_eq_right hr]
        by_cases hr' : r.val = k + 1
        · have hreq : r = ⟨k + 1, hk⟩ := Fin.ext hr'
          have hpred : predIndex r (by omega) = ⟨k, Nat.lt_of_succ_lt hk⟩ :=
            Fin.ext (by simp [predIndex, hr'])
          rw [dite_eq_left ⟨by omega, by omega⟩, hpred, hreq, Function.update_self]
        · have hne : r ≠ ⟨k + 1, hk⟩ := fun h => hr' (by rw [h])
          rw [dite_eq_right (by omega), Function.update_of_ne hne]
    · simp only [sweepDescend, dite_eq_right hk]
      rw [ih]
      have hlt := r.isLt
      by_cases hr : 1 ≤ r.val ∧ r.val ≤ k
      · rw [dite_eq_left hr, dite_eq_left ⟨hr.1, by omega⟩]
      · rw [dite_eq_right hr, dite_eq_right (by omega)]

/- The binary strings of length `m` with `r` ones correspond to the `r`-element subsets of their
positions. -/
private lemma onesShellCard_eq_choose (m r : ℕ) : onesShellCard m r = m.choose r := by
  classical
  unfold onesShellCard numExcitedSites
  rw [show m.choose r = (Finset.univ : Finset (Fin m)).card.choose r by simp,
    ← Finset.card_powersetCard]
  refine Finset.card_nbij' (fun x => Finset.univ.filter fun i => x i = 1)
    (fun s i => if i ∈ s then 1 else 0) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.mem_coe, Finset.mem_filter] at hx
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hx.2⟩
  · intro s hs
    rw [Finset.mem_coe, Finset.mem_powersetCard] at hs
    rw [Finset.mem_coe, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [← hs.2]
    congr 1
    ext i
    by_cases hi : i ∈ s <;> simp [hi]
  · intro x _
    funext i
    rcases Fin.exists_fin_two.mp ⟨x i, rfl⟩ with h | h <;> simp [h]
  · intro s _
    ext i
    by_cases hi : i ∈ s <;> simp [hi]

/- After `m ≤ N` sites, entry `r` of the array is `m.choose r`. -/
private lemma runCounts_eq_choose {N : ℕ} (m : ℕ) (hm : m ≤ N) (r : Fin (N + 1)) :
    runCounts N m r = m.choose r.val := by
  induction m generalizing r with
  | zero =>
    simp only [runCounts, initCounts]
    rcases Nat.eq_zero_or_pos r.val with h | h
    · simp [h]
    · rw [ite_eq_right (by omega), Nat.choose_eq_zero_of_lt (by omega)]
  | succ m ih =>
    have hmN : m < N := by omega
    simp only [runCounts, stepCounts, ite_eq_left hmN]
    rw [sweepDescend_apply]
    by_cases hr : 1 ≤ r.val ∧ r.val ≤ m + 1
    · rw [dite_eq_left hr, ih (by omega), ih (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, r.val = k + 1 := ⟨r.val - 1, by omega⟩
      simp only [predIndex, hk, Nat.add_sub_cancel]
      rw [Nat.choose_succ_succ', add_comm]
    · rw [dite_eq_right hr, ih (by omega)]
      rcases Nat.eq_zero_or_pos r.val with h | h
      · simp [h]
      · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.choose_eq_zero_of_lt (by omega)]

/- For `ε > 0`, the configurations of total energy `r * ε` are those with `r` excited sites. -/
private lemma energyShellCard_eq {N : ℕ} {ε : ℝ} (hε : 0 < ε) (r : ℕ) :
    energyShellCard N ε r = onesShellCard N r := by
  unfold energyShellCard onesShellCard
  congr 1
  refine Finset.filter_congr fun x _ => ?_
  rw [totalEnergySites_eq, mul_left_inj' hε.ne', Nat.cast_inj]

/-- **Computing the energy-shell counts of two-level sites.** For `N` labeled sites with
occupancies `0` or `1`, site energies `0` and `ε > 0`
(`Chemistry.FiniteEnsembles.twoLevelEnergy`) and additive total energy, the descending in-place
integer algorithm computes the energy-shell counts. Starting from `a[0] = 1` and `a[r] = 0` for
`1 ≤ r ≤ N`, each round `m = 0, …, N - 1` replaces `a[r]` by `a[r] + a[r - 1]` for
`r = m + 1, …, 1` in descending order, leaving `a[0]` unchanged, using a single row. Each round
reads only old entries: for every array `a` and every `m < N`, the round leaves `a[0]` and every
`a[r]` with `r > m + 1` unchanged and sets `a[r]` to the old `a[r] + a[r - 1]` for `1 ≤ r ≤ m + 1`.
After `m` sites, entry `r` counts the length-`m` binary strings with exactly `r` ones and is zero
for `r > m`; the output is `a[r] = N.choose r`, the number of configurations of total energy
`r * ε`, including the single empty configuration when `N = 0`. A configuration with `k` excited
sites has total energy `k * ε`, and for every natural number `r`, including `r > N`, the
configurations of total energy `r * ε` are exactly as many as the length-`N` binary strings with
exactly `r` ones. The closed-form recurrence is
the binomial recursion `Nat.choose_succ_succ`; the choice of excited positions is the
fixed-size-subset count `Finset.card_filter_powersetCard_inter_eq_choose`.

Sources: David Tong, Statistical Physics, §1.2.3, "An Example: The Two State System", for the
site model, total energy and choice of excited positions; NIST Digital Library of Mathematical
Functions, §26.3(iii), equation (26.3.5), for the recurrence. -/
public theorem twoLevelSites_energyShell_counts (N : ℕ) (ε : ℝ) (hε : 0 < ε) :
  (∀ x : Fin N → Fin 2, totalEnergySites ε x = (numExcitedSites x : ℝ) * ε) ∧
  (runCounts N 0 ⟨0, Nat.zero_lt_succ N⟩ = 1 ∧
    ∀ r : Fin (N + 1), 1 ≤ r.val → runCounts N 0 r = 0) ∧
  (∀ (a : Fin (N + 1) → ℕ) (m : ℕ), m < N →
    (stepCounts N a m ⟨0, Nat.zero_lt_succ N⟩ = a ⟨0, Nat.zero_lt_succ N⟩ ∧
    (∀ (r : Fin (N + 1)) (h1 : 1 ≤ r.val), r.val ≤ m + 1 →
      stepCounts N a m r = a r + a (predIndex r h1)) ∧
    (∀ r : Fin (N + 1), m + 1 < r.val → stepCounts N a m r = a r))) ∧
  (∀ (m : ℕ), m ≤ N → ∀ r : Fin (N + 1),
    runCounts N m r = onesShellCard m r.val ∧
    (m < r.val → runCounts N m r = 0)) ∧
  (∀ r : Fin (N + 1), runCounts N N r = N.choose r.val) ∧
  (∀ r : ℕ, energyShellCard N ε r = onesShellCard N r) ∧
  (∀ r : Fin (N + 1), runCounts N N r = energyShellCard N ε r.val) := by
  refine ⟨totalEnergySites_eq ε, ⟨rfl, fun r hr => ?_⟩, fun a m hm => ?_, fun m hm r => ?_,
    fun r => runCounts_eq_choose N le_rfl r, energyShellCard_eq hε, fun r => ?_⟩
  · simp only [runCounts, initCounts]
    rw [ite_eq_right (by omega)]
  · simp only [stepCounts, ite_eq_left hm]
    refine ⟨?_, fun r h1 hr => ?_, fun r hr => ?_⟩
    · rw [sweepDescend_apply, dite_eq_right (by simp)]
    · rw [sweepDescend_apply, dite_eq_left ⟨h1, hr⟩]
    · rw [sweepDescend_apply, dite_eq_right (by omega)]
  · rw [runCounts_eq_choose m hm, onesShellCard_eq_choose]
    exact ⟨rfl, fun h => Nat.choose_eq_zero_of_lt h⟩
  · rw [energyShellCard_eq hε, onesShellCard_eq_choose, runCounts_eq_choose N le_rfl]

end WantedExt.StatisticalMechanics
