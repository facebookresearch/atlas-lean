/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.AncestralSelectionGraph
public import Mathlib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Basic.Countable.Basic
import Mathlib.Algebra.BigOperators.Fin

/-!
# Jump probabilities of the ancestral selection graph

The holding-time rate of the ancestral selection graph is positive, its jump probabilities sum to
one (when the mutation probabilities do), and its expected line count after one event moves down by
at least `1 / 3` once the line count is large.
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.AncestralSelectionGraph

open scoped NNReal ENNReal

instance instCountableASGChannel : Countable ASGChannel := by
  let f : ASGChannel → ℕ ⊕ (ℕ × ℕ) ⊕ (ℕ × Fin 2) ⊕ Unit := fun
    | .branch i => .inl i
    | .coalesce i j => .inr (.inl (i, j))
    | .mutation i a => .inr (.inr (.inl (i, a)))
    | .idle => .inr (.inr (.inr ()))
  refine Function.Injective.countable (f := f) ?_
  intro a b h
  cases a <;> cases b <;> simp_all [f]

instance instCountableASGState : Countable ASGState := by
  refine Function.Injective.countable (f := fun s : ASGState => (s.active, s.nextFresh)) ?_
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  simp_all

instance instMeasurableSingletonClassASGChannel : MeasurableSingletonClass ASGChannel :=
  ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- The ordered pairs `i < j` of labels of a finite set. -/
private def ltPairs (t : Finset ℕ) : Finset (ℕ × ℕ) :=
  (t ×ˢ t).filter (fun p => p.1 < p.2)

private theorem mem_ltPairs {t : Finset ℕ} {p : ℕ × ℕ} :
    p ∈ ltPairs t ↔ p.1 ∈ t ∧ p.2 ∈ t ∧ p.1 < p.2 := by
  simp [ltPairs, and_assoc]

private theorem card_ltPairs (t : Finset ℕ) : (ltPairs t).card = t.card * (t.card - 1) / 2 := by
  classical
  have hswap : ((t ×ˢ t).filter (fun p => p.2 < p.1)).card = (ltPairs t).card := by
    refine Finset.card_nbij' Prod.swap Prod.swap ?_ ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      simp only [ltPairs, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p hp
      rw [Finset.mem_coe] at hp ⊢
      simp only [ltPairs, Finset.mem_filter, Finset.mem_product, Prod.fst_swap,
        Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
    · intro p _
      simp
    · intro p _
      simp
  have hoff : t.offDiag.card =
      (ltPairs t).card + ((t ×ˢ t).filter (fun p => p.2 < p.1)).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext ⟨a, b⟩
      simp only [Finset.mem_offDiag, Finset.mem_union, mem_ltPairs, Finset.mem_filter,
        Finset.mem_product]
      constructor
      · rintro ⟨ha, hb, hab⟩
        rcases lt_or_gt_of_ne hab with h | h
        · exact Or.inl ⟨ha, hb, h⟩
        · exact Or.inr ⟨⟨ha, hb⟩, h⟩
      · rintro (⟨ha, hb, h⟩ | ⟨⟨ha, hb⟩, h⟩)
        · exact ⟨ha, hb, h.ne⟩
        · exact ⟨ha, hb, h.ne'⟩
    · rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ h1 h2
      rw [mem_ltPairs] at h1
      rw [Finset.mem_filter] at h2
      exact absurd h1.2.2 (not_lt.2 h2.2.le)
  rw [Finset.offDiag_card, hswap] at hoff
  have : t.card * (t.card - 1) = t.card * t.card - t.card := Nat.mul_sub_one _ _
  omega

/-- A nonnegative function on event kinds that vanishes off the events possible in `s` sums to
its sum over branching, coalescence of ordered pairs, mutation and idle events. -/
private theorem hasSum_channel (s : ASGState) (F : ASGChannel → ℝ≥0)
    (hb : ∀ i, i ∉ s.active → F (.branch i) = 0)
    (hc : ∀ i j, (i, j) ∉ ltPairs s.active → F (.coalesce i j) = 0)
    (hm : ∀ i a, i ∉ s.active → F (.mutation i a) = 0) :
    HasSum F (∑ i ∈ s.active, F (.branch i) + ∑ p ∈ ltPairs s.active, F (.coalesce p.1 p.2) +
      ∑ i ∈ s.active, ∑ a, F (.mutation i a) + F .idle) := by
  classical
  set A : Finset ASGChannel := s.active.image ASGChannel.branch with hA
  set C : Finset ASGChannel :=
    (ltPairs s.active).image (fun p => ASGChannel.coalesce p.1 p.2) with hC
  set M : Finset ASGChannel :=
    (s.active ×ˢ (Finset.univ : Finset (Fin 2))).image (fun p => ASGChannel.mutation p.1 p.2)
    with hM
  have hB : ∀ e ∉ A ∪ C ∪ M ∪ {ASGChannel.idle}, F e = 0 := by
    intro e he
    simp only [Finset.mem_union, Finset.mem_singleton, not_or] at he
    cases e with
    | branch i =>
      refine hb i fun hi => he.1.1.1 ?_
      exact Finset.mem_image_of_mem _ hi
    | coalesce i j =>
      refine hc i j fun hij => he.1.1.2 ?_
      exact Finset.mem_image_of_mem (fun p : ℕ × ℕ => ASGChannel.coalesce p.1 p.2) hij
    | mutation i a =>
      refine hm i a fun hi => he.1.2 ?_
      have hia : (i, a) ∈ s.active ×ˢ (Finset.univ : Finset (Fin 2)) :=
        Finset.mem_product.2 ⟨hi, Finset.mem_univ a⟩
      exact Finset.mem_image_of_mem (fun p : ℕ × Fin 2 => ASGChannel.mutation p.1 p.2) hia
    | idle => exact absurd rfl he.2
  have dAC : Disjoint A C := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    cases h
  have dAM : Disjoint A M := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    cases h
  have dCM : Disjoint C M := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    rw [Finset.mem_image] at h1 h2
    obtain ⟨_, _, rfl⟩ := h1
    obtain ⟨_, _, h⟩ := h2
    cases h
  have dI : Disjoint (A ∪ C ∪ M) {ASGChannel.idle} := by
    rw [Finset.disjoint_singleton_right]
    simp only [Finset.mem_union, Finset.mem_image, hA, hC, hM]
    rintro ((⟨_, _, h⟩ | ⟨_, _, h⟩) | ⟨_, _, h⟩) <;> cases h
  have e1 : ∑ e ∈ A, F e = ∑ i ∈ s.active, F (.branch i) :=
    Finset.sum_image fun i _ j _ h => ASGChannel.branch.inj h
  have e2 : ∑ e ∈ C, F e = ∑ p ∈ ltPairs s.active, F (.coalesce p.1 p.2) := by
    refine Finset.sum_image fun p _ q _ h => ?_
    simp only [ASGChannel.coalesce.injEq] at h
    exact Prod.ext h.1 h.2
  have e3 : ∑ e ∈ M, F e = ∑ i ∈ s.active, ∑ a, F (.mutation i a) := by
    rw [hM, Finset.sum_image, Finset.sum_product]
    intro p _ q _ h
    simp only [ASGChannel.mutation.injEq] at h
    exact Prod.ext h.1 h.2
  have key : HasSum F (∑ e ∈ A ∪ C ∪ M ∪ {ASGChannel.idle}, F e) :=
    hasSum_sum_of_ne_finset_zero hB
  convert key using 1
  rw [Finset.sum_union dI, Finset.sum_union (Finset.disjoint_union_left.2 ⟨dAM, dCM⟩),
    Finset.sum_union dAC, e1, e2, e3, Finset.sum_singleton]

/-- The event rates in state `s` sum to the holding-time rate. -/
private theorem hasSum_asgEventRate (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (hν : ν 0 + ν 1 = 1)
    (s : ASGState) : HasSum (asgEventRate σ ϑ ν s) (asgStepRate σ ϑ s) := by
  classical
  have h := hasSum_channel s (asgEventRate σ ϑ ν s)
    (fun i hi => by simp [asgEventRate, hi])
    (fun i j hij => by
      rw [mem_ltPairs] at hij
      simp only [asgEventRate]
      exact ite_eq_right_iff.2 fun h => absurd h hij)
    (fun i a hi => by simp [asgEventRate, hi])
  convert h using 1
  have e1 : ∑ i ∈ s.active, asgEventRate σ ϑ ν s (.branch i) = s.active.card * σ := by
    rw [Finset.sum_congr rfl fun i hi => (by simp [asgEventRate, hi] :
      asgEventRate σ ϑ ν s (.branch i) = σ)]
    simp
  have e2 : ∑ p ∈ ltPairs s.active, asgEventRate σ ϑ ν s (.coalesce p.1 p.2) =
      ((s.active.card * (s.active.card - 1) / 2 : ℕ) : ℝ≥0) := by
    rw [Finset.sum_congr rfl fun p hp => (by
      rw [mem_ltPairs] at hp
      simp [asgEventRate, hp] : asgEventRate σ ϑ ν s (.coalesce p.1 p.2) = 1)]
    simp [card_ltPairs]
  have e3 : ∑ i ∈ s.active, ∑ a, asgEventRate σ ϑ ν s (.mutation i a) = s.active.card * ϑ := by
    rw [Finset.sum_congr rfl fun i hi => (by
      simp [asgEventRate, hi, Fin.sum_univ_two, ← mul_add, hν] :
        ∑ a, asgEventRate σ ϑ ν s (.mutation i a) = ϑ)]
    simp
  rw [e1, e2, e3]
  simp only [asgStepRate, asgEventRate]
  split_ifs with hf
  · rw [asgFrozen, asgTotalRate] at hf
    rw [hf, zero_add]
  · rw [asgTotalRate, add_zero]

/-- **The holding-time rate is positive.** For all `σ, ϑ ≥ 0` and every state `s`, the
holding-time rate `asgStepRate σ ϑ s` is positive: it is the total event rate when that is
nonzero, and `1` once the graph is frozen.

Source: derived here. -/
theorem asgStepRate_pos (σ ϑ : ℝ≥0) (s : ASGState) : 0 < asgStepRate σ ϑ s := by
  unfold asgStepRate
  split_ifs with h
  · exact one_pos
  · exact pos_iff_ne_zero.2 h

/-- **The jump probabilities sum to one.** For `σ, ϑ ≥ 0`, mutation probabilities `ν` with
`ν 0 + ν 1 = 1` and every state `s`, the jump probabilities `asgJumpProb σ ϑ ν s e`, over all event
kinds `e`, sum to `1`.

Source: derived here. -/
theorem hasSum_asgJumpProb (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (hν : ν 0 + ν 1 = 1) (s : ASGState) :
    HasSum (fun e => asgJumpProb σ ϑ ν s e) 1 := by
  have h := (hasSum_asgEventRate σ ϑ ν hν s).div_const (asgStepRate σ ϑ s)
  rw [div_self (asgStepRate_pos σ ϑ s).ne'] at h
  exact h

/-- **Jump law of the ancestral selection graph.** For `σ, ϑ ≥ 0`, mutation probabilities `ν` with
`ν 0 + ν 1 = 1` and a state `s`, the probability mass function on event kinds that gives each kind
`e` its jump probability `asgJumpProb σ ϑ ν s e`, the law of the next event in state `s`.

Source: introduced here, for the ancestral selection graph of E. Baake and A. Wakolbinger, "Lines
of descent under selection", J. Stat. Phys. 172 (2018), 156–174,
https://doi.org/10.1007/s10955-017-1921-9, Section 3. -/
noncomputable def asgJumpPMF (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (hν : ν 0 + ν 1 = 1)
    (s : ASGState) : PMF ASGChannel :=
  ⟨fun e => (asgJumpProb σ ϑ ν s e : ℝ≥0∞), ENNReal.hasSum_coe.2 (hasSum_asgJumpProb σ ϑ ν hν s)⟩

/-- **Masses of the jump law.** The jump law in state `s` gives each event kind `e` the mass
`asgJumpProb σ ϑ ν s e`.

Source: derived here. -/
theorem asgJumpPMF_apply (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (hν : ν 0 + ν 1 = 1) (s : ASGState)
    (e : ASGChannel) : asgJumpPMF σ ϑ ν hν s e = (asgJumpProb σ ϑ ν s e : ℝ≥0∞) :=
  rfl

/-- **One event adds at most one line.** For every state `s` and event kind `e`, the number of
active lines after updating `s` by `e` is at most one more than in `s`.

Source: derived here. -/
theorem card_asgUpdate_le (s : ASGState) (e : ASGChannel) :
    (asgUpdate s e).active.card ≤ s.active.card + 1 := by
  cases e with
  | branch i =>
    dsimp only [asgUpdate]
    split_ifs with hi
    · have h1 := Finset.card_insert_le (s.nextFresh + 1) (insert s.nextFresh (s.active.erase i))
      have h2 := Finset.card_insert_le s.nextFresh (s.active.erase i)
      have h3 := Finset.card_erase_of_mem hi
      have h4 := Finset.card_pos.2 ⟨i, hi⟩
      dsimp only
      omega
    · omega
  | coalesce i j =>
    dsimp only [asgUpdate]
    split_ifs with h
    · have h1 := Finset.card_insert_le s.nextFresh ((s.active.erase i).erase j)
      have h2 := Finset.card_erase_le (s := s.active.erase i) (a := j)
      have h3 := Finset.card_erase_le (s := s.active) (a := i)
      dsimp only
      omega
    · omega
  | mutation i a => exact Nat.le_succ _
  | idle => exact Nat.le_succ _

/-- Coalescence of two distinct active lines lowers the line count by at least one. -/
private theorem card_asgUpdate_coalesce {s : ASGState} {i j : ℕ} (hi : i ∈ s.active)
    (hj : j ∈ s.active) (hij : i < j) :
    (asgUpdate s (.coalesce i j)).active.card + 1 ≤ s.active.card := by
  have hne : i ≠ j := hij.ne
  have hj' : j ∈ s.active.erase i := Finset.mem_erase.2 ⟨hne.symm, hj⟩
  simp only [asgUpdate, hi, hj, ne_eq, hne, not_false_eq_true, and_self, ↓reduceIte]
  have h1 := Finset.card_insert_le s.nextFresh ((s.active.erase i).erase j)
  have h2 := Finset.card_erase_of_mem hj'
  have h3 := Finset.card_erase_of_mem hi
  have h4 := Finset.card_pos.2 ⟨j, hj'⟩
  omega

/-- **Drift level of the line count.** For `σ, ϑ ≥ 0`, the line count
`max 2 (⌈4σ + ϑ⌉ + 1)`, above which the expected line count after one event is at least `1 / 3`
lower (`asgJump_drift`).

Source: introduced here, for the finiteness of the line count of the ancestral selection graph of
E. Baake and A. Wakolbinger, "Lines of descent under selection", J. Stat. Phys. 172 (2018),
156–174, https://doi.org/10.1007/s10955-017-1921-9, Section 3. -/
noncomputable def asgDriftLevel (σ ϑ : ℝ≥0) : ℕ :=
  max 2 (⌈(4 * σ + ϑ : ℝ≥0)⌉₊ + 1)

/-- **The line count drifts down above the drift level.** Let `σ, ϑ ≥ 0` and let `ν` be mutation
probabilities with `ν 0 + ν 1 = 1`. In every state `s` with at least `asgDriftLevel σ ϑ` active
lines, the expected number of active lines after one event drawn from the jump law, plus `1 / 3`,
is at most the number of active lines of `s`.

Source: derived here. -/
theorem asgJump_drift (σ ϑ : ℝ≥0) (ν : Fin 2 → ℝ≥0) (hν : ν 0 + ν 1 = 1) (s : ASGState)
    (hs : asgDriftLevel σ ϑ ≤ s.active.card) :
    (∑' e, asgJumpPMF σ ϑ ν hν s e * ((asgUpdate s e).active.card : ℝ≥0∞)) + 3⁻¹ ≤
      (s.active.card : ℝ≥0∞) := by
  classical
  set k := s.active.card with hk
  obtain ⟨hk2, hceil⟩ := max_le_iff.1 hs
  have hk1 : 1 ≤ k := le_trans one_le_two hk2
  -- the coalescence rate `k * (k - 1) / 2` is positive, so the graph is not frozen
  have hC2 : 2 * (k * (k - 1) / 2) = k * (k - 1) :=
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self k)
  have hkk : 2 * 1 ≤ k * (k - 1) := Nat.mul_le_mul hk2 (by omega)
  have hCpos : 0 < k * (k - 1) / 2 := by omega
  have hTpos : 0 < asgTotalRate σ ϑ k := by
    unfold asgTotalRate
    have : (0 : ℝ≥0) < ((k * (k - 1) / 2 : ℕ) : ℝ≥0) := by exact_mod_cast hCpos
    exact lt_of_lt_of_le this (le_add_right (le_add_left le_rfl))
  have hnf : ¬ asgFrozen σ ϑ s := fun h => hTpos.ne' h
  have hstep : asgStepRate σ ϑ s = asgTotalRate σ ϑ k := by
    simp only [asgStepRate, hnf, ↓reduceIte, hk]
  set T := asgTotalRate σ ϑ k with hT
  -- the expected line count, as a sum in `ℝ≥0`
  set G : ASGChannel → ℝ≥0 := fun e => asgJumpProb σ ϑ ν s e * (asgUpdate s e).active.card
    with hG
  have hGs := hasSum_channel s G
    (fun i hi => by simp [hG, asgJumpProb, asgEventRate, hi])
    (fun i j hij => by
      rw [mem_ltPairs] at hij
      have : asgEventRate σ ϑ ν s (.coalesce i j) = 0 := by
        simp only [asgEventRate]
        exact ite_eq_right_iff.2 fun h => absurd h hij
      simp [hG, asgJumpProb, this])
    (fun i a hi => by simp [hG, asgJumpProb, asgEventRate, hi])
  set V := ∑ i ∈ s.active, G (.branch i) + ∑ p ∈ ltPairs s.active, G (.coalesce p.1 p.2) +
      ∑ i ∈ s.active, ∑ a, G (.mutation i a) + G .idle with hV
  have htsum : ∑' e, asgJumpPMF σ ϑ ν hν s e * ((asgUpdate s e).active.card : ℝ≥0∞) =
      (V : ℝ≥0∞) := by
    rw [← (ENNReal.hasSum_coe.2 hGs).tsum_eq]
    congr 1
  -- termwise bounds
  have hb : ∀ i ∈ s.active, G (.branch i) ≤ σ / T * ((k : ℝ≥0) + 1) := by
    intro i hi
    have hc : ((asgUpdate s (.branch i)).active.card : ℝ≥0) ≤ (k : ℝ≥0) + 1 := by
      exact_mod_cast card_asgUpdate_le s (.branch i)
    simp only [hG, asgJumpProb, hstep, asgEventRate, hi, ↓reduceIte]
    exact mul_le_mul_right hc _
  have hcoal : ∀ p ∈ ltPairs s.active, G (.coalesce p.1 p.2) ≤ 1 / T * ((k - 1 : ℕ) : ℝ≥0) := by
    intro p hp
    rw [mem_ltPairs] at hp
    have hc : ((asgUpdate s (.coalesce p.1 p.2)).active.card : ℝ≥0) ≤ ((k - 1 : ℕ) : ℝ≥0) := by
      have := card_asgUpdate_coalesce hp.1 hp.2.1 hp.2.2
      exact_mod_cast (by omega : (asgUpdate s (.coalesce p.1 p.2)).active.card ≤ k - 1)
    simp only [hG, asgJumpProb, hstep, asgEventRate, hp, and_self, ↓reduceIte]
    exact mul_le_mul_right hc _
  have hmut : ∀ i ∈ s.active, ∑ a, G (.mutation i a) = ϑ / T * k := by
    intro i hi
    simp only [hG, asgJumpProb, hstep, asgEventRate, hi, ↓reduceIte, Fin.sum_univ_two]
    change ϑ * ν 0 / T * k + ϑ * ν 1 / T * k = ϑ / T * k
    rw [← add_mul, ← add_div, ← mul_add, hν, mul_one]
  have hidle : G .idle = 0 := by
    simp [hG, asgJumpProb, asgEventRate, hnf]
  have hVle : V ≤ k * (σ / T * ((k : ℝ≥0) + 1)) +
      ((k * (k - 1) / 2 : ℕ) : ℝ≥0) * (1 / T * ((k - 1 : ℕ) : ℝ≥0)) + k * (ϑ / T * k) := by
    rw [hV, hidle, add_zero, Finset.sum_congr rfl hmut]
    refine add_le_add (add_le_add ?_ ?_) ?_
    · refine (Finset.sum_le_sum hb).trans ?_
      simp [hk]
    · refine (Finset.sum_le_sum hcoal).trans ?_
      simp [card_ltPairs, hk]
    · simp [hk]
  -- the arithmetic
  have hreal : (V : ℝ) + 3⁻¹ ≤ k := by
    have hceil' : 4 * (σ : ℝ) + ϑ + 1 ≤ k := by
      have h1 := NNReal.coe_le_coe.2 (Nat.le_ceil (4 * σ + ϑ))
      have h2 : ((⌈(4 * σ + ϑ : ℝ≥0)⌉₊ + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hceil
      push_cast at h1 h2
      linarith
    have hC2' : (2 : ℝ) * ((k * (k - 1) / 2 : ℕ) : ℝ) = k * ((k : ℝ) - 1) := by
      have := congrArg (Nat.cast (R := ℝ)) hC2
      push_cast [Nat.cast_sub hk1] at this
      linarith
    have hTr : (T : ℝ) = k * σ + ((k * (k - 1) / 2 : ℕ) : ℝ) + k * ϑ := by
      simp [hT, asgTotalRate]
    have hTpos' : (0 : ℝ) < T := by exact_mod_cast hTpos
    have hVle' := NNReal.coe_le_coe.2 hVle
    push_cast at hVle'
    rw [NNReal.coe_sub (by exact_mod_cast hk1), NNReal.coe_natCast, NNReal.coe_one] at hVle'
    refine le_trans (add_le_add hVle' le_rfl) ?_
    set c : ℝ := ((k * (k - 1) / 2 : ℕ) : ℝ)
    set x : ℝ := (k : ℝ)
    have hx : 0 ≤ x := Nat.cast_nonneg _
    have key : x * σ * (x + 1) + c * (x - 1) + x * ϑ * x + (T : ℝ) / 3 ≤ x * T := by
      rw [hTr]
      nlinarith [mul_nonneg hx (by linarith : (0 : ℝ) ≤ x - 1 - 4 * σ - ϑ)]
    have heq : x * (σ / T * (x + 1)) + c * (1 / T * (x - 1)) + x * (ϑ / T * x) + 3⁻¹ =
        (x * σ * (x + 1) + c * (x - 1) + x * ϑ * x + (T : ℝ) / 3) / T := by
      field_simp
    rw [heq, div_le_iff₀ hTpos']
    exact key
  rw [htsum]
  have h3 : ((3⁻¹ : ℝ≥0) : ℝ≥0∞) = 3⁻¹ := by
    rw [ENNReal.coe_inv (by norm_num), ENNReal.coe_ofNat]
  rw [← h3, ← ENNReal.coe_natCast, ← ENNReal.coe_add, ENNReal.coe_le_coe, ← NNReal.coe_le_coe]
  push_cast
  exact hreal

/-- **The holding-time rate is bounded by the line count.** For all `σ, ϑ ≥ 0`, every state `s`
and every `k` at least the number of active lines of `s`, the holding-time rate of `s` is at most
`1` plus the total event rate `asgTotalRate σ ϑ k` with `k` lines.

Source: derived here. -/
theorem asgStepRate_le (σ ϑ : ℝ≥0) (s : ASGState) (k : ℕ) (hs : s.active.card ≤ k) :
    asgStepRate σ ϑ s ≤ 1 + asgTotalRate σ ϑ k := by
  unfold asgStepRate
  split_ifs
  · exact le_self_add
  · refine le_add_left ?_
    unfold asgTotalRate
    have h1 : s.active.card * (s.active.card - 1) / 2 ≤ k * (k - 1) / 2 :=
      Nat.div_le_div_right (Nat.mul_le_mul hs (Nat.sub_le_sub_right hs 1))
    have h2 : (s.active.card : ℝ≥0) ≤ k := by exact_mod_cast hs
    have h3 : ((s.active.card * (s.active.card - 1) / 2 : ℕ) : ℝ≥0) ≤
        ((k * (k - 1) / 2 : ℕ) : ℝ≥0) := by exact_mod_cast h1
    gcongr

end Domains.Biology.PopulationGenetics.AncestralSelectionGraph
