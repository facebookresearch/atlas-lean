/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Distributed.AsynchronousConvergence
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Tests for the asynchronous convergence theorem

* Without the hypothesis on update times the theorem is false. In a one-node history of the model,
  the computations take the intervals `[1 - 2⁻¹ ^ k, 1 - 2⁻¹ ^ (k + 1))` for `k ≥ 0` and then
  `[k + 1, k + 2)`. They accumulate from the left at time `1`, where the model constrains nothing:
  every window `(s, 1]` with `s < 1` holds an update. So the buffer can hold `0` before time `1`
  and `1` from time `1` on. With `f` the identity and every `X^k = {0}`, Assumption B holds and the
  initial buffer lies in `X^0`, yet the buffer does not converge to `0`. This history has
  infinitely many updates before time `1`.
* Updates cannot accumulate from the right in the model: a schedule cannot contain the
  computations `[1 + 2⁻¹ ^ (k + 1), 1 + 2⁻¹ ^ k)` for all `k ≥ 0`, since the activity covering
  time `1` would overlap them.
* The theorem applies to the one-node history with the computations `[k, k + 1)`.
-/

open Cslib.Distributed.TotallyAsynchronousIteration Filter Topology

namespace CSLibExtTest.Computability.Distributed.AsynchronousConvergenceTests

/-- The left endpoints `1 - 2⁻¹ ^ k`, increasing to `1`. -/
noncomputable def leftEnd (k : ℕ) : ℝ := 1 - (2⁻¹ : ℝ) ^ k

theorem leftEnd_strictMono : StrictMono leftEnd := fun a b hab => by
  have := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 2⁻¹) (by norm_num) hab
  unfold leftEnd
  linarith

theorem leftEnd_nonneg (k : ℕ) : 0 ≤ leftEnd k := by
  have := pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num : (2⁻¹ : ℝ) ≤ 1) (n := k)
  unfold leftEnd
  linarith

theorem leftEnd_lt_one (k : ℕ) : leftEnd k < 1 := by
  have := pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) k
  unfold leftEnd
  linarith

theorem exists_lt_leftEnd {s : ℝ} (hs : s < 1) : ∃ k, s < leftEnd k := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hs) (by norm_num : (2⁻¹ : ℝ) < 1)
  exact ⟨k, by unfold leftEnd; linarith⟩

theorem exists_mem_Ico_leftEnd {t : ℝ} (ht : 0 ≤ t) (ht1 : t < 1) :
    ∃ k, leftEnd k ≤ t ∧ t < leftEnd (k + 1) := by
  classical
  have hex : ∃ k, t < leftEnd k := exists_lt_leftEnd ht1
  have hspec := Nat.find_spec hex
  have h0 : Nat.find hex ≠ 0 := by
    intro h
    rw [h] at hspec
    simp only [leftEnd, pow_zero, sub_self] at hspec
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0
  refine ⟨k, le_of_not_gt fun hlt => Nat.find_min hex (by omega : k < Nat.find hex) hlt, ?_⟩
  rw [hk] at hspec
  exact hspec

/-- One node computing on `[leftEnd k, leftEnd (k + 1))` for `k ≥ 0`, then on `[k + 1, k + 2)`. -/
noncomputable def leftSchedule : Schedule 1 := fun _ =>
  Set.range (fun k : ℕ => (Activity.compute, leftEnd k, leftEnd (k + 1))) ∪
    Set.range (fun k : ℕ => (Activity.compute, (k : ℝ) + 1, (k : ℝ) + 2))

/-- No transmissions. -/
def noTransmissions (n : ℕ) : TransmissionIntervals n := fun _ _ => ∅

/-- The buffer holds `0` before time `1` and `1` from time `1` on. -/
noncomputable def leftHistory : BufferHistory Unit 1 := fun t _ _ => if t < 1 then 0 else 1

theorem isSchedule_leftSchedule : IsSchedule 1 leftSchedule := by
  refine ⟨?_, fun _ => ?_, fun _ t ht => ?_⟩
  · rintro _ _ (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨leftEnd_nonneg k, leftEnd_strictMono (Nat.lt_succ_self k)⟩
    · exact ⟨by positivity, by linarith⟩
  · refine Set.PairwiseDisjoint.union ?_ ?_ ?_
    · rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ hne
      have hkk : k ≠ k' := fun h => hne (by rw [h])
      refine Set.disjoint_left.mpr fun t ht ht' => ?_
      rcases lt_or_gt_of_ne hkk with h | h
      · exact absurd ht'.1 (not_le.mpr (ht.2.trans_le
          (leftEnd_strictMono.monotone (Nat.succ_le_of_lt h))))
      · exact absurd ht.1 (not_le.mpr (ht'.2.trans_le
          (leftEnd_strictMono.monotone (Nat.succ_le_of_lt h))))
    · rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ hne
      have hkk : k ≠ k' := fun h => hne (by rw [h])
      refine Set.disjoint_left.mpr fun t ht ht' => ?_
      have h1 := ht.1
      have h2 := ht.2
      have h3 := ht'.1
      have h4 := ht'.2
      dsimp only at h1 h2 h3 h4
      rcases lt_or_gt_of_ne hkk with h | h
      · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast Nat.succ_le_of_lt h
        linarith
      · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
        linarith
    · rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ -
      refine Set.disjoint_left.mpr fun t ht ht' => ?_
      have h1 : t < 1 := ht.2.trans (leftEnd_lt_one (k + 1))
      have h2 := ht'.1
      dsimp only at h2
      have : (0 : ℝ) ≤ k' := Nat.cast_nonneg k'
      linarith
  · rcases lt_or_ge t 1 with h1 | h1
    · obtain ⟨k, hk1, hk2⟩ := exists_mem_Ico_leftEnd ht h1
      exact ⟨_, Or.inl ⟨k, rfl⟩, hk1, hk2⟩
    · refine ⟨_, Or.inr ⟨⌊t - 1⌋₊, rfl⟩, ?_, ?_⟩
      · have := Nat.floor_le (sub_nonneg.mpr h1)
        show (⌊t - 1⌋₊ : ℝ) + 1 ≤ t
        linarith
      · have := Nat.lt_floor_add_one (t - 1)
        show t < (⌊t - 1⌋₊ : ℝ) + 2
        linarith

theorem computationRule_leftHistory :
    ComputationRule Unit 1 (fun _ => 0) Set.univ id leftSchedule leftHistory := by
  rintro j a b (⟨k, hk⟩ | ⟨k, hk⟩) <;> simp only [Prod.mk.injEq, true_and] at hk <;>
    obtain ⟨rfl, rfl⟩ := hk <;> refine ⟨Set.mem_univ _, fun i _ => ?_⟩
  · simp [leftHistory, leftEnd_lt_one]
  · have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have h1 : ¬ (k : ℝ) + 2 < 1 := by linarith
    have h2 : ¬ (k : ℝ) + 1 < 1 := by linarith
    simp [leftHistory, h1, h2]

theorem buffersConstant_leftHistory :
    BuffersConstant Unit 1 (fun _ => 0) leftSchedule (noTransmissions 1) leftHistory := by
  intro j m s t hs hst hdisj i _
  simp only [leftHistory]
  by_cases hs1 : s < 1
  · by_cases ht1 : t < 1
    · simp [hs1, ht1]
    · exfalso
      obtain ⟨k, hk⟩ := exists_lt_leftEnd hs1
      have hmem : leftEnd (k + 1) ∈ Set.Ioc s t :=
        ⟨hk.trans (leftEnd_strictMono (Nat.lt_succ_self k)),
          (leftEnd_lt_one (k + 1)).le.trans (not_lt.mp ht1)⟩
      have hupd : leftEnd (k + 1) ∈ UpdateTimes 1 leftSchedule (noTransmissions 1) j m :=
        Or.inl ⟨Subsingleton.elim j m, leftEnd k, Or.inl ⟨k, rfl⟩⟩
      exact Set.disjoint_left.mp hdisj hmem hupd
  · have ht1 : ¬ t < 1 := fun h => hs1 (hst.trans_lt h)
    simp [hs1, ht1]

theorem assumptionA_leftSchedule : AssumptionA 1 leftSchedule (noTransmissions 1) := by
  intro j t _
  have := Nat.lt_floor_add_one t
  refine ⟨(⌊t⌋₊ : ℝ) + 2, by linarith,
    ⟨(⌊t⌋₊ : ℝ) + 1, (⌊t⌋₊ : ℝ) + 2, by linarith, le_rfl, Or.inr ⟨⌊t⌋₊, rfl⟩⟩,
    fun m hm => absurd (Subsingleton.elim m j) hm⟩

theorem mem_model_leftHistory :
    (leftSchedule, noTransmissions 1, leftHistory) ∈
      (totallyAsynchronousIterationModel Unit 1 (fun _ => 0) Set.univ id).1 :=
  ((totallyAsynchronousIterationModel Unit 1 (fun _ => 0) Set.univ id).2 _ _ _).mpr
    ⟨isSchedule_leftSchedule, fun _ _ _ _ h => (Set.notMem_empty _ h).elim,
      computationRule_leftHistory, fun _ _ _ _ h => (Set.notMem_empty _ h).elim,
      buffersConstant_leftHistory, assumptionA_leftSchedule⟩

/-- Without the hypothesis that every buffer has only finitely many updates in every bounded time
interval, the asynchronous convergence theorem is false: the one-node history `leftHistory` lies
in the model, the identity map and the sets `X^k = {0}` satisfy Assumption B, and the initial
buffer lies in `X^0`, but the buffer does not converge to `0`. -/
example : ¬ ∀ (I : Type) (n : ℕ) (owner : I → Fin n) (X : Set (I → EReal)) (f : X → X)
    (Xs : ℕ → Set (I → EReal)) (hXs : ∀ k, Xs k ⊆ X) (xStar : X), f xStar = xStar →
    (∀ y : ℕ → I → EReal, (∀ k, y k ∈ Xs k) →
      ∀ i, Tendsto (fun k => y k i) atTop (𝓝 (xStar.val i))) →
    (∀ k j (z : I → EReal) (hz : z ∈ Xs k),
      (fun i => if owner i = j then (f ⟨z, hXs k hz⟩).val i else z i) ∈ Xs k) →
    (∀ k j (z z' : I → EReal), z ∈ Xs k → z' ∈ Xs k →
      (fun i => if owner i = j then z' i else z i) ∈ Xs k) →
    (∀ k (y : Fin n → I → EReal) (hy : ∀ j, y j ∈ Xs k),
      (fun i => (f ⟨y (owner i), hXs k (hy (owner i))⟩).val i) ∈ Xs (k + 1)) →
    ∀ (σ : Schedule n) (τ : TransmissionIntervals n) (x : BufferHistory I n),
      (σ, τ, x) ∈ (totallyAsynchronousIterationModel I n owner X f).1 →
      (∀ j, x 0 j ∈ Xs 0) → ConvergenceQuestion I n X f x xStar := by
  intro h
  have hconv := (h Unit 1 (fun _ => 0) Set.univ id (fun _ => {0}) (fun _ => Set.subset_univ _)
    ⟨0, Set.mem_univ _⟩ rfl
    (fun y hy i => by
      have : (fun k => y k i) = fun _ => 0 := funext fun k => by
        rw [Set.mem_singleton_iff.mp (hy k)]
        rfl
      rw [this]
      exact tendsto_const_nhds)
    (fun k j z hz => by
      rw [Set.mem_singleton_iff] at hz ⊢
      subst hz
      funext i
      simp)
    (fun k j z z' hz hz' => by
      rw [Set.mem_singleton_iff] at hz hz' ⊢
      subst hz hz'
      funext i
      simp)
    (fun k y hy => by
      rw [Set.mem_singleton_iff]
      funext i
      exact congrFun (Set.mem_singleton_iff.mp (hy _)) i)
    leftSchedule (noTransmissions 1) leftHistory mem_model_leftHistory
    (fun _ => Set.mem_singleton_iff.mpr (funext fun _ => by simp [leftHistory]))).2 () 0
  have hone : Tendsto (fun t => leftHistory t 0 ()) atTop (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    simp [leftHistory, not_lt.mpr ht]
  exact absurd (tendsto_nhds_unique hone hconv) (by norm_num)

/-- `leftHistory` has infinitely many updates before time `1`. -/
example : ¬ (UpdateTimes 1 leftSchedule (noTransmissions 1) 0 0 ∩ Set.Iic 1).Finite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k => leftEnd (k + 1)) ?_ fun k => ?_
  · exact fun a b hab => by simpa using leftEnd_strictMono.injective hab
  · exact ⟨Or.inl ⟨rfl, leftEnd k, Or.inl ⟨k, rfl⟩⟩, (leftEnd_lt_one (k + 1)).le⟩

/-- A schedule cannot contain computations that accumulate from the right at time `1`. -/
example (σ : Schedule 1)
    (hσ : ∀ k : ℕ, (Activity.compute, 1 + (2⁻¹ : ℝ) ^ (k + 1), 1 + (2⁻¹ : ℝ) ^ k) ∈ σ 0) :
    ¬ IsSchedule 1 σ := by
  intro hS
  obtain ⟨e, he, he1, he2⟩ := hS.2.2 0 1 zero_le_one
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr he2) (by norm_num : (2⁻¹ : ℝ) < 1)
  have hpos := pow_pos (by norm_num : (0 : ℝ) < 2⁻¹) (k + 1)
  have hlt : (2⁻¹ : ℝ) ^ (k + 1) < 2⁻¹ ^ k :=
    pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) (Nat.lt_add_one k)
  have hne : e ≠ (Activity.compute, 1 + (2⁻¹ : ℝ) ^ (k + 1), 1 + (2⁻¹ : ℝ) ^ k) := by
    rintro rfl
    dsimp only at he1
    linarith
  have hd := hS.2.1 0 he (hσ k) hne
  refine Set.disjoint_left.mp hd (show 1 + (2⁻¹ : ℝ) ^ (k + 1) ∈ Set.Ico e.2.1 e.2.2 from
    ⟨by linarith, by linarith⟩) ⟨le_rfl, by dsimp only; linarith⟩

/-- One node computing on `[k, k + 1)` for `k ≥ 0`. -/
noncomputable def unitSchedule : Schedule 1 := fun _ =>
  Set.range (fun k : ℕ => (Activity.compute, (k : ℝ), (k : ℝ) + 1))

/-- The theorem applies to the one-node history with the computations `[k, k + 1)` and the
buffer constantly `0`, with the identity map and the sets `X^k = {0}`. -/
example : ConvergenceQuestion Unit 1 (Set.univ : Set (Unit → EReal)) id (fun _ _ _ => 0)
    ⟨0, Set.mem_univ _⟩ := by
  have hS : IsSchedule 1 unitSchedule := by
    refine ⟨?_, fun _ => ?_, fun _ t ht => ?_⟩
    · rintro _ _ ⟨k, rfl⟩
      exact ⟨Nat.cast_nonneg k, by dsimp only; linarith⟩
    · rintro _ ⟨k, rfl⟩ _ ⟨k', rfl⟩ hne
      have hkk : k ≠ k' := fun h => hne (by rw [h])
      refine Set.disjoint_left.mpr fun t ht ht' => ?_
      have h1 := ht.1
      have h2 := ht.2
      have h3 := ht'.1
      have h4 := ht'.2
      dsimp only at h1 h2 h3 h4
      rcases lt_or_gt_of_ne hkk with h | h
      · have : (k : ℝ) + 1 ≤ k' := by exact_mod_cast Nat.succ_le_of_lt h
        linarith
      · have : (k' : ℝ) + 1 ≤ k := by exact_mod_cast Nat.succ_le_of_lt h
        linarith
    · exact ⟨_, ⟨⌊t⌋₊, rfl⟩, Nat.floor_le ht, Nat.lt_floor_add_one t⟩
  have hmodel : (unitSchedule, noTransmissions 1, (fun _ _ _ => 0 : BufferHistory Unit 1)) ∈
      (totallyAsynchronousIterationModel Unit 1 (fun _ => 0) Set.univ id).1 := by
    refine ((totallyAsynchronousIterationModel Unit 1 (fun _ => 0) Set.univ id).2 _ _ _).mpr
      ⟨hS, fun _ _ _ _ h => (Set.notMem_empty _ h).elim,
        fun _ _ _ _ => ⟨Set.mem_univ _, fun _ _ => rfl⟩,
        fun _ _ _ _ h => (Set.notMem_empty _ h).elim, fun _ _ _ _ _ _ _ _ _ => rfl,
        fun j t _ => ?_⟩
    have := Nat.lt_floor_add_one t
    refine ⟨(⌊t⌋₊ : ℝ) + 2, by linarith,
      ⟨(⌊t⌋₊ : ℝ) + 1, (⌊t⌋₊ : ℝ) + 2, by linarith, le_rfl, ⟨⌊t⌋₊ + 1, ?_⟩⟩,
      fun m hm => absurd (Subsingleton.elim m j) hm⟩
    simp only [Nat.cast_add, Nat.cast_one]
    ring_nf
  refine asynchronous_convergence Unit 1 (fun _ => 0) Set.univ id (fun _ => {0})
    (fun _ => Set.subset_univ _) ⟨0, Set.mem_univ _⟩ rfl ?_ ?_ ?_ ?_ unitSchedule
    (noTransmissions 1) (fun _ _ _ => 0) hmodel ?_ fun _ => rfl
  · intro y hy i
    have : (fun k => y k i) = fun _ => 0 := funext fun k => by
      rw [Set.mem_singleton_iff.mp (hy k)]
      rfl
    rw [this]
    exact tendsto_const_nhds
  · intro k j z hz
    rw [Set.mem_singleton_iff] at hz ⊢
    subst hz
    funext i
    simp
  · intro k j z z' hz hz'
    rw [Set.mem_singleton_iff] at hz hz' ⊢
    subst hz hz'
    funext i
    simp
  · intro k y hy
    rw [Set.mem_singleton_iff]
    funext i
    exact congrFun (Set.mem_singleton_iff.mp (hy _)) i
  · intro j m T
    refine ((Finset.range (⌊T⌋₊ + 1)).finite_toSet.image (fun k : ℕ => (k : ℝ) + 1)).subset ?_
    rintro u ⟨(⟨-, a, k, hk⟩ | ⟨hjm, -⟩), huT⟩
    · simp only [Prod.mk.injEq, true_and] at hk
      obtain ⟨rfl, rfl⟩ := hk
      refine ⟨k, Finset.mem_coe.mpr (Finset.mem_range.mpr ?_), rfl⟩
      have hT : (k : ℝ) + 1 ≤ T := huT
      have : (k : ℝ) < ⌊T⌋₊ + 1 := by
        have := Nat.floor_le (show (0 : ℝ) ≤ T by have := Nat.cast_nonneg (α := ℝ) k; linarith)
        have h' : (k : ℝ) ≤ ⌊T⌋₊ := by
          exact_mod_cast Nat.le_floor (show (k : ℝ) ≤ T by linarith)
        linarith
      exact_mod_cast this
    · exact absurd (Subsingleton.elim j m) hjm

end CSLibExtTest.Computability.Distributed.AsynchronousConvergenceTests
